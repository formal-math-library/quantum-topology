import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.KeptSpaces

/-!
# Orders of flags of boxes that keep flats

The flags of boxes with disjoint roots in one member of a family are ordered by the inclusions that
keep the flats which the boxes meet. This order models the space of flags none of whose boxes
touches a flat only with its boundary.

## Main definitions

* `FactorizationHomology.BoxForest.KeptFlag`: the order of flags.

## Main results

* `FactorizationHomology.BoxForest.isWeakEquivalence_keptInclusion`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Topology
open CartesianMonoidalCategory (fst snd)
open Canon (IsWeakEquivalence singularIn)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {ι : Type} {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))}

theorem EndsMeet.mono {T : Set (Fin n)} {e e' : (Fin n → ℝ) × (Fin n → ℝ)} (he : EndsMeet S T e)
    (h : ∀ d, e'.1 d ≤ e.1 d ∧ e.2 d ≤ e'.2 d) : EndsMeet S T e' := fun d hd =>
  let ⟨s, hs, h₁, h₂⟩ := he d hd
  ⟨s, hs, (h d).1.trans_lt h₁, h₂.trans_le (h d).2⟩

/-- A smaller box meets at most one flat if a larger one does. -/
theorem RnBox.MeetsOnce.mono {a b : RnBox n} (hb : b.MeetsOnce S 𝒯) (h : a ≤ b) :
    a.MeetsOnce S 𝒯 := fun T hT ha d hd s hs s' hs' h₁ h₂ h₁' h₂' =>
  hb T hT (ha.mono h) d hd s hs s' hs' ((h d).1.trans_lt h₁) (h₂.trans_le (h d).2)
    ((h d).1.trans_lt h₁') (h₂'.trans_le (h d).2)

namespace BoxForest

/-- The flags of boxes with disjoint roots in one member of `𝒰`, ordered by the inclusions that keep
the flats which the boxes meet. -/
structure KeptFlag (F : BoxForest ι) (S : Fin n → Finset ℝ) (𝒯 : Set (Set (Fin n)))
    (𝒰 : Set (Set (RnBox n))) : Type where
  /-- The flag. -/
  flag : (F.disjointShape n).Flag
  mem : ∃ M ∈ 𝒰, ∀ r : F.Root, flag.1 r.1 ∈ M

variable {F : BoxForest ι} {𝒰 𝒱 : Set (Set (RnBox n))}

instance : PartialOrder (F.KeptFlag S 𝒯 𝒰) where
  le z z' := z.flag ≤ z'.flag ∧ ∀ a, ∀ T ∈ 𝒯, (z'.flag.1 a).Meets S T →
    (z.flag.1 a).Meets S T
  le_refl _ := ⟨le_rfl, fun _ _ _ h => h⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, fun a T hT hz => h.2 a T hT (h'.2 a T hT hz)⟩
  le_antisymm z z' h h' := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨z', hz'⟩ := z'
    obtain rfl : z = z' := le_antisymm h.1 h'.1
    rfl

/-- The points of the space in a flag that meet the same flats. -/
def keptMember (z : F.KeptFlag S 𝒯 𝒰) : Set (TopCat.of (F.keptIn S 𝒯 𝒰)) :=
  {e | e.1 ∈ (F.disjointShape n).member z.flag ∧ ∀ a, ∀ T ∈ 𝒯,
    (z.flag.1 a).Meets S T → EndsMeet S T (e.1.1 a)}

theorem endsMeet_of_member {z : (F.disjointShape n).Flag} {e : (F.disjointShape n).top}
    (he : e ∈ (F.disjointShape n).member z) {a : ι} {T : Set (Fin n)} (h : EndsMeet S T (e.1 a)) :
    (z.1 a).Meets S T :=
  h.mono fun d => ⟨(he a d).1.le, (he a d).2.le⟩

theorem endsMiss_of_member {z : (F.disjointShape n).Flag} {e : (F.disjointShape n).top}
    (he : e ∈ (F.disjointShape n).member z) {a : ι} {T : Set (Fin n)}
    (h : ¬ (z.1 a).Meets S T) : EndsMiss S T (e.1 a) := by
  simp only [EndsMeet, not_forall, not_exists, not_and, not_lt] at h
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d, hd, fun s hs => ?_⟩
  rcases lt_or_ge (z.1 a |>.lo d) s with h' | h'
  · exact .inr ((he a d).2.trans_le (h s hs h'))
  · exact .inl (h'.trans_lt (he a d).1)

theorem monotone_keptMember : Monotone (keptMember (F := F) (S := S) (𝒯 := 𝒯) (𝒰 := 𝒰)) :=
  fun _ _ h _ he => ⟨(F.disjointShape n).monotone_member h.1 he.1,
    fun a T hT hz => he.2 a T hT (h.2 a T hT hz)⟩

theorem isOpen_endsMeet [Finite ι] (a : ι) (T : Set (Fin n)) :
    IsOpen (X := (F.disjointShape n).top) {e | EndsMeet S T (e.1 a)} := by
  simp only [EndsMeet, ofPred_forall]
  refine isOpen_iInter_of_finite fun d => isOpen_iInter_of_finite fun _ => ?_
  have hc : Continuous fun e : (F.disjointShape n).top => e.1 a :=
    (continuous_apply a).comp continuous_subtype_val
  convert isOpen_biUnion fun s (_ : s ∈ S d) =>
    (isOpen_lt ((continuous_apply d).comp hc.fst) (continuous_const (y := s))).and
      (isOpen_lt (continuous_const (y := s)) ((continuous_apply d).comp hc.snd)) using 1
  ext e
  simp [and_left_comm]

theorem isOpen_keptMember [Finite ι] (z : F.KeptFlag S 𝒯 𝒰) : IsOpen (keptMember z) := by
  have h : keptMember z = Subtype.val ⁻¹' ((F.disjointShape n).member z.flag ∩ ⋂ a, ⋂ T : 𝒯,
      {e | (z.flag.1 a).Meets S T.1 → EndsMeet S T.1 (e.1 a)}) := by
    ext e
    simp only [keptMember, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, Subtype.forall]
  rw [h]
  refine IsOpen.preimage continuous_subtype_val (((F.disjointShape n).isOpen_member z.flag).inter
    (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun T => ?_))
  by_cases h : (z.flag.1 a).Meets S T.1
  · simpa only [h, true_imp_iff] using isOpen_endsMeet a T.1
  · simp only [h, false_imp_iff]
    exact isOpen_univ

/-- Around a point of the space there are small flags that meet the same flats. -/
theorem exists_kept_le [Finite ι] {e : (F.disjointShape n).top}
    (he : ∀ a, ∀ T ∈ 𝒯, EndsMeet S T (e.1 a) ∨ EndsMiss S T (e.1 a)) {w : (F.disjointShape n).Flag}
    (hw : e ∈ (F.disjointShape n).member w) :
    ∃ z ≤ w, e ∈ (F.disjointShape n).member z ∧ ∀ a, ∀ T ∈ 𝒯,
      (z.1 a).Meets S T → EndsMeet S T (e.1 a) := by
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ ∀ a d, ∀ s ∈ S d,
      (s < (e.1 a).1 d → s < (1 - t) * (e.1 a).1 d + t * (w.1 a).lo d) ∧
      ((e.1 a).2 d < s → (1 - t) * (e.1 a).2 d + t * (w.1 a).hi d < s) := by
    refine Filter.Eventually.and ?_ (eventually_all.2 fun a => eventually_all.2 fun d =>
      (Filter.eventually_all_finset _).2 fun s _ => Filter.Eventually.and ?_ ?_)
    · exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
    · by_cases h : s < (e.1 a).1 d
      · have hc : Continuous fun t : ℝ => (1 - t) * (e.1 a).1 d + t * (w.1 a).lo d := by fun_prop
        have := (hc.tendsto' 0 ((e.1 a).1 d) (by simp)).eventually (lt_mem_nhds h)
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht _ => ht
      · exact Eventually.of_forall fun t h' => absurd h' h
    · by_cases h : (e.1 a).2 d < s
      · have hc : Continuous fun t : ℝ => (1 - t) * (e.1 a).2 d + t * (w.1 a).hi d := by fun_prop
        have := (hc.tendsto' 0 ((e.1 a).2 d) (by simp)).eventually (gt_mem_nhds h)
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht _ => ht
      · exact Eventually.of_forall fun t h' => absurd h' h
  obtain ⟨t, ht, ht₁, h⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and key).exists
  replace ht : 0 < t := ht
  have h₁ : 0 < 1 - t := sub_pos.2 ht₁
  have hlo : ∀ a d, (w.1 a).lo d < (1 - t) * (e.1 a).1 d + t * (w.1 a).lo d ∧
      (1 - t) * (e.1 a).1 d + t * (w.1 a).lo d < (e.1 a).1 d := fun a d => by
    have := mul_pos h₁ (sub_pos.2 (hw a d).1)
    have := mul_pos ht (sub_pos.2 (hw a d).1)
    constructor <;> linarith
  have hhi : ∀ a d, (1 - t) * (e.1 a).2 d + t * (w.1 a).hi d < (w.1 a).hi d ∧
      (e.1 a).2 d < (1 - t) * (e.1 a).2 d + t * (w.1 a).hi d := fun a d => by
    have := mul_pos h₁ (sub_pos.2 (hw a d).2)
    have := mul_pos ht (sub_pos.2 (hw a d).2)
    constructor <;> linarith
  let z : ι → RnBox n := fun a => .ofEnds (fun d => (1 - t) * (e.1 a).1 d + t * (w.1 a).lo d)
    (fun d => (1 - t) * (e.1 a).2 d + t * (w.1 a).hi d) fun d =>
      (hlo a d).2.trans ((e.2.1 a d).trans (hhi a d).2)
  have hzw : ∀ a, z a ≤ w.1 a := fun a d => by
    simp only [z, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
    exact ⟨(hlo a d).1.le, (hhi a d).1.le⟩
  have hez : ∀ a d, (z a).lo d < (e.1 a).1 d ∧ (e.1 a).2 d < (z a).hi d := fun a d => by
    simp only [z, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
    exact ⟨(hlo a d).2, (hhi a d).2⟩
  refine ⟨⟨z, fun a b hab d => ?_, fun a a' hs hne => (w.2.disjoint a a' hs hne).mono
    (RnBox.set_mono (hzw a)) (RnBox.set_mono (hzw a')),
    fun a => (RnBox.set_mono (hzw a)).trans (w.2.subset a)⟩, hzw, hez, fun a T hT hz => ?_⟩
  · have h₂ := e.2.2.1 a b hab d
    have h₃ := w.2.le a b hab d
    simp only [z, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left h₂.1 h₁.le) (mul_le_mul_of_nonneg_left h₃.1 ht.le),
      add_le_add (mul_le_mul_of_nonneg_left h₂.2 h₁.le) (mul_le_mul_of_nonneg_left h₃.2 ht.le)⟩
  · refine (he a T hT).resolve_right fun ⟨d, hd, hd'⟩ => ?_
    obtain ⟨s, hs, hzd⟩ := hz d hd
    simp only [z, RnBox.lo_ofEnds, RnBox.hi_ofEnds] at hzd
    exact (hd' s hs).elim (fun h' => lt_asymm hzd.1 ((h a d s hs).1 h')) fun h' =>
      lt_asymm hzd.2 ((h a d s hs).2 h')

/-- The ends of the boxes that lie strictly in a flag and meet the same flats. -/
def keptEnds (z : F.KeptFlag S 𝒯 𝒰) : Set (ι → (Fin n → ℝ) × (Fin n → ℝ)) :=
  (F.disjointShape n).memberEnds z.flag ∩ {e | ∀ a, ∀ T ∈ 𝒯,
    (z.flag.1 a).Meets S T → EndsMeet S T (e a)}

theorem nonempty_keptEnds [Finite ι] (z : F.KeptFlag S 𝒯 𝒰) : (keptEnds z).Nonempty := by
  have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a d, 2 * t < (z.flag.1 a).hi d - (z.flag.1 a).lo d ∧
      ∀ s ∈ S d, ((z.flag.1 a).lo d < s → (z.flag.1 a).lo d + t < s) ∧
        (s < (z.flag.1 a).hi d → s < (z.flag.1 a).hi d - t) :=
    eventually_all.2 fun a => eventually_all.2 fun d => by
      have h := sub_pos.2 ((z.flag.1 a).lo_lt_hi d)
      refine Filter.Eventually.and ?_
        ((Filter.eventually_all_finset _).2 fun s _ => Filter.Eventually.and ?_ ?_)
      · filter_upwards [Ioo_mem_nhdsGT (half_pos h)] with t ht using by linarith [ht.2]
      · by_cases h : (z.flag.1 a).lo d < s
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with t ht _ using by linarith [ht.2]
        · exact Eventually.of_forall fun t h' => absurd h' h
      · by_cases h : s < (z.flag.1 a).hi d
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with t ht _ using by linarith [ht.2]
        · exact Eventually.of_forall fun t h' => absurd h' h
  obtain ⟨t, ht, htz⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and this).exists
  replace ht : 0 < t := ht
  refine ⟨fun a => (fun i => (z.flag.1 a).lo i + t, fun i => (z.flag.1 a).hi i - t),
    fun a i => ⟨by simp [ht], by linarith [(htz a i).1], by simp [ht], fun b hb => ?_⟩,
    fun a T hT hz d hd => ?_⟩
  · obtain ⟨h₁, h₂⟩ := z.flag.2.le a b hb i
    constructor <;> simp only <;> linarith
  · obtain ⟨s, hs, h₁, h₂⟩ := hz d hd
    exact ⟨s, hs, ((htz a d).2 s hs).1 h₁, ((htz a d).2 s hs).2 h₂⟩

/-- The boxes of a flag meet at most one flat if those of the members do. -/
theorem meetsOnce_keptFlag (honce : ∀ M ∈ 𝒰, ∀ b ∈ M, b.MeetsOnce S 𝒯) (z : F.KeptFlag S 𝒯 𝒰)
    (a : ι) : (z.flag.1 a).MeetsOnce S 𝒯 := by
  induction hd : F.depth a using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    cases h : F.parent a with
    | none =>
      obtain ⟨M, hM, hz⟩ := z.mem
      exact honce M hM _ (hz ⟨a, h⟩)
    | some b => exact (ih _ (hd ▸ F.depth_lt h) b rfl).mono (z.flag.2.le a b h)

theorem convex_keptEnds (honce : ∀ M ∈ 𝒰, ∀ b ∈ M, b.MeetsOnce S 𝒯) (z : F.KeptFlag S 𝒯 𝒰) :
    Convex ℝ (keptEnds z) := fun e he e' he' u v hu hv huv =>
  ⟨(F.disjointShape n).convex_memberEnds z.flag he.1 he'.1 hu hv huv, fun a T hT hz d hd => by
    obtain ⟨s, hs, h₁, h₂⟩ := he.2 a T hT hz d hd
    obtain ⟨s', hs', h₁', h₂'⟩ := he'.2 a T hT hz d hd
    obtain rfl := meetsOnce_keptFlag honce z a T hT hz d hd s hs s' hs' ((he.1 a d).1.trans h₁)
      (h₂.trans (he.1 a d).2.2.1) ((he'.1 a d).1.trans h₁') (h₂'.trans (he'.1 a d).2.2.1)
    exact ⟨s, hs, convex_Iio s h₁ h₁' hu hv huv, convex_Ioi s h₂ h₂' hu hv huv⟩⟩

theorem contractibleSpace_keptMember [Finite ι] (honce : ∀ M ∈ 𝒰, ∀ b ∈ M, b.MeetsOnce S 𝒯)
    (z : F.KeptFlag S 𝒯 𝒰) : ContractibleSpace (keptMember z) :=
  have : ContractibleSpace (keptEnds z) :=
    (convex_keptEnds honce z).contractibleSpace (nonempty_keptEnds z)
  let h : keptMember z ≃ₜ keptEnds z :=
    { toFun x := ⟨x.1.1.1, fun a i => ⟨(x.2.1 a i).1, x.1.1.2.1 a i, (x.2.1 a i).2,
        fun b hb => x.1.1.2.2.1 a b hb i⟩, x.2.2⟩
      invFun x :=
        have hx : (⟨x.1, (F.disjointShape n).memberEnds_subset_space z.flag x.2.1⟩ :
            (F.disjointShape n).top) ∈ (F.disjointShape n).member z.flag :=
          fun a i => ⟨(x.2.1 a i).1, (x.2.1 a i).2.2.1⟩
        ⟨⟨_, fun a T hT => (em ((z.flag.1 a).Meets S T)).imp (x.2.2 a T hT)
          (endsMiss_of_member hx), z.mem.imp fun _ hM => ⟨hM.1, fun r => ⟨_, hM.2 r, hx r.1⟩⟩⟩,
          hx, x.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _ }
  h.contractibleSpace

/-- The mapping simplex between the order of flags and the space that it models. -/
abbrev keptZigzag (F : BoxForest ι) (S : Fin n → Finset ℝ) (𝒯 : Set (Set (Fin n)))
    (𝒰 : Set (Set (RnBox n))) : (nerve (F.KeptFlag S 𝒯 𝒰) ⊗
      TopCat.toSSet.obj (TopCat.of (F.keptIn S 𝒯 𝒰)) : SSet.{0}).Subcomplex :=
  SSet.mappingSimplex (singularIn.family keptMember)

theorem isWeakEquivalence_keptZigzag_fst [Finite ι]
    (honce : ∀ M ∈ 𝒰, ∀ b ∈ M, b.MeetsOnce S 𝒯) :
    IsWeakEquivalence ((F.keptZigzag S 𝒯 𝒰).ι ≫ fst _ _) :=
  have := contractibleSpace_keptMember (F := F) honce
  singularIn.isWeakEquivalence_fst _ monotone_keptMember

theorem isOpen_rootBound {U : F.Root → Set (Fin n → ℝ)} (hU : ∀ r, IsOpen (U r)) (a : ι) :
    IsOpen (F.rootBound U a) := by
  by_cases h : F.parent a = none
  · rw [F.rootBound_of_root U ⟨a, h⟩]
    exact hU _
  · convert isOpen_univ
    exact eq_univ_of_forall fun x h' => absurd h' h

theorem isWeakEquivalence_keptZigzag_snd [Finite ι] (hlow : ∀ M ∈ 𝒰, IsLowerSet M) :
    IsWeakEquivalence ((F.keptZigzag S 𝒯 𝒰).ι ≫ snd _ _) := by
  refine singularIn.isWeakEquivalence_snd _ isOpen_keptMember (fun e => ?_) fun p q hpq => ?_
  · obtain ⟨he, M, hM, hroot⟩ := e.2
    choose b hb hlt using hroot
    have he' : e.1.1 ∈ (F.shapeAt (fun r => (b r).set) fun _ _ => True).space :=
      ⟨e.1.2.1, e.1.2.2.1, e.1.2.2.2.1, fun a x hx h => RnBox.mem_set.2 fun i =>
        ⟨(hlt ⟨a, h⟩ i).1.trans_le (hx.1 i), (hx.2 i).trans_lt (hlt ⟨a, h⟩ i).2⟩⟩
    obtain ⟨w, hw⟩ := (F.shapeAt (fun r => (b r).set) fun _ _ => True).exists_mem_member
      (fun a => isOpen_rootBound (fun r => (b r).isOpen_set) a) ⟨e.1.1, he'⟩
    obtain ⟨z, hz, hez⟩ := exists_kept_le he
      (w := (le_shapeAt (R := fun _ _ => True) fun _ => subset_univ _).flag w) hw
    refine ⟨⟨z, M, hM, fun r => hlow M hM ((hz r.1).trans (RnBox.set_subset_iff.1 ?_)) (hb r)⟩, hez⟩
    exact (w.2.subset r.1).trans (F.rootBound_of_root (fun r => (b r).set) r).subset
  · obtain ⟨e, hp, hq⟩ := hpq
    obtain ⟨r, hr, hsub⟩ := (F.disjointShape n).exists_glb_member p.flag q.flag ⟨e.1, hp.1, hq.1⟩
    have hrp := hr.1 (mem_insert _ _)
    have hrq := hr.1 (mem_insert_of_mem _ rfl)
    have her := hsub ⟨hp.1, hq.1⟩
    let s : F.KeptFlag S 𝒯 𝒰 :=
      ⟨r, p.mem.imp fun M hM => ⟨hM.1, fun i => hlow M hM.1 (hrp i.1) (hM.2 i)⟩⟩
    refine ⟨s, ⟨?_, fun t ht => ?_⟩, fun x hx => ?_⟩
    · rintro t (rfl | rfl)
      exacts [⟨hrp, fun a T hT h => endsMeet_of_member her (hp.2 a T hT h)⟩,
        ⟨hrq, fun a T hT h => endsMeet_of_member her (hq.2 a T hT h)⟩]
    · have htp := ht (mem_insert p {q})
      refine ⟨hr.2 ?_, fun a T hT h => htp.2 a T hT (h.mono fun d => hrp a d)⟩
      rintro u (rfl | rfl)
      exacts [htp.1, (ht (mem_insert_of_mem p (mem_singleton q))).1]
    · exact ⟨hsub ⟨hx.1.1, hx.2.1⟩, fun a T hT h => hx.1.2 a T hT (h.mono fun d => hrp a d)⟩

/-- Enlarging the members, as a map of orders of flags. -/
def keptInclusion (hle : ∀ M ∈ 𝒰, ∃ N ∈ 𝒱, M ⊆ N) : F.KeptFlag S 𝒯 𝒰 ⥤ F.KeptFlag S 𝒯 𝒱 :=
  Monotone.functor (f := fun z => ⟨z.flag, z.mem.elim fun M hM => (hle M hM.1).imp fun _ hN =>
    ⟨hN.1, fun r => hN.2 (hM.2 r)⟩⟩) fun _ _ h => h

/-- **Enlarging the members is a weak equivalence of orders of flags if it is one of spaces.** -/
theorem isWeakEquivalence_keptInclusion [Finite ι] (hle : ∀ M ∈ 𝒰, ∃ N ∈ 𝒱, M ⊆ N)
    (h𝒰 : ∀ M ∈ 𝒰, IsLowerSet M) (h𝒱 : ∀ M ∈ 𝒱, IsLowerSet M)
    (honce : ∀ M ∈ 𝒱, ∀ b ∈ M, b.MeetsOnce S 𝒯)
    (h : IsWeakEquivalence (TopCat.toSSet.map (X := TopCat.of (F.keptIn S 𝒯 𝒰))
      (Y := TopCat.of (F.keptIn S 𝒯 𝒱))
      (TopCat.ofHom ⟨Set.inclusion (keptIn_mono hle), continuous_inclusion _⟩))) :
    IsWeakEquivalence (nerveMap (keptInclusion (F := F) (S := S) (𝒯 := 𝒯) hle)) := by
  have honce' : ∀ M ∈ 𝒰, ∀ b ∈ M, b.MeetsOnce S 𝒯 := fun M hM b hb =>
    let ⟨N, hN, hMN⟩ := hle M hM
    honce N hN b (hMN hb)
  let s := TopCat.toSSet.map (X := TopCat.of (F.keptIn S 𝒯 𝒰)) (Y := TopCat.of (F.keptIn S 𝒯 𝒱))
    (TopCat.ofHom ⟨Set.inclusion (keptIn_mono hle), continuous_inclusion _⟩)
  let i := nerveMap (keptInclusion (F := F) (S := S) (𝒯 := 𝒯) hle)
  let z : (F.keptZigzag S 𝒯 𝒰 : SSet.{0}) ⟶ (F.keptZigzag S 𝒯 𝒱 : SSet.{0}) :=
    SSet.Subcomplex.lift ((F.keptZigzag S 𝒯 𝒰).ι ≫ (i ⊗ₘ s)) (by
      rintro m - ⟨p, rfl⟩ i x
      exact p.2 i x)
  have e₁ : z ≫ (F.keptZigzag S 𝒯 𝒱).ι ≫ snd _ _ = ((F.keptZigzag S 𝒯 𝒰).ι ≫ snd _ _) ≫ s := rfl
  have e₂ : z ≫ (F.keptZigzag S 𝒯 𝒱).ι ≫ fst _ _ = ((F.keptZigzag S 𝒯 𝒰).ι ≫ fst _ _) ≫ i := rfl
  have hz : IsWeakEquivalence z := by
    refine (isWeakEquivalence_keptZigzag_snd h𝒱).comp_iff_left.1 ?_
    rw [e₁]
    exact (isWeakEquivalence_keptZigzag_snd h𝒰).comp h
  refine (isWeakEquivalence_keptZigzag_fst honce').comp_iff_right.1 ?_
  change IsWeakEquivalence (((F.keptZigzag S 𝒯 𝒰).ι ≫ fst _ _) ≫ i)
  rw [← e₂]
  exact hz.comp (isWeakEquivalence_keptZigzag_fst honce)

end BoxForest

end FactorizationHomology
