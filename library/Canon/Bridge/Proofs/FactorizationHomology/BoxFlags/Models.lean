import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.CubeCarriers

/-!
# Flags and carriers of cubes model the cells of a forest

The cells whose tuples of boxes come with a simplex of tuples inside them model both the cells,
as the tuples inside a given one form a convex set, and the space of cells, by a cover with
meets.  So the nerve of the order of flags of a forest, at the identities, and the singular
simplicial set of the assignments that carry the cubes, at the constant chain, map to the
simplicial set of cells by weak equivalences.

## Main definitions

* `FactorizationHomology.BoxForest.ofCarriers`: carriers of the cubes as cells.

## Main results

* `FactorizationHomology.BoxForest.isWeakEquivalence_ofFlags`
* `FactorizationHomology.BoxForest.isWeakEquivalence_ofCarriers`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Topology
open CartesianMonoidalCategory (fst snd lift)
open Canon (IsWeakEquivalence singularIn)

noncomputable section

namespace Canon.singularIn

variable {X : TopCat.{0}} {P : Type} [PartialOrder P] (U : P → Set X)

/-- The projection to the singular simplices of the space, for a cover with meets by sets whose
interiors cover it. -/
theorem isWeakEquivalence_snd_of_interior (hcover : ∀ x, ∃ p, x ∈ interior (U p))
    (hmeet : ∀ p q, (U p ∩ U q).Nonempty → ∃ r, IsGLB {p, q} r ∧ U p ∩ U q ⊆ U r) :
    IsWeakEquivalence ((SSet.mappingSimplex (family U)).ι ≫ snd _ _) := by
  let A : (TopCat.toSSet.obj X).Subcomplex :=
    { obj := fun L ↦ {σ | ∃ p, σ ∈ (singularIn (U p)).obj L}
      map := fun φ σ ⟨p, hp⟩ ↦ ⟨p, (singularIn (U p)).map φ hp⟩ }
  have hA : ∀ t, family U t ≤ A := fun t L σ hσ ↦ ⟨_, hσ⟩
  have h₁ : IsWeakEquivalence (SSet.mappingSimplex.toUnion (family U) A hA) := by
    refine SSet.mappingSimplex.isWeakEquivalence_toUnion _ A hA fun {m} σ ⟨p₀, hp₀⟩ ↦ ?_
    let Q : ObjectProperty P := fun p ↦ σ ∈ (singularIn (U p)).obj (op ⦋m⦌)
    let z₀ : TopologicalSimplex m := stdSimplex.vertex 0
    have hne : ∀ p : Q.FullSubcategory, (U p.1 ∩ U p₀).Nonempty :=
      fun p ↦ ⟨_, p.2 z₀, hp₀ z₀⟩
    choose r hr hsub using fun p : Q.FullSubcategory ↦ hmeet p.1 p₀ (hne p)
    have hQ : ∀ p, Q (r p) := fun p z ↦ hsub p ⟨p.2 z, hp₀ z⟩
    have hc : IsWeakEquivalence (Limits.terminal.from (nerve Q.FullSubcategory)) :=
      isWeakEquivalence_terminalFrom_nerve_of_subsingleton (fun p ↦ ⟨r p, hQ p⟩) ⟨p₀, hp₀⟩
        (fun X Y ↦ ⟨fun f g ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩)
        (fun p ↦ ⟨ObjectProperty.homMk (homOfLE ((hr p).1 (Set.mem_insert _ _)))⟩)
        (fun p ↦ ⟨ObjectProperty.homMk (homOfLE ((hr p).1 (Set.mem_insert_of_mem _ rfl)))⟩)
        fun {p q} f ↦ ⟨ObjectProperty.homMk (homOfLE ((hr q).2 (by
          rintro x (rfl | rfl)
          · exact ((hr p).1 (Set.mem_insert _ _)).trans f.hom.le
          · exact (hr p).1 (Set.mem_insert_of_mem _ rfl))))⟩
    let u : (SSet.indexPart (family U) σ : SSet.{0}) ⟶ nerve Q.FullSubcategory :=
      { app := fun L ↦ ↾fun c ↦ Q.lift c.1 c.2
        naturality := fun _ _ _ ↦ rfl }
    have : IsIso u := ⟨⟨{ app := fun L ↦ ↾fun c ↦ ⟨c ⋙ Q.ι, fun i ↦ (c.obj i).property⟩
                          naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
    have := (IsWeakEquivalence.of_isIso u).comp hc
    rwa [Limits.terminal.comp_from] at this
  have h₂ : IsWeakEquivalence A.ι := by
    refine AffinePullback.isWeakEquivalence_of_openCover
      (fun {m n} g σ ↦ (X.toSSetObjEquiv (op ⦋m⦌)).symm ((X.toSSetObjEquiv (op ⦋n⦌) σ).comp g))
      (fun {m n} α σ ↦ (Equiv.symm_apply_eq _).2 (ContinuousMap.ext fun z ↦
        (toSSetObjEquiv_map_apply α.op σ z).symm))
      (fun v u σ ↦ by rw [Equiv.apply_symm_apply, ContinuousMap.comp_assoc])
      (fun {m n} g σ ⟨p, hp⟩ ↦ ⟨p, fun z ↦ by rw [Equiv.apply_symm_apply]; exact hp (g z)⟩)
      fun n σ ↦ ⟨P, fun p ↦ X.toSSetObjEquiv (op ⦋n⦌) σ ⁻¹' interior (U p),
        fun p ↦ isOpen_interior.preimage (X.toSSetObjEquiv (op ⦋n⦌) σ).continuous,
        fun z ↦ hcover _,
        fun m g p hg ↦ ⟨p, fun z ↦ by
          rw [Equiv.apply_symm_apply]; exact interior_subset (hg ⟨z, rfl⟩)⟩⟩
  have e : SSet.mappingSimplex.toUnion (family U) A hA ≫ A.ι =
      (SSet.mappingSimplex (family U)).ι ≫ snd _ _ := by
    rw [SSet.mappingSimplex.toUnion]
    exact Subfunctor.lift_ι _ _
  rw [← e]
  exact h₁.comp h₂

end Canon.singularIn

namespace FactorizationHomology.BoxForest

variable {n : ℕ} {ι : Type} (T : BoxForest ι)

/-- The points of the space of cells inside a tuple that their assignment carries. -/
def cellMember (z : Tuples n ι) : Set (T.cellSpace n) :=
  {p | T.Carries z p.1.1 ∧ p.1.2 ∈ inside z}

/-- Disjoint boxes are apart in some coordinate. -/
theorem exists_coord_apart {a b : RnBox n} (h : Disjoint a.set b.set) :
    ∃ i, a.hi i ≤ b.lo i ∨ b.hi i ≤ a.lo i := by
  by_contra hc
  push Not at hc
  have hm : ∀ i, max (a.lo i) (b.lo i) < min (a.hi i) (b.hi i) := fun i =>
    max_lt (lt_min (a.lo_lt_hi i) (hc i).2) (lt_min (hc i).1 (b.lo_lt_hi i))
  refine h.ne_of_mem (a := fun i => (max (a.lo i) (b.lo i) + min (a.hi i) (b.hi i)) / 2)
    (b := fun i => (max (a.lo i) (b.lo i) + min (a.hi i) (b.hi i)) / 2)
    (RnBox.mem_set.2 fun i => ?_) (RnBox.mem_set.2 fun i => ?_) rfl <;>
  · have := hm i
    constructor <;> linarith [le_max_left (a.lo i) (b.lo i), le_max_right (a.lo i) (b.lo i),
      min_le_left (a.hi i) (b.hi i), min_le_right (a.hi i) (b.hi i)]

theorem exists_glb_cellMember (z w : Tuples n ι)
    (h : (T.cellMember z ∩ T.cellMember w).Nonempty) :
    ∃ r, IsGLB {z, w} r ∧ T.cellMember z ∩ T.cellMember w ⊆ T.cellMember r := by
  obtain ⟨p, ⟨-, hz⟩, -, hw⟩ := h
  choose r hr hlo hhi using fun a => RnBox.exists_meet_of_lt (fun i => (hz a i).2.1.le)
    (fun i => ⟨(hz a i).1, (hz a i).2.2⟩) fun i => ⟨(hw a i).1, (hw a i).2.2⟩
  have hrz : ∀ a, r a ≤ z a := fun a => (hr a).1 (mem_insert _ _)
  have hrw : ∀ a, r a ≤ w a := fun a => (hr a).1 (mem_insert_of_mem _ rfl)
  refine ⟨r, ⟨?_, fun s hs a => (hr a).2 ?_⟩, fun x hx => ⟨⟨fun a b hab => (hr b).2 ?_,
    fun a a' hs hne => ?_⟩, fun a i => ?_⟩⟩
  · rintro s (rfl | rfl)
    exacts [hrz, hrw]
  · rintro b (rfl | rfl)
    exacts [hs (mem_insert _ _) a, hs (mem_insert_of_mem _ rfl) a]
  · rintro s (rfl | rfl)
    exacts [((x.1.1 a).onBox_le_iff.2 (hrz a)).trans (hx.1.1.le a b hab),
      ((x.1.1 a).onBox_le_iff.2 (hrw a)).trans (hx.2.1.le a b hab)]
  · exact (hx.1.1.disjoint a a' hs hne).mono (RnBox.set_mono ((x.1.1 a).onBox_le_iff.2 (hrz a)))
      (RnBox.set_mono ((x.1.1 a').onBox_le_iff.2 (hrz a')))
  · rw [show (r a).lo = _ from hlo a, show (r a).hi = _ from hhi a]
    exact ⟨max_lt (hx.1.2 a i).1 (hx.2.2 a i).1, (hx.1.2 a i).2.1,
      lt_min (hx.1.2 a i).2.2 (hx.2.2 a i).2.2⟩

variable [Finite ι]

theorem exists_mem_interior_cellMember (p : T.cellSpace n) :
    ∃ z, p ∈ interior (T.cellMember z) := by
  obtain ⟨y, hy⟩ := T.exists_flag_rootEnds p
  have ht' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a i,
      (y.1 a).lo i + t * (T.depth a + 1) < (T.rootEnds p a).1 i ∧
        (T.rootEnds p a).2 i < (y.1 a).hi i - t * (T.depth a + 1) := by
    refine eventually_all.2 fun a => eventually_all.2 fun i => ?_
    have h₁ := sub_pos.2 (hy a i).1
    have h₂ := sub_pos.2 (hy a i).2.2
    obtain ⟨d, hd, hd₁, hd₂⟩ : ∃ d > (0 : ℝ), (y.1 a).lo i + d ≤ (T.rootEnds p a).1 i ∧
        (T.rootEnds p a).2 i ≤ (y.1 a).hi i - d := by
      refine ⟨min ((T.rootEnds p a).1 i - (y.1 a).lo i) ((y.1 a).hi i - (T.rootEnds p a).2 i),
        lt_min h₁ h₂, ?_, ?_⟩
      · have := min_le_left ((T.rootEnds p a).1 i - (y.1 a).lo i)
          ((y.1 a).hi i - (T.rootEnds p a).2 i)
        linarith
      · have := min_le_right ((T.rootEnds p a).1 i - (y.1 a).lo i)
          ((y.1 a).hi i - (T.rootEnds p a).2 i)
        linarith
    have hk : (0 : ℝ) < T.depth a + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos hd hk)] with t ht
    have := (lt_div_iff₀ hk).1 ht.2
    constructor <;> linarith
  obtain ⟨t, ht, hty⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and ht').exists
  replace ht : 0 < t := ht
  have hpos : ∀ a, 0 < t * ((T.depth a : ℝ) + 1) := fun a => by positivity
  let z' : Tuples n ι := fun a => RnBox.ofEnds (fun i => (y.1 a).lo i + t * (T.depth a + 1))
    (fun i => (y.1 a).hi i - t * (T.depth a + 1)) fun i => by
      linarith [(hty a i).1, (hty a i).2, (hy a i).2.1]
  let A : ι → BoxMap n := p.1.1
  let z : Tuples n ι := fun a => (T.toRoot A a)⁻¹.onBox (z' a)
  let S : Set (T.cellSpace n) :=
    {x | (∀ a b, T.parent a = some b → ∀ i, (z b).lo i < (x.1.1 a).toFun (z a).lo i ∧
        (x.1.1 a).toFun (z a).hi i < (z b).hi i) ∧
      (∀ a a', T.Sibling a a' → a ≠ a' → ∃ i,
        (x.1.1 a).toFun (z a).hi i < (x.1.1 a').toFun (z a').lo i ∨
          (x.1.1 a').toFun (z a').hi i < (x.1.1 a).toFun (z a).lo i) ∧
      ∀ a i, (z a).lo i < (x.1.2 a).1 i ∧ (x.1.2 a).2 i < (z a).hi i}
  have hS : S ⊆ T.cellMember z := fun x hx => by
    obtain ⟨h₁, h₂, h₃⟩ := hx
    refine ⟨⟨fun a b hab i => ?_, fun a a' hs hne => ?_⟩, fun a i => ?_⟩
    · simp only [BoxMap.lo_onBox, BoxMap.hi_onBox]
      exact ⟨(h₁ a b hab i).1.le, (h₁ a b hab i).2.le⟩
    · obtain ⟨i, hi⟩ := h₂ a a' hs hne
      refine Set.disjoint_left.2 fun v hv hv' => ?_
      have e₁ := RnBox.mem_set.1 hv i
      have e₂ := RnBox.mem_set.1 hv' i
      simp only [BoxMap.lo_onBox, BoxMap.hi_onBox] at e₁ e₂
      rcases hi with hi | hi <;> linarith
    · obtain ⟨w, -, hw⟩ := x.2
      exact ⟨(h₃ a i).1, (hw a i).2.1, (h₃ a i).2⟩
  refine ⟨z, interior_maximal hS ?_ ?_⟩
  · have hA : ∀ a (v : Fin n → ℝ) i,
        Continuous fun x : T.cellSpace n => (x.1.1 a).toFun v i := fun a v i => by
      have h : Continuous fun x : T.cellSpace n => x.1.1 a :=
        (continuous_apply a).comp (continuous_fst.comp continuous_subtype_val)
      exact (((continuous_apply i).comp (BoxMap.continuous_scale.comp h)).mul
        continuous_const).add ((continuous_apply i).comp (BoxMap.continuous_shift.comp h))
    have hb : ∀ a i, Continuous (fun x : T.cellSpace n => (x.1.2 a).1 i) ∧
        Continuous fun x : T.cellSpace n => (x.1.2 a).2 i := fun a i => by
      have h : Continuous fun x : T.cellSpace n => x.1.2 a :=
        (continuous_apply a).comp (continuous_snd.comp continuous_subtype_val)
      exact ⟨(continuous_apply i).comp h.fst, (continuous_apply i).comp h.snd⟩
    simp only [S, ofPred_and, ofPred_forall, ofPred_exists, ofPred_or]
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
        isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun i =>
          (isOpen_lt continuous_const (hA a _ i)).inter (isOpen_lt (hA a _ i) continuous_const)
    · exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun a' =>
        isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_iUnion fun i =>
          (isOpen_lt (hA a _ i) (hA a' _ i)).union (isOpen_lt (hA a' _ i) (hA a _ i))
    · exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (hb a i).1).inter (isOpen_lt (hb a i).2 continuous_const)
  · have key : ∀ {a b}, T.parent a = some b → ∀ v : Fin n → ℝ,
        (A a).toFun ((T.toRoot A a)⁻¹.toFun v) = (T.toRoot A b)⁻¹.toFun v := fun {a b} hab v => by
      rw [← BoxMap.toFun_mul, T.toRoot_eq_mul _ hab, mul_inv_rev, mul_inv_cancel_left]
    refine ⟨fun a b hab i => ?_, fun a a' hs hne => ?_, fun a i => ?_⟩
    · simp only [z, BoxMap.lo_onBox, BoxMap.hi_onBox]
      show _ < (A a).toFun _ i ∧ (A a).toFun _ i < _
      rw [key hab, key hab, BoxMap.toFun_lt_iff, BoxMap.toFun_lt_iff]
      have hd : (T.depth b : ℝ) + 1 ≤ T.depth a := by exact_mod_cast T.depth_lt hab
      have h := y.2.le a b hab i
      simp only [z', RnBox.lo_ofEnds, RnBox.hi_ofEnds]
      have := mul_le_mul_of_nonneg_left hd ht.le
      constructor <;> linarith [h.1, h.2]
    · obtain ⟨b, hb, hb'⟩ := hs
      obtain ⟨i, hi⟩ := exists_coord_apart (y.2.disjoint a a' ⟨b, hb, hb'⟩ hne)
      refine ⟨i, ?_⟩
      simp only [z, BoxMap.lo_onBox, BoxMap.hi_onBox]
      show (A a).toFun _ i < (A a').toFun _ i ∨ (A a').toFun _ i < (A a).toFun _ i
      rw [key hb, key hb, key hb', key hb', BoxMap.toFun_lt_iff, BoxMap.toFun_lt_iff]
      simp only [z', RnBox.lo_ofEnds, RnBox.hi_ofEnds]
      exact hi.imp (fun h => by linarith [hpos a, hpos a']) fun h => by
        linarith [hpos a, hpos a']
    · have e : ∀ v : Fin n → ℝ, v = (T.toRoot A a)⁻¹.toFun ((T.toRoot A a).toFun v) := fun v => by
        rw [← BoxMap.toFun_mul, inv_mul_cancel, BoxMap.toFun_one]
      simp only [z, BoxMap.lo_onBox, BoxMap.hi_onBox]
      conv => arg 1; rhs; rw [e (p.1.2 a).1]
      conv => arg 2; lhs; rw [e (p.1.2 a).2]
      rw [BoxMap.toFun_lt_iff, BoxMap.toFun_lt_iff]
      simpa [z', rootEnds, BoxMap.onEnds] using hty a i

variable (n) in
/-- The cells with a simplex of tuples inside: chains of tuples and singular simplices of the
space of cells in their members. -/
abbrev cellsWithEnds :
    (nerve (Tuples n ι) ⊗ TopCat.toSSet.obj (T.cellSpace n) : SSet.{0}).Subcomplex :=
  SSet.mappingSimplex (singularIn.family (T.cellMember (n := n)))

/-- The assignment of a point of the space of cells. -/
def assignment : C(T.cellSpace n, maps n ι) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

omit [Finite ι] in
/-- The vertices of the chain of a cell with ends carry its assignments. -/
theorem cellsWithEnds_le : T.cellsWithEnds n ≤ (T.cells n).preimage
    (nerve (Tuples n ι) ◁ TopCat.toSSet.map (TopCat.ofHom T.assignment)) :=
  fun _ _ hx i t => (hx i t).1

variable (n) in
/-- Forgetting the tuples inside. -/
def forgetEnds : (T.cellsWithEnds n : SSet.{0}) ⟶ (T.cells n : SSet.{0}) :=
  SSet.Subcomplex.lift ((T.cellsWithEnds n).ι ≫
    nerve (Tuples n ι) ◁ TopCat.toSSet.map (TopCat.ofHom T.assignment)) (by
    rintro m - ⟨x, rfl⟩
    exact T.cellsWithEnds_le m x.2)

variable (n ι) in
/-- The space of all tuples of ends. -/
abbrev endsSpace : TopCat.{0} :=
  TopCat.of (ι → (Fin n → ℝ) × (Fin n → ℝ))

/-- The ends that lie inside the tuple of a cell at a vertex. -/
def endsFamily (v : (T.cells n : SSet.{0}) _⦋0⦌) :
    (TopCat.toSSet.obj (endsSpace n ι)).Subcomplex :=
  singularIn (inside (v.1.1.obj 0 : Tuples n ι))

omit [Finite ι] in
theorem isContractibleSSet_endsFamily [Finite ι] (v : (T.cells n : SSet.{0}) _⦋0⦌) :
    Canon.IsContractibleSSet (T.endsFamily v : SSet.{0}) := by
  have hconv : Convex ℝ (inside (v.1.1.obj 0 : Tuples n ι)) := by
    intro e he e' he' s t hs ht hst a i
    obtain ⟨h₁, h₂, h₃⟩ := he a i
    obtain ⟨h₁', h₂', h₃'⟩ := he' a i
    have hlt : ∀ {x y x' y' : ℝ}, x < y → x' < y' → s * x + t * x' < s * y + t * y' :=
      fun {x y x' y'} h h' => by
        rcases hs.eq_or_lt with rfl | hs'
        · obtain rfl : t = 1 := by linarith
          simpa using h'
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hs')
            (mul_le_mul_of_nonneg_left h'.le ht)
    have hconst : ∀ x : ℝ, x = s * x + t * x := fun x => by rw [← add_mul, hst, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    exact ⟨(hconst _).trans_lt (hlt h₁ h₁'), hlt h₂ h₂', (hlt h₃ h₃').trans_eq (hconst _).symm⟩
  have : ContractibleSpace (inside (v.1.1.obj 0 : Tuples n ι)) :=
    hconv.contractibleSpace ⟨_, shrink_mem_inside one_half_pos one_half_lt_one _⟩
  exact singularIn.isContractible (X := endsSpace n ι)

omit [Finite ι] in
theorem endsFamily_mono (e : (T.cells n : SSet.{0}) _⦋1⦌) :
    T.endsFamily ((T.cells n : SSet.{0}).δ 1 e) ≤ T.endsFamily ((T.cells n : SSet.{0}).δ 0 e) :=
  singularIn.mono fun _ hw a i =>
    have h : (e.1.1.obj 0 : Tuples n ι) ≤ e.1.1.obj 1 := e.1.1.hom.le
    ⟨((h a) i).1.trans_lt (hw a i).1, (hw a i).2.1, (hw a i).2.2.trans_le ((h a) i).2⟩

/-- The ends of a point of the space of cells. -/
def endsMap : C(T.cellSpace n, endsSpace n ι) :=
  ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩

variable (n) in
/-- Cells with ends as cells with a simplex of ends inside. -/
def splitEnds : (T.cellsWithEnds n : SSet.{0}) ⟶
    (SSet.mappingSimplex (T.endsFamily (n := n)) : SSet.{0}) :=
  SSet.Subcomplex.lift (lift (T.forgetEnds n)
    ((T.cellsWithEnds n).ι ≫ snd _ _ ≫ TopCat.toSSet.map (TopCat.ofHom T.endsMap))) (by
    rintro m - ⟨x, rfl⟩ i t
    exact (x.2 i t).2)

omit [Finite ι] in
theorem isIso_splitEnds : IsIso (T.splitEnds n) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun l => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro x y h
    have h' := congrArg Subtype.val h
    have hc : x.1.1 = y.1.1 := congrArg (fun q => q.1.1.1) h'
    refine Subtype.ext (Prod.ext hc (((T.cellSpace n).toSSetObjEquiv l).injective
      (ContinuousMap.ext fun t => Subtype.ext (Prod.ext ?_ ?_))))
    · exact congrArg (fun q => (maps n ι).toSSetObjEquiv l q.1.1.2 t) h'
    · exact congrArg (fun q => (endsSpace n ι).toSSetObjEquiv l q.2 t) h'
  · rintro ⟨⟨⟨⟨c, τ⟩, hτ⟩, b⟩, hb⟩
    let τ' := (maps n ι).toSSetObjEquiv l τ
    let b' := (endsSpace n ι).toSSetObjEquiv l b
    have hmem : ∀ i t, T.Carries (c.obj i : Tuples n ι) (τ' t) ∧
        b' t ∈ inside (c.obj i : Tuples n ι) :=
      fun i t => ⟨hτ i t, hb i t⟩
    let σ : C(Canon.TopologicalSimplex l.unop.len, T.cellSpace n) :=
      ⟨fun t => ⟨(τ' t, b' t), c.obj 0, hmem 0 t⟩,
        (τ'.continuous.prodMk b'.continuous).subtype_mk _⟩
    refine ⟨⟨(c, ((T.cellSpace n).toSSetObjEquiv l).symm σ), fun i t => ?_⟩, ?_⟩
    · show (((T.cellSpace n).toSSetObjEquiv l _) t) ∈ T.cellMember _
      rw [Equiv.apply_symm_apply]
      exact hmem i t
    · refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_)
      · refine ((maps n ι).toSSetObjEquiv l).injective (ContinuousMap.ext fun t => ?_)
        exact congrArg (fun f => (f t).1.1)
          (Equiv.apply_symm_apply ((T.cellSpace n).toSSetObjEquiv l) σ)
      · refine ((endsSpace n ι).toSSetObjEquiv l).injective (ContinuousMap.ext fun t => ?_)
        exact congrArg (fun f => (f t).1.2)
          (Equiv.apply_symm_apply ((T.cellSpace n).toSSetObjEquiv l) σ)

/-- Forgetting the tuples inside is a weak equivalence. -/
theorem isWeakEquivalence_forgetEnds : IsWeakEquivalence (T.forgetEnds n) := by
  have := T.isIso_splitEnds (n := n)
  have hfst := SSet.mappingSimplex.isWeakEquivalence_fst_of_isContractible
    (T.endsFamily_mono (n := n)) (T.isContractibleSSet_endsFamily (n := n))
  have e : T.splitEnds n ≫ (SSet.mappingSimplex (T.endsFamily (n := n))).ι ≫ fst _ _ =
      T.forgetEnds n :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [← e]
  exact (IsWeakEquivalence.of_isIso (T.splitEnds n)).comp hfst

/-- The projection of cells with ends to the space of cells is a weak equivalence. -/
theorem isWeakEquivalence_toCellSpace :
    IsWeakEquivalence ((T.cellsWithEnds n).ι ≫ snd _ _) :=
  singularIn.isWeakEquivalence_snd_of_interior (T.cellMember (n := n))
    T.exists_mem_interior_cellMember T.exists_glb_cellMember

variable (n) in
/-- Flags with a simplex of the space of flags as cells with ends. -/
def zigzagToCells : ((T.freeShape n).zigzag : SSet.{0}) ⟶ (T.cellsWithEnds n : SSet.{0}) :=
  SSet.Subcomplex.lift ((T.freeShape n).zigzag.ι ≫ (nerveMap T.monotone_flagTuple.functor ⊗ₘ
    TopCat.toSSet.map (TopCat.ofHom T.ofSpace))) (by
    rintro m - ⟨x, rfl⟩ i t
    exact ⟨(T.carries_one_iff _).2 (x.1.1.obj i).2, fun a j =>
      ⟨(x.2 i t a j).1, (((T.freeShape n).top.toSSetObjEquiv m x.1.2 t).2).1 a j,
        (x.2 i t a j).2⟩⟩)

/-- **Flags model cells.** The order of flags of a forest, at the identities, maps to the
simplicial set of cells by a weak equivalence. -/
theorem isWeakEquivalence_ofFlags : IsWeakEquivalence (T.ofFlags n) := by
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := T.exists_homotopyEquiv_ofSpace n
  have hspace : IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom (T.ofSpace (n := n)))) :=
    he ▸ IsWeakEquivalence.toSSet_map e
  have e₁ : T.zigzagToCells n ≫ (T.cellsWithEnds n).ι ≫ snd _ _ =
      (T.freeShape n).toSingular ≫ TopCat.toSSet.map (TopCat.ofHom T.ofSpace) := rfl
  have hz : IsWeakEquivalence (T.zigzagToCells n) := by
    refine T.isWeakEquivalence_toCellSpace.comp_iff_left.1 ?_
    rw [e₁]
    exact ((T.freeShape n).isWeakEquivalence_toSingular fun _ => isOpen_univ).comp hspace
  have e₂ : T.zigzagToCells n ≫ T.forgetEnds n = (T.freeShape n).toNerve ≫ T.ofFlags n :=
    SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (Prod.ext rfl (((maps n ι).toSSetObjEquiv l).injective
        (ContinuousMap.ext fun t => (oneSimplices_apply x t).symm)))
  refine ((T.freeShape n).isWeakEquivalence_toNerve.comp_iff_right).1 ?_
  rw [← e₂]
  exact hz.comp T.isWeakEquivalence_forgetEnds

/-- The assignment of a carrier of the cubes. -/
def carrierInclusion : C(T.carrierSpace n, maps n ι) :=
  ⟨fun A => A.1, continuous_subtype_val⟩

variable (n) in
/-- Carriers of the cubes as cells over the constant chain of cubes. -/
def ofCarriers : TopCat.toSSet.obj (T.carrierSpace n) ⟶ (T.cells n : SSet.{0}) :=
  SSet.Subcomplex.lift (lift
    (SSet.const (ComposableArrows.mk₀ (cubes : Tuples n ι) : (nerve (Tuples n ι)) _⦋0⦌))
    (TopCat.toSSet.map (TopCat.ofHom T.carrierInclusion))) (by
    rintro m - ⟨x, rfl⟩ i t
    exact ((T.carrierSpace n).toSSetObjEquiv m x t).2)

variable (n) in
/-- Carriers of the cubes with the cubes of half the size. -/
def ofCarriersWithEnds :
    TopCat.toSSet.obj (T.carrierSpace n) ⟶ (T.cellsWithEnds n : SSet.{0}) :=
  SSet.Subcomplex.lift (lift
    (SSet.const (ComposableArrows.mk₀ (cubes : Tuples n ι) : (nerve (Tuples n ι)) _⦋0⦌))
    (TopCat.toSSet.map (TopCat.ofHom T.ofCarrier))) (by
    rintro m - ⟨x, rfl⟩ i t
    exact ⟨((T.carrierSpace n).toSSetObjEquiv m x t).2,
      shrink_mem_inside one_half_pos one_half_lt_one cubes⟩)

/-- **Carriers of the cubes model cells.** The singular simplicial set of the assignments that
carry the cubes maps to the simplicial set of cells by a weak equivalence. -/
theorem isWeakEquivalence_ofCarriers : IsWeakEquivalence (T.ofCarriers n) := by
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := T.exists_homotopyEquiv_carrierToSpace n
  obtain ⟨e', he'⟩ := T.exists_homotopyEquiv_ofSpace n
  have hspace : IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom (T.ofSpace (n := n)))) :=
    he' ▸ IsWeakEquivalence.toSSet_map e'
  have hto : IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom (T.toSpace (n := n)))) := by
    refine hspace.comp_iff_right.1 ?_
    rw [← Functor.map_comp, ← TopCat.ofHom_comp,
      show (T.toSpace (n := n)).comp T.ofSpace = ContinuousMap.id _ from
        ContinuousMap.ext T.toSpace_ofSpace]
    exact .of_isIso (TopCat.toSSet.map (𝟙 ((T.freeShape n).top)))
  have hc : IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom (T.ofCarrier (n := n)))) := by
    refine hto.comp_iff_left.1 ?_
    rw [← Functor.map_comp, ← TopCat.ofHom_comp]
    have := IsWeakEquivalence.toSSet_map e
    rw [he] at this
    exact this
  have e₁ : T.ofCarriersWithEnds n ≫ (T.cellsWithEnds n).ι ≫ snd _ _ =
      TopCat.toSSet.map (TopCat.ofHom T.ofCarrier) := rfl
  have e₂ : T.ofCarriersWithEnds n ≫ T.forgetEnds n = T.ofCarriers n := rfl
  rw [← e₂]
  refine IsWeakEquivalence.comp ?_ T.isWeakEquivalence_forgetEnds
  refine T.isWeakEquivalence_toCellSpace.comp_iff_left.1 ?_
  rwa [e₁]

end FactorizationHomology.BoxForest
