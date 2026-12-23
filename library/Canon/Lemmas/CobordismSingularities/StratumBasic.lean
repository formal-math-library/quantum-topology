import Canon.CobordismSingularities.Stratum
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.StrShift

/-!
# Elementary framed bordisms with corners

The empty bordism, a framed bordism without corners, and the move of a bordism with corners off a
new hyperplane are framed bordisms with corners.  These need no shape.

## Main results

* `CobordismSingularities.isStratum_empty`: empty graphs.
* `CobordismSingularities.isStratum_label`: labelled framed bordisms without corners.
* `CobordismSingularities.IsStratum.shift`: the move off a new hyperplane.
* `CobordismSingularities.IsStratum.shift_zero`: the move into a new hyperplane.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities

variable {n j c l m : ℕ} {L : Type} {K : Fin n → ℕ}

/-- Empty graphs form a stratum. -/
theorem isStratum_empty (I : ∀ d : Fin n, IntSimplex (K d) l) :
    IsStratum (m := m) c I fun _ => (∅ : Set (StratumGraph n j L l)) := by
  refine ⟨0, fun _ => PBordSimplex.empty 0 (n - j) I, fun _ _ _ => Set.disjoint_empty _,
    fun _ => ⟨rfl, fun _ hx => hx.elim, ?_⟩⟩
  let F : cornerBundle (PBordSimplex.empty 0 (n - j) I).M c →
      TotalSpace (EuclideanSpace ℝ (Fin (n - j)))
        (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j)))) :=
    fun q => q.2.1.1.elim
  refine ⟨F, continuous_of_const fun q => q.2.1.1.elim, fun _ hx => hx.elim, ?_⟩
  refine (Set.eq_empty_of_forall_notMem fun z hz => ?_).symm
  obtain ⟨q, -⟩ := hz
  exact q.2.1.1.elim

/-- Tuples of disjoint framed bordisms, every point labelled by `a`, form a stratum without
corners. -/
theorem isStratum_label (a : L)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n - j)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n - j)))) (n - j) n m K l) :
    IsStratum 0 p.1.1 fun β =>
      (fun z => ((z.1, ⟨WithTopology.toTopology ⊥ a, z.2.snd⟩) : StratumGraph n j L l)) ''
        p.1.2 β := by
  obtain ⟨⟨r, hr⟩, hdisj⟩ := p.2
  choose σ hI hG using hr
  refine ⟨r, fun β => (σ β).toPBordSimplex, fun β β' hne => ?_,
    fun β => ⟨hI β, fun _ _ p hp => absurd hp p.val.not_lt_zero, ?_⟩⟩
  · refine Disjoint.of_image (f := Total.toInf) ?_
    rw [← (σ β).image_graphInf, ← (σ β').image_graphInf, hG, hG]
    exact hdisj hne
  let F : cornerBundle (σ β).M 0 → TotalSpace (EuclideanSpace ℝ (Fin (n - j)))
      (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j)))) := fun q =>
    ⟨WithTopology.toTopology ⊥ a, ((σ β).total ⟨q.1, q.2.1⟩).snd⟩
  refine ⟨F, ?_, fun x hx _ => ?_, ?_⟩
  · refine (Bundle.Trivial.homeomorphProd _ _).isInducing.continuous_iff.2 ?_
    refine continuous_const.prodMk ?_
    exact ((continuous_snd.comp (Bundle.Trivial.homeomorphProd _ _).continuous).comp
      ((σ β).continuous_total.comp (Continuous.subtype_mk continuous_subtype_val _)))
  · refine ⟨WithTopology.toTopology ⊥ a, (σ β).triv ⟨x, hx⟩, fun q hq => ?_⟩
    subst hq
    rfl
  · show _ '' p.1.2 β = _
    rw [← hG β]
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨⟨q.1, q.2, fun p hp => absurd hp p.val.not_lt_zero⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨⟨q.1, q.2.1⟩, rfl⟩, rfl⟩

/-- Putting `1` in front turns a stratum into one with one more wall, which it does not meet: its
double is the union of its doubles at `1` and at `-1` in the new coordinate. -/
theorem IsStratum.shift {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) :
    IsStratum (c + 1) I fun β => GraphInf.shift 1 '' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  have hpair : ∀ β, Pairwise (Function.onFun Disjoint fun b : Bool =>
      ((σ β).shift (if b then 1 else -1)).M) := by
    intro β b b' hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h0 := hx.2.symm.trans hx'.2
    cases b <;> cases b' <;> first | exact absurd rfl hne | norm_num at h0
  have hex := fun β => PBordSimplex.exists_iUnion I
    (fun b : Bool => (σ β).shift (if b then 1 else -1)) (fun _ => (hσ β).1) (hpair β)
  choose τ hτI hτM using hex
  refine ⟨r + 1, τ, fun β β' hne => ?_, fun β => ⟨hτI β, fun x hx p hp => ?_, ?_⟩⟩
  · change Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    refine Set.disjoint_iUnion_left.2 fun b => Set.disjoint_iUnion_right.2 fun b' => ?_
    exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdisj hne) hx.1 hx'.1
  · rw [hτM] at hx ⊢
    obtain ⟨b, hb, hb0⟩ := Set.mem_iUnion.1 hx
    induction p using Fin.cases with
    | zero =>
      refine Set.mem_iUnion.2 ⟨!b, ?_, ?_⟩
      · have e : Total.tail ((Function.update x.1 0 (-(x.1 0)), x.2) : Total (r + 1) n l) =
            x.tail := Prod.ext (funext fun q => show Function.update x.1 0 (-(x.1 0)) q.succ =
              x.1 q.succ from
              Function.update_of_ne (Fin.succ_ne_zero q) _ _) rfl
        exact e.symm ▸ hb
      · show Function.update x.1 0 (-(x.1 0)) 0 = _
        rw [Function.update_self, hb0]
        cases b <;> norm_num
    | succ p =>
      refine Set.mem_iUnion.2 ⟨b, ?_, ?_⟩
      · have e : Total.tail
            ((Function.update x.1 p.succ (-(x.1 p.succ)), x.2) : Total (r + 1) n l) =
            (Function.update x.tail.1 p (-(x.tail.1 p)), x.2) := by
          refine Prod.ext (funext fun q => ?_) rfl
          show Function.update x.1 p.succ (-(x.1 p.succ)) q.succ =
            Function.update x.tail.1 p (-(x.tail.1 p)) q
          by_cases hq : q = p
          · subst hq
            rw [Function.update_self, Function.update_self]
            rfl
          · rw [Function.update_of_ne fun e => hq (Fin.succ_injective _ e),
              Function.update_of_ne hq]
            rfl
        have hp' : (p : ℕ) < c := by simpa using hp
        exact e.symm ▸ (hσ β).2.1 x.tail hb p hp'
      · show Function.update x.1 p.succ (-(x.1 p.succ)) 0 = _
        rw [Function.update_of_ne (Fin.succ_ne_zero p).symm]
        exact hb0
  obtain ⟨-, -, F, hF, hlin, hG⟩ := hσ β
  have hvert : ∀ (b : Bool) x, x ∈ ((σ β).shift (if b then 1 else -1)).M →
      verticalSpace (τ β).M x = verticalSpace ((σ β).shift (if b then 1 else -1)).M x := by
    intro b x hx
    rw [hτM]
    exact PBordSimplex.verticalSpace_iUnion I
      (fun b : Bool => (σ β).shift (if b then 1 else -1)) (fun _ => (hσ β).1) (hpair β) b x hx
  have hpos : ∀ x ∈ (τ β).M, 0 ≤ x.1 0 → x ∈ ((σ β).shift 1).M := by
    intro x hx h0
    rw [hτM] at hx
    obtain ⟨b, hb, hb0⟩ := Set.mem_iUnion.1 hx
    cases b
    · norm_num at hb0
      linarith
    · exact ⟨hb, hb0⟩
  have hmem : ∀ q ∈ cornerBundle (τ β).M (c + 1),
      ((q.1.tail, (fun i => q.2.1 i.succ, q.2.2)) :
          Total r n l × ((Fin r → ℝ) × (Fin n → ℝ))) ∈ cornerBundle (σ β).M c ∧
        q.1.1 0 = 1 ∧ q.2.1 0 = 0 := by
    intro q hq
    have hM : q.1 ∈ ((σ β).shift 1).M := hpos q.1 hq.1.1 (hq.2 0 (Nat.succ_pos c))
    have hv := ((σ β).mem_verticalSpace_shift 1 hM q.2).1 ((hvert true q.1 hM) ▸ hq.1.2)
    exact ⟨⟨⟨hM.1, hv.1⟩, fun p hp => hq.2 p.succ (Nat.succ_lt_succ hp)⟩, hM.2, hv.2⟩
  let φ : cornerBundle (τ β).M (c + 1) → cornerBundle (σ β).M c := fun q => ⟨_, (hmem q.1 q.2).1⟩
  refine ⟨F ∘ φ, hF.comp ?_, fun x hx hx0 => ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact (Total.continuous_tail.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (((continuous_pi fun i : Fin r => (continuous_apply i.succ).comp continuous_fst).prodMk
        continuous_snd).comp (continuous_snd.comp continuous_subtype_val))
  · have hM : x ∈ ((σ β).shift 1).M := hpos x hx (hx0 0 (Nat.succ_pos c))
    obtain ⟨a, e, he⟩ := hlin x.tail hM.1 fun p hp => hx0 p.succ (Nat.succ_lt_succ hp)
    refine ⟨a, (LinearEquiv.ofEq _ _ (hvert true x hM)).trans
      (((σ β).verticalSpaceShift 1 ⟨x, hM⟩).trans e), fun q hq => ?_⟩
    exact he (φ q) (congrArg Total.tail hq)
  · show GraphInf.shift 1 '' G β = _
    rw [hG]
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      let x : Total (r + 1) n l := (Fin.cons 1 q.1.1.1, q.1.1.2)
      let v : (Fin (r + 1) → ℝ) × (Fin n → ℝ) := (Fin.cons 0 q.1.2.1, q.1.2.2)
      have htail : x.tail = q.1.1 := Prod.ext (funext fun i =>
        show x.1 i.succ = q.1.1.1 i from Fin.cons_succ (α := fun _ => ℝ) 1 q.1.1.1 i) rfl
      have hvtail : ((fun i => v.1 i.succ, v.2) : (Fin r → ℝ) × (Fin n → ℝ)) = q.1.2 :=
        Prod.ext (funext fun i => show v.1 i.succ = q.1.2.1 i from Fin.cons_succ (α := fun _ =>
          ℝ) 0 q.1.2.1 i) rfl
      have hM : x ∈ ((σ β).shift 1).M := ⟨htail.symm ▸ q.2.1.1,
        Fin.cons_zero (α := fun _ => ℝ) 1 q.1.1.1⟩
      have hv : v ∈ verticalSpace (τ β).M x := by
        rw [hvert true x hM]
        refine ((σ β).mem_verticalSpace_shift 1 hM v).2
          ⟨?_, Fin.cons_zero (α := fun _ => ℝ) 0 q.1.2.1⟩
        rw [hvtail, htail]
        exact q.2.1.2
      refine ⟨⟨(x, v), ⟨(hτM β).symm ▸ Set.mem_iUnion.2 ⟨true, hM⟩, hv⟩, fun p hp => ?_⟩, ?_⟩
      · induction p using Fin.cases with
        | zero =>
          show 0 ≤ x.1 0
          rw [show x.1 0 = 1 from Fin.cons_zero (α := fun _ => ℝ) 1 q.1.1.1]
          exact zero_le_one
        | succ p =>
          show 0 ≤ x.1 p.succ
          rw [show x.1 p.succ = q.1.1.1 p from Fin.cons_succ (α := fun _ => ℝ) 1 q.1.1.1 p]
          exact q.2.2 p (Nat.lt_of_succ_lt_succ hp)
      · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
        · show extendZero (r + 1) x.1 = shiftInf 1 (extendZero r q.1.1.1)
          rw [extendZero_eq_shiftInf _ (Fin.cons_zero _ _)]
          congr 2
        · show extendZero (r + 1) v.1 = shiftInf 0 (extendZero r q.1.2.1)
          rw [extendZero_eq_shiftInf _ (Fin.cons_zero _ _)]
          congr 2
        · exact congrArg F (Subtype.ext (Prod.ext htail hvtail))
    · rintro ⟨q, rfl⟩
      refine ⟨_, ⟨φ q, rfl⟩, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext (extendZero_eq_shiftInf _ (hmem q.1 q.2).2.1).symm rfl)
        (Prod.ext (extendZero_eq_shiftInf _ (hmem q.1 q.2).2.2).symm rfl)) rfl

/-- Putting `0` in front turns a stratum into one with one more wall that contains it: the double
is the old one, which the reflection in the new coordinate fixes. -/
theorem IsStratum.shift_zero {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) :
    IsStratum (c + 1) I fun β => GraphInf.shift 0 '' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  refine ⟨r + 1, fun β => (σ β).shift 0, fun β β' hne => Set.disjoint_left.2 fun x hx hx' =>
    Set.disjoint_left.1 (hdisj hne) hx.1 hx'.1, fun β => ⟨(hσ β).1, fun x hx p hp => ?_, ?_⟩⟩
  · induction p using Fin.cases with
    | zero => rwa [show -(x.1 0) = x.1 0 by rw [hx.2, neg_zero], Function.update_eq_self]
    | succ p =>
      refine ⟨?_, (Function.update_of_ne (Fin.succ_ne_zero p).symm (-(x.1 p.succ)) x.1).trans hx.2⟩
      have e : Total.tail ((Function.update x.1 p.succ (-(x.1 p.succ)), x.2) : Total (r + 1) n l) =
          (Function.update x.tail.1 p (-(x.tail.1 p)), x.2) :=
        Prod.ext (funext fun q => by
          simp [Total.tail, Function.update_apply, Fin.succ_inj]) rfl
      exact e.symm ▸ (hσ β).2.1 x.tail hx.1 p (Nat.lt_of_succ_lt_succ hp)
  obtain ⟨-, -, F, hF, hlin, hG⟩ := hσ β
  let φ : cornerBundle ((σ β).shift 0).M (c + 1) → cornerBundle (σ β).M c := fun q =>
    ⟨(q.1.1.tail, (fun i => q.1.2.1 i.succ, q.1.2.2)),
      ⟨q.2.1.1.1, (((σ β).mem_verticalSpace_shift 0 q.2.1.1 q.1.2).1 q.2.1.2).1⟩,
      fun p hp => q.2.2 p.succ (Nat.succ_lt_succ hp)⟩
  refine ⟨F ∘ φ, hF.comp ?_, fun x hx hx0 => ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact (Total.continuous_tail.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (((continuous_pi fun i : Fin r => (continuous_apply i.succ).comp continuous_fst).prodMk
        continuous_snd).comp (continuous_snd.comp continuous_subtype_val))
  · obtain ⟨a, e, he⟩ := hlin x.tail hx.1 fun p hp => hx0 p.succ (Nat.succ_lt_succ hp)
    exact ⟨a, ((σ β).verticalSpaceShift 0 ⟨x, hx⟩).trans e,
      fun q hq => he (φ q) (congrArg Total.tail hq)⟩
  · show GraphInf.shift 0 '' G β = _
    rw [hG]
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      let x : Total (r + 1) n l := (Fin.cons 0 q.1.1.1, q.1.1.2)
      let v : (Fin (r + 1) → ℝ) × (Fin n → ℝ) := (Fin.cons 0 q.1.2.1, q.1.2.2)
      have htail : x.tail = q.1.1 := Prod.ext (funext fun i => by simp [x, Total.tail]) rfl
      have hvtail : ((fun i => v.1 i.succ, v.2) : (Fin r → ℝ) × (Fin n → ℝ)) = q.1.2 :=
        Prod.ext (funext fun i => by simp [v]) rfl
      have hM : x ∈ ((σ β).shift 0).M := ⟨htail.symm ▸ q.2.1.1, by simp [x]⟩
      have hv : v ∈ verticalSpace ((σ β).shift 0).M x :=
        ((σ β).mem_verticalSpace_shift 0 hM v).2 ⟨by rw [hvtail, htail]; exact q.2.1.2, by simp [v]⟩
      refine ⟨⟨(x, v), ⟨hM, hv⟩, fun p hp => ?_⟩, ?_⟩
      · induction p using Fin.cases with
        | zero => exact hM.2.ge
        | succ p =>
          show 0 ≤ x.1 p.succ
          rw [show x.1 p.succ = q.1.1.1 p by simp [x]]
          exact q.2.2 p (Nat.lt_of_succ_lt_succ hp)
      · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
        · exact (extendZero_eq_shiftInf x.1 hM.2).trans
            (congrArg (fun w => shiftInf 0 (extendZero r w)) (congrArg Prod.fst htail))
        · exact (extendZero_eq_shiftInf v.1 (by simp [v])).trans
            (congrArg (fun w => shiftInf 0 (extendZero r w)) (congrArg Prod.fst hvtail))
        · exact congrArg F (Subtype.ext (Prod.ext htail hvtail))
    · rintro ⟨q, rfl⟩
      refine ⟨_, ⟨φ q, rfl⟩, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext (extendZero_eq_shiftInf _ q.2.1.1.2).symm rfl)
        (Prod.ext (extendZero_eq_shiftInf _
          (((σ β).mem_verticalSpace_shift 0 q.2.1.1 q.1.2).1 q.2.1.2).2).symm rfl)) rfl

end CobordismSingularities
