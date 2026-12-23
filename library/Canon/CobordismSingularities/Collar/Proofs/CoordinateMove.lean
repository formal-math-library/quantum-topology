import Canon.CobordismSingularities.Collar.Proofs.ProductAlgebra
import Canon.CobordismSingularities.Reduction.Proofs.Move

/-!
# Bordisms placed in selected coordinates

An injective map of coordinates places the tuples of structured bordisms in the coordinates that
it selects, and every tuple whose points and vectors vanish at all other coordinates is placed
there by it.

## Main definitions

* `CobordismSingularities.Collar.posTriple P`: a map of `ℝ^∞` on positions of points and vectors.

## Main results

* `CobordismSingularities.Collar.exists_stableStrTuple_push`: a tuple in selected coordinates.
* `CobordismSingularities.Collar.exists_eq_push`: the converse.
-/

open Bundle HigherBord CobordismSingularities.Reduction
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Collar

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d l m : ℕ} {K : Fin d → ℕ} {ι : ℕ → ℕ}

omit [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] in
/-- A map of `ℝ^∞` applied to the positions of a point and a vector. -/
def posTriple (P : (ℕ → ℝ) → ℕ → ℝ) (z : GraphInf F E d l) : GraphInf F E d l :=
  (((P z.1.1.1, z.1.1.2), (P z.1.2.1, z.1.2.2)), z.2)

/-- A map of positions that is injective on a set containing those of a tuple, and is on every
`ℝ^r` an injective linear map, moves the tuple to one. -/
theorem exists_stableStrTuple_posMap (p : StableStrTuple F E n d m K l)
    (P : (ℕ → ℝ) → ℕ → ℝ) (S : Set (ℕ → ℝ))
    (hS : ∀ β, ∀ z ∈ p.1.2 β, z.1.1.1 ∈ S ∧ z.1.2.1 ∈ S) (hinj : Set.InjOn P S)
    (h : ∀ r : ℕ, ∃ (R : ℕ) (A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ), Function.Injective A ∧
      ∀ v, extendZero r v ∈ S → extendZero R (A v) = P (extendZero r v)) :
    ∃ q : StableStrTuple F E n d m K l,
      q.1.1 = p.1.1 ∧ ∀ β, q.1.2 β = posTriple P '' p.1.2 β := by
  choose R A hA hP using h
  refine exists_stableStrTuple_map p (fun x => (P x.1, x.2)) (fun z => rfl) ?_
    fun r => ⟨r + R r, fun σ _ ⟨β, hσ⟩ => ?_⟩
  · intro x hx y hy e
    obtain ⟨β, z, hz, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨β', z', hz', rfl⟩ := Set.mem_iUnion.1 hy
    exact Prod.ext (hinj (hS β z hz).1 (hS β' z' hz').1 (congrArg Prod.fst e :))
      (congrArg Prod.snd e :)
  refine exists_strSimplex_affine σ (A := fun _ => A r) contDiff_const (fun _ => hA r)
    (b := fun _ => 0) contDiff_const ?_ fun x hx u hu v => ?_
  · refine ((A r).lipschitz.isBounded_image σ.isBounded).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.1, ⟨y, hy, rfl⟩, (add_zero _).symm⟩
  · have hz : ((x.toInf, (extendZero r u.1, u.2)), σ.total ⟨(x, u), hx, hu⟩) ∈ p.1.2 β := by
      rw [← hσ]
      exact ⟨⟨(x, u), hx, hu⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hS β _ hz
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · show P (extendZero r x.1) = extendZero (R r) (A r x.1 + 0)
      rw [add_zero, hP r x.1 h1]
    · show P (extendZero r u.1) = extendZero (R r) _
      rw [← hP r u.1 h2]
      refine congrArg _ ?_
      have hd : HasFDerivAt (fun e : Ambient r d l => A r e.1 + 0)
          ((A r).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) _)) x.toAmbient := by
        simpa using ((A r).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ)
          ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))).hasFDerivAt (x := x.toAmbient)
      simp only [moveVec, hd.fderiv]
      rfl

/-- An injective map of coordinates places a tuple in the coordinates that it selects. -/
theorem exists_stableStrTuple_push (hι : Function.Injective ι) (p : StableStrTuple F E n d m K l) :
    ∃ q : StableStrTuple F E n d m K l,
      q.1.1 = p.1.1 ∧ ∀ β, q.1.2 β = posTriple (push ι) '' p.1.2 β := by
  refine exists_stableStrTuple_posMap p (push ι) Set.univ
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun v _ w _ e => funext fun i => ?_) fun r => ?_
  · rw [← push_apply hι v i, e, push_apply hι]
  let R := (Finset.range r).sup ι + 1
  let e : Fin r → Fin R := fun i =>
    ⟨ι i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.2 i.2))⟩
  have he : Function.Injective e := fun i j hij => Fin.ext (hι (congrArg Fin.val hij))
  let A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ :=
    LinearMap.toContinuousLinearMap (Function.ExtendByZero.linearMap ℝ e)
  have hA : ∀ v i, A v (e i) = v i := fun v i => he.extend_apply v (0 : Fin R → ℝ) i
  refine ⟨R, A, fun v w h => funext fun i => by rw [← hA v i, h, hA], fun v _ => funext fun q => ?_⟩
  by_cases hq : q ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hq
    rw [push_apply hι]
    by_cases hi : i < r
    · rw [extendZero, dif_pos (e ⟨i, hi⟩).2, extendZero, dif_pos hi]
      exact hA v ⟨i, hi⟩
    · rw [extendZero, extendZero, dif_neg hi]
      split
      · exact Function.extend_apply' v (0 : Fin R → ℝ) _ fun ⟨j, hj⟩ =>
          hi (hι (congrArg Fin.val hj) ▸ j.2)
      · rfl
  · rw [push_apply_of_notMem hq, extendZero]
    split
    · exact Function.extend_apply' v (0 : Fin R → ℝ) _ fun ⟨j, hj⟩ =>
        hq ⟨j, congrArg Fin.val hj⟩
    · rfl

/-- A tuple whose points and vectors vanish outside selected coordinates is a tuple placed
there. -/
theorem exists_eq_push (hι : Function.Injective ι) (p : StableStrTuple F E n d m K l)
    (hp : ∀ β, ∀ z ∈ p.1.2 β, ∀ q ∉ Set.range ι, z.1.1.1 q = 0 ∧ z.1.2.1 q = 0) :
    ∃ q : StableStrTuple F E n d m K l,
      q.1.1 = p.1.1 ∧ ∀ β, p.1.2 β = posTriple (push ι) '' q.1.2 β := by
  let S : Set (ℕ → ℝ) := {v | ∀ q ∉ Set.range ι, v q = 0}
  have hS : ∀ β, ∀ z ∈ p.1.2 β, z.1.1.1 ∈ S ∧ z.1.2.1 ∈ S := fun β z hz =>
    ⟨fun q hq => (hp β z hz q hq).1, fun q hq => (hp β z hz q hq).2⟩
  obtain ⟨q, hqI, hqG⟩ := exists_stableStrTuple_posMap p (fun v => v ∘ ι) S hS
    (fun v hv w hw e => by rw [← push_comp hι hv, ← push_comp hι hw]; exact congrArg (push ι) e)
    fun r => by
      obtain ⟨M, hM⟩ := ((Set.finite_Iio r).preimage hι.injOn).bddAbove
      let A : (Fin r → ℝ) →L[ℝ] Fin (M + 1 + r) → ℝ := ContinuousLinearMap.pi fun i =>
        haveI := Classical.dec ((i : ℕ) - (M + 1) ∈ Set.range ι)
        if hi : (i : ℕ) < M + 1 then
          if h : ι i < r then ContinuousLinearMap.proj ⟨ι i, h⟩ else 0
        else if (i : ℕ) - (M + 1) ∈ Set.range ι then 0
          else ContinuousLinearMap.proj ⟨(i : ℕ) - (M + 1), by omega⟩
      refine ⟨M + 1 + r, A, fun v w h => funext fun q => ?_, fun v hv => funext fun i => ?_⟩
      · by_cases hq : (q : ℕ) ∈ Set.range ι
        · obtain ⟨i, hi⟩ := hq
          have hlt : ι i < r := hi ▸ q.2
          have hiM : i ≤ M := hM hlt
          have := congrFun h ⟨i, by omega⟩
          simp only [A, ContinuousLinearMap.pi_apply, dif_pos (show i < M + 1 by omega),
            dif_pos hlt, ContinuousLinearMap.proj_apply] at this
          rwa [show (⟨ι i, hlt⟩ : Fin r) = q from Fin.ext hi] at this
        · have := congrFun h ⟨M + 1 + q, by omega⟩
          simp only [A, ContinuousLinearMap.pi_apply,
            dif_neg (show ¬ M + 1 + (q : ℕ) < M + 1 by omega)] at this
          rw [if_neg (show M + 1 + (q : ℕ) - (M + 1) ∉ Set.range ι from
            (Nat.add_sub_cancel_left (M + 1) q).symm ▸ hq)] at this
          simpa using this
      · show extendZero _ (A v) i = extendZero r v (ι i)
        by_cases hi : i < M + 1 + r
        · rw [extendZero, dif_pos hi]
          by_cases hiM : i < M + 1
          · simp only [A, ContinuousLinearMap.pi_apply, dif_pos hiM]
            by_cases hr : ι i < r
            · simp [hr, extendZero]
            · simp [hr, extendZero]
          · have hr : ¬ ι i < r := fun hlt => hiM (Nat.lt_succ_of_le (hM hlt))
            simp only [A, ContinuousLinearMap.pi_apply, dif_neg hiM]
            rw [extendZero, dif_neg hr]
            split_ifs with h
            · rfl
            · have := hv _ h
              rwa [extendZero, dif_pos (show i - (M + 1) < r by omega)] at this
        · rw [extendZero, dif_neg hi, extendZero, dif_neg fun hlt => ?_]
          have : i ≤ M := hM hlt
          omega
  refine ⟨q, hqI, fun β => ?_⟩
  rw [hqG, Set.image_image]
  refine (Set.EqOn.image_eq_self fun z hz => ?_).symm
  exact Prod.ext (Prod.ext (Prod.ext (push_comp hι (hS β z hz).1) rfl)
    (Prod.ext (push_comp hι (hS β z hz).2) rfl)) rfl

end CobordismSingularities.Collar
