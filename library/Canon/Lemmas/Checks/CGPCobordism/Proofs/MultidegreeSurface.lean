/-
The vector space of a decorated surface is the direct sum of its multidegrees.
-/
import Canon.Lemmas.CGP.Scalars
import Canon.Lemmas.Checks.CGPCobordism.Proofs.GradedStateSpace
import Canon.Lemmas.Checks.CGPCobordism.Proofs.MultidegreeSum

/-!
# The multidegrees of a surface

Proposition 4.28 (4) of Blanchet, Costantino, Geer and Patureau-Mirand: the vector space `V(S)` of
a decorated surface is the direct sum of the subspaces `V_k(S)` of the multidegrees `k`.  So the
operators of the degree cylinders can be diagonalised together, and their eigenvalues are the
scalars of the definition and no others.

The disjoint union with a unit ball makes `V(S)` a subspace of `𝕍^0(S)` that is stable under the
degree cylinders of `S`, and `𝕍^0(S)` is the direct sum of its multidegrees.

## Main results

* `Checks.MultidegreeSurface.isInternal_multidegreePart`: the direct sum.
-/

open scoped DirectSum
open CGP Checks.CGPCobordism

namespace Checks.MultidegreeSurface

section Algebra

variable {K V W G ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {D : G → Module.End K W} {χ : ι → G → K}

/-- A subspace that is stable under a family of operators contains, with a sum of common
eigenvectors of different eigenvalues, each of them. -/
theorem forall_mem_of_sum_mem (hχ : Function.Injective χ) {U : Submodule K W}
    (hU : ∀ g, ∀ w ∈ U, D g w ∈ U) (s : Finset ι) {y : ι → W}
    (hy : ∀ i ∈ s, ∀ g, D g (y i) = χ i g • y i) (h : ∑ i ∈ s, y i ∈ U) : ∀ i ∈ s, y i ∈ U := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, y i ∈ U := fun i hi => by
      obtain ⟨g, hg⟩ := Function.ne_iff.1 (hχ.ne (ne_of_mem_of_not_mem hi hj))
      have h1 : ∑ i ∈ s, (χ i g - χ j g) • y i ∈ U := by
        have h2 := U.sub_mem (hU g _ h) (U.smul_mem (χ j g) h)
        rw [Finset.sum_insert hj, map_add, map_sum, smul_add, Finset.smul_sum,
          hy j (Finset.mem_insert_self j s), add_sub_add_left_eq_sub,
          ← Finset.sum_sub_distrib] at h2
        refine (Finset.sum_congr rfl fun i hi => ?_).subst
          (motive := fun w => w ∈ U) h2
        rw [hy i (Finset.mem_insert_of_mem hi), sub_smul]
      have h3 := ih (y := fun i => (χ i g - χ j g) • y i)
        (fun i hi g' => by rw [map_smul, hy i (Finset.mem_insert_of_mem hi), smul_comm]) h1 i hi
      exact (U.smul_mem_iff (sub_ne_zero.2 hg)).1 h3
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Finset.sum_insert hj] at h
      exact (U.add_mem_iff_left (U.sum_mem hs)).1 h
    · exact hs i hi

/-- If a space is embedded in another one, so that operators correspond, and a vector is there a sum
of common eigenvectors of different eigenvalues, then it is such a sum in the first space. -/
theorem mem_iSup_of_injective (hχ : Function.Injective χ) {E : G → Module.End K V} {u : V →ₗ[K] W}
    (hu : Function.Injective u) (hD : ∀ g x, D g (u x) = u (E g x)) {A : ι → Submodule K V}
    (hA : ∀ i x, (∀ g, E g x = χ i g • x) → x ∈ A i) {s : Finset ι} {y : ι → W}
    (hy : ∀ i ∈ s, ∀ g, D g (y i) = χ i g • y i) {x : V} (hx : u x = ∑ i ∈ s, y i) :
    x ∈ ⨆ i, A i := by
  have h1 : ∀ i ∈ s, ∃ z, u z = y i := forall_mem_of_sum_mem (U := LinearMap.range u) hχ
    (by rintro g _ ⟨w, rfl⟩; exact ⟨_, (hD g w).symm⟩) s hy ⟨x, hx⟩
  choose! z hz using h1
  have h2 : x = ∑ i ∈ s, z i := hu (by rw [map_sum, hx]; exact (Finset.sum_congr rfl hz).symm)
  rw [h2]
  refine Submodule.sum_mem _ fun i hi => Submodule.mem_iSup_of_mem i (hA i _ fun g => hu ?_)
  rw [← hD, hz i hi, map_smul, hz i hi, hy i hi]

end Algebra

variable {r : ℕ} [NeZero r]

/-- Different multidegrees have different scalars. -/
theorem injective_multidegreeScalar (n : ℕ) :
    Function.Injective fun (k : Fin n → ℤ) (φ : Fin n → ℂ) => multidegreeScalar r k φ := by
  have hr : r ≠ 0 := NeZero.ne r
  have hr' : ((if Even r then r / 2 else r : ℕ) : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 ?_
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      omega
    · exact hr
  intro k l h
  funext i
  by_contra hne
  have hx : ((k i : ℂ) - l i) ≠ 0 := sub_ne_zero.2 (Int.cast_injective.ne hne)
  let a : ℂ := -r / (2 * ((if Even r then r / 2 else r : ℕ) : ℂ) * (k i - l i))
  have h1 : multidegreeScalar r k (Pi.single i a) = multidegreeScalar r l (Pi.single i a) :=
    congrFun h _
  simp only [multidegreeScalar] at h1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
    Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same] at h1
  have h3 : -(2 * (if Even r then r / 2 else r : ℕ) : ℂ) * (k i * a) =
      -(2 * (if Even r then r / 2 else r : ℕ) : ℂ) * (l i * a) + r := by
    simp only [a]
    field_simp
    ring
  rw [h3, qPow_add_cast_self _ hr, neg_eq_self] at h1
  exact Complex.exp_ne_zero _ h1

/-- The operators of the degree cylinders on the vectors of a multidegree. -/
theorem mem_multidegreePart {S : DecoratedSurface r} {k : Fin S.numComponentsB → ℤ}
    {x : StateSpace r S} : x ∈ multidegreePart S k ↔ ∀ φ : Fin S.numComponentsB → ℂ,
      StateSpace.degreeMap S (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) x =
        multidegreeScalar r k φ • x := by
  simp only [multidegreePart, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- The degree cylinders of `S` on the vectors of `𝕍^0(S)` of a multidegree. -/
theorem degreeMap_append_zero {S : DecoratedSurface r} {k : Fin S.numComponentsB → ℤ}
    (hk : ∑ i, k i = 0) {x : StateSpace r (S.sum (sphere r (-0)))}
    (hx : x ∈ gradedMultidegreePart S k 0 hk) (φ : Fin S.numComponentsB → ℂ) :
    StateSpace.degreeMap (S.sum (sphere r (-0)))
      (Fin.append (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) 0) x =
        multidegreeScalar r k φ • x := by
  have e1 : (fun i => ((Fin.append φ 0 : Fin (S.numComponentsB + 1) → ℂ) i :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
      Fin.append (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have e2 : multidegreeScalar r (sphereMultidegree k 0) (Fin.append φ 0) =
      multidegreeScalar r k φ := by
    simp [multidegreeScalar, sphereMultidegree, Fin.sum_univ_add]
  have h1 : x ∈ multidegreePart (S.sum (sphere r (-0))) (sphereMultidegree k 0) := hx
  exact (congrArg (fun ψ => StateSpace.degreeMap (S.sum (sphere r (-0))) ψ x) e1).symm.trans
    ((mem_multidegreePart.1 h1 (Fin.append φ 0)).trans (congrArg (· • x) e2))

/-- The disjoint union with a unit ball, as an injective map from `V(S)` to `𝕍^0(S)` that commutes
with the degree cylinders of `S`. -/
theorem exists_injective_unitBall (h2 : 2 ≤ r) (h4 : ¬ 4 ∣ r) (S : DecoratedSurface r) :
    ∃ u : StateSpace r S →ₗ[ℂ] StateSpace r (S.sum (sphere r (-0))), Function.Injective u ∧
      ∀ φ x, StateSpace.degreeMap (S.sum (sphere r (-0))) (Fin.append φ 0) (u x) =
        u (StateSpace.degreeMap S φ x) := by
  obtain ⟨-, -, -, -, -, -, ⟨⟨B, hB⟩, -⟩, -⟩ := exists_monoidal_gradedStateSpace_proved h2 h4
  refine ⟨(stateUnion S (sphere r 0)).flip (StateSpace.of B),
    (injective_iff_map_eq_zero _).2 fun x hx => ?_, fun φ x => ?_⟩
  · by_contra h
    exact stateUnion_ne_zero h2 h4 h (isUnitBall_generates h2 h4 hB).1 hx
  · refine (degreeMap_stateUnion φ 0 x _).trans ?_
    exact congrArg (stateUnion S (sphere r 0) _) (degreeMap_const (sphere r 0) 0 _)

/-- **Proposition 4.28 (4).**  The vector space `V(S)` of a decorated surface is the direct sum of
its subspaces `V_k(S)` of the multidegrees `k`. -/
theorem isInternal_multidegreePart (h2 : 2 ≤ r) (h4 : ¬ 4 ∣ r) (S : DecoratedSurface r) :
    DirectSum.IsInternal (multidegreePart S) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (eq_top_iff.2 fun x _ => ?_)
  · refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv h i hi => ?_
    refine (Submodule.mem_bot ℂ).1 (forall_mem_of_sum_mem (U := ⊥)
      (D := fun φ : Fin S.numComponentsB → ℂ => StateSpace.degreeMap S
        fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (injective_multidegreeScalar _) (fun φ w hw => ?_) s
      (fun i hi φ => mem_multidegreePart.1 (hv i hi) φ) ((Submodule.mem_bot ℂ).2 h) i hi)
    rw [Submodule.mem_bot] at hw ⊢
    rw [hw, map_zero]
  · obtain ⟨u, hu, hD⟩ := exists_injective_unitBall h2 h4 S
    obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
      ((MultidegreeSum.isInternal_gradedMultidegreePart h2 h4 S 0).submodule_iSup_eq_top.symm ▸
        Submodule.mem_top (x := u x))
    have h1 := mem_iSup_of_injective ((injective_multidegreeScalar (r := r) _).comp
      Subtype.val_injective) hu (fun (φ : Fin S.numComponentsB → ℂ) x =>
        hD (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) x)
      (A := fun k => multidegreePart S k.1) (fun k x => mem_multidegreePart.2)
      (fun k _ φ => degreeMap_append_zero k.2 (hf k) φ) hsum.symm
    exact SetLike.le_def.1 (iSup_comp_le (multidegreePart S) Subtype.val) h1

end Checks.MultidegreeSurface
