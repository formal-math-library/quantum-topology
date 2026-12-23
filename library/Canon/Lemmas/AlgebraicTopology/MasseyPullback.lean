/-
Pull-backs, shifts and completions of defining systems of Massey products.
-/
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.AlgebraicTopology.MasseyTransport
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Building defining systems

A defining system pulls back along continuous maps, restricts to a block along the diagonal and
is built one diagonal at a time, so every statement on systems solved up to a diagonal reduces to
blocks solved away from the corner.  The value of a one-cocycle on a loop is the pairing of its
class with the class of the loop.

## Main results

* `AlgebraicTopology.Massey.IsSystem.map`, `AlgebraicTopology.Massey.IsSystem.shift`.
* `AlgebraicTopology.Massey.IsSystem.exists_complete`,
  `AlgebraicTopology.Massey.IsSystem.exists_extend`: one more place, one more diagonal.
* `AlgebraicTopology.Massey.kronecker_loopClass`: values on loops.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Hurewicz

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The simplex of the image of a loop, moved to an equal base point, is the image of its
simplex. -/
theorem pathSimplex_map_cast (f : C(X, Y)) {x : X} {y : Y} (h : y = f x) (γ : Path x x) :
    pathSimplex ((γ.map f.continuous).cast h h) =
      (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋1⦌) (pathSimplex γ) := by
  subst h
  rw [pathSimplex_eq_ofPath, pathSimplex_eq_ofPath, SingularSimplex.toSSet_map_ofPath]
  rfl

end Hurewicz

namespace AlgebraicTopology.Massey

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {n d : ℕ} {a : ℕ → ℕ → singularCochain X ℤ 1}

/-- Sums of cup products are natural. -/
theorem singularCochainMap_cupSum (f : C(Y, X)) (a : ℕ → ℕ → singularCochain X ℤ 1) (i j : ℕ) :
    singularCochainMap ℤ ℤ 2 f (cupSum a i j) =
      cupSum (fun p q => singularCochainMap ℤ ℤ 1 f (a p q)) i j := by
  rw [cupSum, map_sum]
  exact Finset.sum_congr rfl fun l _ => singularCochainMap_cochainCup f _ 1 1 _ _

/-- A system pulls back to a system. -/
theorem IsSystem.map (ha : IsSystem n d a) (f : C(Y, X)) :
    IsSystem n d fun p q => singularCochainMap ℤ ℤ 1 f (a p q) := fun i j hij hj hji => by
  rw [← singularCochainMap_singularCoboundary, ha i j hij hj hji, singularCochainMap_cupSum]

/-- A sum of cup products depends only on the entries strictly inside. -/
theorem cupSum_congr {b : ℕ → ℕ → singularCochain X ℤ 1} {i j : ℕ}
    (h : ∀ l, i < l → l < j → a i l = b i l ∧ a l j = b l j) : cupSum a i j = cupSum b i j :=
  Finset.sum_congr rfl fun l hl => by
    rw [Finset.mem_Ioo] at hl
    rw [(h l hl.1 hl.2).1, (h l hl.1 hl.2).2]

/-- The sum with no place inside is zero. -/
theorem cupSum_self_succ (a : ℕ → ℕ → singularCochain X ℤ 1) (i : ℕ) : cupSum a i (i + 1) = 0 :=
  Finset.sum_eq_zero fun l hl => by rw [Finset.mem_Ioo] at hl; omega

/-- The sum of a shifted family. -/
theorem cupSum_shift (a : ℕ → ℕ → singularCochain X ℤ 1) (i p q : ℕ) :
    cupSum (fun r s => a (i + r) (i + s)) p q = cupSum a (i + p) (i + q) := by
  rw [cupSum, cupSum, ← Finset.map_add_left_Ioo p q i, Finset.sum_map]
  rfl

/-- A block along the diagonal of a system is a system. -/
theorem IsSystem.shift (ha : IsSystem n d a) {i m : ℕ} (h : i + m ≤ n) :
    IsSystem m d fun r s => a (i + r) (i + s) := fun p q hpq hq hqp => by
  rw [cupSum_shift]
  exact ha (i + p) (i + q) (by omega) (by omega) (by omega)

/-- A primitive of the last sum completes a system. -/
theorem IsSystem.exists_complete (ha : IsSystem (d + 1) d a) {c : singularCochain X ℤ 1}
    (hc : singularCoboundary ℤ X ℤ 1 c = cupSum a 0 (d + 1)) :
    ∃ A : ℕ → ℕ → singularCochain X ℤ 1, IsSystem (d + 1) (d + 1) A ∧ A 0 (d + 1) = c ∧
      ∀ i j, ¬(i = 0 ∧ j = d + 1) → A i j = a i j := by
  let A : ℕ → ℕ → singularCochain X ℤ 1 := fun i j => if i = 0 ∧ j = d + 1 then c else a i j
  have hA : ∀ i j, ¬(i = 0 ∧ j = d + 1) → A i j = a i j := fun i j h => if_neg h
  refine ⟨A, fun i j hij hj hji => ?_, if_pos ⟨rfl, rfl⟩, hA⟩
  rw [cupSum_congr (b := a) fun l h1 h2 => ⟨hA i l (by omega), hA l j (by omega)⟩]
  by_cases h : i = 0 ∧ j = d + 1
  · obtain ⟨rfl, rfl⟩ := h
    exact (congrArg _ (if_pos ⟨rfl, rfl⟩)).trans hc
  · rw [hA i j h]
    exact ha i j hij hj (by omega)

/-- A system is continued along the next diagonal by primitives of its sums. -/
theorem IsSystem.exists_extend (ha : IsSystem n d a) {P : ℕ → singularCochain X ℤ 1 → Prop}
    (h : ∀ i, i + (d + 1) ≤ n →
      ∃ e, singularCoboundary ℤ X ℤ 1 e = cupSum a i (i + (d + 1)) ∧ P i e) :
    ∃ A : ℕ → ℕ → singularCochain X ℤ 1, IsSystem n (d + 1) A ∧
      (∀ i j, j ≤ i + d → A i j = a i j) ∧
      ∀ i, i + (d + 1) ≤ n → P i (A i (i + (d + 1))) := by
  choose e he hP using h
  let A : ℕ → ℕ → singularCochain X ℤ 1 := fun i j =>
    if hij : j = i + (d + 1) ∧ i + (d + 1) ≤ n then e i hij.2 else a i j
  have hA : ∀ i j, j ≤ i + d → A i j = a i j := fun i j hij => dif_neg (by omega)
  have hnew : ∀ i (hi : i + (d + 1) ≤ n), A i (i + (d + 1)) = e i hi :=
    fun i hi => dif_pos ⟨rfl, hi⟩
  refine ⟨A, fun i j hij hj hji => ?_, hA, fun i hi => by rw [hnew i hi]; exact hP i hi⟩
  rw [cupSum_congr (b := a) fun l h1 h2 => ⟨hA i l (by omega), hA l j (by omega)⟩]
  rcases Nat.lt_or_ge (i + d) j with hlt | hle
  · obtain rfl : j = i + (d + 1) := by omega
    rw [hnew i hj]
    exact he i hj
  · rw [hA i j hle]
    exact ha i j hij hj hle

/-- The pairing of the class of a one-cocycle with the class of a loop is its value on the
simplex of the loop. -/
theorem kronecker_loopClass {Z : Type} [TopologicalSpace Z] (φ : singularCocyclesB ℤ Z ℤ 1)
    {z : Z} (γ : Path z z) :
    singularCohomologyB.kronecker ℤ Z ℤ 1 (Submodule.Quotient.mk φ)
      (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) z
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      (φ : singularCochain Z ℤ 1) (Hurewicz.pathSimplex γ) := by
  let K := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Z)
  obtain ⟨v, hv, hk⟩ := singularCohomologyB.kronecker_mk_ofPath ℤ φ γ
  have hι : Function.Injective (K.homologyι 1).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hcls : Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) z
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      (K.homologyπ 1).hom v := by
    apply hι
    have e3 := congrArg (fun f => f.hom v) (K.homology_π_ι 1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e3
    rw [e3, hv]
    refine (Hurewicz.homologyι_loopClass_mk (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) γ).trans ?_
    rw [Hurewicz.pathSimplex_eq_ofPath]
    rfl
  rw [hcls, Hurewicz.pathSimplex_eq_ofPath]
  exact hk

end AlgebraicTopology.Massey
