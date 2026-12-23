import Canon.Lemmas.ClassicalLanglands.Connection.LiftedField
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Box
import Canon.Lemmas.ClassicalLanglands.Mukai.Translates.Primitive
import Mathlib.RingTheory.PicardGroup

/-!
# Logarithmic derivatives of the transition functions of a line bundle

For an invertible module with generators `e i` on a cover and a global vector field `Q`, the
functions `Q g / g`, `g` a transition function, are a cocycle; its primitives are the coefficients
of derivatives of the module along `Q` on the generators. It has a primitive on every affine open.

## Main results

* `ClassicalLanglands.exists_isLogDerivative`, `ClassicalLanglands.IsLogDerivative.rule`.
* `ClassicalLanglands.IsLogDerivative.exists_isPrimitive_affine`.
-/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry Scheme.Modules TensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {M : X.left.Modules}
  {Q : vectorFields X ⊤} {ι : Type w} {W : ι → X.left.Opens}

/-- `c i j` is the logarithmic derivative along `Q` of the transition function from the `i`th to
the `j`th generator. -/
def IsLogDerivative (Q : vectorFields X ⊤) (e : ∀ i, Γ(M, W i))
    (c : ∀ i j, Γ(X.left, W i ⊓ W j)) : Prop :=
  ∀ i j (V : X.left.Opens) (hi : V ≤ W i) (hj : V ≤ W j) (r : Γ(X.left, V)),
    M.res hj (e j) = r • M.res hi (e i) →
      restrictSections X (le_inf hi hj) (c i j) * r = globalDerivation Q V r

variable {e : ∀ i, Γ(M, W i)}

/-- The transition functions have logarithmic derivatives. -/
theorem exists_isLogDerivative (Q : vectorFields X ⊤) (he : ∀ i, IsGenerator M (e i)) :
    ∃ c, IsLogDerivative Q e c := by
  choose g hg using fun i j => (he i _ (inf_le_left : W i ⊓ W j ≤ W i)).2
    (M.res inf_le_right (e j))
  choose g' hg' using fun i j => (he j _ (inf_le_right : W i ⊓ W j ≤ W j)).2
    (M.res inf_le_left (e i))
  refine ⟨fun i j => globalDerivation Q _ (g i j) * g' i j, fun i j V hi hj r hr => ?_⟩
  dsimp only at hg hg'
  have hgg : g i j * g' i j = 1 := by
    refine (he j _ inf_le_right).1 ?_
    change (g i j * g' i j) • _ = (1 : Γ(X.left, W i ⊓ W j)) • _
    rw [one_smul, mul_comm, mul_smul, smul_comm, hg', hg]
  have hr' : restrictSections X (le_inf hi hj) (g i j) = r := by
    refine (he i V hi).1 ?_
    dsimp only
    rw [← hr, ← res_res inf_le_right (le_inf hi hj) (e j), ← hg, res_smul, res_res]
    rfl
  rw [map_mul, show restrictSections X (le_inf hi hj) (globalDerivation Q _ (g i j)) =
      globalDerivation Q V r by
    rw [← hr']
    exact (isSheafDerivation_globalDerivation Q).res _ _]
  rw [← hr', mul_assoc, ← map_mul, mul_comm (g' i j), hgg, map_one, mul_one]

/-- A primitive of the logarithmic derivatives obeys the rule for a change of generator. -/
theorem IsLogDerivative.rule {c : ∀ i j, Γ(X.left, W i ⊓ W j)} (hc : IsLogDerivative Q e c)
    {O : X.left.Opens} {b : ∀ i, Γ(X.left, O ⊓ W i)} (hb : IsPrimitive c O b) (i j : ι)
    (V : X.left.Opens) (hi : V ≤ O ⊓ W i) (hj : V ≤ O ⊓ W j) (r : Γ(X.left, V))
    (hr : M.res (hj.trans inf_le_right) (e j) = r • M.res (hi.trans inf_le_right) (e i)) :
    restrictSections X hj (b j) * r = globalDerivation Q V r + r * restrictSections X hi (b i) := by
  rw [← hc i j V (hi.trans inf_le_right) (hj.trans inf_le_right) r hr,
    ← hb i j V (hi.trans inf_le_left) (hi.trans inf_le_right) (hj.trans inf_le_right)]
  ring

/-- **Derivatives exist on affine opens**: there the logarithmic derivatives have a primitive. -/
theorem IsLogDerivative.exists_isPrimitive_affine [X.left.IsSeparated]
    {c : ∀ i j, Γ(X.left, W i ⊓ W j)} (hc : IsLogDerivative Q e c) (hM : M.IsInvertible)
    (he : ∀ i, IsGenerator M (e i)) (hW : ∀ i, IsAffineOpen (W i)) {O : X.left.Opens}
    (hO : IsAffineOpen O) : ∃ b, IsPrimitive c O b := by
  classical
  have := hM.isQuasicoherent
  have := hM.invertible_sections hO
  obtain ⟨t, ht⟩ := (Module.Invertible.linearEquiv Γ(X.left, O) Γ(M, O)).surjective 1
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset t
  have hsum : ∑ p ∈ S, p.1 p.2 = 1 := by
    rw [← ht, hS, map_sum]
    exact Finset.sum_congr rfl fun p _ => rfl
  have hcomm : ∀ (φ : Module.Dual Γ(X.left, O) Γ(M, O)) (x y : Γ(M, O)), φ x • y = φ y • x :=
    fun φ x y => by
      have h := congrArg (TensorProduct.lift ((LinearMap.lsmul Γ(X.left, O) Γ(M, O)).comp φ))
        (Module.Invertible.tmul_comm : x ⊗ₜ[Γ(X.left, O)] y = _)
      simpa using h
  -- the coordinates of the sections and their duals in the generator
  choose ψ hψ using fun (p : S) i => (he i _ (inf_le_right : O ⊓ W i ≤ W i)).2
    (M.res inf_le_left p.1.2)
  dsimp only at hψ
  have hgen : ∀ i, M.res (inf_le_right : O ⊓ W i ≤ W i) (e i) ∈
      Submodule.span Γ(X.left, O ⊓ W i) (Set.range fun p : S =>
        M.res (inf_le_left : O ⊓ W i ≤ O) p.1.2) := fun i => by
    refine (?_ : ⊤ ≤ Submodule.span _ _) Submodule.mem_top
    rw [← (isBaseChangeMap_res M hO (hO.inf (hW i)) inf_le_left).span_range, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    have hz : z = ∑ p : S, p.1.1 z • p.1.2 := by
      simp_rw [← hcomm _ _ z, ← Finset.sum_smul]
      rw [Finset.sum_coe_sort S fun p => p.1 p.2, hsum, one_smul]
    change M.res inf_le_left z ∈ Submodule.span _ _
    rw [hz]
    simp only [res, map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    change M.res inf_le_left (p.1.1 z • p.1.2) ∈ _
    rw [res_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  choose v hv using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (hgen i)
  let ρ := fun i => restrictSections X (inf_le_left : O ⊓ W i ≤ O)
  let φ : ∀ (_ : S) i, Γ(X.left, O ⊓ W i) := fun p i => ∑ q, v i q * ρ i (p.1.1 q.1.2)
  have hψ1 : ∀ i, ∑ q, v i q * ψ q i = 1 := fun i => by
    refine (he i _ inf_le_right).1 ?_
    simp only [Finset.sum_smul, mul_smul, hψ, one_smul]
    exact hv i
  have hφψ : ∀ i (p q : S), φ p i * ψ q i = ρ i (p.1.1 q.1.2) := fun i p q => by
    have h : ∀ q' : S, ρ i (p.1.1 q'.1.2) * ψ q i = ρ i (p.1.1 q.1.2) * ψ q' i := fun q' => by
      refine (he i _ inf_le_right).1 ?_
      simp only [mul_smul, hψ]
      exact (res_smul _ _ _).symm.trans ((congrArg _ (hcomm _ _ _)).trans (res_smul _ _ _))
    calc φ p i * ψ q i = ∑ q', v i q' * (ρ i (p.1.1 q'.1.2) * ψ q i) := by
          simp only [φ, Finset.sum_mul, mul_assoc]
      _ = ρ i (p.1.1 q.1.2) * ∑ q', v i q' * ψ q' i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q' _ => by rw [h q']; ring
      _ = _ := by rw [hψ1, mul_one]
  refine ⟨fun i => ∑ p : S, globalDerivation Q _ (φ p i) * ψ p i, fun i j V hO' hi hj => ?_⟩
  obtain ⟨r, hr⟩ := (he i V hi).2 (M.res hj (e j))
  dsimp only at hr
  let li : Γ(X.left, O ⊓ W i) →ₐ[k] Γ(X.left, V) := restrictSections X (le_inf hO' hi)
  let lj : Γ(X.left, O ⊓ W j) →ₐ[k] Γ(X.left, V) := restrictSections X (le_inf hO' hj)
  have hψr : ∀ p, li (ψ p i) = lj (ψ p j) * r := fun p => by
    refine (he i V hi).1 ?_
    dsimp only
    rw [mul_smul, hr]
    have h₁ := congrArg (M.res (le_inf hO' hi)) (hψ p i)
    have h₂ := congrArg (M.res (le_inf hO' hj)) (hψ p j)
    rw [res_smul, res_res, res_res] at h₁ h₂
    exact h₁.trans h₂.symm
  have hφr : ∀ p, lj (φ p j) = r * li (φ p i) := fun p => by
    have hlj : ∀ q, lj (φ p j) * lj (ψ q j) = li (φ p i) * li (ψ q i) := fun q => by
      rw [← map_mul, ← map_mul, hφψ, hφψ]
      exact (restrictSections_restrictSections _ _ _).trans
        (restrictSections_restrictSections _ _ _).symm
    have hone : ∑ q, lj (v j q) * lj (ψ q j) = 1 := by
      rw [← map_one lj, ← hψ1 j, map_sum]
      simp only [map_mul]
    calc lj (φ p j) = ∑ q, lj (v j q) * (lj (φ p j) * lj (ψ q j)) := by
          conv_lhs => rw [← mul_one (lj (φ p j)), ← hone, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = r * li (φ p i) * ∑ q, lj (v j q) * lj (ψ q j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by rw [hlj, hψr]; ring
      _ = _ := by rw [hone, mul_one]
  have hsum' : ∑ p : S, li (φ p i) * li (ψ p i) = 1 := by
    simp only [← map_mul, hφψ, ← map_sum]
    rw [Finset.sum_coe_sort S fun p => p.1 p.2, hsum, map_one, map_one]
  have hD := isSheafDerivation_globalDerivation Q
  have hDli : ∀ x, li (globalDerivation Q _ x) = globalDerivation Q V (li x) := fun x => hD.res _ x
  have hDlj : ∀ x, lj (globalDerivation Q _ x) = globalDerivation Q V (lj x) := fun x => hD.res _ x
  change lj _ - li _ = _
  simp only [map_sum, map_mul, hDli, hDlj]
  have hcr := hc i j V hi hj r hr.symm
  obtain ⟨r', hr'⟩ := (he j V hj).2 (M.res hi (e i))
  dsimp only at hr'
  have hrr : r' * r = 1 := (he i V hi).1 <| by
    change (r' * r) • _ = (1 : Γ(X.left, V)) • _
    rw [one_smul, mul_smul, hr, hr']
  rw [← mul_one (restrictSections X _ (c i j)), ← hrr, mul_comm r', ← mul_assoc, hcr,
    ← mul_one (globalDerivation Q V r), ← hsum', Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hφr, hD.leibniz, hψr]
  linear_combination -(globalDerivation Q V r * li (φ p i) * lj (ψ p j)) * hrr

end ClassicalLanglands

end
