/-
The sign of the two systems of circles of a Heegaard diagram, on a Riemann surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.FloerAnalysis.CLS.ComplexDiagram
import Canon.Lemmas.Kuperberg.SignOrdering.LagrangianSign
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# The sign of the circles of a Heegaard diagram

On a closed Riemann surface the classes of the circles of an attaching system are a basis of a
Lagrangian subspace of the first homology. So two systems have a sign, which changes with the
determinants of changes of their classes. The circles of a smooth Heegaard diagram are such systems
on the Heegaard surface, and their intersection numbers are read from a code of the diagram.

## Main results

* `Supplements.SignOrdering.isHeegaardCode_comp_perm`: the code after the circles are numbered
  differently.
* `Supplements.SignOrdering.hasLagrangianSign_iff_of_classes`: the change of the sign.
* `Supplements.SignOrdering.exists_isAttachingFamily`: the circles of a Heegaard diagram.
* `Supplements.SignOrdering.algebraicIntersection_eq`: their intersection numbers.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Matrix
  FloerTheory.AbsoluteGrading

noncomputable section

namespace Supplements.SignOrdering

section Reordering

open Manifold3

/-- The code of a Heegaard diagram after its circles are numbered differently. -/
theorem isHeegaardCode_comp_perm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X} {ε : X → ℤˣ}
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) (σ τ : Equiv.Perm (Fin g)) :
    IsHeegaardCode o H₁ H₂ (α ∘ σ) (β ∘ τ) (lower ∘ σ) (upper ∘ τ) ε := by
  obtain ⟨hd, i, j, s, t, hst, hcr, hinj, hall, hlow, hup⟩ := h
  refine ⟨⟨hd.isHeegaardSplitting, fun k => hd.lower_isEmbedding _, fun k => hd.upper_isEmbedding _,
    fun k => hd.lower_subset _, fun k => hd.upper_subset _,
    fun k l hkl => hd.lower_disjoint (σ.injective.ne hkl),
    fun k l hkl => hd.upper_disjoint (τ.injective.ne hkl),
    fun k => hd.lower_bounds _, fun k => hd.upper_bounds _, ?_, ?_⟩,
    fun x => σ.symm (i x), fun x => τ.symm (j x), s, t, hst, fun x => by simpa using hcr x,
    fun x y hxy => hinj x y (by simpa using hxy), fun i₀ j₀ u v huv => ?_,
    fun i₀ => ⟨(hlow _).1, fun x => ?_⟩, fun j₀ => ⟨(hup _).1, fun x => ?_⟩⟩
  · have h1 := hd.lower_connected
    rwa [← σ.surjective.iUnion_comp] at h1
  · have h1 := hd.upper_connected
    rwa [← τ.surjective.iUnion_comp] at h1
  · obtain ⟨x, hx⟩ := hall _ _ u v huv
    exact ⟨x, by simpa using hx⟩
  · exact ((hlow _).2 x).trans σ.symm_apply_eq.symm
  · exact ((hup _).2 x).trans τ.symm_apply_eq.symm

end Reordering

/-- Combinations of closed curves have the same class exactly when every map to the circle turns
equally often along both. -/
theorem sum_smul_circleClass_eq_iff {S : Type} [TopologicalSpace S] {g : ℕ}
    {a b : Fin g → C(Circle, S)} {u v : Fin g → ℝ} :
    ∑ j, u j • circleClass ℝ (a j) = ∑ j, v j • circleClass ℝ (b j) ↔ ∀ f : C(S, Circle),
      ∑ j, u j * Circle.degree (f.comp (a j)) = ∑ j, v j * Circle.degree (f.comp (b j)) := by
  refine ⟨fun h f => ?_, fun h => LinearMap.ext fun x => ?_⟩
  · simpa [LinearMap.sum_apply] using LinearMap.congr_fun h (cls f)
  · obtain ⟨f, rfl⟩ := cls_surjective x
    simpa [LinearMap.sum_apply] using h f

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {a b a' b' : Fin g → Circle → S} {z₁ z₂ z₃ z₄ : S}

/-- A matrix which expresses the classes of one attaching system by those of another is
invertible. -/
theorem det_ne_zero_of_classes (ha : IsAttachingFamily a z₁) (ha' : IsAttachingFamily a' z₂)
    {A : Matrix (Fin g) (Fin g) ℝ} (hA : ∀ i, circleClass ℝ (circleMap (ha'.1 i)) =
      ∑ j, A i j • circleClass ℝ (circleMap (ha.1 j))) : A.det ≠ 0 := fun h0 => by
  obtain ⟨r, hr0, hr⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hr0 (funext (Fintype.linearIndependent_iff.1 (linearIndependent_circleClass ℝ ha') r ?_))
  simp only [hA, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, show ∑ i, r i * A i j = (r ᵥ* A) j from rfl, hr, Pi.zero_apply, zero_smul]

/-- The products of the vectors of two bases of Lagrangian subspaces determine the intersection of
the subspaces: for the classes of two attaching systems these are their intersection numbers. -/
theorem mul_eq_zero_and_exists_of_intersection (hS : Surface.IsOfType S g 0 0)
    (ha : IsAttachingFamily a z₁) (hb : IsAttachingFamily b z₂) (hab : IsTransversePair a b)
    {N : Matrix (Fin g) (Fin g) ℝ} (hN : ∀ i j, N i j = algebraicIntersection (a i) (b j)) :
    (∀ r s : Fin g → ℝ, ∑ i, r i • circleClass ℝ (circleMap (ha.1 i)) =
        ∑ j, s j • circleClass ℝ (circleMap (hb.1 j)) → r ᵥ* N = 0 ∧ N *ᵥ s = 0) ∧
      ∀ r : Fin g → ℝ, r ᵥ* N = 0 → ∃ s : Fin g → ℝ,
        ∑ i, r i • circleClass ℝ (circleMap (ha.1 i)) =
          ∑ j, s j • circleClass ℝ (circleMap (hb.1 j)) := by
  obtain ⟨Q, hQ, halt, hn, hfin, hdim⟩ := exists_intersectionForm_of_system ℝ hS ha
  set x := fun i => circleClass ℝ (circleMap (ha.1 i)) with hx
  set y := fun i => circleClass ℝ (circleMap (hb.1 i)) with hy
  have hQN : ∀ i j, N i j = Q (x i) (y j) := fun i j =>
    (hN i j).trans (hQ.apply_eq_algebraicIntersection (ha.1 i) (hb.1 j) (hab i j)).symm
  have hxx : ∀ (r : Fin g → ℝ) i, Q (∑ k, r k • x k) (x i) = 0 := fun r i =>
    hQ.systemSpan_isotropic ha _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)) _ (Submodule.subset_span ⟨i, rfl⟩)
  have hyy : ∀ (s : Fin g → ℝ) j, Q (∑ k, s k • y k) (y j) = 0 := fun r i =>
    hQ.systemSpan_isotropic hb _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)) _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrow : ∀ (r : Fin g → ℝ) j, (r ᵥ* N) j = Q (∑ k, r k • x k) (y j) := fun r j => by
    simp [Matrix.vecMul, dotProduct, hQN]
  have hcol : ∀ (s : Fin g → ℝ) i, (N *ᵥ s) i = -Q (∑ k, s k • y k) (x i) := fun s i => by
    rw [halt.neg_eq]
    simp [Matrix.mulVec, dotProduct, hQN, mul_comm]
  refine ⟨fun r s hrs => ⟨funext fun j => ?_, funext fun i => ?_⟩, fun r hr => ?_⟩
  · rw [hrow, hrs, hyy, Pi.zero_apply]
  · rw [hcol, ← hrs, hxx, neg_zero, Pi.zero_apply]
  · have h1 : ∑ k, r k • x k ∈ systemSpan ℝ hb := by
      rw [← hQ.orthogonal_systemSpan hn hdim hb, LinearMap.BilinForm.mem_orthogonal_iff]
      intro w hw
      obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
      show Q (∑ j, s j • y j) (∑ k, r k • x k) = 0
      rw [← halt.neg_eq, map_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, ← hrow, hr, Pi.zero_apply, smul_zero]
    obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
    exact ⟨s, hs.symm⟩

/-- The sign of two transverse attaching systems changes with the determinants of the matrices which
express the classes of the new circles by those of the old ones. -/
theorem hasLagrangianSign_iff_of_classes (hS : Surface.IsOfType S g 0 0)
    (ha : IsAttachingFamily a z₁) (hb : IsAttachingFamily b z₂)
    (ha' : IsAttachingFamily a' z₃) (hb' : IsAttachingFamily b' z₄)
    (hab : IsTransversePair a b) (hab' : IsTransversePair a' b') {N N' : Matrix (Fin g) (Fin g) ℝ}
    (hN : ∀ i j, N i j = algebraicIntersection (a i) (b j))
    (hN' : ∀ i j, N' i j = algebraicIntersection (a' i) (b' j)) {A B : Matrix (Fin g) (Fin g) ℝ}
    (hA : ∀ i, circleClass ℝ (circleMap (ha'.1 i)) =
      ∑ j, A i j • circleClass ℝ (circleMap (ha.1 j)))
    (hB : ∀ i, circleClass ℝ (circleMap (hb'.1 i)) =
      ∑ j, B i j • circleClass ℝ (circleMap (hb.1 j))) :
    HasLagrangianSign (fun i => circleClass ℝ (circleMap (ha'.1 i)))
        (fun i => circleClass ℝ (circleMap (hb'.1 i))) N' 1 ↔
      (HasLagrangianSign (fun i => circleClass ℝ (circleMap (ha.1 i)))
        (fun i => circleClass ℝ (circleMap (hb.1 i))) N 1 ↔ 0 < A.det * B.det) := by
  obtain ⟨Q, hQ, -⟩ := exists_intersectionForm_of_system ℝ hS ha
  have hNA : N' = A * N * Bᵀ := by
    ext i j
    rw [hN', ← hQ.apply_eq_algebraicIntersection (ha'.1 i) (hb'.1 j) (hab' i j), hA, hB]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, hN, ← hQ.apply_eq_algebraicIntersection (ha.1 _)
        (hb.1 _) (hab _ _), Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  obtain ⟨h1, h2⟩ := mul_eq_zero_and_exists_of_intersection hS ha hb hab hN
  have h := hasLagrangianSign_mul_iff (linearIndependent_circleClass ℝ ha) h1 h2
    (det_ne_zero_of_classes ha ha' hA) (det_ne_zero_of_classes hb hb' hB)
  rw [hNA]
  simp only [hA, hB]
  exact h

end Surface

section Splitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {o : Manifold.Orientation 𝓘(ℝ, E) M}
  {H₁ H₂ : Set M} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {g c : ℕ} {α β : Fin g → Circle → M}

/-- Smooth circles of a Heegaard diagram, read on the Riemann surface, are attaching circles. -/
theorem exists_isAttachingFamily [FiniteDimensional ℝ E]
    (hι : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (α i))
    (hsub : ∀ i, range (α i) ⊆ H₁ ∩ H₂)
    (hd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hc : IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (α i))) :
    ∃ (a : Fin g → Circle → S) (z : S), (∀ i u, ι (a i u) = α i u) ∧ IsAttachingFamily a z := by
  choose a ha using fun i u => (hι.range_eq ▸ hsub i (mem_range_self u) : α i u ∈ range ι)
  have hrange : ∀ i, range (α i) = ι '' range (a i) := fun i => by
    rw [← range_comp]
    exact congrArg range (funext fun u => (ha i u).symm)
  have h1 : IsConnected (ι '' (⋃ i, range (a i))ᶜ) :=
    PointedDiagram.image_compl_lifts hι ha ▸ hc
  obtain ⟨_, z, hz, -⟩ := h1.nonempty
  exact ⟨a, z, ha, fun i => PointedDiagram.isSmoothEmbedding_lift hι (ha i) (hα i),
    fun i j hij => (disjoint_image_iff hι.isEmbedding.injective).1 (hrange i ▸ hrange j ▸ hd hij),
    hι.isEmbedding.isInducing.isPreconnected_image.1 h1.isPreconnected, hz⟩

/-- The circles of a Heegaard diagram which has a code cross transversally on the Riemann surface,
and their intersection numbers are the sums of the signs of their crossings. -/
theorem algebraicIntersection_eq {a b : Fin g → Circle → S} {z₁ z₂ : S}
    {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}
    (hι : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (h : Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε) (ha : IsAttachingFamily a z₁)
    (hb : IsAttachingFamily b z₂) (haα : ∀ i u, ι (a i u) = α i u)
    (hbβ : ∀ i u, ι (b i u) = β i u) :
    IsTransversePair a b ∧ ∀ i j, algebraicIntersection (a i) (b j) =
      ∑ x with x ∈ lower i ∧ x ∈ upper j, (ε x : ℤ) := by
  obtain ⟨hd, i, j, s, t, hst, hcr, hinj, hall, hlow, hup⟩ := h
  have key : ∀ i₀ j₀ u v, a i₀ u = b j₀ v →
      ∃ x, i x = i₀ ∧ j x = j₀ ∧ Circle.exp (s x) = u ∧ Circle.exp (t x) = v := by
    intro i₀ j₀ u v huv
    have h1 : α i₀ u = β j₀ v := by rw [← haα, ← hbβ, huv]
    obtain ⟨x, hx⟩ := hall i₀ j₀ u v h1
    have hx' : β (j x) (Circle.exp (t x)) = β j₀ v := by rw [← (hcr x).eq, hx, h1]
    have hi : i x = i₀ := by_contra fun h =>
      disjoint_left.1 (hd.lower_disjoint h) ⟨_, hx⟩ (mem_range_self u)
    have hj : j x = j₀ := by_contra fun h =>
      disjoint_left.1 (hd.upper_disjoint h) ⟨_, hx'⟩ (mem_range_self v)
    subst hi hj
    exact ⟨x, rfl, rfl, (hd.lower_isEmbedding _).injective hx,
      (hd.upper_isEmbedding _).injective hx'⟩
  have hsign : ∀ x, crossingSign (a (i x)) (b (j x)) (Circle.exp (s x)) (Circle.exp (t x)) =
      ε x := fun x => by
    have h1 := hι.frame (a (i x)) (b (j x)) _ _ (ε x) (ha.isCurveFamily.velocity_ne_zero _ _)
      (hb.isCurveFamily.velocity_ne_zero _ _) (by
        rw [show ι ∘ a (i x) = α (i x) from funext (haα _),
          show ι ∘ b (j x) = β (j x) from funext (hbβ _)]
        exact hcr x)
    rcases Int.units_eq_one_or (ε x) with h2 | h2 <;> rw [h2] at h1 ⊢
    · rw [crossingSign, sign_pos (by simpa using h1)]
      rfl
    · rw [crossingSign, sign_neg (by simpa using h1)]
      rfl
  refine ⟨fun i₀ j₀ u v huv => ?_, fun i₀ j₀ => ?_⟩
  · obtain ⟨x, rfl, rfl, rfl, rfl⟩ := key i₀ j₀ u v huv
    rw [hsign]
    exact (ε x).ne_zero
  have hmem : ∀ x, x ∈ (({x | x ∈ lower i₀ ∧ x ∈ upper j₀} : Finset (Fin c)) : Set (Fin c)) ↔
      i x = i₀ ∧ j x = j₀ := fun x => by
    simp [(hlow i₀).2 x, (hup j₀).2 x]
  rw [← finsum_mem_coe_finset, algebraicIntersection]
  refine (finsum_mem_eq_of_bijOn (fun x => (Circle.exp (s x), Circle.exp (t x)))
    ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun p hp => ?_⟩ fun x hx => ?_).symm
  · obtain ⟨rfl, rfl⟩ := (hmem x).1 hx
    refine hι.isEmbedding.injective ?_
    rw [haα, hbβ]
    exact (hcr x).eq
  · refine hinj x y ?_
    rw [((hmem x).1 hx).1, ((hmem y).1 hy).1]
    exact congrArg (α i₀) (Prod.ext_iff.1 hxy).1
  · obtain ⟨x, hi, hj, h1, h2⟩ := key i₀ j₀ p.1 p.2 hp
    exact ⟨x, (hmem x).2 ⟨hi, hj⟩, Prod.ext h1 h2⟩
  · obtain ⟨rfl, rfl⟩ := (hmem x).1 hx
    exact (hsign x).symm

end Splitting

end Supplements.SignOrdering
