/-
A space filled from the product of a punctured surface and the circle by solid tori over discs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# Filling the product over a punctured surface

Let a space map to a surface so that it is the product with the circle off finitely many
points, and let solid tori be exactly the parts over closed discs about these points, glued to
the product by linear maps on their boundaries.  Then they fill the product over the surface less
the open discs, along the slopes of their meridians.

## Main results

* `Export.isDehnFillingBy_of_productTube`: the filling.
-/

noncomputable section

open Set Metric Topology Function Canon

namespace Export

variable {ι M B : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
  [TopologicalSpace B] {F : B × Circle → M} {π : M → B} {R : Set B} {c : ι → ℂ → B}
  {τ : ι → SolidTorus → M} {p : ι → ℕ} {q a b : ι → ℤ}

/-- The parts over the discs fill the product over the rest. -/
theorem isDehnFillingBy_of_productTube (hπ : Continuous π) (hFc : ContinuousOn F (R ×ˢ univ))
    (hFi : InjOn F (R ×ˢ univ)) (hFπ : ∀ x ∈ R, ∀ u, π (F (x, u)) = x)
    (hFs : ∀ y, π y ∈ R → ∃ u, F (π y, u) = y) (hc : ∀ i, IsOpenEmbedding (c i))
    (hdisj : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hcR : ∀ i, ∀ v ≠ 0, c i v ∈ R) (hRc : ∀ x ∉ R, ∃ i, c i 0 = x)
    (hτ : ∀ i, IsClosedEmbedding (τ i))
    (hτr : ∀ i, range (τ i) = π ⁻¹' (c i '' closedBall 0 1))
    (hτo : ∀ i x, ‖(x.2 : ℂ)‖ < 1 → π (τ i x) ∈ c i '' ball 0 1)
    (hτb : ∀ i (t : Torus), τ i (SolidTorus.boundaryMap t) =
      F (c i ((t.2 ^ p i * t.1 ^ b i : Circle) : ℂ), t.2 ^ q i * t.1 ^ a i))
    (hdet : ∀ i, a i * p i - q i * b i = 1) (hpq : ∀ i, IsCoprime (p i : ℤ) (q i))
    (hrim : ∀ i, ∀ w : Circle, c i w ∈ (⋃ j, c j '' ball 0 1)ᶜ) :
    IsDehnFillingBy
      (fun i (t : Torus) => (⟨F (c i t.2, t.1),
          mem_image_of_mem F (mk_mem_prod (hrim i t.2) (mem_univ t.1))⟩ :
        F '' ((⋃ j, c j '' ball 0 1)ᶜ ×ˢ univ)))
      (fun i => Slope.ofCoprime (p i) (q i) (hpq i)) Subtype.val τ := by
  set S₀ := (⋃ j, c j '' ball 0 1)ᶜ
  have hS₀ : S₀ ⊆ R := fun x hx => by_contra fun h => by
    obtain ⟨i, rfl⟩ := hRc x h
    exact hx (mem_iUnion.2 ⟨i, 0, mem_ball_self one_pos, rfl⟩)
  have hX : F '' (S₀ ×ˢ univ) = π ⁻¹' S₀ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨⟨x, u⟩, ⟨hx, -⟩, rfl⟩
      rwa [mem_preimage, hFπ x (hS₀ hx)]
    · obtain ⟨u, hu⟩ := hFs y (hS₀ hy)
      exact ⟨(π y, u), ⟨hy, mem_univ _⟩, hu⟩
  have hcl : IsClosed (F '' (S₀ ×ˢ univ)) := hX ▸ ((isOpen_iUnion fun j =>
    (hc j).isOpenMap _ isOpen_ball).isClosed_compl.preimage hπ)
  have hne : ∀ w : Circle, (w : ℂ) ≠ 0 := Circle.coe_ne_zero
  have hbd : ∀ (i : ι) (t : Torus), ∃ s : Torus,
      τ i (SolidTorus.boundaryMap s) = F (c i t.2, t.1) := fun i t => by
    refine ⟨(t.2 ^ (-q i) * t.1 ^ (p i : ℤ), t.2 ^ a i * t.1 ^ (-b i)), ?_⟩
    rw [hτb]
    refine congrArg F (Prod.ext (congrArg (c i) (congrArg Subtype.val ?_)) ?_)
    · simp only [← zpow_natCast, mul_zpow, ← zpow_mul, mul_mul_mul_comm _ (t.1 ^ (-b i * _)),
        ← zpow_add]
      rw [show a i * (p i : ℤ) + -q i * b i = 1 by linarith [hdet i],
        show -b i * (p i : ℤ) + (p i : ℤ) * b i = 0 by ring]
      simp
      rfl
    · simp only [mul_zpow, ← zpow_mul, mul_mul_mul_comm _ (t.1 ^ (-b i * _)), ← zpow_add]
      rw [show a i * q i + -q i * a i = 0 by ring,
        show -b i * q i + (p i : ℤ) * a i = 1 by linarith [hdet i]]
      simp
  have hinj : ∀ i, Injective fun t : Torus => F (c i t.2, t.1) := fun i t t' e => by
    have he := hFi ⟨hcR i _ (hne _), mem_univ _⟩ ⟨hcR i _ (hne _), mem_univ _⟩ e
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.2 (Circle.ext ((hc i).injective he.1))
  refine
    { isEmbedding := fun i => (Continuous.isClosedEmbedding ?_ fun t t' e =>
        hinj i (congrArg Subtype.val e)).isEmbedding
      isClosedEmbedding := hcl.isClosedEmbedding_subtypeVal
      isClosedEmbedding_solidTorus := hτ
      disjoint := fun i j hij => disjoint_left.2 fun y hy hy' => ?_
      union_eq_univ := eq_univ_of_forall fun y => ?_
      inter_eq := fun i => ?_
      image_torus := fun i => ?_
      meridian_slope := fun i => ?_ }
  · exact (hFc.comp_continuous (((hc i).continuous.comp (by fun_prop)).prodMk continuous_fst)
      fun t => ⟨hcR i _ (hne _), mem_univ _⟩).subtype_mk _
  · rw [hτr] at hy hy'
    obtain ⟨v, -, e⟩ := hy
    obtain ⟨v', -, e'⟩ := hy'
    exact disjoint_left.1 (hdisj hij) ⟨v, e⟩ ⟨v', e'⟩
  · rw [Subtype.range_coe, hX]
    by_cases h : π y ∈ S₀
    · exact .inl h
    · obtain ⟨i, v, hv, e⟩ := mem_iUnion.1 (not_not.1 h)
      exact .inr (mem_iUnion.2 ⟨i, hτr i ▸ ⟨v, ball_subset_closedBall hv, e⟩⟩)
  · rw [Subtype.range_coe, hX]
    ext y
    constructor
    · rintro ⟨hy, x, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rcases (mem_closedBall_zero_iff.1 x.2.2).lt_or_eq with h | h
      · exact absurd (mem_iUnion.2 ⟨i, hτo i x h⟩) hy
      · exact ⟨(x.1, ⟨x.2, mem_sphere_zero_iff_norm.2 h⟩), Prod.ext rfl (Subtype.ext rfl)⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨?_, mem_range_self _⟩
      rw [mem_preimage, hτb, hFπ _ (hcR i _ (hne _))]
      exact hrim i _
  · ext y
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := hbd i t
      exact ⟨_, ⟨s, rfl⟩, hs⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, ⟨(t.2 ^ q i * t.1 ^ a i, t.2 ^ p i * t.1 ^ b i), rfl⟩, (hτb i t).symm⟩
  · refine Slope.ofCoprime_isRepresentedBy _ ?_
    ext t
    simp only [mem_preimage, mem_image, Function.comp_apply, mem_range]
    constructor
    · rintro ⟨s, hs, e⟩
      rw [hτb i s] at e
      have := hinj i (a₁ := (s.2 ^ q i * s.1 ^ a i, s.2 ^ p i * s.1 ^ b i)) e
      simp only [SolidTorus.meridian, mem_ofPred_eq] at hs
      exact ⟨s.2, by rw [← this]; simp [torusCurve, hs]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(1, u), rfl, by rw [hτb i (1, u)]; simp [torusCurve]⟩

end Export

end
