/-
The map to the circle dual to one upper circle of a diagram of a rational homology sphere.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.PeriodicExtension
import Canon.Lemmas.FloerAnalysis.Diag.SmoothDiagram
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceCircleMap
import Canon.Lemmas.Topology.BruschlinskyTorsion

/-!
# The class dual to an upper circle

The classes of maps to the circle on the surface of a diagram of genus `g` have rank `2 g`, so
some class has degree zero on all lower and all upper circles but one and is not zero.  If every
map of the three-manifold to the circle has a logarithm, its degree on the last circle is not
zero: otherwise a multiple would extend over both handlebodies.  For the diagram of a knot in a
rational homology sphere with the meridian as the last circle this degree is the order of the
knot in the rational sense.

## Main results

* `FloerAnalysis.Diag.IsSmoothDiagram.exists_circleMap_degree_pos`: the map.
-/

open Set Function Topology Metric Module
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Diag

open Bruschlinsky

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {oX : Manifold.Orientation (𝓡 2) X}
  {C : X × ℝ → M} {H₁ H₂ : Set M} {a b : Fin (g + 1 - 1) → Circle → X} {w : Fin 1 → X}

/-- On the surface of a diagram of a manifold all whose maps to the circle have logarithms a map
to the circle is null as soon as it has degree zero on all the circles. -/
theorem IsSmoothDiagram.isNull_of_degree_eq_zero [CompactSpace X] [T2Space X]
    (h : IsSmoothDiagram o g 1 oX C H₁ H₂ a b w) (hM : ∀ u : C(M, Circle), IsNull u)
    (u : C(X, Circle))
    (ha : ∀ i, Circle.degree
      (u.comp ⟨a i, (h.lower_isSmoothEmbedding i).isEmbedding.continuous⟩) = 0)
    (hb : ∀ j, Circle.degree
      (u.comp ⟨b j, (h.upper_isSmoothEmbedding j).isEmbedding.continuous⟩) = 0) :
    IsNull u := by
  let j : X ≃ₜ ↥(H₁ ∩ H₂) :=
    h.isEmbedding_level.toHomeomorph.trans (Homeomorph.setCongr h.range_eq)
  set θ : C(↥(H₁ ∩ H₂), Circle) := u.comp (j.symm : C(↥(H₁ ∩ H₂), X)) with hθ
  have hp := h.isPointed
  have hsp := hp.isHeegaardSplitting
  have himg : ∀ k : Circle → X, (fun x => (j x : M)) '' range k = range (level C ∘ k) := fun k =>
    (range_comp _ k).symm
  have hzero : ∀ (k : Circle → X) (hk : Continuous k), Circle.degree (u.comp ⟨k, hk⟩) = 0 →
      ∀ c : C(Circle, ↥(H₁ ∩ H₂)), (∀ z, (c z : M) = level C (k z)) →
        Circle.degree (θ.comp c) = 0 := fun k hk h0 c hc => by
    rw [show θ.comp c = u.comp ⟨k, hk⟩ from ContinuousMap.ext fun z =>
      congrArg u ((j.symm_apply_eq).2 (Subtype.ext (hc z)))]
    exact h0
  obtain ⟨e₁, he₁⟩ := hsp.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := hsp.exists_homeomorph_snd
  obtain ⟨N₁, Θ₁, hN₁, hΘ₁⟩ := exists_pow_extends_of_degree_eq_zero (m := g + 1 - 1) (by omega)
    (Function.Embedding.refl _) (inter_subset_left : H₁ ∩ H₂ ⊆ H₁) e₁
    (fun x => (and_iff_right x.2).trans (he₁ x)) oX.toOther j hp.lower_isEmbedding
    h.lower_isSmoothEmbedding (fun i => himg _) hp.lower_disjoint
    (fun i => (hp.lower_bounds i).imp fun _ hd => ⟨hd.1.continuous, hd.2.1, hd.2.2.2⟩)
    hp.isHeegaardDiagram.lower_connected.isPreconnected θ
    fun i => hzero (a i) (h.lower_isSmoothEmbedding i).isEmbedding.continuous (ha i)
  obtain ⟨N₂, Θ₂, hN₂, hΘ₂⟩ := exists_pow_extends_of_degree_eq_zero (m := g + 1 - 1) (by omega)
    (Function.Embedding.refl _) (inter_subset_right : H₁ ∩ H₂ ⊆ H₂) e₂
    (fun x => (and_iff_left x.2).trans (he₂ x)) oX.toOther j hp.upper_isEmbedding
    h.upper_isSmoothEmbedding (fun i => himg _) hp.upper_disjoint
    (fun i => (hp.upper_bounds i).imp fun _ hd => ⟨hd.1.continuous, hd.2.1, hd.2.2.2⟩)
    hp.isHeegaardDiagram.upper_connected.isPreconnected θ
    fun i => hzero (b i) (h.upper_isSmoothEmbedding i).isEmbedding.continuous (hb i)
  obtain ⟨Θ, hΘ, -⟩ := exists_continuousMap_union hsp.isClosed_fst hsp.isClosed_snd (Θ₁ ^ N₂)
    (Θ₂ ^ N₁) fun x h₁ h₂ => by
      rw [ContinuousMap.pow_apply, ContinuousMap.pow_apply, hΘ₁ ⟨x, h₁, h₂⟩, hΘ₂ ⟨x, h₁, h₂⟩,
        ← pow_mul, ← pow_mul, mul_comm]
  have hmem : ∀ x, x ∈ H₁ ∪ H₂ := fun x => hsp.union_eq_univ ▸ mem_univ x
  obtain ⟨L, hL⟩ := hM (Θ.comp ⟨fun x => ⟨x, hmem x⟩, continuous_id.subtype_mk _⟩)
  refine isNull_of_pow (mul_ne_zero hN₁ hN₂)
    ⟨L.comp ⟨level C, h.isEmbedding_level.continuous⟩, fun x => ?_⟩
  refine Eq.trans ?_ (hL (level C x))
  rw [ContinuousMap.pow_apply, pow_mul,
    show u x = θ (j x) from congrArg u (j.symm_apply_apply x).symm, ← hΘ₁ (j x),
    ← ContinuousMap.pow_apply, ← hΘ]
  rfl

/-- **The dual map of an upper circle.**  If every map of the manifold to the circle has a
logarithm, then on the surface of a diagram with one basepoint some map to the circle is one on
the lower circles, has degree zero on the upper circles but one and positive degree on that. -/
theorem IsSmoothDiagram.exists_circleMap_degree_pos [CompactSpace X] [T2Space X]
    (h : IsSmoothDiagram o g 1 oX C H₁ H₂ a b w) (hM : ∀ u : C(M, Circle), IsNull u)
    (j₀ : Fin (g + 1 - 1)) :
    ∃ f : C(X, Circle), (∀ i z, f (a i z) = 1) ∧
      (∀ j, j ≠ j₀ → Circle.degree
        (f.comp ⟨b j, (h.upper_isSmoothEmbedding j).isEmbedding.continuous⟩) = 0) ∧
      0 < Circle.degree
        (f.comp ⟨b j₀, (h.upper_isSmoothEmbedding j₀).isEmbedding.continuous⟩) := by
  classical
  let A : Fin (g + 1 - 1) → C(Circle, X) := fun i =>
    ⟨a i, (h.lower_isSmoothEmbedding i).isEmbedding.continuous⟩
  let B : Fin (g + 1 - 1) → C(Circle, X) := fun i =>
    ⟨b i, (h.upper_isSmoothEmbedding i).isEmbedding.continuous⟩
  let c : Fin (g + 1 - 1) ⊕ {j // j ≠ j₀} → C(Circle, X) := Sum.elim A fun j => B j
  let D : H1 X →ₗ[ℤ] (Fin (g + 1 - 1) ⊕ {j // j ≠ j₀}) → ℤ := LinearMap.pi fun i => degree (c i)
  obtain ⟨hfin, -, hrk⟩ := h.isOfType.finrank_H1
  have hpos : 0 < finrank ℤ (LinearMap.ker D) := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker D)
    rw [(LinearMap.quotKerEquivRange D).finrank_eq, hrk rfl] at h1
    have h2 := Submodule.finrank_le (LinearMap.range D)
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq] at h2
    have := j₀.isLt
    omega
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : LinearMap.ker D)
  replace hx0 : x ≠ 0 := fun e => hx0 (Subtype.ext e)
  have hxc : ∀ i, degree (c i) x = 0 := fun i => congrFun (LinearMap.mem_ker.1 hx) i
  have hne : degree (B j₀) x ≠ 0 := fun h0 => by
    obtain ⟨u, rfl⟩ := cls_surjective x
    refine hx0 (cls_eq_zero_iff.2 (h.isNull_of_degree_eq_zero hM u (fun i => hxc (.inl i))
      fun j => ?_))
    rcases eq_or_ne j j₀ with rfl | hj
    exacts [h0, hxc (.inr ⟨j, hj⟩)]
  obtain ⟨y, hy, hyc⟩ : ∃ y, 0 < degree (B j₀) y ∧ ∀ i, degree (c i) y = 0 := by
    rcases hne.lt_or_gt with hlt | hlt
    · exact ⟨-x, by rw [map_neg]; omega, fun i => by rw [map_neg, hxc, neg_zero]⟩
    · exact ⟨x, hlt, hxc⟩
  obtain ⟨u, rfl⟩ := cls_surjective y
  obtain ⟨f, hf, hdeg⟩ := Surgery.exists_circleMap_eq_one u A
    (fun i => (h.lower_isSmoothEmbedding i).isEmbedding.injective) h.lower_disjoint
    fun i => hyc (.inl i)
  exact ⟨f, hf, fun j hj => (hdeg (B j)).trans (hyc (.inr ⟨j, hj⟩)), hy.trans_eq (hdeg (B j₀)).symm⟩

end FloerAnalysis.Diag

end
