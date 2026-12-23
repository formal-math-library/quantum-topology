/-
The Gordon–Litherland form on the first homology of a spanning surface.
-/
import Canon.Bridge.Proofs.GordonLitherland.Homology
import Canon.Lemmas.GordonLitherland.BasedForm
import Canon.Lemmas.GordonLitherland.HomologyForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The Gordon–Litherland form of a spanning surface

The transfer linking number is a bilinear form on the first homology of a spanning surface, the
only one with these values, and smooth loops that carry a basis span the loops as far as linking
with curves off the surface goes.

## Main results

* `Knot.Link.IsSpanningSurface.exists_isBasedForm`,
  `Knot.Link.IsSpanningSurface.isBasedForm_unique`
* `Knot.Link.IsSpanningSurface.isGordonLitherlandForm_comp_symm`,
  `Knot.Link.IsSpanningSurface.exists_isGordonLitherlandForm`,
  `Knot.Link.IsSpanningSurface.isGordonLitherlandForm_unique`
* `Knot.Link.IsSpanningSurface.isLinkingSpanning_of_basis`,
  `Knot.GordonLitherland.IsBasedForm.isTransferMatrix`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Knot

open GordonLitherland

/-- A Gordon–Litherland form has the matrix of the transfer linking numbers in a basis carried by
smooth loops. -/
theorem GordonLitherland.IsBasedForm.isTransferMatrix {F : Set E3} {x₀ : F}
    {G : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀)))}
    (hG : IsBasedForm F x₀ G) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Module.Basis ι ℤ (Additive (Abelianization (FundamentalGroup F x₀)))}
    {g : ι → FundamentalGroup F x₀} {a : ι → C(Circle, F)}
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3))
    (hg : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (hv : ∀ i, v i = Additive.ofMul (Abelianization.of (g i))) :
    IsTransferMatrix F (fun i (t : ℝ) => (a i (Circle.exp t) : E3))
      (LinearMap.BilinForm.toMatrix v G) := fun i j => by
  rw [LinearMap.BilinForm.toMatrix_apply, hv, hv]
  exact hG _ _ _ _ (ha i) (ha j) (hg i) (hg j)

namespace Link.IsSpanningSurface

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}

/-- At every base point of a connected spanning surface the transfer linking numbers form a bilinear form. -/
theorem exists_isBasedForm (h : L.IsSpanningSurface F) (hC : IsConnected F)
    (x₀ : F) :
    ∃ G, IsBasedForm F x₀ G := by
  have := h.pathConnectedSpace hC
  have hper : ∀ a : C(Circle, F),
      Function.Periodic (fun t : ℝ => (a (Circle.exp t) : E3)) (2 * Real.pi) :=
    fun a t => by simp [Circle.exp_add, Circle.exp_two_pi]
  have hrep : ∀ y : Additive (Abelianization (FundamentalGroup F x₀)),
      ∃ (a : C(Circle, F)) (g : FundamentalGroup F x₀),
        ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t) : E3)) ∧
          FundamentalGroup.RepresentsLoop g a ∧ Additive.ofMul (Abelianization.of g) = y :=
    fun y => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    obtain ⟨a, ha, hga⟩ := exists_contDiff_representsLoop h.2.2.1 h.2.2.2 g
    exact ⟨a, g, ha, hga, congrArg Additive.ofMul hg⟩
  choose a g ha hga hy using hrep
  choose W hW using fun y => exists_hom_isTransferLinkingNumber h.2.2.1 h.2.2.2 h.1 (ha y)
    (hper _) (fun t => (a y _).2) x₀
  choose φ hφ using fun y => exists_hom_two_mul_isTransferLinkingNumber h.2.2.1 h.2.2.2 h.1 x₀
    (ha y) (hper _) fun t => (a y _).2
  have key : ∀ x y, φ y x = 2 * W x y := fun x y => by
    have h1 := hW x (a y) (g y) (ha y) (hga y)
    rw [hy] at h1
    have h2 := hφ y (a x) (g x) _ (ha x) (hga x) h1
    rwa [hy] at h2
  have hadd : ∀ x x' y, W (x + x') y = W x y + W x' y := fun x x' y => by
    have := map_add (φ y) x x'
    rw [key, key, key] at this
    linarith
  have hsmul : ∀ (c : ℤ) (x y), W (c • x) y = c * W x y := fun c x y => by
    have := map_zsmul (φ y) c x
    rw [key, key, smul_eq_mul] at this
    linarith
  refine ⟨LinearMap.mk₂ ℤ (fun x y => W x y) hadd hsmul (fun x y y' => map_add (W x) y y')
    fun c x y => map_zsmul (W x) c y, fun b c k l hb hc hk hl => ?_⟩
  obtain ⟨m, hm⟩ := exists_isTransferLinkingNumber h.1 h.2.2.1 h.2.2.2 hb (hper b)
    (fun t => (b _).2) hc (hper c) fun t => (c _).2
  obtain ⟨ψ, hψ⟩ := exists_hom_two_mul_isTransferLinkingNumber h.2.2.1 h.2.2.2 h.1 x₀ hc (hper c)
    fun t => (c _).2
  have e1 := hψ b k m hb hk hm
  have h1 := hW (Additive.ofMul (Abelianization.of k)) c l hc hl
  have e2 := hψ _ _ _ (ha _) (hga _) h1
  rw [hy, e1] at e2
  have hmW : m = W (Additive.ofMul (Abelianization.of k)) (Additive.ofMul (Abelianization.of l)) :=
      by
    linarith
  rw [LinearMap.mk₂_apply, ← hmW]
  exact hm

/-- At a base point of a spanning surface at most one form has the transfer linking numbers as values. -/
theorem isBasedForm_unique (h : L.IsSpanningSurface F) {x₀ : F}
    {G G' : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀)))}
    (hG : IsBasedForm F x₀ G) (hG' : IsBasedForm F x₀ G') : G' = G := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨k, rfl⟩ : ∃ k, Additive.ofMul (Abelianization.of k) = x :=
    (QuotientGroup.mk_surjective (Additive.toMul x)).imp fun _ => congrArg Additive.ofMul
  obtain ⟨l, rfl⟩ : ∃ l, Additive.ofMul (Abelianization.of l) = y :=
    (QuotientGroup.mk_surjective (Additive.toMul y)).imp fun _ => congrArg Additive.ofMul
  obtain ⟨a, ha, hk⟩ := exists_contDiff_representsLoop h.2.2.1 h.2.2.2 k
  obtain ⟨b, hb, hl⟩ := exists_contDiff_representsLoop h.2.2.1 h.2.2.2 l
  exact IsTransferLinkingNumber.unique h.2.2.1 h.2.2.2 (fun t => (b _).2)
    (hG a b k l ha hb hk hl) (hG' a b k l ha hb hk hl)

/-- A form at a base point moves to the Gordon–Litherland form on `H₁(F; ℤ)`. -/
theorem isGordonLitherlandForm_comp_symm (h : L.IsSpanningSurface F) [PathConnectedSpace F]
    {x₀ : F} {G : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀)))}
    (hG : IsBasedForm F x₀ G) :
    IsGordonLitherlandForm F
      (G.comp (baseEquiv x₀).symm.toLinearMap (baseEquiv x₀).symm.toLinearMap) := by
  refine (isGordonLitherlandForm_iff h x₀).2 fun a b g k ha hb hg hk => ?_
  simpa only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    using hG a b g k ha hb hg hk

/-- A connected spanning surface has a Gordon–Litherland form. -/
theorem exists_isGordonLitherlandForm (h : L.IsSpanningSurface F) (hC : IsConnected F) :
    ∃ G, IsGordonLitherlandForm F G := by
  have := h.pathConnectedSpace hC
  obtain ⟨x, hx⟩ := hC.nonempty
  obtain ⟨G, hG⟩ := h.exists_isBasedForm hC ⟨x, hx⟩
  exact ⟨_, h.isGordonLitherlandForm_comp_symm hG⟩

/-- A connected spanning surface has at most one Gordon–Litherland form. -/
theorem isGordonLitherlandForm_unique (h : L.IsSpanningSurface F) (hC : IsConnected F)
    {G G' : LinearMap.BilinForm ℤ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))}
    (hG : IsGordonLitherlandForm F G) (hG' : IsGordonLitherlandForm F G') : G' = G := by
  have := h.pathConnectedSpace hC
  obtain ⟨x, hx⟩ := hC.nonempty
  set x₀ : F := ⟨x, hx⟩
  have e := h.isBasedForm_unique ((isGordonLitherlandForm_iff h x₀).1 hG)
    ((isGordonLitherlandForm_iff h x₀).1 hG')
  refine LinearMap.ext fun u => LinearMap.ext fun w => ?_
  have := LinearMap.congr_fun₂ e ((baseEquiv x₀).symm u) ((baseEquiv x₀).symm w)
  simpa using this

/-- Smooth loops carrying a basis of the first homology span the loops as far as linking with
curves off the surface goes. -/
theorem isLinkingSpanning_of_basis (h : L.IsSpanningSurface F) (hC : IsConnected F)
    {x₀ : F} {ι : Type*} [Fintype ι]
    {v : Module.Basis ι ℤ (Additive (Abelianization (FundamentalGroup F x₀)))}
    {g : ι → FundamentalGroup F x₀} {a : ι → C(Circle, F)}
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3))
    (hg : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (hv : ∀ i, v i = Additive.ofMul (Abelianization.of (g i))) :
    IsLinkingSpanning F fun i (t : ℝ) => (a i (Circle.exp t) : E3) := by
  have := h.pathConnectedSpace hC
  refine ⟨fun i => ⟨ha i, fun t => by simp [Circle.exp_add, Circle.exp_two_pi],
    fun t => (a i _).2⟩, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := exists_circleMap_of_periodic
    (f := fun t => (⟨x t, hx.mem t⟩ : F)) (hx.contDiff.continuous.subtype_mk _)
    fun t => Subtype.ext (hx.periodic t)
  obtain ⟨k, hk⟩ := FundamentalGroup.exists_representsLoop x₀ c
  have hcx : (fun t : ℝ => (c (Circle.exp t) : E3)) = x := funext fun t => by rw [hc]
  refine ⟨fun i => (v.repr (Additive.ofMul (Abelianization.of k)) i : ℤ), fun z hz => ?_⟩
  have hz1 : ContDiff ℝ 1 z := hz.contDiff.of_le ENat.LEInfty.out
  have ex := curveLinkingNumber_eq_windingHom hz1 hz.periodic hz.mem hk
    ((hcx.symm ▸ hx.contDiff : ContDiff ℝ ∞ fun t : ℝ => (c (Circle.exp t) : E3)).of_le
      ENat.LEInfty.out)
  rw [hcx] at ex
  have ei := fun i => curveLinkingNumber_eq_windingHom hz1 hz.periodic hz.mem (hg i)
    ((ha i).of_le ENat.LEInfty.out)
  rw [← v.sum_repr (Additive.ofMul (Abelianization.of k)), map_sum] at ex
  simp only [map_zsmul, hv, ← ei, smul_eq_mul] at ex
  rw [ex]
  push_cast
  rfl

end Link.IsSpanningSurface

end Knot
