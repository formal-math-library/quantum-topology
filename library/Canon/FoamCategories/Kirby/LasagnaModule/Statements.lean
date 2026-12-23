/-
Kirby-coloured Khovanov homology and skein lasagna modules: statement.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.FoamCategories.Kirby.FramedTube
import Canon.Lasagna.HandleCoordinates
import Canon.Lasagna.HomologyClass

/-!
# Kirby-coloured homology and the skein lasagna module of a 2-handlebody

The skein lasagna module of the 2-handlebody of a framed link is the direct sum of its parts by
class in `H₂ = ℤⁿ` and bidegree.  Colouring the components with the halves of the Kirby colour of
given parities gives the part of the class with entries `0` and `1` of these parities; the part of
every other class is a shift of the one with the same parities.
-/

open AlgebraicTopology CategoryTheory Lasagna
open scoped Manifold ContDiff Matrix
open Metric

namespace FoamCat.KirbyColour

/-- **Kirby-coloured Khovanov homology is the `gl₂` skein lasagna module, class by class.**  Over a
field of characteristic zero functorial `gl₂` Khovanov–Rozansky homology `A` exists, every framed
oriented link `L` of `S³` has a 2-handlebody `W`, and for each such `A` the link has Khovanov
homologies `Kh(L; ω)` and `Kh(L; ω_a)`, coloured by the Kirby colour and by each choice of its
halves, `a ∈ {0, 1}ⁿ`.  For all such data, with `H₂(W; ℤ) ≅ ℤⁿ` by the cores of the handles, the
module of `W` with empty boundary link is the direct sum of its parts `S(x)` of class `x ∈ ℤⁿ`,
each the sum of its bidegrees, and, as bigraded spaces:

* `Kh(L; ω_a)` is `S(a)`, and `Kh(L; ω)` is the sum of the `S(a)` over `a ∈ {0, 1}ⁿ`;
* for every `x ∈ ℤⁿ`, `a` being its remainder modulo `2` and `Λ` the framed linking matrix, the
  number `s(x) = (xᵀΛx - aᵀΛa) / 2` is an integer, and `S(x)` in bidegree `(h, q)` is `S(a)` in
  bidegree `(h + s(x), q - s(x))`;
* the whole module in bidegree `(h, q)` is the direct sum, over all `x ∈ ℤⁿ`, of `Kh(L; ω_a)` in
  bidegree `(h + s(x), q - s(x))`, `a` being again the remainder of `x`.

Catalogue: qt-thm-w-kirby-coloured-khovanov-homology-equals-the-gl-2

First proved or stated (we believe): Hogancamp, Rose, Wedrich (2022), A Kirby color for Khovanov homology; Manolescu, Neithalath (2020), Skein lasagna modules for 2-handlebodies; Ren, Willis (2024), Khovanov homology and exotic 4-manifolds.
See more: hrw-kirby-color-khovanov p.70
See more: ren-willis-khovanov-homology-exotic p.19
See more: hrw-kirby-color-khovanov p.6
See more: hrw-kirby-color-khovanov p.71
Convention: HRW p.70 class by class on `{0,1}ⁿ`, others by p.71's remark, shift as Ren–Willis p.19; p.6 at `L₁ = ∅`, (1) ≅ (3). `Kh(L^ω)` against the whole module (all `ℤⁿ`), as we read and formalise the printed claim, fails in Lean: refuted for unknot framed `-1` in `Proofs/WholeModule`. `KhR₂` is any `A` with `IsFoamKhRAlgebra`. `M[s]{t}(h,q)=M(h-s,q-t)`. -/
theorem kirbyColouredKhR_eq_skeinModule (k : Type) [Field k] [CharZero k] :
    (∃ A : Theory.{0} k 2, IsFoamKhRAlgebra A) ∧
    ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∃ (T : Knot.Tube L.toLink) (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
          (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
          (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
          (η : Fin n → ℂ × ℂ → W),
          L.IsFramedBy T ∧ IsHandleMaps o T g η) ∧
      ∀ A : Theory.{0} k 2, IsFoamKhRAlgebra A →
      (∃ H, IsColouredKhR A L (fun _ => kirbyColour k) H) ∧
      (∀ a : Fin n → Fin 2, ∃ H, IsColouredKhR A L (fun i => kirbyColourPart k (a i).val) H) ∧
      ∀ (T : Knot.Tube L.toLink) (W : Type) [TopologicalSpace W] [T2Space W]
        [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
        (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin n → ℂ × ℂ → W),
        L.IsFramedBy T → IsHandleMaps o T g η →
        ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ),
          IsHandleCoordinates o g η T κ ∧
          let S : (Fin n → ℤ) → ℤ × ℤ → Submodule k _ := fun x p =>
            SkeinModule.classPiece o A (κ.symm x) ⊓
              SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p
          let w : (Fin n → ℤ) → ℤ := fun x => x ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ x)
          (iSupIndep (fun x : (Fin n → ℤ) × (ℤ × ℤ) => S x.1 x.2) ∧
            (⨆ x : (Fin n → ℤ) × (ℤ × ℤ), S x.1 x.2) = ⊤) ∧
          (∀ (a : Fin n → Fin 2) (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)),
            IsColouredKhR A L (fun i => kirbyColourPart k (a i).val) H →
            ∀ p, Nonempty (H p ≃ₗ[k] ↥(S (fun i => (a i).val) p))) ∧
          (∀ H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
            IsColouredKhR A L (fun _ => kirbyColour k) H →
            ∀ p, Nonempty (H p ≃ₗ[k] ((a : Fin n → Fin 2) → ↥(S (fun i => (a i).val) p)))) ∧
          ∃ s : (Fin n → ℤ) → ℤ, (∀ x, 2 * s x = w x - w fun i => x i % 2) ∧
            (∀ x h q, Nonempty (↥(S x (h, q)) ≃ₗ[k]
              ↥(S (fun i => x i % 2) (h + s x, q - s x)))) ∧
            ∀ H : (Fin n → ℤ) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
              (∀ x, IsColouredKhR A L (fun i => kirbyColourPart k (x i % 2).toNat) (H x)) →
              ∀ h q, Nonempty
                (↥(SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) (h, q)) ≃ₗ[k]
                  DirectSum (Fin n → ℤ) fun x => H x (h + s x, q - s x)) :=
  sorry

end FoamCat.KirbyColour
