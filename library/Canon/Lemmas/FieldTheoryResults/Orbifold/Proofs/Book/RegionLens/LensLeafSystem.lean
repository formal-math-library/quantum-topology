/-
The glued value on the complement of the leaves in the lenses.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinBookWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LeafSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensJoinRegular

/-!
# The system at the leaves in the lenses

The book pushed off the lenses of a list, with the collars of the regions as bands, is a regular
weighted system on the complement of the leaves whose free faces are the triangulations at the
leaves.  So it is a glued value with one graph; its factor is that of the book times numbers of
the collars.

## Main results

* `FieldTheoryResults.Orbifold.IsLensFamily.exists_leafSystem`: the system, its graph and its factor.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory
open BordismB DGGPR RibbonGraphB
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookLayering bookFlips bookWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (IsStraightening slope)
open Canon.HandlebodyProfile (edge)
open scoped Manifold ContDiff

universe v u w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold.IsLensFamily

variable {k : Type v} [Field k] [IsAlgClosed k] {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞]
  [Linear k 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] [RigidCategory 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear k 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {Val : StateValues D Z}
  {I : Type v} {π : I → ℕ} {l : FreeMagma (Option I)}
  {n : ℕ} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {P : Presentation φ w t d V.orientation γ} {a : ListLeaf l → ℕ}
  {δ : ∀ i : ListLeaf l, RegionIndex (π i.label) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K K₀ : ListLeaf l → ℝ × ℝ × ℝ → ℂ} {hL : IsRegionLayout w (fun i : ListLeaf l => π i.label) a}
  {b κ : ℝ} {ρ : C(page n, ℝ)} {Φ : ∀ i : ListLeaf l, C(closedRounded (π i.label), V.carrier)}
  (hΦ : IsLensFamily (ι := ListLeaf l) (g := fun i : ListLeaf l => π i.label) P hL
    δ K b κ ρ Φ)
  {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h) {cut : ℝ} (hc : 0 < cut)
  (hcF : ((bookFlips w).length : ℝ) * cut + MoveBall.rate ≤ 1 / 2)
  (hzero : ∀ s, cut ≤ s → χ s = 0) (hone : ∀ s, s ≤ cut / 2 → χ s = 1) (hcb : cut ≤ b)
  (hχ : ContDiff ℝ ∞ χ) (hκh : κ * Real.sqrt edge < h)
  (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
  {hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts}
  {η : V.carrier ≃ₜ V.carrier} {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {rad : Fin (bookFlips w).length × Fin 4 → ℝ}
  (hT : (heightLayering hh).IsTimed P.isBookMap_bookMap S η τ rad)
  {ε : Fin (bookFlips w).length → ℝ}
  (hS : ∀ k, IsStraightening (slope ((bookSchedule w).ratios k)) (ε k) (S k))
  {hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))}
  {ℓ : Fin (bookFlips w).length → C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap hμ))}
  (hℓ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap η ℓ)
  {σ : ∀ g, OrderedTriangulation (atomSurface g).surface}
  {href : ∀ i : ListLeaf l, 1 + π i.label ≤ π i.label + 2}
  {hK₀ : ∀ i : ListLeaf l, IsRegionChart (href i) (δ i) (K₀ i)}
  (A : ∀ i : ListLeaf l, RegionCollar (hΦ.isPattern i) (hK₀ i))
  (hσ : ∀ i : ListLeaf l, (A i).triangulation = σ (π i.label))
  {W' : ExtendedBordismB (listSurface (fun a => atomSurface (π a)) l)
    BordismB.ExtendedSurface.empty} {j : C(W'.toBordismB.carrier, V.carrier)}
  (hW : IsLensComplement Φ W'.toBordismB
    (fun i => ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i) j)
  {lev : ListLeaf l → ℝ → ℝ}
  (hlev : ∀ i : ListLeaf l,
    IsBandLevel (π i.label) (MoveBall.rate / (bookFlips w).length / κ) (lev i))

include hΦ H hc hcF hzero hone hcb hχ hκh hB hT hS hℓ hσ hW hlev in
open scoped Classical in
omit [IsAlgClosed k] in
/-- **The system at the leaves in the lenses.**  The book pushed off the lenses with the collars
of the regions as bands is regular and, weighted by exponents of the book and of the collars, a
glued value with one graph of its figure; its free faces are the triangulations at the leaves and
its factor is that of the book times those of the collars below height one. -/
theorem exists_leafSystem (hV : IsStateSum D Z Val)
    (u : Fin (bookFlips w).length → Fin 4 → Fin 4 → ℕ)
    (hu : IsCentreWeighting
      (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η)) u)
    (hdiag : ∀ k, 1 ≤ u k (min ((bookFlips w)[k].order 1) ((bookFlips w)[k].order 3))
        (max ((bookFlips w)[k].order 1) ((bookFlips w)[k].order 3)) ∧
      1 ≤ u k (min ((bookFlips w)[k].order 0) ((bookFlips w)[k].order 2))
        (max ((bookFlips w)[k].order 0) ((bookFlips w)[k].order 2)))
    (v : ∀ i : ListLeaf l, Fin (A i).system.card → Fin 4 → Fin 4 → ℕ)
    (hv : ∀ i : ListLeaf l, ∀ z ∈ (A i).system.edgeCentres,
      centreShare (A i).system (v i) z = collarShare (π i.label) z)
    (τ₀ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface) :
    ∃ (col : C(range (lensMap H P.bookMap hμ), V.carrier))
      (f : C(range (lensMap H P.bookMap hμ), W'.toBordismB.carrier))
      (β : ∀ i : ListLeaf l, C((BordismB.cylinder (atomSurface (π i.label)).surface).carrier,
        W'.toBordismB.carrier))
      (att : {x // cutMate (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
          ℓ x = none} ≃ Σ i : ListLeaf l, Fin (doublePattern (hΦ.isPattern i) (hK₀ i)).card)
      (hJ : IsAttached col (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
        ℓ (fun i => doublePattern (hΦ.isPattern i) (hK₀ i)) (fun i => (A i).system)
        (fun i => (A i).top) f β att)
      (hbd : (⋃ i, β i '' {z | cylinderHeight (atomSurface (π i.label)).surface z = 0}) =
        (𝓡∂ (2 + 1)).boundary W'.toBordismB.carrier),
      (∀ x, col ⟨_, mem_range_self x⟩ = P.bookMap x) ∧ (∀ x, j (f x) = x) ∧
      (∀ i z, j (β i z) = Φ i (bandMap (hlev i) z)) ∧
      (boundarySystem hJ hbd).IsRegular ∧
      (systemFactor D (boundarySystem hJ hbd) =
        systemFactor D (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η)) *
        ∏ i : ListLeaf l, ((D.phi ^ ∑ z ∈ (vertexPoints (A i).system).filter
            fun z => cylinderHeight (atomSurface (π i.label)).surface z ≠ 1,
          pointWeight ((𝓡∂ (2 + 1)).boundary
            (BordismB.cylinder (atomSurface (π i.label)).surface).carrier) z : kˣ) : k)) ∧
      ∃ G₀ : CobordismGraph
          (S := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
            (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
          (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ₀) W'.toBordismB,
        IsGluedValue
            (S := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
              (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
            (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ₀)
            (V := W'.toBordismB) D Z W'.weight (boundarySystem hJ hbd)
            (systemFactor D (boundarySystem hJ hbd) •
              Z.map (⟨W'.toBordismB, G₀, W'.weight⟩ :
                DecoratedCobordism
                  (halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
                    (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
                  (halfDualSurface D BordismB.ExtendedSurface.empty τ₀))) ∧
        freeFaces (boundarySystem hJ hbd) = (⋃ i : ListLeaf l, range
          fun s : (reversedEnd (σ (π i.label))).toTriangulation.Simplex 2 =>
            W'.toBordismB.inEnd ∘ ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i ∘
              s.toSingular) ∧
        G₀.figure = (datumData D (boundarySystem hJ hbd)
          (joinExponents (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
            (fun i => (A i).system) u v)).innerFigure := by
  have hb : ∀ i : ListLeaf l, IsBand (π i.label) (bandMap (hlev i)) :=
    fun i => isBand_bandMap (hlev i)
  obtain ⟨col, f, β, att, hJ, hcol, hjf, hjβ, hseam⟩ :=
    hΦ.exists_isAttached H hμ hb href hK₀ hT hℓ hW fun i => (A i).isTop
  have hbd := hW.boundary_eq_bottoms hb hjβ
  have hR : (boundarySystem hJ hbd).IsRegular :=
    hΦ.isRegular_lensJoin H hc hcF hzero hone hcb hχ hκh hB hT hS hℓ hW hlev hJ
      (fun i => (A i).isRegular) hjf hjβ hseam
  have hw := isCentreWeighting_joinSystem hJ u v
    (fun i z hz h1 => (hv i z hz).trans (collarShare_of_height_ne_one h1))
    (fun x hx => hΦ.mappedShare_add_bands_eq_two hh hcol hW.injective hb hjf hjβ hJ hT hℓ
      (P.isGlued_system hh rfl) u hu hdiag v hv x hx)
  refine ⟨col, f, β, att, hJ, hbd, hcol, hjf, hjβ, hR, (systemFactor_map D _ _).trans
    (systemFactor_joinSystem hJ D (fun _ _ => by simp) fun s l₁ s' l₂ e => ?_), ?_⟩
  · exact hΦ.lift_vertex_eq hh hcol hW.injective hb hjf hjβ hJ
      (fun i => surfaceHeight_doublePattern_vertex (hΦ.isPattern i) (hK₀ i)) e
  · exact Orbifold.exists_leafSystem hV A hσ W' hJ (hW.band_inEnd hb hjβ) hbd hR hw τ₀

end FieldTheoryResults.Orbifold.IsLensFamily

end
