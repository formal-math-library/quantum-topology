/-
Systems on complements of lenses from collars of the genera.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Weights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensLeafSystem

/-!
# Systems on the complements of lenses

The collar of a region and the weights it supplies depend on the genus alone.  With one collar
for each genus every timed book with lenses gives a system on the complement of the leaves: the
tetrahedra lift, bands of the slope of the timing exist, and the exponents of the book at chosen
edges of the classes on the binding are weights.

## Main results

* `FieldTheoryResults.Orbifold.exists_collarWeights`: weights of the collars of the genera.
* `FieldTheoryResults.Orbifold.IsLensFamily.exists_lensSystem`: the systems.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory
open BordismB DGGPR RibbonGraphB
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookLayering bookFlips bookWord staticFlips staticWalks)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (IsStraightening slope)
open Canon.HandlebodyProfile (edge)
open scoped Manifold ContDiff

universe v u w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {δ : ∀ g, RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {K₀ : ℕ → ℝ × ℝ × ℝ → ℂ}
  {h₀ : ∀ g, 1 + g ≤ g + 2} {hδ : ∀ g, IsRegionPattern g (δ g)}
  {hK₀ : ∀ g, IsRegionChart (h₀ g) (δ g) (K₀ g)}
  (A : ∀ g, RegionCollar (hδ g) (hK₀ g))

/-- **Weights of the collars**: for each genus exponents with the shares that a band supplies. -/
theorem exists_collarWeights :
    ∃ v : ∀ g, Fin (A g).system.card → Fin 4 → Fin 4 → ℕ,
      ∀ g, ∀ z ∈ (A g).system.edgeCentres, centreShare (A g).system (v g) z = collarShare g z :=
  ⟨_, fun g => (exists_centreShare_eq (T := (A g).system) (collarShare g)).choose_spec⟩

variable {k : Type v} [Field k] [IsAlgClosed k] {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞]
  [Linear k 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] [RigidCategory 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear k 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {Val : StateValues D Z}
  (v : ∀ g, Fin (A g).system.card → Fin 4 → Fin 4 → ℕ)
  (hv : ∀ g, ∀ z ∈ (A g).system.edgeCentres, centreShare (A g).system (v g) z = collarShare g z)

/-- The monodromy of a book moved by the end of its isotopy is continuous. -/
theorem continuous_bookMonodromy {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    Continuous fun p : page n => pageMonodromy w ((bookSchedule w).isotopy (1, p)) :=
  (((continuous_turn w).comp (by fun_prop : Continuous fun p : page n =>
    (((bookSchedule w).isotopy (1, p) : ℂ), (w.length : ℝ))))).subtype_mk _

include hv in
open scoped Classical in
omit [IsAlgClosed k] in
/-- **Systems on the complements of lenses.**  Every timed book with lenses and the complement of
its leaves has, with the collars of the genera, a regular system that is a glued value with one
graph, with the triangulations at the leaves as free faces and the factor of the book times
numbers of the genera. -/
theorem IsLensFamily.exists_lensSystem (hV : IsStateSum D Z Val) {I : Type v} {π : I → ℕ}
    {l : FreeMagma (Option I)} {n : ℕ} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'}
    [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G}
    {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
    {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
    {P : Presentation φ w t d V.orientation γ} {a : ListLeaf l → ℕ}
    {hL : IsRegionLayout w (fun i : ListLeaf l => π i.label) a}
    {K : ListLeaf l → ℝ × ℝ × ℝ → ℂ} {b κ : ℝ} {ρ : C(page n, ℝ)}
    {Φ : ∀ i : ListLeaf l, C(closedRounded (π i.label), V.carrier)}
    (hΦ : IsLensFamily (ι := ListLeaf l) (g := fun i : ListLeaf l => π i.label) P hL
      (fun i : ListLeaf l => δ (π i.label)) K b κ ρ Φ)
    {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h) {cut : ℝ} (hc : 0 < cut)
    (hcF : ((bookFlips w).length : ℝ) * cut + MoveBall.rate ≤ 1 / 2)
    (hzero : ∀ s, cut ≤ s → χ s = 0) (hone : ∀ s, s ≤ cut / 2 → χ s = 1) (hcb : cut ≤ b)
    (hχ : ContDiff ℝ ∞ χ) (hκh : κ * Real.sqrt edge < h)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
    {W' : ExtendedBordismB (listSurface (fun a => atomSurface (π a)) l)
      BordismB.ExtendedSurface.empty} {j : C(W'.toBordismB.carrier, V.carrier)}
    (hW : IsLensComplement Φ W'.toBordismB
      (fun i : ListLeaf l => ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i) j)
    {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
    {hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts}
    {η : V.carrier ≃ₜ V.carrier} {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
    {rad : Fin (bookFlips w).length × Fin 4 → ℝ}
    (hT : (heightLayering hh).IsTimed P.isBookMap_bookMap S η τ rad)
    {ε : Fin (bookFlips w).length → ℝ}
    (hS : ∀ k, IsStraightening (slope ((bookSchedule w).ratios k)) (ε k) (S k))
    (τ₀ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface) :
    ∃ (ℓ : Fin (bookFlips w).length →
        C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap (continuous_bookMonodromy w))))
      (_ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap η ℓ)
      (lev : ListLeaf l → ℝ → ℝ)
      (hlev : ∀ i : ListLeaf l,
        IsBandLevel (π i.label) (MoveBall.rate / (bookFlips w).length / κ) (lev i))
      (col : C(range (lensMap H P.bookMap (continuous_bookMonodromy w)), V.carrier))
      (f : C(range (lensMap H P.bookMap (continuous_bookMonodromy w)), W'.toBordismB.carrier))
      (β : ∀ i : ListLeaf l, C((BordismB.cylinder (atomSurface (π i.label)).surface).carrier,
        W'.toBordismB.carrier))
      (att : {x // cutMate (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
          ℓ x = none} ≃
        Σ i : ListLeaf l, Fin (doublePattern (hδ (π i.label)) (hK₀ (π i.label))).card)
      (hJ : IsAttached col (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
        ℓ (fun i : ListLeaf l => doublePattern (hδ (π i.label)) (hK₀ (π i.label)))
        (fun i : ListLeaf l => (A (π i.label)).system) (fun i => (A (π i.label)).top) f β att)
      (hbd : (⋃ i, β i '' {z | cylinderHeight (atomSurface (π i.label)).surface z = 0}) =
        (𝓡∂ (2 + 1)).boundary W'.toBordismB.carrier),
      (∀ x, col ⟨_, mem_range_self x⟩ = P.bookMap x) ∧ (∀ x, j (f x) = x) ∧
      (∀ i z, j (β i z) = Φ i (bandMap (hlev i) z)) ∧
      (boundarySystem hJ hbd).IsRegular ∧
      (systemFactor D (boundarySystem hJ hbd) =
        systemFactor D (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η)) *
        ∏ i : ListLeaf l, ((D.phi ^ ∑ z ∈ (vertexPoints (A (π i.label)).system).filter
            fun z => cylinderHeight (atomSurface (π i.label)).surface z ≠ 1,
          pointWeight ((𝓡∂ (2 + 1)).boundary
            (BordismB.cylinder (atomSurface (π i.label)).surface).carrier) z : kˣ) : k)) ∧
      ∃ G₀ : CobordismGraph
          (S := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
            (hV.listTriangulation (fun a => atomSurface (π a))
              (fun a => (A (π a)).triangulation) l))
          (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ₀) W'.toBordismB,
        IsGluedValue
            (S := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
              (hV.listTriangulation (fun a => atomSurface (π a))
                (fun a => (A (π a)).triangulation) l))
            (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ₀)
            (V := W'.toBordismB) D Z W'.weight (boundarySystem hJ hbd)
            (systemFactor D (boundarySystem hJ hbd) •
              Z.map (⟨W'.toBordismB, G₀, W'.weight⟩ :
                DecoratedCobordism
                  (halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
                    (hV.listTriangulation (fun a => atomSurface (π a))
                      (fun a => (A (π a)).triangulation) l))
                  (halfDualSurface D BordismB.ExtendedSurface.empty τ₀))) ∧
        freeFaces (boundarySystem hJ hbd) = (⋃ i : ListLeaf l, range
          fun s : (reversedEnd (A (π i.label)).triangulation).toTriangulation.Simplex 2 =>
            W'.toBordismB.inEnd ∘ ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i ∘
              s.toSingular) ∧
        G₀.figure = (datumData D (boundarySystem hJ hbd)
          (joinExponents (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
            (fun i : ListLeaf l => (A (π i.label)).system)
            (bookExponent w (bindingExponent w (classEdge w)))
            fun i => v (π i.label))).innerFigure := by
  obtain ⟨ℓ, hℓ⟩ := exists_lensLift (L := heightLayering hh) (H := H)
    (hμ := continuous_bookMonodromy w) P.isBookMap_bookMap
    (fun p => (bookSchedule w).exists_tri_eq (Nat.zero_le _) p) hT.fixed
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 <| by
    rw [bookFlips, List.length_append]
    refine Nat.add_pos_left (List.length_pos_iff.2 ?_) _
    rcases n with _ | _ | n <;> simp [staticFlips, staticWalks]
  choose lev hlev using fun i : ListLeaf l => exists_isBandLevel (π i.label)
    (m := MoveBall.rate / (bookFlips w).length / κ)
    (div_pos (div_pos (by norm_num [MoveBall.rate]) hF) hΦ.depth_pos)
  obtain ⟨hu, hdiag⟩ := isCentreWeighting_heightLayering P hh (boundClass_classEdge (w := w)) η
  obtain ⟨col, f, β, att, hJ, hbd, hrest⟩ := hΦ.exists_leafSystem H hc hcF hzero hone hcb hχ hκh hB
    hT hS hℓ (σ := fun g => (A g).triangulation) (hK₀ := fun i : ListLeaf l => hK₀ (π i.label))
    (fun i => A (π i.label)) (fun _ => rfl) hW hlev hV _ hu hdiag (fun i => v (π i.label))
    (fun i => hv (π i.label)) τ₀
  exact ⟨ℓ, hℓ, lev, hlev, col, f, β, att, hJ, hbd, hrest⟩

end FieldTheoryResults.Orbifold

end
