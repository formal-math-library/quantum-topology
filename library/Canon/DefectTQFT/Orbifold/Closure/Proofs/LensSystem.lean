/-
Systems of tetrahedra on the complements of lenses, as glued values.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.BookNumber
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Weights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinBookWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensBand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensJoinRegular
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.RegionCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegularOriented
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeEnds
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedMove

/-!
# Systems on the complements of lenses

The book pushed off the lenses of a list, joined to the collars of the regions of the genera, is a
regular weighted system on the complement of the leaves, whose free faces are the triangulations
at the leaves.  So it is a glued value with one graph; its factor is that of the book times
numbers of the genera.

## Main definitions

* `FurtherProofs.Orbifold.boundarySystem`: a joined system with the boundary as its free part.

## Main results

* `FurtherProofs.Orbifold.freeFaces_joinSystem`: the free faces of a join with collars.
* `FurtherProofs.Orbifold.exists_lensSystem`: the systems.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory
open BordismB hiding cylinderHeight
open DefectTQFT.TetraSystem hiding vertexPoints
open DGGPR RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookLayering bookFlips bookWord staticFlips staticWalks)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (IsStraightening slope)
open Canon.HandlebodyProfile (edge)
open scoped Manifold ContDiff

universe v u w' v'

noncomputable section

namespace FurtherProofs.Orbifold

section Value

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  (D : SpecialOrbifoldDatum k θ) (Z : RTTheory k θ r)

omit [IsAlgClosed k] in
/-- **A regular glued system with the triangles of the ends as free faces is a glued value**: the
map of one graph with its figure, times the weights of its vertices. -/
theorem exists_graph_isGluedValue {S S' : BordismB.ExtendedSurface}
    {W : BordismB S.surface S'.surface} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface}
    {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} (hreg : T.IsRegular)
    (hglue : T.IsGlued) {w : Fin T.card → Fin 4 → Fin 4 → ℕ} (hw : IsCentreWeighting T w)
    (hfree : freeFaces T = endFaces W (reversedEnd τ) (reversedEnd τ')) (n : ℤ) :
    ∃ G₀ : CobordismGraph (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') W,
      G₀.figure = (datumData D T w).innerFigure ∧
      IsGluedValue (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') (V := W) D Z n T
        (systemFactor D T • Z.map (⟨W, G₀, n⟩ :
          DecoratedCobordism (halfDualSurface D S τ) (halfDualSurface D S' τ'))) := by
  have hor := hreg.isOriented_relBoundary
  have hends := hasSmoothEnds_of_freeFaces D τ τ' hor hfree w
  obtain ⟨G₀, hG, -⟩ := (DualData.ribbons (S := halfDualSurface D S τ)
    (S' := halfDualSurface D S' τ') (W := W) (datumData D T w) hreg
    hends.marksMatch).exists_cobordismGraph
  refine ⟨G₀, hG.trans (DualData.figure_ribbons (S := halfDualSurface D S τ)
      (S' := halfDualSurface D S' τ') (W := W) (datumData D T w) hreg hends.marksMatch),
    hor, hglue, w, hw, hends, _, ?_, rfl⟩
  exact ⟨Homeomorph.refl _, image_id _, fun _ y => y, fun _ y => y, hreg, hends.marksMatch, G₀,
    IsSmoothingTrack.refl _, IsSmoothingTrack.refl _, fun _ => rfl, fun _ => rfl, hG, rfl⟩

end Value

section Boundary

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {B : Set M}
  {ι : Type} [Fintype ι] {S : ι → BordismB.ClosedOrientedManifold 2} {c : C(X, M)}
  {T : TetraSystem M B} {ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)}
  {P : ∀ i, SurfacePattern (S i)}
  {C : ∀ i, TetraSystem (BordismB.cylinder (S i)).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier)}
  {face : ∀ i, Fin (P i).card → Fin (C i).card × Fin 4}
  {A₀ A₁ : BordismB.ClosedOrientedManifold 2} {W : BordismB A₀ A₁}
  {f : C(X, W.carrier)} {β : ∀ i, C((BordismB.cylinder (S i)).carrier, W.carrier)}
  {att : {a // cutMate T ℓ a = none} ≃ Σ i, Fin (P i).card}

/-- The joined system in a bordism whose boundary is the bottoms of the bands, with the boundary
as its free part. -/
def boundarySystem (hJ : IsAttached c T ℓ P C face f β att)
    (hbd : (⋃ i, β i '' {z | cylinderHeight (S i) z = 0}) = (𝓡∂ (2 + 1)).boundary W.carrier) :
    TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier) :=
  (joinSystem hJ).map (Homeomorph.refl W.carrier) (by simpa using hbd)

end Boundary

section Free

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {B : Set M}
  {ι : Type} [Fintype ι] {g : ι → ℕ}
  {δ : ∀ i, RegionIndex (g i) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {h₀ : ∀ i, 1 + g i ≤ g i + 2} {K : ι → ℝ × ℝ × ℝ → ℂ} {hδ : ∀ i, IsRegionPattern (g i) (δ i)}
  {hK : ∀ i, IsRegionChart (h₀ i) (δ i) (K i)} (A : ∀ i, RegionCollar (hδ i) (hK i))
  {c : C(X, M)} {T : TetraSystem M B} {ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)}
  {A₀ A₁ : BordismB.ClosedOrientedManifold 2} {W : BordismB A₀ A₁} {f : C(X, W.carrier)}
  {β : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, W.carrier)}
  {att : {a // cutMate T ℓ a = none} ≃ Σ i, Fin (doublePattern (hδ i) (hK i)).card}
  (hJ : IsAttached c T ℓ (fun i => doublePattern (hδ i) (hK i)) (fun i => (A i).system)
    (fun i => (A i).top) f β att)
  {e : ∀ i, (atomSurface (g i)).surface.carrier → A₀.carrier}
  (he : ∀ i z, β i ((BordismB.cylinder (atomSurface (g i)).surface).inEnd z) = W.inEnd (e i z))
include hJ he

/-- **The free faces of a join with collars of regions**: their triangulations at the lower ends
in the reversed orders, moved to the incoming end. -/
theorem freeFaces_joinSystem
    (hbd : (⋃ i, β i '' {z | cylinderHeight (atomSurface (g i)).surface z = 0}) =
      (𝓡∂ (2 + 1)).boundary W.carrier) :
    freeFaces (boundarySystem hJ hbd) =
      ⋃ i, range fun r : (reversedEnd (A i).triangulation).toTriangulation.Simplex 2 =>
        W.inEnd ∘ e i ∘ r.toSingular := by
  have hmove : ∀ i, (range fun r : (reversedEnd (A i).triangulation).toTriangulation.Simplex 2 =>
      W.inEnd ∘ e i ∘ r.toSingular) =
      range fun s => β i ∘ faceMapping (A i).system ((A i).bottom s) := fun i => by
    rw [range_comp' (fun φ => β i ∘ φ), (A i).range_faceMapping_bottom, ← range_comp]
    exact congrArg range (funext fun r => funext fun q => (he i _).symm)
  simp only [hmove]
  ext φ
  simp only [freeFaces, mem_image, mem_ofPred_eq, mem_iUnion, mem_range]
  constructor
  · rintro ⟨⟨t, l⟩, ha, rfl⟩
    obtain ⟨a', rfl⟩ := (joinIndex T (fun i => (A i).system)).surjective t
    have ha' : joinMate (fun i => (A i).top) att
        (joinIndex T (fun i => (A i).system) a', l) = none := ha
    rw [joinMate, Equiv.symm_apply_apply, Option.map_eq_none_iff] at ha'
    obtain ⟨i, t, rfl, hm, hn⟩ := (joinMateSum_eq_none_iff hJ (a', l)).1 ha'
    rcases ((A i).mate_eq_none_iff (t, l)).1 hm with ⟨x, hx⟩ | ⟨s, hs⟩
    · exact absurd hx (hn x)
    refine ⟨i, s, funext fun q => ?_⟩
    rw [hs]
    simp [faceMapping, boundarySystem, joinSystem, systemOfGluing, joinCell, TetraSystem.map]
  · rintro ⟨i, s, rfl⟩
    refine ⟨(joinIndex T (fun i => (A i).system) (.inr ⟨i, ((A i).bottom s).1⟩),
      ((A i).bottom s).2), ?_, funext fun q => ?_⟩
    · show Option.map _ (joinMateSum (fun i => (A i).top) att _) = none
      rw [Equiv.symm_apply_apply, Option.map_eq_none_iff, joinMateSum_eq_none_iff hJ]
      refine ⟨i, _, rfl, (A i).isBottom.mate_eq_none s, fun x hx => ?_⟩
      have h0 := congrFun (show faceMapping (A i).system ((A i).top x) =
        faceMapping (A i).system ((A i).bottom s) from congrArg _ hx) stdSimplex.barycenter
      obtain ⟨r, hr⟩ := (A i).range_faceMapping_bottom.subset (mem_range_self s)
      rw [(A i).faceMapping_top, ← hr] at h0
      exact (BordismB.cylinder _).inCollar_ne_outCollar _ _ h0.symm
    simp [faceMapping, boundarySystem, joinSystem, systemOfGluing, joinCell, TetraSystem.map]

end Free

/-- **A band begins at the end of the complement.** -/
theorem band_inEnd {ι : Type} {g : ι → ℕ}
    {B₀ B₁ A₀ A₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁}
    {Φ : ∀ i, C(closedRounded (g i), V.carrier)} {W : BordismB A₀ A₁}
    {e : ∀ i, (atomSurface (g i)).surface.carrier → A₀.carrier} {j : C(W.carrier, V.carrier)}
    (hW : IsLensComplement Φ W e j)
    {b : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, closedRounded (g i))}
    (hb : ∀ i, IsBand (g i) (b i))
    {β : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, W.carrier)}
    (hβ : ∀ i z, j (β i z) = Φ i (b i z)) (i : ι) (z : (atomSurface (g i)).surface.carrier) :
    β i ((BordismB.cylinder (atomSurface (g i)).surface).inEnd z) = W.inEnd (e i z) :=
  hW.injective <| by
    rw [← cylinderLevel_zero, hβ, (hb i).bottom]
    exact ((congrArg (collarPoint (g i) z) neg_zero).symm ▸
      (hW.collar i).self_of_nhdsWithin self_mem_Ici z).symm

section Lenses

variable {δ : ∀ g, RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {K₀ : ℕ → ℝ × ℝ × ℝ → ℂ}
  {h₀ : ∀ g, 1 + g ≤ g + 2} {hδ : ∀ g, IsRegionPattern g (δ g)}
  {hK₀ : ∀ g, IsRegionChart (h₀ g) (δ g) (K₀ g)}
  (A : ∀ g, RegionCollar (hδ g) (hK₀ g))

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
theorem exists_lensSystem (hV : IsStateSum D Z Val) {I : Type v} {π : I → ℕ}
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
  have hb : ∀ i : ListLeaf l, IsBand (π i.label) (bandMap (hlev i)) :=
    fun i => isBand_bandMap (hlev i)
  have hA := fun i : ListLeaf l => hK₀ (π i.label)
  obtain ⟨col, f, β, att, hJ, hcol, hjf, hjβ, hseam⟩ :=
    hΦ.exists_isAttached H (continuous_bookMonodromy w) hb (fun i => h₀ (π i.label)) hA hT hℓ hW
      fun i => (A (π i.label)).isTop
  have hbd := hW.boundary_eq_bottoms hb hjβ
  have hR : (boundarySystem hJ hbd).IsRegular :=
    hΦ.isRegular_lensJoin H hc hcF hzero hone hcb hχ hκh hB hT hS hℓ hW hlev hJ
      (fun i => (A (π i.label)).isRegular) hjf hjβ hseam
  have hw := isCentreWeighting_joinSystem hJ (bookExponent w (bindingExponent w (classEdge w)))
    (fun i => v (π i.label))
    (fun i z hz h1 => (hv _ z hz).trans (collarShare_of_height_ne_one h1))
    (fun x hx => hΦ.mappedShare_add_bands_eq_two hh hcol hW.injective hb hjf hjβ hJ hT hℓ
      (P.isGlued_system hh rfl) _ hu hdiag (fun i => v (π i.label)) (fun i => hv _) x hx)
  have hfree := freeFaces_joinSystem (fun i : ListLeaf l => A (π i.label)) hJ
    (band_inEnd hW hb hjβ) hbd
  obtain ⟨G₀, hG, hval⟩ := exists_graph_isGluedValue D Z hR ((isGlued_joinSystem hJ).map _ _)
    (isCentreWeighting_map hw _ _) (hfree.trans (hV.endFaces_listTriangulation
      (fun a => (A (π a)).triangulation) W'.toBordismB (reversedEnd τ₀)).symm) W'.weight
  refine ⟨ℓ, hℓ, lev, hlev, col, f, β, att, hJ, hbd, hcol, hjf, hjβ, hR,
    (systemFactor_map D _ _).trans (systemFactor_joinSystem hJ D (fun _ _ => by simp)
      fun s l₁ s' l₂ e => ?_), G₀, hval, hfree, hG⟩
  exact hΦ.lift_vertex_eq hh hcol hW.injective hb hjf hjβ hJ
    (fun i => surfaceHeight_doublePattern_vertex (hΦ.isPattern i) (hA i)) e

end Lenses

end FurtherProofs.Orbifold

end
