/-
The joined system on the complement of the leaves as a glued system.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.BookNumber
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegularOriented
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensBand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.RegionCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeEnds
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedMove

/-!
# The system at the leaves

A regular glued system whose free faces are the triangles of triangulated ends is a glued value:
its coloured dual graph is one ribbon graph with the figure of the system.  A joined system whose
bands are the collars of regions has as free faces the triangulations at the lower ends of the
collars, read backwards.  On a bordism out of a list these are the triangulations at the leaves,
so the joined system gives the system and the graph at the leaves.

## Main definitions

* `FieldTheoryResults.Orbifold.boundarySystem`: a joined system with the boundary as its free part.

## Main results

* `FieldTheoryResults.Orbifold.exists_graph_isGluedValue`: regular glued systems are glued values.
* `FieldTheoryResults.Orbifold.freeFaces_joinSystem`: the free faces of a join with collars of regions.
* `FieldTheoryResults.Orbifold.IsLensComplement.band_inEnd`: a band begins at the end of the complement.
* `FieldTheoryResults.Orbifold.exists_leafSystem`: the system at the leaves.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory
open BordismB DGGPR DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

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
theorem IsLensComplement.band_inEnd {ι : Type} {g : ι → ℕ}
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

section Leaves

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {V : StateValues D Z}

omit [IsAlgClosed k] in
/-- **The system at the leaves.**  A join with collars of regions on a bordism from a list to the
empty surface, once regular and weighted, is a glued value with one graph of its figure, and its
free faces are the triangulations at the leaves in the reversed orders. -/
theorem exists_leafSystem (hV : IsStateSum D Z V)
    {σ : ∀ g, OrderedTriangulation (atomSurface g).surface} {I : Type v} {π : I → ℕ}
    {l : FreeMagma (Option I)}
    {δ : ∀ i : ListLeaf l, RegionIndex (π i.label) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
    {h₀ : ∀ i : ListLeaf l, 1 + π i.label ≤ π i.label + 2}
    {K : ListLeaf l → ℝ × ℝ × ℝ → ℂ}
    {hδ : ∀ i : ListLeaf l, IsRegionPattern (π i.label) (δ i)}
    {hK : ∀ i : ListLeaf l, IsRegionChart (h₀ i) (δ i) (K i)}
    (A : ∀ i : ListLeaf l, RegionCollar (hδ i) (hK i))
    (hσ : ∀ i : ListLeaf l, (A i).triangulation = σ (π i.label))
    {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {B : Set M} {c : C(X, M)}
    {T : TetraSystem M B} {ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)}
    (W' : ExtendedBordismB (listSurface (fun a => atomSurface (π a)) l)
      BordismB.ExtendedSurface.empty)
    {f : C(X, W'.toBordismB.carrier)}
    {β : ∀ i : ListLeaf l, C((BordismB.cylinder (atomSurface (π i.label)).surface).carrier,
      W'.toBordismB.carrier)}
    {att : {a // cutMate T ℓ a = none} ≃
      Σ i : ListLeaf l, Fin (doublePattern (hδ i) (hK i)).card}
    (hJ : IsAttached c T ℓ (fun i => doublePattern (hδ i) (hK i)) (fun i => (A i).system)
      (fun i => (A i).top) f β att)
    (he : ∀ (i : ListLeaf l) (z : (atomSurface (π i.label)).surface.carrier),
      β i ((BordismB.cylinder (atomSurface (π i.label)).surface).inEnd z) =
        W'.toBordismB.inEnd (ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i z))
    (hbd : (⋃ i, β i '' {z | cylinderHeight (atomSurface (π i.label)).surface z = 0}) =
      (𝓡∂ (2 + 1)).boundary W'.toBordismB.carrier)
    (hR : (boundarySystem hJ hbd).IsRegular)
    {w : Fin (joinSystem hJ).card → Fin 4 → Fin 4 → ℕ} (hw : IsCentreWeighting (joinSystem hJ) w)
    (τ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface) :
    ∃ G₀ : CobordismGraph
        (S := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
          (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
        (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ) W'.toBordismB,
      IsGluedValue
          (S := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
            (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
          (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ)
          (V := W'.toBordismB) D Z W'.weight (boundarySystem hJ hbd)
          (systemFactor D (boundarySystem hJ hbd) •
            Z.map (⟨W'.toBordismB, G₀, W'.weight⟩ :
              DecoratedCobordism
                (halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
                  (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
                (halfDualSurface D BordismB.ExtendedSurface.empty τ))) ∧
      freeFaces (boundarySystem hJ hbd) = (⋃ i : ListLeaf l, range
        fun s : (reversedEnd (σ (π i.label))).toTriangulation.Simplex 2 =>
          W'.toBordismB.inEnd ∘ ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i ∘
            s.toSingular) ∧
      G₀.figure = (datumData D (boundarySystem hJ hbd) w).innerFigure := by
  have hfree := (freeFaces_joinSystem A hJ he hbd).trans
    (iUnion_congr fun i =>
      show _ = range fun s : (reversedEnd (σ (π i.label))).toTriangulation.Simplex 2 =>
        W'.toBordismB.inEnd ∘ ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i ∘
          s.toSingular by
        rw [hσ i])
  have hends := hfree.trans (hV.endFaces_listTriangulation (fun a => σ (π a)) W'.toBordismB
    (reversedEnd τ)).symm
  obtain ⟨G₀, hG, hval⟩ := exists_graph_isGluedValue D Z hR
    ((isGlued_joinSystem hJ).map _ _) (hw.map _ _) hends W'.weight
  exact ⟨G₀, hval, hfree, hG⟩

end Leaves

end FieldTheoryResults.Orbifold

end
