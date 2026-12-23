/-
Bands between the lenses and their handlebodies in the complement.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.BandMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Complement
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinGlue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensFamily

/-!
# Bands in the complement

A band of genus `g` is the rounded handlebody off the open handlebody, read as the cylinder over
the surface.  The pushed book and the bands lie in the complement of the handlebodies, as maps
into a bordism placed as that complement.

## Main definitions

* `FieldTheoryResults.Orbifold.IsBand`: the cylinder read as a band.

## Main results

* `FieldTheoryResults.Orbifold.isBand_bandMap`: the band in space is one.
* `FieldTheoryResults.Orbifold.IsLensComplement.exists_lift`: maps into the complement lift.
* `FieldTheoryResults.Orbifold.IsLensComplement.boundary_eq_bottoms`: the boundary is the bottoms.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open SkeinStructure.GraphBasis (Model.openSolid)
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **A band**: the cylinder over the surface of genus `g` read as the rounded handlebody off the
open handlebody, from its surface at the height zero to that of the rounded one at height one. -/
structure IsBand (g : ℕ)
    (b : C((BordismB.cylinder (atomSurface g).surface).carrier, closedRounded g)) : Prop where
  /-- The band is injective. -/
  injective : Injective b
  /-- It is everything off the open handlebody. -/
  range_eq : range b = {y | y.1 ∉ Model.openSolid g}
  /-- It reaches the surface at the height one only. -/
  notMem_openRounded_iff : ∀ z,
    (b z).1 ∉ openRounded g ↔ cylinderHeight (atomSurface g).surface z = 1
  /-- At the height one it is the surface. -/
  top : ∀ p : (atomSurface g).surface.carrier,
    (b (cylinderLevel _ (⟨1, right_mem_Icc.2 zero_le_one⟩, p))).1 =
      Knot.coords3 (Canon.RegularFunction.incl p)
  /-- At the height zero it is the surface of the handlebody. -/
  bottom : ∀ p : (atomSurface g).surface.carrier,
    b (cylinderLevel _ (⟨0, left_mem_Icc.2 zero_le_one⟩, p)) = collarPoint g p 0

/-- **The band in space is a band.** -/
theorem isBand_bandMap {g : ℕ} {m : ℝ} {c : ℝ → ℝ} (hc : IsBandLevel g m c) :
    IsBand g (bandMap hc) where
  injective := injective_bandMap hc
  range_eq := range_bandMap hc
  notMem_openRounded_iff := bandMap_notMem_openRounded_iff hc
  top p := by
    have h := bandMap_top hc (z := cylinderLevel (atomSurface g).surface
      (⟨1, right_mem_Icc.2 zero_le_one⟩, p)) (by rw [SurfacePattern.cylinderDiffeomorph_level])
    rwa [SurfacePattern.cylinderDiffeomorph_level] at h
  bottom p := by
    have h := (eventually_bandMap_inCollar hc).self_of_nhdsWithin self_mem_Ici p
    rw [neg_zero] at h
    rw [← h]
    refine congrArg (bandMap hc) ((BordismB.cylinderDiffeomorph _).injective ?_)
    refine (SurfacePattern.cylinderDiffeomorph_level _).trans ?_
    refine Prod.ext (Subtype.ext ?_) rfl
    show (0 : ℝ) = (BordismB.cylinderInCollar _ (Manifold.halfLineMk 0, p)).1
    rw [BordismB.cylinderInCollar_fst, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp [BordismB.collarProfile]

/-- The open handlebody is inside the rounded one. -/
theorem openSolid_subset_openRounded (g : ℕ) : Model.openSolid g ⊆ openRounded g := fun p hp => by
  have h : 0 < Canon.HandlebodyProfile.rounded g (Skein.ofCoords3 p) :=
    (half_pos (Canon.StandardCollar.level_spec g).1).trans hp
  show p.2.2 ^ 2 < planeProfile g (p.1, p.2.1)
  rw [planeProfile, Canon.HandlebodyProfile.profile_congr (q' := Skein.ofCoords3 p)
    (by simp [Skein.ofCoords3]) (by simp [Skein.ofCoords3])]
  simpa [Canon.HandlebodyProfile.rounded, Skein.ofCoords3] using h

section Lift

variable {ι : Type} {g : ι → ℕ} {B₀ B₁ A₀ A₁ : BordismB.ClosedOrientedManifold 2}
  {V : BordismB B₀ B₁} {Φ : ∀ i, C(closedRounded (g i), V.carrier)} {W : BordismB A₀ A₁}
  {e : ∀ i, (atomSurface (g i)).surface.carrier → A₀.carrier} {j : C(W.carrier, V.carrier)}
  (hW : IsLensComplement Φ W e j)
include hW

/-- A map into the complement of the open handlebodies is one into the bordism. -/
theorem IsLensComplement.exists_lift {Z : Type} [TopologicalSpace Z] (k : C(Z, V.carrier))
    (hk : ∀ z, k z ∉ ⋃ i, Φ i '' {y | y.1 ∈ Model.openSolid (g i)}) :
    ∃ k' : C(Z, W.carrier), ∀ z, j (k' z) = k z := by
  have hemb : IsEmbedding j := (j.continuous.isClosedEmbedding hW.injective).isEmbedding
  have hmem : ∀ z, k z ∈ range j := fun z => hW.range_eq ▸ hk z
  refine ⟨⟨fun z => (hmem z).choose, hemb.continuous_iff.2 ?_⟩, fun z => (hmem z).choose_spec⟩
  rw [show j ∘ (fun z => (hmem z).choose) = k from funext fun z => (hmem z).choose_spec]
  exact k.continuous

/-- **The boundary consists of the bottoms of the bands.** -/
theorem IsLensComplement.boundary_eq_bottoms
    {b : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, closedRounded (g i))}
    (hb : ∀ i, IsBand (g i) (b i))
    {β : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, W.carrier)}
    (hβ : ∀ i z, j (β i z) = Φ i (b i z)) :
    (⋃ i, β i '' {z | cylinderHeight (atomSurface (g i)).surface z = 0}) =
      (𝓡∂ (2 + 1)).boundary W.carrier := by
  have := hW.isEmpty
  have key : ∀ i z, β i (cylinderLevel _ (⟨0, left_mem_Icc.2 zero_le_one⟩, z)) =
      W.inCollar (Manifold.halfLineMk 0, e i z) := fun i z => hW.injective <| by
    rw [hβ, (hb i).bottom, (hW.collar i).self_of_nhdsWithin self_mem_Ici z, neg_zero]
  ext x
  rw [W.boundary_eq]
  constructor
  · intro hx
    obtain ⟨i, z, hz, rfl⟩ : ∃ i z, cylinderHeight (atomSurface (g i)).surface z = 0 ∧
        β i z = x := by simpa using hx
    obtain ⟨⟨s, p⟩, rfl⟩ := bijective_cylinderLevel.surjective z
    obtain rfl : s = ⟨0, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext <| by
      simpa [cylinderHeight, SurfacePattern.cylinderDiffeomorph_level] using hz
    exact Or.inl ⟨(Manifold.halfLineMk 0, e i p),
      Manifold.halfLineCoord_mk_of_nonneg le_rfl, (key i p).symm⟩
  · rintro (⟨⟨u, y⟩, hu, rfl⟩ | ⟨⟨u, y⟩, -, rfl⟩)
    swap
    · exact isEmptyElim y
    obtain rfl : u = Manifold.halfLineMk 0 := Manifold.halfLine_ext
      (hu.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
    obtain ⟨i, z, rfl⟩ := hW.end_surjective y
    exact mem_iUnion.2 ⟨i, _, by simp [cylinderHeight, SurfacePattern.cylinderDiffeomorph_level],
      key i z⟩

end Lift

section Meets

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d V.orientation γ}
  {hL : IsRegionLayout w g a} {m κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} (hΦ : IsLensFamily P hL δ K m κ ρ Φ)
  {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h)
  (hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p)))
include hΦ

/-- The pushed book is off the open handlebodies. -/
theorem IsLensFamily.lensMap_notMem_openSolid (z : page n × Icc (0 : ℝ) 1) :
    lensMap H P.bookMap hμ z ∉ ⋃ i, Φ i '' {y | y.1 ∈ Model.openSolid (g i)} := by
  intro hz
  obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 hz
  exact (hΦ.mem_range_lensMap_iff H hμ y).1 ⟨z, e.symm⟩ (openSolid_subset_openRounded _ hy)

/-- A band is off the open handlebodies. -/
theorem IsLensFamily.band_notMem_openSolid {i : ι}
    {b : C((BordismB.cylinder (atomSurface (g i)).surface).carrier, closedRounded (g i))}
    (hb : IsBand (g i) b) (z : (BordismB.cylinder (atomSurface (g i)).surface).carrier) :
    Φ i (b z) ∉ ⋃ k, Φ k '' {y | y.1 ∈ Model.openSolid (g k)} := by
  intro hz
  obtain ⟨k, y, hy, e⟩ := mem_iUnion.1 hz
  obtain rfl := hΦ.eq_of_apply_eq (openSolid_subset_openRounded _ hy) e
  obtain rfl := hΦ.injective k e
  exact (hb.range_eq.subset (mem_range_self z) : _) hy

end Meets

end FieldTheoryResults.Orbifold

end
