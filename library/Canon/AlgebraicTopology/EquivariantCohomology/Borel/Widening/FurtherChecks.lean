import Canon.AlgebraicTopology.EquivariantCohomology.Borel

universe u

namespace Action

open CategoryTheory Limits MonoidalCategory TopCat

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `G` acts on the orbit `G/H` by left translation of left cosets: `g • xH = (gx)H`.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem orbit_ρ_mk (H : Subgroup G) (g x : G) :
    TopCat.Hom.hom ((orbit G H).ρ g) (QuotientGroup.mk x : G ⧸ H) =
      (QuotientGroup.mk (g * x) : G ⧸ H) :=
  rfl

/-- The points of the orbit `G/H` are left cosets: `xH = yH` exactly when `x⁻¹y ∈ H`.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem orbit_mk_eq_mk_iff (H : Subgroup G) (x y : G) :
    @Eq (orbit G H).V (QuotientGroup.mk x) (QuotientGroup.mk y) ↔ x⁻¹ * y ∈ H :=
  QuotientGroup.eq

/-- The action `G × G/H → G/H` on the orbit is jointly continuous, for every subgroup `H`
(closed or not).
Catalogue: ht-def-finite-g-cw-complex. -/
theorem continuous_orbit_action (H : Subgroup G) :
    Continuous fun p : G × (orbit G H).V => TopCat.Hom.hom ((orbit G H).ρ p.1) p.2 :=
  continuous_smul (M := G) (X := G ⧸ H)

/-- The orbit `G/H` is a `T₁` space exactly when the subgroup `H` is closed.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem isClosed_iff_t1Space_orbit (H : Subgroup G) :
    IsClosed (H : Set G) ↔ T1Space (orbit G H).V := by
  change IsClosed (H : Set G) ↔ T1Space (G ⧸ H)
  have hpre : ∀ x : G, (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk x} =
      (x * ·) '' (H : Set G) := by
    intro x
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro h
      refine ⟨x⁻¹ * y, QuotientGroup.eq.1 h.symm, by group⟩
    · rintro ⟨h, hh, rfl⟩
      exact (QuotientGroup.eq.2 (by simpa using hh)).symm
  constructor
  · intro hH
    refine ⟨fun q => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← (QuotientGroup.isQuotientMap_mk H).isClosed_preimage, hpre x]
    exact (Homeomorph.mulLeft x).isClosedMap _ hH
  · intro _
    have h1 := (isClosed_singleton (x := (QuotientGroup.mk 1 : G ⧸ H))).preimage
      (QuotientGroup.isQuotientMap_mk H).continuous
    rw [hpre 1] at h1
    simpa using h1

/-- The regime `H` closed is carried by a finite `G`-CW complex: each of its orbit pieces
`G/H` is a `T₁` space.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem FiniteCellComplex.t1Space_orbit {X : Action TopCat.{u} G} (C : FiniteCellComplex X)
    (i : Fin C.cells) : T1Space (orbit G (C.isotropy i)).V :=
  (isClosed_iff_t1Space_orbit _).1 (C.isClosed_isotropy i)

end Action
