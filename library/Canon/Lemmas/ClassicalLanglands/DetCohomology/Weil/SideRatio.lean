import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.CokernelFrame
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Ratio

/-!
# The ratio of a map of twists that is bijective along one fibre of the coordinate

On a pair of charts, a map of line bundles bijective along the zeros of one coordinate gives
inclusions of the three Čech complexes with cokernels on the other chart. In resolutions of the six
complexes and a frame of the cokernels this gives the ratio, which does not depend on the frame or
on the basis of the functions on the divisor.

## Main definitions

* `DetCohomology.Weil.Charts`, `DetCohomology.Weil.Bundle`, `DetCohomology.Weil.Twisted`,
  `DetCohomology.Weil.Map`.
* `DetCohomology.Weil.frameRatio`.

## Main statements

* `DetCohomology.Weil.frameRatio_eq`: independence of the frame and the basis.
-/

open Module

universe u

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P]

section Cokernel

variable {M M' : Type u} [AddCommGroup M] [AddCommGroup M'] [Module P M] [Module P M'] [Module R M]
  [Module R M'] [IsScalarTower R P M] [IsScalarTower R P M'] {A : Subalgebra R P}
  (f : M →ₗ[P] M') (U : Submodule A M) (U' : Submodule A M')

/-- The cokernel on a chart as a quotient over the base and over the ring of the chart. -/
noncomputable def cokernelEquiv :
    ((U'.restrictScalars R) ⧸ image₁ (f.restrictScalars R) (U.restrictScalars R)
      (U'.restrictScalars R)) ≃ₗ[R] CokernelFrame.cokernel f U U' :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _
      ({ toFun := fun x ↦ Submodule.Quotient.mk (⟨x.1, x.2⟩ : U')
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        (U'.restrictScalars R) →ₗ[R] CokernelFrame.cokernel f U U')
      fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).2 hx)
    ⟨by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x⟩ hx
      exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero _).1 hx :),
    by
      rintro ⟨x⟩
      exact ⟨Submodule.Quotient.mk ⟨x.1, x.2⟩, rfl⟩⟩

@[simp]
theorem cokernelEquiv_mk (x : U'.restrictScalars R) :
    cokernelEquiv f U U' (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨x.1, x.2⟩ : U') :=
  rfl

end Cokernel

variable {r : ℕ}

/-- Two charts with inverse coordinates. -/
structure Charts (R P : Type u) [CommRing R] [CommRing P] [Algebra R P] where
  /-- The coordinate. -/
  t : Pˣ
  /-- The chart where it is regular. -/
  zero : Chart R t
  /-- The chart where its inverse is regular. -/
  infty : Chart R t⁻¹

/-- A bundle on two charts, with its determinant on the overlap. -/
structure Bundle (Q : Charts R P) (r : ℕ) where
  /-- The sections on the overlap. -/
  S : Setting P r
  /-- The sections on the first chart. -/
  E₀ : Submodule Q.zero.ring S.E.carrier
  /-- The sections on the second chart. -/
  E₁ : Submodule Q.infty.ring S.E.carrier

/-- A line bundle on two charts with its products with a bundle and the determinant of that. -/
structure Twisted {Q : Charts R P} (E : Bundle Q r) where
  /-- The products on the overlap. -/
  T : Triple E.S
  /-- The sections on the first chart. -/
  Y₀ : Submodule Q.zero.ring T.Y.carrier
  /-- The sections on the second chart. -/
  Y₁ : Submodule Q.infty.ring T.Y.carrier
  /-- The frames on the first chart. -/
  cover₀ : TripleCover T E.E₀ Y₀
  /-- The frames on the second chart. -/
  cover₁ : TripleCover T E.E₁ Y₁

variable {Q : Charts R P} {E : Bundle Q r}

namespace Twisted

variable (L : Twisted E)

/-- The Čech complex of `E ⊗ L`. -/
noncomputable abbrev dX :=
  cech ((L.T.spanX E.E₀ L.Y₀).restrictScalars R) ((L.T.spanX E.E₁ L.Y₁).restrictScalars R)

/-- The Čech complex of `L`. -/
noncomputable abbrev dY := cech (L.Y₀.restrictScalars R) (L.Y₁.restrictScalars R)

/-- The Čech complex of `det E ⊗ L`. -/
noncomputable abbrev dZ :=
  cech ((L.T.spanZ E.E₀ L.Y₀).restrictScalars R) ((L.T.spanZ E.E₁ L.Y₁).restrictScalars R)

end Twisted

/-- A map of line bundles on two charts with the maps of the twists. -/
structure Map (L L' : Twisted E) where
  /-- The maps on the overlap. -/
  σ : TripleHom L.T L'.T
  mapsTo₀ : ∀ y ∈ L.Y₀, σ.Y y ∈ L'.Y₀
  mapsTo₁ : ∀ y ∈ L.Y₁, σ.Y y ∈ L'.Y₁

namespace Map

variable {L L' : Twisted E} (f : Map L L')

/-- The map is bijective along the zeros of the coordinate. -/
def Good₀ : Prop :=
  ∀ y ∈ L'.Y₀, ∃ x ∈ L.Y₀, ∃ z ∈ L'.Y₀, y = f.σ.Y x + (Q.t : P) • z

/-- The map is bijective along the poles of the coordinate. -/
def Good₁ : Prop :=
  ∀ y ∈ L'.Y₁, ∃ x ∈ L.Y₁, ∃ z ∈ L'.Y₁, y = f.σ.Y x + ((Q.t⁻¹ : Pˣ) : P) • z

theorem isGoodMod₀ (h : f.Good₀) :
    IsGoodMod f.σ.X (Q.t : P) (L.T.spanX E.E₀ L.Y₀) (L'.T.spanX E.E₀ L'.Y₀) ∧
      IsGoodMod f.σ.Y (Q.t : P) L.Y₀ L'.Y₀ ∧
        IsGoodMod f.σ.Z (Q.t : P) (L.T.spanZ E.E₀ L.Y₀) (L'.T.spanZ E.E₀ L'.Y₀) :=
  f.σ.isGoodMod L.cover₀ L'.cover₀ Q.zero.coe_mem f.mapsTo₀ h

theorem isGoodMod₁ (h : f.Good₁) :
    IsGoodMod f.σ.X ((Q.t⁻¹ : Pˣ) : P) (L.T.spanX E.E₁ L.Y₁) (L'.T.spanX E.E₁ L'.Y₁) ∧
      IsGoodMod f.σ.Y ((Q.t⁻¹ : Pˣ) : P) L.Y₁ L'.Y₁ ∧
        IsGoodMod f.σ.Z ((Q.t⁻¹ : Pˣ) : P) (L.T.spanZ E.E₁ L.Y₁) (L'.T.spanZ E.E₁ L'.Y₁) :=
  f.σ.isGoodMod L.cover₁ L'.cover₁ Q.infty.coe_mem f.mapsTo₁ h

section Inclusions

/-- The inclusion of the complexes of `E ⊗ L`. -/
noncomputable def inclX₀ (h : f.Good₀) : Inclusion L.dX L'.dX :=
  cechInclusion (f.σ.X.restrictScalars R) (f.σ.mapsTo_X f.mapsTo₀) (f.σ.mapsTo_X f.mapsTo₁)
    ((f.isGoodMod₀ h).1.injective Q.zero rfl L.cover₀.coverX)
    (by rw [(f.isGoodMod₀ h).1.range_sup_eq_top Q.zero rfl L'.cover₀.coverX, top_sup_eq])

/-- The inclusion of the complexes of `L`. -/
noncomputable def inclY₀ (h : f.Good₀) : Inclusion L.dY L'.dY :=
  cechInclusion (f.σ.Y.restrictScalars R) f.mapsTo₀ f.mapsTo₁
    ((f.isGoodMod₀ h).2.1.injective Q.zero rfl L.cover₀.coverY)
    (by rw [(f.isGoodMod₀ h).2.1.range_sup_eq_top Q.zero rfl L'.cover₀.coverY, top_sup_eq])

/-- The inclusion of the complexes of `det E ⊗ L`. -/
noncomputable def inclZ₀ (h : f.Good₀) : Inclusion L.dZ L'.dZ :=
  cechInclusion (f.σ.Z.restrictScalars R) (f.σ.mapsTo_Z f.mapsTo₀) (f.σ.mapsTo_Z f.mapsTo₁)
    ((f.isGoodMod₀ h).2.2.injective Q.zero rfl L.cover₀.coverZ)
    (by rw [(f.isGoodMod₀ h).2.2.range_sup_eq_top Q.zero rfl L'.cover₀.coverZ, top_sup_eq])

/-- The cokernel of `E ⊗ L → E ⊗ L'` lives on the second chart. -/
noncomputable def clsX₀ (h : f.Good₀) : (f.inclX₀ h).Classes
    (CokernelFrame.cokernel f.σ.X (L.T.spanX E.E₁ L.Y₁) (L'.T.spanX E.E₁ L'.Y₁)) :=
  (classesSnd ((f.isGoodMod₀ h).1.range_sup_eq_top Q.zero rfl L'.cover₀.coverX)
    (fun _ ↦ (f.isGoodMod₀ h).1.mem_of_apply_mem Q.zero rfl L.cover₀.coverX)).map
    (cokernelEquiv _ _ _)

/-- The cokernel of `L → L'` lives on the second chart. -/
noncomputable def clsY₀ (h : f.Good₀) :
    (f.inclY₀ h).Classes (CokernelFrame.cokernel f.σ.Y L.Y₁ L'.Y₁) :=
  (classesSnd ((f.isGoodMod₀ h).2.1.range_sup_eq_top Q.zero rfl L'.cover₀.coverY)
    (fun _ ↦ (f.isGoodMod₀ h).2.1.mem_of_apply_mem Q.zero rfl L.cover₀.coverY)).map
    (cokernelEquiv _ _ _)

/-- The cokernel of `det E ⊗ L → det E ⊗ L'` lives on the second chart. -/
noncomputable def clsZ₀ (h : f.Good₀) : (f.inclZ₀ h).Classes
    (CokernelFrame.cokernel f.σ.Z (L.T.spanZ E.E₁ L.Y₁) (L'.T.spanZ E.E₁ L'.Y₁)) :=
  (classesSnd ((f.isGoodMod₀ h).2.2.range_sup_eq_top Q.zero rfl L'.cover₀.coverZ)
    (fun _ ↦ (f.isGoodMod₀ h).2.2.mem_of_apply_mem Q.zero rfl L.cover₀.coverZ)).map
    (cokernelEquiv _ _ _)

/-- The inclusion of the complexes of `E ⊗ L`, for a map bijective along the poles. -/
noncomputable def inclX₁ (h : f.Good₁) : Inclusion L.dX L'.dX :=
  cechInclusion (f.σ.X.restrictScalars R) (f.σ.mapsTo_X f.mapsTo₀) (f.σ.mapsTo_X f.mapsTo₁)
    ((f.isGoodMod₁ h).1.injective Q.infty rfl L.cover₁.coverX)
    (by rw [sup_right_comm, (f.isGoodMod₁ h).1.range_sup_eq_top Q.infty rfl L'.cover₁.coverX,
      top_sup_eq])

/-- The inclusion of the complexes of `L`, for a map bijective along the poles. -/
noncomputable def inclY₁ (h : f.Good₁) : Inclusion L.dY L'.dY :=
  cechInclusion (f.σ.Y.restrictScalars R) f.mapsTo₀ f.mapsTo₁
    ((f.isGoodMod₁ h).2.1.injective Q.infty rfl L.cover₁.coverY)
    (by rw [sup_right_comm, (f.isGoodMod₁ h).2.1.range_sup_eq_top Q.infty rfl L'.cover₁.coverY,
      top_sup_eq])

/-- The inclusion of the complexes of `det E ⊗ L`, for a map bijective along the poles. -/
noncomputable def inclZ₁ (h : f.Good₁) : Inclusion L.dZ L'.dZ :=
  cechInclusion (f.σ.Z.restrictScalars R) (f.σ.mapsTo_Z f.mapsTo₀) (f.σ.mapsTo_Z f.mapsTo₁)
    ((f.isGoodMod₁ h).2.2.injective Q.infty rfl L.cover₁.coverZ)
    (by rw [sup_right_comm, (f.isGoodMod₁ h).2.2.range_sup_eq_top Q.infty rfl L'.cover₁.coverZ,
      top_sup_eq])

/-- The cokernel of `E ⊗ L → E ⊗ L'` lives on the first chart. -/
noncomputable def clsX₁ (h : f.Good₁) : (f.inclX₁ h).Classes
    (CokernelFrame.cokernel f.σ.X (L.T.spanX E.E₀ L.Y₀) (L'.T.spanX E.E₀ L'.Y₀)) :=
  (classesFst ((f.isGoodMod₁ h).1.range_sup_eq_top Q.infty rfl L'.cover₁.coverX)
    (fun _ ↦ (f.isGoodMod₁ h).1.mem_of_apply_mem Q.infty rfl L.cover₁.coverX)).map
    (cokernelEquiv _ _ _)

/-- The cokernel of `L → L'` lives on the first chart. -/
noncomputable def clsY₁ (h : f.Good₁) :
    (f.inclY₁ h).Classes (CokernelFrame.cokernel f.σ.Y L.Y₀ L'.Y₀) :=
  (classesFst ((f.isGoodMod₁ h).2.1.range_sup_eq_top Q.infty rfl L'.cover₁.coverY)
    (fun _ ↦ (f.isGoodMod₁ h).2.1.mem_of_apply_mem Q.infty rfl L.cover₁.coverY)).map
    (cokernelEquiv _ _ _)

/-- The cokernel of `det E ⊗ L → det E ⊗ L'` lives on the first chart. -/
noncomputable def clsZ₁ (h : f.Good₁) : (f.inclZ₁ h).Classes
    (CokernelFrame.cokernel f.σ.Z (L.T.spanZ E.E₀ L.Y₀) (L'.T.spanZ E.E₀ L'.Y₀)) :=
  (classesFst ((f.isGoodMod₁ h).2.2.range_sup_eq_top Q.infty rfl L'.cover₁.coverZ)
    (fun _ ↦ (f.isGoodMod₁ h).2.2.mem_of_apply_mem Q.infty rfl L.cover₁.coverZ)).map
    (cokernelEquiv _ _ _)

end Inclusions

end Map

section Frame

variable {S : Setting P r} {T T' : Triple S} {σ : TripleHom T T'} {A : Subalgebra R P}
  {SE : Submodule A S.E.carrier} {SY : Submodule A T.Y.carrier} {SY' : Submodule A T'.Y.carrier}

/-- The frames over the functions on the divisor given by a frame of the cokernels. -/
noncomputable def CokernelFrame.frames (F : CokernelFrame σ SE SY SY')
    (K' : TripleCover T' SE SY') :
    Frames R (A ⧸ σ.ideal SY SY') (CokernelFrame.cokernel σ.X (T.spanX SE SY) (T'.spanX SE SY'))
      (CokernelFrame.cokernel σ.Y SY SY')
      (CokernelFrame.cokernel σ.Z (T.spanZ SE SY) (T'.spanZ SE SY')) r where
  E := LinearEquiv.ofBijective (F.mapX.restrictScalars R) (F.bijective_X K')
  L := LinearEquiv.ofBijective (F.mapY.restrictScalars R) F.bijective_Y
  K := LinearEquiv.ofBijective (F.mapZ.restrictScalars R) (F.bijective_Z K')

theorem CokernelFrame.compatible (F F' : CokernelFrame σ SE SY SY')
    (K' : TripleCover T' SE SY') : (F.frames K').Compatible (F'.frames K') := by
  obtain ⟨G, g, h, hG, hg, hh, hrel⟩ := F.exists_change K' F'
  exact ⟨G, g, h, hG, hg, hh, hrel⟩

variable {X₀ X₁ X₀' X₁' Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ Z₀' Z₁' : Type u}
  [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup X₀'] [AddCommGroup X₁']
  [AddCommGroup Y₀] [AddCommGroup Y₁] [AddCommGroup Y₀'] [AddCommGroup Y₁']
  [AddCommGroup Z₀] [AddCommGroup Z₁] [AddCommGroup Z₀'] [AddCommGroup Z₁']
  [Module R X₀] [Module R X₁] [Module R X₀'] [Module R X₁']
  [Module R Y₀] [Module R Y₁] [Module R Y₀'] [Module R Y₁']
  [Module R Z₀] [Module R Z₁] [Module R Z₀'] [Module R Z₁']
  {dX : X₀ →ₗ[R] X₁} {dX' : X₀' →ₗ[R] X₁'} {dY : Y₀ →ₗ[R] Y₁} {dY' : Y₀' →ₗ[R] Y₁'}
  {dZ : Z₀ →ₗ[R] Z₁} {dZ' : Z₀' →ₗ[R] Z₁'}
  {IX : Inclusion dX dX'} {IY : Inclusion dY dY'} {IZ : Inclusion dZ dZ'}
  (PX : IX.Classes (CokernelFrame.cokernel σ.X (T.spanX SE SY) (T'.spanX SE SY')))
  (PY : IY.Classes (CokernelFrame.cokernel σ.Y SY SY'))
  (PZ : IZ.Classes (CokernelFrame.cokernel σ.Z (T.spanZ SE SY) (T'.spanZ SE SY')))

/-- The ratio in a frame of the cokernels and a basis of the functions on the divisor. -/
noncomputable def frameRatio (K' : TripleCover T' SE SY') (A' : Resolutions dX dX' dY dY' dZ dZ')
    {d : ℕ} (F : CokernelFrame σ SE SY SY') (b : Basis (Fin d) R (A ⧸ σ.ideal SY SY')) : R :=
  ratio PX PY PZ A' b (F.frames K')

/-- The ratio depends neither on the frame nor on the basis. -/
theorem frameRatio_eq (K' : TripleCover T' SE SY') (A' : Resolutions dX dX' dY dY' dZ dZ')
    {d d' : ℕ} (F F' : CokernelFrame σ SE SY SY') (b : Basis (Fin d) R (A ⧸ σ.ideal SY SY'))
    (b' : Basis (Fin d') R (A ⧸ σ.ideal SY SY')) :
    frameRatio PX PY PZ K' A' F b = frameRatio PX PY PZ K' A' F' b' := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  obtain rfl : d = d' := by
    simpa using Fintype.card_congr (b.indexEquiv b')
  exact (ratio_eq_of_compatible PX PY PZ A' b _ b' _ (F.compatible F' K')).symm

end Frame

end DetCohomology.Weil
