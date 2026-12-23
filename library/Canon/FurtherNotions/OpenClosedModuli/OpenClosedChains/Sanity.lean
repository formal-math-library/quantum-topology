/-
Tests for the category of chains on the moduli spaces of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.ConstantSurfaces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.FlatChains
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GradedSigns
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Invariants
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Morphisms
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.NoLabels
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenMiddle
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenSurfaces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SingleInterval
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.DiscChains
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.SimplyConnected
import Canon.Models.FurtherNotions.CircleMorphisms
import Canon.StatementNotions.OpenModuli.ModuliChains

/-!
# Tests for the category of chains on the moduli spaces of open–closed surfaces

* The objects are the boundary types.
* The identity is the thinnest strips and annuli, and longer ones differ from it.
* Annuli are glued to annuli, to a disc and to discs with several holes, such as a pair of pants.
* Composition glues surfaces, and strips and annuli that rename boundaries compose as the renamings
  do.
* The square of two families over intervals is cut into two triangles.
* A rescaling of surfaces changes the order in which sections are multiplied.
* With even powers of the determinant lines surfaces with the same chain are isomorphic.
* Open surfaces are composed as in the category of chains on their moduli spaces.
* The identity of a circle does not factor through open boundaries.
* The square of a closed disc is zero if and only if the power of the determinant lines is odd.
* Without D-branes no surface has outgoing circles but no incoming ones.
* Both ends of a single open boundary lie on the same D-brane.
-/

noncomputable section

namespace FurtherNotions.OpenClosedModuli.OpenClosedChainsSanity

universe u

open CategoryTheory ChainFactorization OpenClosedChains _root_.StatementNotions.OpenModuli

/-- The objects are the boundary types. -/
theorem bijective_boundary (K : Type u) (d : ℤ) (L : Type u) :
    Function.Bijective (boundary (K := K) (d := d) (L := L)) :=
  ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg mk h, fun α => ⟨⟨α⟩, rfl⟩⟩

variable {L K : Type u} [Field K] [CharZero K] {d e e' : ℤ} {X Y Z : OpenClosedChains K d L}

/-- The identity is the chain of any thinnest strips and annuli. -/
theorem surface_eq_id {x : TwistedSimplex (det K d X.boundary X.boundary) 0 0}
    (h : IsThin (.refl X.boundary) x) : surface x = 𝟙 X :=
  surfaceChain_eq_thin h

/-- Strips and annuli of any positive length `log l` are not the identity. -/
theorem exists_surface_ne_id [Nonempty (EndPoint X.boundary)] {l : ℝ} (hl : 1 < l) :
    ∃ x : TwistedSimplex (det K d X.boundary X.boundary) 0 0, IsFlat l x.1 ∧ surface x ≠ 𝟙 X :=
  let ⟨x, _, h, _, hx⟩ := exists_boundary_eq_sub_thin K d X.boundary hl.le
  ⟨x, h, hx ‹_› hl.ne'⟩

/-- Composition glues surfaces. -/
theorem surface_comp_surface {x : TwistedSimplex (det K d X.boundary Y.boundary) 0 e}
    {y : TwistedSimplex (det K d Y.boundary Z.boundary) 0 e'}
    {z : TwistedSimplex (det K d X.boundary Z.boundary) 0 (e' + e)} (h : IsComposite y x z) :
    surface x ≫ surface y = surface z :=
  comp_surfaceChain h

/-- Annuli are glued to an annulus, and the positions of their holes are composed. -/
theorem annulusHom_comp_annulusHom (D E : RoundHoles 1) :
    annulusHom K d L D ≫ annulusHom K d L E = annulusHom K d L (D.comp E) :=
  comp_annulus_annulus K d L D E

/-- An annulus is the identity if and only if its hole is the unit disc with the collar that is not
turned. -/
theorem annulusHom_eq_id_iff {E : RoundHoles 1} :
    annulusHom K d L E = 𝟙 _ ↔ E.point 0 = 0 ∧ E.factor 0 = 1 :=
  annulus_eq_thin_iff K d L

/-- A disc that is glued to an annulus remains a disc. -/
theorem annulusHom_comp_capHom (E : RoundHoles 1) :
    annulusHom K d L E ≫ capHom K d L = capHom K d L :=
  comp_cap_annulus K d L E

/-- An annulus that is glued to a disc with several holes moves the holes. -/
theorem exists_holesHom_comp_annulusHom {m : ℕ} [NeZero m] (D : RoundHoles m) (E : RoundHoles 1)
    (o : PairOrientation (outgoingEnds (D.family L 0))) :
    ∃ o', holesHom K d L D o ≫ annulusHom K d L E = holesHom K d L (D.comp E) o' :=
  exists_comp_annulus_holes K d L D E o

/-- Composition of two families over intervals.  Their square is cut into two triangles, and the
line of the later surfaces changes places with the interval of the earlier ones. -/
theorem surface_comp_surface_of_interval
    {x : TwistedSimplex (det K d X.boundary Y.boundary) 1 e}
    {y : TwistedSimplex (det K d Y.boundary Z.boundary) 1 e'}
    {z z' : TwistedSimplex (det K d X.boundary Z.boundary) 2 (e' + e)}
    (h : IsComposite (y.comap (Fin.predAbove 1)) (x.comap (Fin.predAbove 0)) z)
    (h' : IsComposite (y.comap (Fin.predAbove 0)) (x.comap (Fin.predAbove 1)) z') :
    surface x ≫ surface y = ((e'.negOnePow : ℤ) : K) • (surfaceChain z - surfaceChain z') :=
  comp_surfaceChain_one_one h h'

variable (K d L) in
/-- The order in which sections are multiplied is a convention: the rescaling of surfaces with
sections of degree `e` by `(-1)^(e * (e - 1) / 2)` changes the composition by the sign of an
exchange of the two sections. -/
theorem exists_rescaling : ∃ T : ∀ X Y : OpenClosedChains K d L, SurfaceChains
      (det K d X.boundary Y.boundary) ≃ₗ[K] SurfaceChains (det K d X.boundary Y.boundary),
    (∀ {X Y} {n : ℕ} {e : ℤ} (x : TwistedSimplex (det K d X.boundary Y.boundary) n e),
      T X Y (surface x) = (((e * (e - 1) / 2).negOnePow : ℤ) : K) • surfaceChain x) ∧
    ∀ {X Y Z} {m n : ℕ} {e e' : ℤ} (x : TwistedSimplex (det K d X.boundary Y.boundary) m e)
      (y : TwistedSimplex (det K d Y.boundary Z.boundary) n e'),
      CategoryStruct.comp (X := X) (Y := Y) (Z := Z) (T X Y (surface x)) (T Y Z (surface y)) =
        (((e' * e).negOnePow : ℤ) : K) • T X Z (surface x ≫ surface y) :=
  ⟨fun _ _ => .ofInvolutive (GradedSigns.turn d) (GradedSigns.turn_turn d),
    GradedSigns.turn_surfaceChain_eq, fun x y => GradedSigns.comp_turn_eq y x⟩

/-- Strips and annuli that rename boundaries compose as the renamings do. -/
theorem surface_comp_surface_of_isThin {f : BoundaryIso X.boundary Y.boundary}
    {g : BoundaryIso Y.boundary Z.boundary}
    {x : TwistedSimplex (det K d X.boundary Y.boundary) 0 0}
    {y : TwistedSimplex (det K d Y.boundary Z.boundary) 0 0}
    {z : TwistedSimplex (det K d X.boundary Z.boundary) 0 0} (hx : IsThin f x) (hy : IsThin g y)
    (hz : IsThin (f.trans g) z) : surface x ≫ surface y = surface z := by
  rw [surface, surface, surface, surfaceChain_eq_thin hx, surfaceChain_eq_thin hy,
    surfaceChain_eq_thin hz]
  exact thin_comp_thin f g

/-- Strips and annuli are the same morphism only if they rename boundaries in the same way. -/
theorem surface_eq_surface_iff_of_isThin {f g : BoundaryIso X.boundary Y.boundary}
    {x y : TwistedSimplex (det K d X.boundary Y.boundary) 0 0} (hx : IsThin f x)
    (hy : IsThin g y) : surface x = surface y ↔ f = g := by
  rw [surface, surface, surfaceChain_eq_thin hx, surfaceChain_eq_thin hy]
  exact thin_injective.eq_iff

/-- Surfaces that are the same morphism are isomorphic. -/
theorem exists_isIso_of_surface_eq (hd : Even d)
    {x : TwistedSimplex (det K d X.boundary Y.boundary) 0 e}
    {y : TwistedSimplex (det K d X.boundary Y.boundary) 0 e'} (hx : x.2 ≠ 0)
    (h : surface x = surface y) : ∃ φ, OpenClosedFamily.IsIso x.1 y.1 φ :=
  exists_isIso_of_surfaceChain_eq hd hx h

/-- Open surfaces are composed as in the category of chains on their moduli spaces. -/
theorem comp_of_open {X Y Z : ModuliChains K d L} (f : X ⟶ Y) (g : Y ⟶ Z) :
    CategoryStruct.comp (obj := OpenClosedChains K d L) (X := ⟨X.boundary.1⟩)
      (Y := ⟨Y.boundary.1⟩) (Z := ⟨Z.boundary.1⟩) f g = f ≫ g :=
  LinearMap.congr_fun₂ (comp_open K d X.boundary Y.boundary Z.boundary) g f

/-- The identity of an object with a circle does not factor through one without circles. -/
theorem comp_ne_id (hd : Even d) (hX : X.boundary.numClosed ≠ 0) (hY : Y.boundary.numClosed = 0)
    (f : X ⟶ Y) (g : Y ⟶ X) : f ≫ g ≠ 𝟙 X :=
  comp_ne_thin_refl (β := ⟨Y.boundary, hY⟩) hd ⟨0, Nat.pos_of_ne_zero hX⟩ g f

/-- The square of a closed disc is zero if and only if the power of the determinant lines is odd. -/
theorem surface_comp_self_eq_zero_iff (hX : X.boundary = (OpenBoundary.empty L).1)
    {x : TwistedSimplex (det K d X.boundary X.boundary) 0 e} (hx : SimplyConnectedSpace x.1.carrier)
    (hs : x.2 ≠ 0) : surface x ≫ surface x = (0 : SurfaceChains (det K d _ _)) ↔ Odd d := by
  obtain ⟨_⟩ := X
  subst hX
  have h := SurfaceChains.comp_surfaceChain_self_eq_zero_iff (α := .empty L) rfl hs
  rwa [← comp_open] at h

/-- Without D-branes there are no surfaces with outgoing circles and no incoming ones. -/
theorem subsingleton_hom [IsEmpty L] (hX : X.boundary.numClosed = 0)
    (hY : Y.boundary.numClosed ≠ 0) : Subsingleton (X ⟶ Y) :=
  subsingleton_surfaceChains hX hY

variable (K d) in
/-- A surface has a single open boundary only if both ends of it lie on the same D-brane. -/
theorem nontrivial_hom_empty_iff (p q : L) :
    Nontrivial ((⟨.interval p q⟩ : OpenClosedChains K d L) ⟶ ⟨(OpenBoundary.empty L).1⟩) ↔ p = q :=
  nontrivial_surfaceChains_interval_iff K d p q

end FurtherNotions.OpenClosedModuli.OpenClosedChainsSanity

end
