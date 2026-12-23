/-
Motions of space that carry the germ of the first slice of a window at its rim onto the last one.
-/
import Canon.FoamCategories.Ball.Proofs.Spliced.RimFlow

/-!
# Carrying the rim

Along a window the surface near the rim follows a flow of space over one of the plane that keeps
the disc (`RimFlow`).  Its motion from the first to the last time carries the first slice onto the last near
the rim and each end on the rim along the surface, whatever the window contains inside.

## Main definitions

* `Canon.Link.RimCarry`: a motion of space that carries one link onto another near a rim.

## Main results

* `Canon.LinkCobordism.IsWindow.exists_rimCarry`: **its motion carries the germ at the rim.**
-/

noncomputable section

open Set Filter Function FoamCat
open FloerLinks.MorseFlat (discFun)
open scoped ContDiff

namespace Canon

namespace Link

/-- A diffeomorphism of space over one of the plane that keeps the disc and the order of heights
over each point and carries the link `L` near the rim of the disc onto the link `L'`. -/
structure RimCarry (L L' : Link) (c : ℝ × ℝ) (r : ℝ) where
  /-- The motion of space. -/
  space : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)
  /-- The motion of the plane under it. -/
  plane : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  contDiff_space : ContDiff ℝ ∞ space
  injective_fderiv_space : ∀ x, Injective (fderiv ℝ space x)
  contDiff_plane : ContDiff ℝ ∞ plane
  injective_fderiv_plane : ∀ P, Injective (fderiv ℝ plane P)
  exists_isotopy : ∃ ψ : FoamCat.PlaneIsotopy, ∀ P, ψ.toFun 1 P = plane P
  planeProj_space : ∀ x, planeProj (space x) = plane (planeProj x)
  mem_roundDisc : ∀ P, plane P ∈ roundDisc c r ↔ P ∈ roundDisc c r
  mem_openRoundDisc : ∀ P, plane P ∈ openRoundDisc c r ↔ P ∈ openRoundDisc c r
  space_lt : ∀ x y, planeProj x = planeProj y → x 2 < y 2 → space x 2 < space y 2
  /-- How far from the rim the carried link is the second. -/
  width : ℝ
  width_pos : 0 < width
  agreesOn : (L.embedded contDiff_space space.injective injective_fderiv_space).AgreesOn L'
    {P | |discFun c r P| < width}

end Link

namespace LinkCobordism

variable {L₀ L₁ U V : Link} {G : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}

/-- **The motion of a window near its rim**: it carries the germ of the first slice at the rim
onto that of the last, and every end on the rim along the surface. -/
theorem IsWindow.exists_rimCarry (hwin : G.IsWindow c r a b) (hU : G.IsSliceAt a U)
    (hV : G.IsSliceAt b V) :
    ∃ K : U.RimCarry V c r, ∀ ξ : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn ξ (Icc a b) →
      (∀ τ ∈ Icc a b,
        (ξ τ, τ) ∈ G.carrier ∧ (ξ τ 0 - c.1) ^ 2 + (ξ τ 1 - c.2) ^ 2 = r ^ 2) →
      K.space (ξ a) = ξ b := by
  obtain ⟨F⟩ := hwin.exists_rimFlow
  obtain ⟨ε, hε, hag⟩ := F.exists_agreesOn hwin
  exact ⟨{
    space := F.carry
    plane := F.planeCarry
    contDiff_space := F.contDiff_carry.1
    injective_fderiv_space := F.injective_fderiv_carry
    contDiff_plane := F.contDiff_planeCarry.1
    injective_fderiv_plane := F.injective_fderiv_planeCarry
    exists_isotopy := F.exists_isotopy
    planeProj_space := F.planeProj_carry
    mem_roundDisc := F.planeCarry_mem_iff
    mem_openRoundDisc := fun P => F.plane_mem_open_iff (b - a) (P, a)
    space_lt := fun x y => F.carry_lt hwin.lt
    width := ε
    width_pos := hε
    agreesOn := hag U V hU hV }, fun ξ hξ hmem => F.carry_rim hwin hV hξ hmem⟩

end LinkCobordism

end Canon

end
