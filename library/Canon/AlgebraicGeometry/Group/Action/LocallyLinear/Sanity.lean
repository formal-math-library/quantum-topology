import Canon.AlgebraicGeometry.Group.Action.LocallyLinear
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace AlgebraicGeometry.LocallyLinearSanity

variable {S : Scheme.{u}}

/-- The trivial action of a monoid object `G` on `Z`: the action map is the projection
`pr₂ : G ×_S Z → Z`. -/
abbrev trivialAction (G Z : Over S) [MonObj G] : ModObj G Z where
  smul := snd G Z
  one_smul := by simp [leftUnitor_hom]
  mul_smul := by simp

/-- `𝔾ₘ = Spec R[T;T⁻¹]` over `Spec R`, a group object through Mathlib's Hopf algebra structure on
Laurent polynomials. -/
abbrev gm (R : Type u) [CommRing R] : Over (Spec (.of R)) :=
  (Spec (.of (LaurentPolynomial R))).asOver (Spec (.of R))

/-- Any action on the empty scheme is locally linear. -/
theorem isLocallyLinearAction_of_isEmpty (G Z : Over S) [MonObj G] [ModObj G Z]
    [IsEmpty Z.left] : IsLocallyLinearAction G Z :=
  fun z => isEmptyElim z

/-- The trivial action of a monoid object on an arbitrary (possibly non-affine) scheme is
locally linear. -/
theorem isLocallyLinearAction_trivialAction (G Z : Over S) [MonObj G] :
    letI := trivialAction G Z; IsLocallyLinearAction G Z := by
  let := trivialAction G Z
  intro z
  obtain ⟨U, hU, hz, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : Z.left.Opens) from trivial)
  exact ⟨U, hU, hz, fun _ h => h⟩

/-- Every action on an affine scheme is locally linear: the whole scheme is a stable affine
open. -/
theorem isLocallyLinearAction_of_isAffine (G Z : Over S) [MonObj G] [ModObj G Z]
    [IsAffine Z.left] : IsLocallyLinearAction G Z :=
  fun _ => ⟨⊤, isAffineOpen_top _, trivial, fun _ _ => trivial⟩

/-- The translation action of `𝔾ₘ` on itself over `Spec R` is locally linear. -/
theorem isLocallyLinearAction_gm_regular (R : Type u) [CommRing R] :
    letI := ModObj.regular (gm R); IsLocallyLinearAction (gm R) (gm R) := by
  let := ModObj.regular (gm R)
  have : IsAffine (gm R).left := inferInstanceAs (IsAffine (Spec (.of (LaurentPolynomial R))))
  exact isLocallyLinearAction_of_isAffine _ _

/-- Over a one-point base, a nonempty group scheme whose translation action on itself is locally
linear is affine: a nonempty translation-stable open is everything. -/
theorem isAffine_of_isLocallyLinearAction_regular [Subsingleton S] (G : Over S) [GrpObj G]
    [Nonempty G.left] :
    letI := ModObj.regular G; IsLocallyLinearAction G G → IsAffine G.left := by
  let := ModObj.regular G
  intro h
  obtain ⟨z₀⟩ := ‹Nonempty G.left›
  obtain ⟨U, hU, hz₀, hst⟩ := h z₀
  have key : lift (fst G G * (snd G G)⁻¹) (snd G G) ≫ μ[G] = fst G G := by
    rw [← Hom.mul_def, inv_mul_cancel_right]
  have hU_top : U = ⊤ := by
    refine top_unique fun g _ => ?_
    obtain ⟨p, hp₁, hp₂⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := G.hom) (g := G.hom) g z₀
        (Subsingleton.elim _ _)
    have h₂ : (snd G G).left ((lift (fst G G * (snd G G)⁻¹) (snd G G)).left p) = z₀ := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
      exact hp₂
    have hmem := hst (x := (lift (fst G G * (snd G G)⁻¹) (snd G G)).left p)
      ((Scheme.Hom.mem_preimage _).mpr (h₂ ▸ hz₀))
    rw [Scheme.Hom.mem_preimage] at hmem
    have h₁ : μ[G].left ((lift (fst G G * (snd G G)⁻¹) (snd G G)).left p) = g := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, key]
      exact hp₁
    exact h₁ ▸ hmem
  have htop : IsAffineOpen (⊤ : G.left.Opens) := hU_top ▸ hU
  have : IsAffine (⊤ : G.left.Opens) := htop
  exact IsAffine.of_isIso G.left.topIso.inv

end AlgebraicGeometry.LocallyLinearSanity

end
