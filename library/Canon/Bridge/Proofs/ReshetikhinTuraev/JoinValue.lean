/-
The join of two surfaces multiplies the pairings of fillings by D.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Components
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Sphere
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Weighted
import Canon.Bridge.Proofs.ReshetikhinTuraev.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Existence
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides

/-!
# Joining two surfaces multiplies the pairings by `D`

Let `τ` be `c ^ weight` times the multiplicative Reshetikhin–Turaev value on closed classes of
weighted bordisms.  Two surfaces with points have a join `J` to a surface with fewer components,
with `τ (x ≫ J ≫ dag (y ≫ J)) = D * τ (x ≫ dag y)`: the closed manifold on the left is surgery on
a pair of points of that on the right, and the weights agree.

## Main results

* `Canon.BoundaryJoin.value_pairing`, `Canon.BoundaryJoin.exists_join`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

universe v u

namespace Canon.BoundaryJoin

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsModularCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Finite (SimpleClass C)] {d c : ℂ} {τ : (𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface) → ℂ}
  (hd : d ^ 2 = sphericalDim ℂ C)
  (hτ : ∀ (W : Bordism ExtendedSurface.empty.surface ExtendedSurface.empty.surface) (n : ℤ)
      (M : ClosedOrientedManifold 3) (κ : M.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W.carrier),
    IsOrientationPreserving M.orientation W.orientation κ → ∀ x,
      IsMultiplicativeReshetikhinTuraevValue ℂ C d M x →
        τ ((⟨W, n⟩ : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty).homMk) =
          c ^ n * x)

include hd hτ in
/-- **The join multiplies the pairings by `D`.** -/
theorem value_pairing {S S' : ExtendedSurface} {F : ClosedOrientedManifold 2}
    {iL : Plane → S.surface.carrier} {iR : Plane → S'.surface.carrier}
    {ψ₁ : puncturedAt (𝓡 2) (iL 0) → F.carrier} {ψ₂ : puncturedAt (𝓡 2) (iR 0) → F.carrier}
    (h : IsOrientedConnectedSumBy S.surface.orientation S'.surface.orientation F.orientation
      iL iR ψ₁ ψ₂) (x y : 𝟙_ ExtendedSurface ⟶ S ⊗ S') :
    τ ((x ≫ joinHom h) ≫ ExtendedSurface.dag (y ≫ joinHom h)) =
      d * τ (x ≫ ExtendedSurface.dag y) := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier := inferInstanceAs (IsEmpty Empty)
  obtain ⟨a, b, hab, hab'⟩ := bordism_pairing h x y
  obtain ⟨M, κ, hκ⟩ := (doubleBordism a b).exists_closedOrientedManifold_diffeomorph
  obtain ⟨N, ν, hν⟩ := (joinBordism h a b).exists_closedOrientedManifold_diffeomorph
  obtain ⟨D, rfl, hN⟩ := exists_isGlued h a b M N κ hκ ν hν
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨v, hv⟩ := IsMultiplicativeReshetikhinTuraevValue.exists_of_connected hd (fun Y _ =>
    let ⟨y, hy⟩ := Modular.exists_isReshetikhinTuraevValue Y.carrier Y.orientation hd
    ⟨Y, y, .refl _, hy⟩) (D.part ())
  have key : ∀ (f : 𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface)
      (W : Bordism ExtendedSurface.empty.surface ExtendedSurface.empty.surface),
      f.bordism = Bord.homMk W →
        f = (⟨W, f.weight⟩ : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty).homMk :=
    fun f W e => ExtendedSurface.hom_ext e rfl
  rw [key _ _ hab, key _ _ hab', hτ _ _ (D.part ()) κ hκ v hv,
    hτ _ _ N ν hν _ (Modular.isMultiplicativeReshetikhinTuraevValue_of_isGlued D hN hv),
    weight_pairing h x y]
  ring

include hd hτ in
/-- Two surfaces with points have a join to a surface with fewer components. -/
theorem exists_join (S S' : ExtendedSurface) [Nonempty S.surface.carrier]
    [Nonempty S'.surface.carrier] :
    ∃ (F : ExtendedSurface) (J : S ⊗ S' ⟶ F), Nonempty F.surface.carrier ∧
      Nat.card (ConnectedComponents F.surface.carrier) <
        Nat.card (ConnectedComponents (S ⊗ S').surface.carrier) ∧
      ∀ x y : 𝟙_ ExtendedSurface ⟶ S ⊗ S',
        τ (x ≫ J ≫ ExtendedSurface.dag (y ≫ J)) = d * τ (x ≫ ExtendedSurface.dag y) := by
  obtain ⟨i, hi, -⟩ := exists_isOrientedDisc (m := 1) S.surface.orientation
    (x := Classical.arbitrary S.surface.carrier) BoundarylessManifold.isInteriorPoint
  obtain ⟨j, hj, -⟩ := exists_isOrientedDisc (m := 1) (-S'.surface.orientation)
    (x := Classical.arbitrary S'.surface.carrier) BoundarylessManifold.isInteriorPoint
  obtain ⟨T, t, ch, hm, o, ψ₁, ψ₂, h⟩ := exists_isOrientedConnectedSumBy (m := 1) hi hj
  have := h.t2Space
  have := h.compactSpace
  let F : ClosedOrientedManifold 2 := { carrier := T, orientation := o }
  have hF : IsOrientedConnectedSumBy S.surface.orientation S'.surface.orientation F.orientation
      i j ψ₁ ψ₂ := h
  exact ⟨sumSurface hF, joinHom hF, ⟨basePoint hF⟩, natCard_connectedComponents_lt hF,
    fun x y => by rw [← Category.assoc, value_pairing hd hτ hF x y]⟩

end Canon.BoundaryJoin

end
