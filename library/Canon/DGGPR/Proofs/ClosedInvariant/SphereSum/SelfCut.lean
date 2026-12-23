/-
Cuts along non-separating spheres.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfColumn
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfPeriod
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfRead
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfValue
import Canon.DGGPR.Proofs.Spanning.Neck.RowColour

/-!
# The relation of cuts along a non-separating sphere

A connected cobordism cut along a non-separating sphere that a row with a projective colour
crosses has `D` times the sum, over dual families of the row, of the values of its cuts with the
two coupons.  The cuts are read in models over space: the piece beside its two balls, the glued
manifold beside one more flat circle, round the row in coordinates of the column.

## Main results

* `DGGPR.SphereSum.eq_sum_of_selfFigureCuts`
-/

open scoped Manifold ContDiff Topology Real
open CategoryTheory MonoidalCategory Limits TensorCat Set Function Filter
open Canon Canon.RibbonCategory Lyubashenko
open BordismB RibbonGraphB DGGPR.Spanning

noncomputable section

universe v

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}
  (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
  (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
  (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
  {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0) (hΛi : IsTwoSidedIntegral m ε Λ)
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dp dm D : k}
  (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
  (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
  (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
    i P ≫ (λ_ F).inv ≫ (Λ ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
    t ⟨P, hp.projective⟩ L = dp * dm)
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  (hZ : IsInvariantExtension θ hF Λ t D dm Z)

include hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ in
/-- **Cuts along a non-separating sphere.**  When the models show a connected cobordism cut along
a sphere crossed by the row into the cuts with the figures of all pairs of coupons, its value is
`D` times the sum over dual families of the values of the cuts. -/
theorem eq_sum_of_selfFigureCuts (row : List (C × Bool)) (h : ∃ a ∈ row, Projective a.1)
    (hrow : row ≠ []) {n : ℕ} (x : Module.Basis (Fin n) k (𝟙_ C ⟶ rowObj row))
    (y : Fin n → (rowObj row ⟶ 𝟙_ C))
    (hxy : ∀ a b, t ⟨rowObj row, isProjective_rowObj row h⟩ (y a ≫ x b) = if a = b then 1 else 0)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (X' : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) →
      DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hX' : ∀ a, (X' a).IsAdmissible)
    (hwt : ∀ a, (X' a).weight = X.weight) (hXc : ConnectedSpace X.toBordismB.carrier)
    (M N : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier]
    (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hf : X.toBordismB.orientation.Preserves M.orientation f)
    (g : ∀ a, (X' a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
    (hg : ∀ a, (X' a).toBordismB.orientation.Preserves N.orientation (g a))
    (TX : InManifold C X.toBordismB.orientation)
    (T : ∀ a, InManifold C (X' a).toBordismB.orientation)
    (φ₁ φ₂ : E3 → N.carrier) (e : N.carrier → M.carrier)
    (hTX : X.HasClosedGraph TX) (hT : ∀ a, (X' a).HasClosedGraph (T a))
    (hcut : ∀ a, IsSelfFigureCut M N φ₁ φ₂ e (TX.mapDiffeomorph f hf)
      ((T a).mapDiffeomorph (g a) (hg a)) (capFigure row hrow a.1) (cupFigure row hrow a.2)) :
    Z X = ∑ j, D * Z (X' (y j, x j)) := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨fc, kc, hp⟩ := exists_isColumnProfile (List.length_pos_iff.2 hrow)
  -- the base cut
  have h₀ := hcut (0, 0)
  obtain ⟨R, hR⟩ := ((T (0, 0)).mapDiffeomorph (g (0, 0)) (hg (0, 0))).exists_graph_eq
  obtain ⟨RR⟩ := R.diagram.exists_realisation
  obtain ⟨L, τ, ψ, σ, hτ, hgl, hcore, -, hk₁, hk₂⟩ := h₀.exists_periodRead RR hR
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_columnPush h₀.cut hp
  obtain ⟨L', U, hap, hn, τ', ψ', σ', Q, RQ, G₀, Mo, hU, ⟨hτJ, hgJ, hsp, hsn⟩, hwin,
      ⟨hQ, hd₀, hcar₀, hpic₀⟩, hMoL, hLf, hsub, hMo⟩ :=
    exists_pushedPeriod (A := Fin n) h₀ (fun j => hcut (y j, x j)) hp hΦp hΦ hgl hτ hk₁ hk₂ hcore
  obtain ⟨B, G, hdG, hpic, hiso₀, hiso, hstraight, hcol, ⟨-, hcurve, hframe⟩, hgerm⟩ :=
    h₀.exists_columnReading hp hU hgJ hwin G₀ hd₀ hpic₀
  have hd₀' : Disjoint (L'.join U hap).toFramedLink.image G₀.1.image :=
    HandleCalculus.image_toFramedLink (L'.join U hap) ▸ hd₀
  exact eq_sum_of_column hC h1 hθ hu hF hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ
    (X' := fun j => X' (y j, x j)) hX (fun _ => hX' _) (fun _ => hwt _) hXc hTX (fun _ => hT _)
    h x y hxy hp (fun j => hcut (y j, x j)) hΦp hΦ hτ hgl hn hτJ hgJ hsp hsn hU.1 hwin hQ hd₀'
    hcar₀ Mo B hMoL hLf hsub hMo hdG hpic hiso₀ (fun ρ => hiso ρ hd₀') hstraight hcol hcurve
    hframe fun z hz => hgerm z hz

end DGGPR.SphereSum

end
