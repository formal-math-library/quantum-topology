import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Chart
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartCover
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.TwistSpace
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme

/-!
# A family of charts of a smooth connected curve

A separated, quasi-compact, connected curve, smooth over an algebraically closed field, has a
finite family of pieces with coordinates that has twist functions of every bound and such that
`X^I` is covered by open spectra whose points have charts.

## Main result

* `AlgebraicGeometry.BeilinsonDrinfeld.exists_curveChartFamily`
-/

noncomputable section

universe u

open CategoryTheory BeilinsonDrinfeldGrassmannian
open scoped TensorProduct

namespace AlgebraicGeometry.BeilinsonDrinfeld

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- Functions on two affine opens pulled back to an affine scheme along a common map differ by a
unit when their restrictions to the intersection do. -/
theorem exists_unit_pullback {B : Type u} [CommRing B] [Algebra k B] {U V : X.left.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (a : Γ(X.left, U) →ₐ[k] B)
    (a' : Γ(X.left, V) →ₐ[k] B)
    (h : algHomEquivSpec a ≫ affineInclusion hU = algHomEquivSpec a' ≫ affineInclusion hV)
    (u : Γ(X.left, U ⊓ V)ˣ) : ∃ v : Bˣ, ∀ (s : Γ(X.left, U)) (s' : Γ(X.left, V)),
      X.left.presheaf.map (homOfLE inf_le_left).op s =
          (u : Γ(X.left, U ⊓ V)) * X.left.presheaf.map (homOfLE inf_le_right).op s' →
        a s = v * a' s' := by
  let f : Spec (CommRingCat.of B) ⟶ X.left := Spec.map (CommRingCat.ofHom a.toRingHom) ≫ hU.fromSpec
  have hf : f = Spec.map (CommRingCat.ofHom a'.toRingHom) ≫ hV.fromSpec :=
    congrArg (·.left) h
  have hle : ⊤ ≤ f ⁻¹ᵁ (U ⊓ V) := fun p _ => by
    refine ⟨?_, ?_⟩
    · show f p ∈ (U : Set X.left)
      rw [← hU.range_fromSpec]
      exact ⟨_, rfl⟩
    · show f p ∈ (V : Set X.left)
      rw [hf, ← hV.range_fromSpec]
      exact ⟨_, rfl⟩
  have key : ∀ {W : X.left.Opens} (hW : IsAffineOpen W) (b : Γ(X.left, W) →+* B)
      (f' : Spec (CommRingCat.of B) ⟶ X.left)
      (_ : f' = Spec.map (CommRingCat.ofHom b) ≫ hW.fromSpec) (hle' : U ⊓ V ≤ W)
      (e : ⊤ ≤ f' ⁻¹ᵁ (U ⊓ V)),
      (X.left.presheaf.map (homOfLE hle').op ≫ f'.appLE (U ⊓ V) ⊤ e ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom = b := by
    intro W hW b f' hfb hle' e
    rw [Scheme.Hom.map_appLE_assoc]
    subst hfb
    have h1 : hW.fromSpec.appLE W ⊤ (by rw [hW.fromSpec_preimage_self]) =
        (Scheme.ΓSpecIso Γ(X.left, W)).inv := by
      rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      exact (congrArg (_ ≫ ·) ((congrArg _ (Subsingleton.elim _ (𝟙 _))).trans
        (CategoryTheory.Functor.map_id _ _))).trans (Category.comp_id _)
    have h2 : (Spec.map (CommRingCat.ofHom b)).appLE ⊤ ⊤ le_top ≫
          (Scheme.ΓSpecIso (CommRingCat.of B)).hom =
        (Scheme.ΓSpecIso Γ(X.left, W)).hom ≫ CommRingCat.ofHom b := by
      refine (congrArg (· ≫ _) ?_).trans (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom b))
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
      exact Category.comp_id _
    rw [← Scheme.Hom.appLE_comp_appLE_assoc (Spec.map (CommRingCat.ofHom b)) hW.fromSpec W ⊤ ⊤
      (by rw [hW.fromSpec_preimage_self]) le_top, h1, h2, Iso.inv_hom_id_assoc]
    rfl
  let g := (f.appLE (U ⊓ V) ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom
  refine ⟨Units.map g.toMonoidHom u, fun s s' hs => ?_⟩
  have hl : a s = g (X.left.presheaf.map (homOfLE inf_le_left).op s) :=
    (RingHom.congr_fun (key hU a.toRingHom f rfl inf_le_left hle) s).symm
  have hr : a' s' = g (X.left.presheaf.map (homOfLE inf_le_right).op s') :=
    (RingHom.congr_fun (key hV a'.toRingHom f hf inf_le_right hle) s').symm
  rw [hl, hs, map_mul, hr]
  rfl

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [QuasiCompact X.hom] [ConnectedSpace X.left] (I : Type u) [Finite I]

/-- **A curve has a family of charts with twist functions, covering the powers of the curve.** -/
theorem exists_curveChartFamily :
    ∃ 𝒲 : ChartFamily X, (∀ L, ∃ (M : ℕ) (s : ∀ h, Fin M → 𝒲.A h), 𝒲.IsTwist L s) ∧
      ∀ z : (power X I).left, ∃ (R₀ : CommAlgCat.{u} k)
        (x₀ : (Spec (.of R₀)).asOver (Spec (.of k)) ⟶ power X I),
        IsOpenImmersion x₀.left ∧ z ∈ Set.range x₀.left ∧ Nonempty (Chart 𝒲 x₀) := by
  let _ := Fintype.ofFinite I
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsIntegral X.left := ClassicalLanglands.CurveBridge.isIntegral_of_connected X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : SmoothOfRelativeDimension 1 (toBase k X.left) := ‹SmoothOfRelativeDimension 1 X.hom›
  have : IsSeparated (toBase k X.left) := ‹IsSeparated X.hom›
  have : LocallyOfFiniteType (toBase k X.left) :=
    (inferInstance : LocallyOfFiniteType X.hom)
  obtain ⟨q, W, y, hW, -, hy, hsep, htwist⟩ := exists_twistSpace (k := k) (X := X.left) I
  let 𝒲 : ChartFamily X :=
    ⟨q, fun h => .of k Γ(X.left, W h), fun h => affineInclusion (hW h), y⟩
  refine ⟨𝒲, fun L => ?_, fun z => ?_⟩
  · obtain ⟨M, s, hspan, hu⟩ := htwist L
    refine ⟨M, s, hspan, fun B _ _ h h' a a' heq => ?_⟩
    obtain ⟨u, hu⟩ := hu h h'
    obtain ⟨v, hv⟩ := exists_unit_pullback X (hW h) (hW h') a a' heq u
    exact ⟨v, v.isUnit, fun c => hv _ _ (hu c)⟩
  · obtain ⟨N, R, x, -, hx, hcover, hchart⟩ := exists_chartCover I W hW y hy hsep
    obtain ⟨a, hz⟩ := Set.mem_iUnion.1 (hcover.ge (Set.mem_univ z))
    obtain ⟨h, g, σ, hpoint, hgraph⟩ := hchart a
    exact ⟨R a, x a, hx a, hz, ⟨{
      h := h
      S := Localization.Away g
      a := (IsScalarTower.toAlgHom k ((R a : Type u) ⊗[k] Γ(X.left, W h))
        (Localization.Away g)).comp Algebra.TensorProduct.includeRight
      σ := σ
      isPointChart := hpoint
      isGraphChart := hgraph }⟩⟩

end AlgebraicGeometry.BeilinsonDrinfeld
