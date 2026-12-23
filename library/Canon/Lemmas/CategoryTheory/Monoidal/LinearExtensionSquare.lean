import Canon.Lemmas.CategoryTheory.EqToHomIdentification
import Canon.Lemmas.CategoryTheory.Monoidal.LinearExtensionEvaluation

/-!
# Linear lifts from a square of monoidal functors

In the application the square consists of postcomposition with a symmetric monoidal functor and
restriction along an exterior product, and all comparisons but one are identifications of equal
objects.  The exception is the image of a chosen morphism `D`, the homotopy between translating
after and before the exterior product.  This is all that the linearity of an extended evaluation
needs.

## Main results

* `CategoryTheory.exists_decomposed_comparison`: the comparison of the two translations.
* `CategoryTheory.exists_linear_lifts_of_square`: the lifts.
-/

universe v v' u u'

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Decompositions determine a comparison compatible with them. -/
theorem exists_decomposed_comparison {W K : Type*} [Category W] [MonoidalCategory W] [Category K]
    [MonoidalCategory K] (P : W ⥤ K) [P.Monoidal] (S : K ⥤ K) [S.Monoidal] {y x X : W}
    {xk j₀ j₁ : K} (ψ : y ≅ x ⊗ X) (c : P.obj x ≅ xk) (π : P.obj X ≅ j₀ ⊗ j₁)
    (ζ : S.obj j₀ ≅ xk ⊗ j₀) (j : S.obj j₁ ≅ j₁) :
    ∃ ω : P.obj y ⟶ S.obj (P.obj X),
      ω ≫ S.map π.hom ≫ δ S j₀ j₁ ≫ (ζ.hom ⊗ₘ j.hom) ≫ (α_ xk j₀ j₁).hom =
        P.map ψ.hom ≫ δ P x X ≫ (c.hom ⊗ₘ π.hom) :=
  ⟨(P.mapIso ψ ≪≫ (Functor.Monoidal.μIso P x X).symm ≪≫ (c ⊗ᵢ π) ≪≫ (α_ xk j₀ j₁).symm ≪≫
      (ζ.symm ⊗ᵢ j.symm) ≪≫ Functor.Monoidal.μIso S j₀ j₁ ≪≫ S.mapIso π.symm).hom, by simp⟩

/-- A morphism is recovered from a conjugate by identifications. -/
theorem eq_sandwich_of_eq {K : Type*} [Category K] {x y p q : K} (hx : x = p) (hy : y = q)
    {ω : x ⟶ y} {D : p ⟶ q} (h : D = eqToHom hx.symm ≫ ω ≫ eqToHom hy) :
    ∃ e e', ω = eqToHom e ≫ D ≫ eqToHom e' :=
  ⟨hx, hy.symm, by subst hx hy; simp [h]⟩

/-- The composite of a sandwich with identifications is one. -/
theorem exists_sandwich_map {K L : Type*} [Category K] [Category L] (F : K ⥤ L) {x y p q : K}
    {ω : x ⟶ y} {D : p ⟶ q} {r s : L} {d : r ⟶ s}
    (hω : ∃ e e', ω = eqToHom e ≫ D ≫ eqToHom e')
    (hd : ∃ e e', F.map D = eqToHom e ≫ d ≫ eqToHom e') :
    ∃ e e', F.map ω = eqToHom e ≫ d ≫ eqToHom e' := by
  obtain ⟨e₁, e₁', rfl⟩ := hω
  obtain ⟨e₂, e₂', h⟩ := hd
  refine ⟨(congrArg F.obj e₁).trans e₂, e₂'.trans (congrArg F.obj e₁'), ?_⟩
  simp [h, eqToHom_map]

variable {B₁ B₂ A₁ A₂ : Type u} [Category.{v} B₁] [Category.{v} B₂] [Category.{v} A₁]
  [Category.{v} A₂] [MonoidalCategory B₁] [MonoidalCategory B₂] [MonoidalCategory A₁]
  [MonoidalCategory A₂] {U : Type u'} [Category.{v'} U] [MonoidalCategory U]

/-- **Linear lifts of an evaluation along a square.** -/
theorem exists_linear_lifts_of_square [SymmetricCategory A₁] [SymmetricCategory A₂]
    (Mb : B₁ ⥤ A₁) [Mb.Monoidal] (Mk : B₂ ⥤ A₂) [Mk.Monoidal] (PB : B₁ ⥤ B₂) [PB.Monoidal]
    (PA : A₁ ⥤ A₂) [PA.Braided] (SB : B₂ ⥤ B₂) [SB.Monoidal] (SA : A₂ ⥤ A₂) [SA.Braided]
    (T : A₁ ⥤ A₁) [T.Monoidal] (Q : U ⥤ A₂) [Q.Monoidal]
    (γ : Mb ⋙ PA ≅ PB ⋙ Mk) [NatTrans.IsMonoidal γ.hom]
    (hγ : ∀ z, ∃ e, γ.hom.app z = eqToHom e)
    (σ : Mk ⋙ SA ≅ SB ⋙ Mk) [NatTrans.IsMonoidal σ.hom]
    (hσ : ∀ z, ∃ e, σ.hom.app z = eqToHom e)
    (κ : Q ⋙ SA ≅ Q) [NatTrans.IsMonoidal κ.hom] (hκ : ∀ z, ∃ e, κ.hom.app z = eqToHom e)
    (w : T ⋙ PA ⟶ PA ⋙ SA) [NatTrans.IsMonoidal w]
    {X Y x : B₁} {xk J₀ J₁ : B₂} (ψ₀ : Y ≅ x ⊗ X) (cB : PB.obj x ≅ xk)
    (hcB : ∃ e, cB.hom = eqToHom e) (π : PB.obj X ≅ J₀ ⊗ J₁) (ζ₀ : SB.obj J₀ ≅ xk ⊗ J₀)
    (j₁ : SB.obj J₁ ≅ J₁) (hj₁ : ∃ e, j₁.hom = eqToHom e)
    (ω : PB.obj Y ⟶ SB.obj (PB.obj X))
    (hω : ω ≫ SB.map π.hom ≫ δ SB J₀ J₁ ≫ (ζ₀.hom ⊗ₘ j₁.hom) ≫ (α_ xk J₀ J₁).hom =
      PB.map ψ₀.hom ≫ δ PB x X ≫ (cB.hom ⊗ₘ π.hom))
    {p q : A₂} (d : p ⟶ q) (hωd : ∃ e e', Mk.map ω = eqToHom e ≫ d ≫ eqToHom e')
    (hwX : ∃ e e', w.app (Mb.obj X) = eqToHom e ≫ d ≫ eqToHom e')
    (hwx : ∃ e, w.app (Mb.obj x) = eqToHom e)
    (ct : T.obj (Mb.obj x) ≅ Mb.obj x) (hct : ∃ e, ct.hom = eqToHom e)
    (τ : T.obj (Mb.obj X) ⟶ Mb.obj Y) (hτ : ∃ e, τ = eqToHom e)
    {r y z : U} (f : r ⊗ y ⟶ z) (qx : Mk.obj xk ≅ Q.obj r) (hqx : ∃ e, qx.hom = eqToHom e)
    (qz : Q.obj z ≅ Mk.obj J₁) (hqz : ∃ e, qz.hom = eqToHom e)
    {H : A₁} (φH : PA.obj H ≅ Mk.obj J₀ ⊗ Q.obj y)
    (surjL : Function.Surjective fun n : Mb.obj x ⊗ H ⟶ Mb.obj X => PA.map n)
    (surjl : Function.Surjective fun n : T.obj H ⟶ Mb.obj x ⊗ H => PA.map n)
    (inj : Function.Injective fun n : Mb.obj x ⊗ T.obj H ⟶ Mb.obj x ⊗ Mb.obj X => PA.map n) :
    ∃ (c : PA.obj (Mb.obj x) ≅ Mk.obj xk)
      (φM : PA.obj (Mb.obj X) ≅ Mk.obj J₀ ⊗ Mk.obj J₁) (ev : Mk.obj xk ⊗ Q.obj y ⟶ Mk.obj J₁)
      (L : Mb.obj x ⊗ H ⟶ Mb.obj X) (l : T.obj H ⟶ Mb.obj x ⊗ H),
      (∃ e, c.hom = eqToHom e) ∧
      ev = (qx.hom ⊗ₘ 𝟙 _) ≫ μ Q r y ≫ Q.map f ≫ qz.hom ∧
      μ PA (Mb.obj x) H ≫ PA.map L ≫ φM.hom = (c.hom ⊗ₘ φH.hom) ≫ (α_ _ _ _).inv ≫
        (β_ (Mk.obj xk) (Mk.obj J₀)).hom ▷ Q.obj y ≫ (α_ _ _ _).hom ≫ Mk.obj J₀ ◁ ev ∧
      Mb.obj x ◁ l ≫ (α_ (Mb.obj x) (Mb.obj x) H).inv ≫
          (β_ (Mb.obj x) (Mb.obj x)).hom ▷ H ≫ (α_ (Mb.obj x) (Mb.obj x) H).hom ≫
            Mb.obj x ◁ L =
        ct.inv ▷ T.obj H ≫ μ T (Mb.obj x) H ≫ T.map L ≫ τ ≫ Mb.map ψ₀.hom ≫ δ Mb x X := by
  let c : PA.obj (Mb.obj x) ≅ Mk.obj xk := γ.app x ≪≫ Mk.mapIso cB
  let φM : PA.obj (Mb.obj X) ≅ Mk.obj J₀ ⊗ Mk.obj J₁ :=
    γ.app X ≪≫ Mk.mapIso π ≪≫ (Functor.Monoidal.μIso Mk J₀ J₁).symm
  let ζ : SA.obj (Mk.obj J₀) ≅ Mk.obj xk ⊗ Mk.obj J₀ :=
    σ.app J₀ ≪≫ Mk.mapIso ζ₀ ≪≫ (Functor.Monoidal.μIso Mk xk J₀).symm
  let m₁ : SA.obj (Mk.obj J₁) ≅ Mk.obj J₁ := σ.app J₁ ≪≫ Mk.mapIso j₁
  let ev := (qx.hom ⊗ₘ 𝟙 (Q.obj y)) ≫ μ Q r y ≫ Q.map f ≫ qz.hom
  let cs : SA.obj (Mk.obj xk) ≅ Mk.obj xk := SA.mapIso qx ≪≫ κ.app r ≪≫ qx.symm
  let g : SA.obj (Q.obj y) ≅ Q.obj y := κ.app y
  have hc : ∃ e, c.hom = eqToHom e := exists_eqToHom_comp (hγ x) (exists_eqToHom_map Mk hcB)
  have hcs : ∃ e, cs.hom = eqToHom e :=
    exists_eqToHom_comp (exists_eqToHom_map SA hqx)
      (exists_eqToHom_comp (hκ r) (exists_eqToHom_inv hqx))
  have hev : μ SA (Mk.obj xk) (Q.obj y) ≫ SA.map ev ≫ m₁.hom = (cs.hom ⊗ₘ g.hom) ≫ ev := by
    have em : m₁.hom = SA.map qz.inv ≫ κ.hom.app z ≫ qz.hom :=
      eq_of_exists_eqToHom (exists_eqToHom_comp (hσ J₁) (exists_eqToHom_map Mk hj₁))
        (exists_eqToHom_comp (exists_eqToHom_map SA (exists_eqToHom_inv hqz))
          (exists_eqToHom_comp (hκ z) hqz))
    have e := evaluation_fixed Q SA κ.hom f qx (Iso.refl (Q.obj y)) qz
    simp only [Iso.refl_hom, Iso.refl_inv, Functor.map_id, Category.id_comp,
      Category.comp_id] at e
    rw [em]
    exact e
  have hw : w.app (Mb.obj x) ≫ SA.map c.hom ≫ cs.hom = PA.map ct.hom ≫ c.hom :=
    eq_of_exists_eqToHom (exists_eqToHom_comp hwx
      (exists_eqToHom_comp (exists_eqToHom_map SA hc) hcs))
      (exists_eqToHom_comp (exists_eqToHom_map PA hct) hc)
  have hwM : w.app (Mb.obj X) ≫ SA.map (γ.hom.app X) ≫ σ.hom.app (PB.obj X) =
      PA.map τ ≫ γ.hom.app Y ≫ Mk.map ω :=
    comp_eq_comp_of_eqToHom_sandwich d hwX (exists_eqToHom_map SA (hγ X)) (hσ _)
      (exists_eqToHom_map PA hτ) (hγ Y) hωd
  have hψ := linear_compat_of_square Mb Mk PB PA SB SA γ.hom σ.hom τ ψ₀.hom cB.hom π.hom ζ₀.hom
    j₁.hom ω hω (w.app (Mb.obj X)) hwM
  obtain ⟨L, l, hL, hl⟩ := exists_linear_lifts PA T SA w ct c cs hw φH φM ev ζ g m₁ hev
    (τ ≫ Mb.map ψ₀.hom ≫ δ Mb x X) hψ surjL surjl inj
  exact ⟨c, φM, ev, L, l, hc, rfl, hL, hl⟩

end CategoryTheory
