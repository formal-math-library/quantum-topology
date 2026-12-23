import Canon.AlgebraicTopology.Chromatic.LubinTate.AutomorphismAction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.Groupoid.Discrete

noncomputable section

open CategoryTheory IsLocalRing

namespace FormalGroup.AutomorphismActionSanity

section Groupoid

/-- Degenerate case: the empty groupoid has empty `π₀`. -/
theorem pi0_empty : IsEmpty (Groupoid.Pi0 (Discrete PEmpty)) :=
  ⟨fun q ↦ _root_.Quotient.inductionOn q fun X ↦ X.as.elim⟩

/-- Test (Rezk §4.3: `π₀` is the set of isomorphism classes): in a discrete groupoid distinct
objects have distinct classes, so `π₀` of the discrete groupoid on `α` is `α`. -/
theorem pi0_discrete_injective (α : Type) :
    Function.Injective (Groupoid.Pi0.mk : Discrete α → Groupoid.Pi0 (Discrete α)) := by
  intro a b h
  have e : Nonempty (a ≅ b) := _root_.Quotient.exact h
  obtain ⟨e⟩ := e
  exact Discrete.ext (Discrete.eq_of_hom e.hom)

/-- Test (Rezk §4.3): objects joined by a morphism have the same class, so the fundamental
groupoid of a path-connected space has a single class in `π₀`. -/
theorem pi0_fundamentalGroupoid_subsingleton (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] : Subsingleton (Groupoid.Pi0 (FundamentalGroupoid X)) :=
  ⟨fun a b ↦ _root_.Quotient.inductionOn₂ a b fun x y ↦ _root_.Quotient.sound
    ⟨(Groupoid.isoEquivHom x y).symm
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x.as y.as))⟩⟩

/-- The class of a loop `p` at `x` as an element of `π₁(π₁(X), x)`. -/
def loopClass {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    Groupoid.Pi1 (FundamentalGroupoid.mk x) :=
  Path.Homotopic.Quotient.mk p

/-- Test (the library's convention for `π₁`): in the fundamental groupoid of a space,
`[p] * [q] = [p · q]`, the class of the concatenated loop `p.trans q` (first `p`, then `q`). -/
theorem pi1_loopClass_mul {X : Type} [TopologicalSpace X] {x : X} (p q : Path x x) :
    loopClass p * loopClass q = loopClass (p.trans q) :=
  rfl

/-- Agreement (with Mathlib's `FundamentalGroup`, whose product is `p * q = q ≫ p`): the
identity map `FundamentalGroup X x → π₁` reverses products. -/
theorem pi1_fundamentalGroup_mul {X : Type} [TopologicalSpace X] {x : X}
    (p q : FundamentalGroup X x) :
    (show Groupoid.Pi1 (FundamentalGroupoid.mk x) from p * q) =
      (show Groupoid.Pi1 (FundamentalGroupoid.mk x) from q) *
        (show Groupoid.Pi1 (FundamentalGroupoid.mk x) from p) :=
  rfl

end Groupoid

section Translate

variable {k : Type} [Field k] {Γ : FGL k} {B : Type} [CommRing B] [IsLocalRing B]
  [IsAdicComplete (maximalIdeal B) B]

/-- Base change of power series commutes with substitution. -/
theorem map_subst' {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) (f a : PowerSeries R)
    (ha : a.constantCoeff = 0) :
    PowerSeries.map h (f.subst a) = (PowerSeries.map h f).subst (PowerSeries.map h a) :=
  PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' ha) f

/-- Characterisation (Rezk p. 6, `γ̃` is well defined on `π₀ Def_Γ(B)_i`): translates by `γ` of
`⋆`-isomorphic deformations are `⋆`-isomorphic; in particular they lie in the same fibre. -/
theorem isAutTranslate_starIso {γ : Aut Γ} {X X' Y Y' : Def Γ B} (s : X ⟶ X')
    (h : X.IsAutTranslate γ Y) (h' : X'.IsAutTranslate γ Y') : Nonempty (Y ⟶ Y') := by
  obtain ⟨hi, g, hg⟩ := h
  obtain ⟨hi', g', hg'⟩ := h'
  refine ⟨Def.StarIso.mk (Groupoid.inv g ≫ Def.StarIso.iso s ≫ g')
    (hi.trans ((Def.StarIso.i_eq s).trans hi'.symm)) ?_⟩
  change PowerSeries.map (residue B) (PowerSeries.subst (FormalGroup.Iso.inv g)
    ((FormalGroup.Iso.hom g').subst (FormalGroup.Iso.hom (Def.StarIso.iso s)))) = PowerSeries.X
  rw [map_subst' _ _ _ (FormalGroup.Iso.constantCoeff_inv g),
    map_subst' _ _ _ (FormalGroup.Iso.constantCoeff_hom (Def.StarIso.iso s)), hg',
    Def.StarIso.map_residue s, PowerSeries.X_subst, ← Def.StarIso.i_eq s, ← hg,
    ← map_subst' _ _ _ (FormalGroup.Iso.constantCoeff_inv g), FormalGroup.Iso.hom_subst_inv,
    PowerSeries.map_X]

/-- Characterisation (Rezk p. 6, the action law): translating by `δ` and then by `γ` is
translating by `γ * δ` (Mathlib's `γ * δ = δ ≪≫ γ`), so `γ̃` is a left action. -/
theorem isAutTranslate_mul {γ δ : Aut Γ} {X Y Z : Def Γ B} (h₁ : X.IsAutTranslate δ Y)
    (h₂ : Y.IsAutTranslate γ Z) : X.IsAutTranslate (γ * δ) Z := by
  obtain ⟨hi₁, g₁, hg₁⟩ := h₁
  obtain ⟨hi₂, g₂, hg₂⟩ := h₂
  refine ⟨hi₂.trans hi₁, g₁ ≫ g₂, ?_⟩
  change PowerSeries.map (residue B) ((FormalGroup.Iso.hom g₂).subst (FormalGroup.Iso.hom g₁)) =
    PowerSeries.map X.i ((FormalGroup.Iso.hom γ.hom).subst (FormalGroup.Iso.hom δ.hom))
  rw [map_subst' _ _ _ (FormalGroup.Iso.constantCoeff_hom g₁), hg₁, hg₂, hi₁,
    map_subst' _ _ _ (FormalGroup.Iso.constantCoeff_hom δ.hom)]

/-- `X` is its own translate by `γ` iff `i_* γ` lifts to an automorphism of `G`. -/
theorem isAutTranslate_self_iff (γ : Aut Γ) (X : Def Γ B) :
    X.IsAutTranslate γ X ↔ ∃ a : X.G ⟶ X.G,
      PowerSeries.map (residue B) (FormalGroup.Iso.hom a) =
        PowerSeries.map X.i (FormalGroup.Iso.hom γ.hom) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- The lift of `i_* γ` has constant term `0`. -/
theorem constantCoeff_liftSeries (γ : Aut Γ) (X : Def Γ B) :
    (X.liftSeries γ).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Def.liftSeries, PowerSeries.coeff_mk,
    if_pos rfl]

/-- Characterisation (Rezk p. 6, the lift of the path `i_* γ`): `Def.liftSeries γ X` reduces
coefficientwise to `i_* γ` over `B/m`. -/
theorem map_liftSeries (γ : Aut Γ) (X : Def Γ B) :
    PowerSeries.map (residue B) (X.liftSeries γ) =
      PowerSeries.map X.i (FormalGroup.Iso.hom γ.hom) := by
  ext n
  rw [PowerSeries.coeff_map, Def.liftSeries, PowerSeries.coeff_mk]
  split_ifs with hn
  · rw [hn, map_zero, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      γ.hom.constantCoeff_hom, map_zero]
  · exact Function.surjInv_eq _ _

/-- The linear coefficient of `g(f(x))` is `g'(0) f'(0)` when `f(0) = 0`. -/
theorem coeff_one_subst {R : Type} [CommRing R] (g f : PowerSeries R)
    (hf : f.constantCoeff = 0) :
    PowerSeries.coeff 1 (g.subst f) = PowerSeries.coeff 1 g * PowerSeries.coeff 1 f := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hf),
    finsum_eq_single _ 1]
  · rw [pow_one, smul_eq_mul]
  · intro d hd
    rcases d with _ | _ | d
    · rw [pow_zero, PowerSeries.coeff_one, if_neg one_ne_zero, smul_zero]
    · exact absurd rfl hd
    · have h : PowerSeries.X ^ (d + 2) ∣ f ^ (d + 2) :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hf) _
      rw [PowerSeries.X_pow_dvd_iff] at h
      rw [h 1 (by omega), smul_zero]

/-- The lift of `i_* γ` has a unit linear coefficient. -/
theorem isUnit_liftSeries (γ : Aut Γ) (X : Def Γ B) :
    IsUnit (PowerSeries.coeff 1 (X.liftSeries γ)) := by
  refine isUnit_of_map_unit (residue B) _ ?_
  rw [← PowerSeries.coeff_map, map_liftSeries, PowerSeries.coeff_map]
  have h := congrArg (PowerSeries.coeff 1) γ.hom.inv_subst_hom
  rw [coeff_one_subst _ _ γ.hom.constantCoeff_hom, PowerSeries.coeff_one_X] at h
  have hu : IsUnit (PowerSeries.coeff 1 (FormalGroup.Iso.hom γ.hom)) :=
    ⟨⟨_, _, (mul_comm _ _).trans h, h⟩, rfl⟩
  exact hu.map X.i

/-- Characterisation (Rezk p. 6, existence of path lifting): `Def.translate γ X` is a translate
of `X` by `γ`. -/
theorem isAutTranslate_translate (γ : Aut Γ) (X : Def Γ B) : X.IsAutTranslate γ (X.translate γ) :=
  ⟨rfl, X.G.transportIso (X.liftSeries γ) (constantCoeff_liftSeries γ X) (isUnit_liftSeries γ X),
    map_liftSeries γ X⟩

/-- `γ̃[X]` is the class of the translate of `X` itself (not only of a representative). -/
theorem autAct_mk (γ : Aut Γ) (X : Def Γ B) :
    Def.autAct B γ (Groupoid.Pi0.mk X) = Groupoid.Pi0.mk (X.translate γ) := by
  obtain ⟨e⟩ : Nonempty ((Groupoid.Pi0.mk X).out ≅ X) :=
    _root_.Quotient.exact (_root_.Quotient.out_eq (Groupoid.Pi0.mk X))
  obtain ⟨t⟩ := isAutTranslate_starIso e.hom (isAutTranslate_translate γ _)
    (isAutTranslate_translate γ X)
  exact _root_.Quotient.sound ⟨(Groupoid.isoEquivHom _ _).symm t⟩

/-- Characterisation (Rezk p. 6, uniqueness of path lifting): `γ̃` is the only map on
`π₀ Def_Γ(B)` sending each `[X]` to the class of a translate of `X` by `γ`. So an action given by
the lifting property alone has at most one value, and `Def.autAct` is it. -/
theorem act_eq (γ : Aut Γ) (f : Groupoid.Pi0 (Def Γ B) → Groupoid.Pi0 (Def Γ B))
    (hf : ∀ X : Def Γ B, ∃ Y : Def Γ B,
      f (Groupoid.Pi0.mk X) = Groupoid.Pi0.mk Y ∧ X.IsAutTranslate γ Y) :
    f = Def.autAct B γ := by
  funext q
  induction q using _root_.Quotient.inductionOn with
  | h X =>
    obtain ⟨Y, hY, hT⟩ := hf X
    obtain ⟨s⟩ := isAutTranslate_starIso (𝟙 X) hT (isAutTranslate_translate γ X)
    change f (Groupoid.Pi0.mk X) = Def.autAct B γ (Groupoid.Pi0.mk X)
    rw [hY, autAct_mk]
    exact _root_.Quotient.sound ⟨(Groupoid.isoEquivHom _ _).symm s⟩

/-- Degenerate case (Rezk p. 6): the identity automorphism acts trivially on `π₀ Def_Γ(B)`. -/
theorem act_one (q : Groupoid.Pi0 (Def Γ B)) : Def.autAct B 1 q = q := by
  induction q using _root_.Quotient.inductionOn with
  | h X =>
    obtain ⟨hi, g, hg⟩ := isAutTranslate_translate (1 : Aut Γ) X
    have hg' : PowerSeries.map (residue B) (FormalGroup.Iso.hom g) = PowerSeries.X := by
      rw [hg]; exact PowerSeries.map_X _
    change Def.autAct B 1 (Groupoid.Pi0.mk X) = Groupoid.Pi0.mk X
    rw [autAct_mk]
    let f : X ⟶ X.translate 1 := Def.StarIso.mk g hi.symm hg'
    exact (_root_.Quotient.sound ⟨(Groupoid.isoEquivHom _ _).symm f⟩ :
      Groupoid.Pi0.mk X = Groupoid.Pi0.mk (X.translate 1)).symm

/-- Characterisation (Rezk p. 6, the action law): `(γ * δ)~ = γ̃ ∘ δ̃`, so with Mathlib's
`γ * δ = δ ≪≫ γ` the map `γ ↦ γ̃` is a left action. -/
theorem act_mul (γ δ : Aut Γ) : Def.autAct B (γ * δ) = Def.autAct B γ ∘ Def.autAct B δ := by
  funext q
  induction q using _root_.Quotient.inductionOn with
  | h X =>
    change Def.autAct B (γ * δ) (Groupoid.Pi0.mk X) =
      Def.autAct B γ (Def.autAct B δ (Groupoid.Pi0.mk X))
    rw [autAct_mk, autAct_mk, autAct_mk]
    obtain ⟨s⟩ := isAutTranslate_starIso (𝟙 X) (isAutTranslate_translate (γ * δ) X)
      (isAutTranslate_mul (isAutTranslate_translate δ X) (isAutTranslate_translate γ _))
    exact _root_.Quotient.sound ⟨(Groupoid.isoEquivHom _ _).symm s⟩

/-- Base change along the identity is `⋆`-isomorphic to the original deformation. -/
def baseChangeIdHom (X : Def Γ B) : X.baseChange (RingHom.id B) ⟶ X :=
  Def.StarIso.mk (𝟙 X.G)
    (by
      change (ResidueField.map (RingHom.id B)).comp X.i = X.i
      rw [ResidueField.map_id, RingHom.id_comp])
    (PowerSeries.map_X _)

end Translate

section Ring

variable {k : Type} [Field k] {Γ : FGL k}

/-- Degenerate case (Rezk p. 6): the identity automorphism acts on `E(k, Γ)` by the identity. -/
theorem ringAction_one (U : UniversalDeformation.{0, 0} Γ) : U.ringAction 1 = RingHom.id U.E := by
  unfold UniversalDeformation.ringAction
  set Y := _root_.Quotient.out (Def.autAct U.E 1 (Groupoid.Pi0.mk U.toDef))
  have hY : Groupoid.Pi0.mk Y = Groupoid.Pi0.mk U.toDef := by
    rw [← act_one (Groupoid.Pi0.mk U.toDef)]; exact _root_.Quotient.out_eq _
  obtain ⟨e⟩ : Nonempty (Y ≅ U.toDef) := _root_.Quotient.exact hY
  have hu := U.isUniversal U.E Y
  unfold UniversalDeformation.lift
  exact hu.unique hu.exists.choose_spec ⟨inferInstance, ⟨baseChangeIdHom U.toDef ≫ e.inv⟩⟩

/-- Characterisation (Rezk p. 6, `ψ_γ` represents `γ̃`): `ψ_γ^*(F, i)` is `⋆`-isomorphic to a
translate of the universal deformation `(F, i)` by `γ`. -/
theorem ringAction_classifies (U : UniversalDeformation.{0, 0} Γ) (γ : Aut Γ) :
    ∃ Y : Def Γ U.E, U.toDef.IsAutTranslate γ Y ∧
      Nonempty (U.toDef.baseChange (U.ringAction γ) ⟶ Y) := by
  have e : Nonempty (_root_.Quotient.out (Def.autAct U.E γ (Groupoid.Pi0.mk U.toDef)) ≅
      U.toDef.translate γ) :=
    _root_.Quotient.exact ((_root_.Quotient.out_eq _).trans (autAct_mk γ U.toDef))
  obtain ⟨e⟩ := e
  obtain ⟨_, ⟨f⟩⟩ := (U.isUniversal U.E
    (_root_.Quotient.out (Def.autAct U.E γ (Groupoid.Pi0.mk U.toDef)))).exists.choose_spec
  exact ⟨_, isAutTranslate_translate γ U.toDef, ⟨f ≫ e.hom⟩⟩

/-- Agreement (with `LubinTateFunctor.autAction`, Rezk §4.4): for `(k, Γ)` in `FG`, the action of
`γ` on `E(k, Γ)` through `π₀ Def_Γ(-)` is the map that the functor `(k, Γ) ↦ E(k, Γ)` assigns to
the morphism `(id, γ)`. -/
theorem ringAction_eq_autAction {p n : ℕ} [Fact p.Prime]
    {U : ∀ X : FG.{0} p n, UniversalDeformation.{0, 0} X.Γ} (L : LubinTateFunctor U)
    (X : FG.{0} p n) (γ : Aut X.Γ) : (U X).ringAction γ = L.autAction X γ := by
  have := L.isLocalHom_map (X.autHom γ)
  have hP := L.isPushforward_map (X.autHom γ)
  have hT' : (U X).toDef.IsAutTranslate γ ((U X).toDef.baseChange (L.autAction X γ)) :=
    ⟨hP.1.trans (RingHom.comp_id _), hP.2⟩
  obtain ⟨s⟩ := isAutTranslate_starIso (𝟙 _) hT' (isAutTranslate_translate γ (U X).toDef)
  have e : Nonempty (_root_.Quotient.out (Def.autAct (U X).E γ (Groupoid.Pi0.mk (U X).toDef)) ≅
      (U X).toDef.translate γ) :=
    _root_.Quotient.exact ((_root_.Quotient.out_eq _).trans (autAct_mk γ (U X).toDef))
  obtain ⟨e⟩ := e
  exact ((U X).isUniversal (U X).E _).unique
    ((U X).isUniversal (U X).E _).exists.choose_spec ⟨inferInstance, ⟨s ≫ e.inv⟩⟩

end Ring

end FormalGroup.AutomorphismActionSanity
