import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Transport
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Value
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Descent

/-!
# The Weil pairing is alternating

Let `L` be a line bundle on a commutative group scheme `A` and `x` a point of order `n`. The Weil
pairing of `x` with `t_x^*L ⊗ L⁻¹` is one. For `x = nx'` a trivialisation of the inverse image of
`t_x^*L ⊗ L⁻¹` under multiplication by `n` is an isomorphism of `[n]^*L` with its translate by `x'`;
its `n`-th power lies over the translation by `x`, so it commutes with the canonical isomorphism of
`[n]^*L` with its translate by `x`.

## Main results

* `ComplementaryLemmas.WeilPairing.factor_eq_one_of_iter`: the factor of a power of a symmetry.
* `ComplementaryLemmas.WeilPairing.value_translate_div`: the Weil pairing is alternating.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace ComplementaryLemmas.WeilPairing

section Factor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} {q : X ⟶ Y} {s t : X ⟶ X} {τ : Y ⟶ Y} {L C : Y.Modules}

/-- The canonical isomorphism of `q^*L` with its inverse image under a morphism over `Y`. -/
def symmetryIso (ht : t ≫ q = q) : (pullback t).obj ((pullback q).obj L) ≅ (pullback q).obj L :=
  (pullbackComp t q).app L ≪≫ (pullbackCongr ht).app L

theorem transport_symmetryIso (ht : t ≫ q = q) {U : Y.Opens} {V W : X.Opens} (hW : W ≤ q ⁻¹ᵁ U)
    (hV : V ≤ t ⁻¹ᵁ W) (h : V ≤ q ⁻¹ᵁ U) (l : Γ(L, U)) :
    transport (symmetryIso ht).hom hV (pullbackSectionHom q L hW l) =
      pullbackSectionHom q L h l := by
  refine (congrArg (((pullbackCongr ht).hom.app L).app V)
    (pullbackComp_hom_pullbackSection t q L hW hV l)).trans ?_
  exact pullbackCongr_hom_pullbackSection _ ht L _ l

/-- The isomorphism of `q^*N` with `q^*L` given by `N ≅ C ⊗ L` and a trivialisation of `q^*C`. -/
def twistIso {N : Y.Modules} (hC : C.IsInvertible) (hL : L.IsInvertible)
    (j : N ≅ Scheme.Modules.tensorObj C L)
    (e : (pullback q).obj C ≅ SheafOfModules.unit X.ringCatSheaf) :
    (pullback q).obj N ≅ (pullback q).obj L :=
  have := hC.isVectorBundle.isIso_tensorPullback q hL.isVectorBundle
  (pullback q).mapIso j ≪≫ asIso (tensorPullback q C L) ≪≫ tensorMapIso e (Iso.refl _) ≪≫
    tensorUnitIso _

theorem twistIso_app {N : Y.Modules} (hC : C.IsInvertible) (hL : L.IsInvertible)
    (j : N ≅ Scheme.Modules.tensorObj C L)
    (e : (pullback q).obj C ≅ SheafOfModules.unit X.ringCatSheaf) {U : Y.Opens} (z : Γ(N, U))
    (c : Γ(C, U)) (l : Γ(L, U)) (hz : j.hom.app U z = Scheme.Modules.tmul c l) :
    (twistIso hC hL j e).hom.app (q ⁻¹ᵁ U) (pullbackSectionHom q N le_rfl z) =
      sectionValue e.hom c • pullbackSectionHom q L (le_refl (q ⁻¹ᵁ U)) l := by
  have h (P : Y.Modules) (y : Γ(P, U)) :
      pullbackSectionHom q P le_rfl y = pullbackSec q P U y := res_self _
  change (tensorUnitIso _).hom.app (q ⁻¹ᵁ U) ((tensorMapIso e (Iso.refl _)).hom.app (q ⁻¹ᵁ U)
    ((tensorPullback q C L).app (q ⁻¹ᵁ U) (((pullback q).map j.hom).app (q ⁻¹ᵁ U)
      (pullbackSectionHom q N le_rfl z)))) = _
  rw [pullbackSection_naturality, hz, h, tensorPullback_app_tmul, tensorMapIso_hom,
    ClassicalLanglands.CurveBridge.tensorMap_app_tmul]
  refine (tensorUnitHom_tmul _ _).trans ?_
  rw [sectionValue, h, h]
  rfl

/-- An isomorphism carries generators to generators. -/
theorem isGenerator_app {N N' : X.Modules} (j : N ≅ N') {U : X.Opens} {e : Γ(N, U)}
    (he : IsGenerator N e) : IsGenerator N' (j.hom.app U e) := fun V h => by
  have : IsIso (j.hom.app V) := Hom.isIso_iff_isIso_app.1 (Iso.isIso_hom j) V
  convert (ConcreteCategory.bijective_of_isIso (j.hom.app V)).comp (he V h) using 1
  funext r
  exact (congrArg (r • ·) (res_app j.hom h e)).trans (Hom.app_smul j.hom r _).symm

/-- **The factor of a power.** Let `s` lie over `τ`, with a power `t` over `Y`. For a line bundle
`C` with `τ^*L ≅ C ⊗ L` and trivial inverse image under `q`, the morphism `t` fixes the
trivialisations of `q^*C`. -/
theorem factor_eq_one_of_iter (hL : L.IsInvertible) (hC : C.IsInvertible) (hs : s ≫ q = q ≫ τ)
    (hsf : ∀ f : Γ(X, ⊤), s.appTop f = f) {n : ℕ} (hst : iter s n = t) (ht : t ≫ q = q)
    (j : (pullback τ).obj L ≅ Scheme.Modules.tensorObj C L)
    (e : (pullback q).obj C ≅ SheafOfModules.unit X.ringCatSheaf) : factor ht e = 1 := by
  refine Units.ext (factor_eq_of_frames hC ht e _ fun y => ?_)
  obtain ⟨U₁, hU₁, l, hl⟩ := hL.exists_isGenerator (τ y)
  obtain ⟨U₂, hU₂, l', hl'⟩ := hL.exists_isGenerator y
  obtain ⟨U₃, hU₃, c₀, hc₀⟩ := hC.exists_isGenerator y
  let U : Y.Opens := τ ⁻¹ᵁ U₁ ⊓ (U₂ ⊓ U₃)
  have h₁ : U ≤ τ ⁻¹ᵁ U₁ := inf_le_left
  have h₂ : U ≤ U₂ := inf_le_right.trans inf_le_left
  have h₃ : U ≤ U₃ := inf_le_right.trans inf_le_right
  -- a generator `c` of `C` with `τ^*l = c ⊗ l'`
  let z : Γ((pullback τ).obj L, U) := pullbackSectionHom τ L h₁ l
  have hz : IsGenerator _ (j.hom.app U z) :=
    isGenerator_app j (hl.pullbackSection_of_le τ hL.isQuasicoherent h₁)
  obtain ⟨a, ha, haz⟩ := ((hc₀.res h₃).tmul (hl'.res h₂)).exists_isUnit_smul hz
  let c : Γ(C, U) := a • C.res h₃ c₀
  have hc : IsGenerator C c := (hc₀.res h₃).smul ha
  have hjz : j.hom.app U z = Scheme.Modules.tmul c (L.res h₂ l') := by
    rw [← haz, Scheme.Modules.smul_tmul_left]
  refine ⟨U, ⟨hU₁, hU₂, hU₃⟩, c, hc, ?_⟩
  rw [Units.val_one, map_one, _root_.mul_one]
  -- the isomorphism of `q^*L` with its inverse image under `s`
  let φ : (pullback s).obj ((pullback q).obj L) ≅ (pullback q).obj L :=
    (pullbackComp s q).app L ≪≫ (pullbackCongr hs).app L ≪≫ ((pullbackComp q τ).app L).symm ≪≫
      twistIso hC hL j e
  have hle : q ⁻¹ᵁ U ≤ s ⁻¹ᵁ (q ⁻¹ᵁ U₁) := by
    rw [← Scheme.Hom.comp_preimage, hs, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ h₁
  have hφ : transport φ.hom hle (pullbackSectionHom q L (le_refl (q ⁻¹ᵁ U₁)) l) =
      sectionValue e.hom c • pullbackSectionHom q L (le_refl (q ⁻¹ᵁ U)) (L.res h₂ l') := by
    have h : ((pullbackComp q τ).inv.app L).app (q ⁻¹ᵁ U)
        (pullbackSectionHom (q ≫ τ) L (Scheme.Hom.preimage_mono q h₁) l) =
          pullbackSectionHom q _ (le_refl (q ⁻¹ᵁ U)) z := by
      refine (congrArg (((pullbackComp q τ).inv.app L).app (q ⁻¹ᵁ U))
        (pullbackComp_hom_pullbackSection q τ L h₁ le_rfl l).symm).trans ?_
      exact ConcreteCategory.congr_hom (congrArg (fun f => Hom.app f (q ⁻¹ᵁ U))
        ((pullbackComp q τ).app L).hom_inv_id) _
    refine Eq.trans ?_ (twistIso_app hC hL j e z c _ hjz)
    rw [← h, ← pullbackCongr_hom_pullbackSection _ hs L hle l,
      ← pullbackComp_hom_pullbackSection s q L le_rfl hle l]
    rfl
  have key := transport_comm (hL.pullback q) hsf φ hst (symmetryIso ht).hom hle
    (le_preimage ht U) (le_preimage ht U₁) hle (pullbackSectionHom q L (le_refl (q ⁻¹ᵁ U₁)) l)
  rw [transport_symmetryIso ht le_rfl (le_preimage ht U₁) le_rfl, hφ, transport_smul,
    transport_symmetryIso ht le_rfl (le_preimage ht U) le_rfl] at key
  have hg := (hl'.res h₂).pullbackSection q hL.isQuasicoherent
  refine (hg (q ⁻¹ᵁ U) le_rfl).1 ?_
  simpa only [res_self] using key

end Factor

variable {B : Scheme.{u}} {A S : Over B} [GrpObj A]

theorem iter_translate (x : S ⟶ A) (n : ℕ) :
    iter (translate x).left n = (translate (x ^ (n + 1))).left := by
  induction n with
  | zero => rw [iter, pow_one]
  | succ n ih => rw [iter, ih, ← Over.comp_left, ← translate_mul, ← pow_succ']

/-- **The Weil pairing is alternating**: `e_n(x, t_x^*L ⊗ L⁻¹) = 1` for a point `x` that is a
multiple by `n`. -/
theorem value_translate_div [IsCommMonObj A] (h : HasBaseFunctions A S) {x x' : S ⟶ A} {n : ℕ}
    (hn : n ≠ 0) (hx' : x' ^ n = x) (hx : x ^ n = 1) (c : (A ⊗ S).left.LineClass)
    (hc : LineClass.along (power A S n) (LineClass.along (translate x) c / c) = 1) :
    value hx hc = 1 := by
  obtain ⟨L, hL, rfl⟩ := LineClass.mk_surjective c
  obtain ⟨C, hC, hCc⟩ := LineClass.mk_surjective
    (LineClass.along (translate x) (LineClass.mk L hL) / LineClass.mk L hL)
  obtain ⟨j⟩ : Nonempty ((pullback (translate x).left).obj L ≅ Scheme.Modules.tensorObj C L) :=
    (LineClass.mk_eq_mk_iff (hL := hL.pullback _) (hM := hC.tensorObj hL)).1
      (div_eq_iff_eq_mul.1 hCc.symm)
  rw [value_congr rfl rfl hx hx hCc.symm hc (by rw [hCc, hc])]
  obtain ⟨e⟩ := LineClass.mk_eq_one_iff.1 (show LineClass.pullback (power A S n).left
    (LineClass.mk C hC) = 1 by rw [hCc]; exact hc)
  rw [value, classFactor_mk _ (h.translate_appTop x) hC e, factor_eq_one_of_iter hL hC
    (s := (translate x').left) (n := n - 1) ?_ (h.translate_appTop x') ?_ _ j e, inv_one, map_one]
  · rw [← Over.comp_left, translate_power, hx', Over.comp_left]
  · rw [iter_translate, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), hx']

end ComplementaryLemmas.WeilPairing
