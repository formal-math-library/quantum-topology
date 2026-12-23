import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorAdjoint
import Canon.Lemmas.ClassicalLanglands.Connection.Seesaw

/-!
# Pullback of a derivative of an invertible module

Let `g : X' ⟶ X` carry a derivation of the structure sheaf of `X` to one of `X'`, and let
`φ : N ⟶ g_* N'` identify `N'` with the pullback of an invertible module `N`. A derivative of `N`
along the first derivation has a unique derivative of `N'` along the second making `φ` horizontal.

## Main result

* `existsUnique_derivative_pullback`: the pullback.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X X' : Scheme.{u}} {g : X' ⟶ X} {N : X.Modules} {N' : X'.Modules}
  {φ : N ⟶ (pushforward g).obj N'}

/-- The pullback of a derivative: the unique one making the map horizontal. -/
theorem existsUnique_derivative_pullback (hN : N.IsInvertible)
    [IsIso (((pullbackPushforwardAdjunction g).homEquiv N N').symm φ)]
    {D : ∀ W : X.Opens, Γ(X, W) →+ Γ(X, W)} {D' : ∀ W : X'.Opens, Γ(X', W) →+ Γ(X', W)}
    (hD' : IsSheafDerivation D')
    (hcomp : ∀ (W : X.Opens) (r : Γ(X, W)), D' (g ⁻¹ᵁ W) (g.app W r) = g.app W (D W r))
    {a : ∀ W : X.Opens, Γ(N, W) →+ Γ(N, W)} (ha : IsDerivativeAlong D N a) :
    ∃! a' : ∀ W : X'.Opens, Γ(N', W) →+ Γ(N', W), IsDerivativeAlong D' N' a' ∧
      ∀ (W : X.Opens) (s : Γ(N, W)),
        (pushApp g φ W (a W s)) = a' (g ⁻¹ᵁ W) (pushApp g φ W s) := by
  choose U hxU e he using fun x => hN.exists_isGenerator x
  choose c hc using fun x => (he x (U x) le_rfl).2 (a (U x) (e x))
  simp only [res_self] at hc
  let U' : X → X'.Opens := fun x => g ⁻¹ᵁ U x
  have hU' : ∀ y : X', ∃ x, y ∈ U' x := fun y => ⟨g y, hxU (g y)⟩
  let e' : ∀ x, Γ(N', U' x) := fun x => pushApp g φ (U x) (e x)
  have he' : ∀ x, IsGenerator N' (e' x) := fun x => isGenerator_app_of_adjoint_isIso g φ hN (he x)
  have hnat : ∀ {V V' : X.Opens} (h : V' ≤ V) (t : Γ(X, V)),
      X'.presheaf.map (homOfLE (g.preimage_mono h)).op (g.app V t) =
        g.app V' (X.presheaf.map (homOfLE h).op t) := fun h t =>
    (ConcreteCategory.congr_hom (g.naturality (homOfLE h).op) t).symm
  have hmap : ∀ {W W' W'' : X'.Opens} (h : W' ≤ W) (h' : W'' ≤ W') (x : Γ(X', W)),
      X'.presheaf.map (homOfLE h').op (X'.presheaf.map (homOfLE h).op x) =
        X'.presheaf.map (homOfLE (h'.trans h)).op x := fun h h' x => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  obtain ⟨a', ha', hval⟩ := exists_isDerivativeAlong hD' U' hU' e' he'
    (fun x => g.app (U x) (c x)) fun i j W hi hj r hr => by
      let V := U i ⊓ U j
      obtain ⟨r₀, hr₀⟩ := (he i V inf_le_left).2 (N.res inf_le_right (e j))
      have hW : W ≤ g ⁻¹ᵁ V := fun y hy => ⟨hi hy, hj hy⟩
      have hrule : X.presheaf.map (homOfLE (inf_le_right : V ≤ U j)).op (c j) * r₀ =
          D V r₀ + r₀ * X.presheaf.map (homOfLE (inf_le_left : V ≤ U i)).op (c i) := by
        refine (he i V inf_le_left).1 ?_
        dsimp only at hr₀ ⊢
        rw [mul_smul, hr₀, ← res_smul, hc, ha.res, ← hr₀, ha.smul, ← ha.res, ← hc i, res_smul,
          add_smul, mul_smul]
      have hr' : r = X'.presheaf.map (homOfLE hW).op (g.app V r₀) := by
        refine (he' i W hi).1 ?_
        dsimp only
        rw [← hr]
        have h1 := congrArg (fun t : Γ(N, V) => N'.res hW (pushApp g φ V t)) hr₀
        simp only [app_smul_pushforward, res_smul, ← res_app_pushforward g φ, res_res] at h1
        exact h1.symm
      have h2 := congrArg (fun t => X'.presheaf.map (homOfLE hW).op (g.app V t)) hrule
      simp only [map_mul, map_add, ← hcomp, hD'.res, ← hr'] at h2
      rw [← hnat inf_le_right, ← hnat inf_le_left, hmap, hmap] at h2
      exact h2
  refine ⟨a', ⟨ha', fun W s => ?_⟩, fun b hb => ?_⟩
  · refine eq_of_res_inf_eq hU' fun x => ?_
    change N'.res (g.preimage_mono (inf_le_left : W ⊓ U x ≤ W))
        (pushApp g φ W (a W s)) =
      N'.res (g.preimage_mono (inf_le_left : W ⊓ U x ≤ W)) (a' (g ⁻¹ᵁ W) (pushApp g φ W s))
    rw [res_app_pushforward g φ (inf_le_left : W ⊓ U x ≤ W), ha'.res,
      res_app_pushforward g φ (inf_le_left : W ⊓ U x ≤ W), ha.res]
    obtain ⟨t, ht⟩ := (he x _ (inf_le_right : W ⊓ U x ≤ U x)).2 (N.res inf_le_left s)
    rw [← ht]
    dsimp only
    rw [ha.smul, ← ha.res, ← hc x, res_smul, smul_smul, ← add_smul, app_smul_pushforward,
      app_smul_pushforward, ← res_app_pushforward g φ (inf_le_right : W ⊓ U x ≤ U x), ha'.smul,
      hcomp, ← ha'.res, hval, res_smul, hnat (inf_le_right : W ⊓ U x ≤ U x), smul_smul, ← map_mul,
      ← add_smul, ← map_add]
  · refine hb.1.eq_of_generators ha' hU' e' he' fun x => ?_
    rw [hval x]
    have h := hb.2 (U x) (e x)
    rw [← hc x, app_smul_pushforward] at h
    exact h.symm

/-- Pullbacks of commuting derivatives commute. -/
theorem derivative_comm_of_horizontal (hN : N.IsInvertible) (hN' : N'.IsInvertible)
    [IsIso (((pullbackPushforwardAdjunction g).homEquiv N N').symm φ)]
    {D₁ D₂ : ∀ W : X'.Opens, Γ(X', W) →+ Γ(X', W)}
    (hD : ∀ W r, D₁ W (D₂ W r) = D₂ W (D₁ W r))
    {a b : ∀ W : X.Opens, Γ(N, W) →+ Γ(N, W)} {a' b' : ∀ W : X'.Opens, Γ(N', W) →+ Γ(N', W)}
    (ha' : IsDerivativeAlong D₁ N' a') (hb' : IsDerivativeAlong D₂ N' b')
    (hha : ∀ W s, pushApp g φ W (a W s) = a' (g ⁻¹ᵁ W) (pushApp g φ W s))
    (hhb : ∀ W s, pushApp g φ W (b W s) = b' (g ⁻¹ᵁ W) (pushApp g φ W s))
    (hab : ∀ W s, a W (b W s) = b W (a W s)) (W : X'.Opens) (s : Γ(N', W)) :
    a' W (b' W s) = b' W (a' W s) := by
  obtain ⟨c, hc⟩ := ha'.exists_comm_eq hN' hb' hD
  have hc₀ : ∀ x : X', ∃ V : X'.Opens, x ∈ V ∧
      X'.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c = 0 := fun x => by
    obtain ⟨U, hxU, e, he⟩ := hN.exists_isGenerator (g x)
    have he' : IsGenerator N' (pushApp g φ U e) := isGenerator_app_of_adjoint_isIso g φ hN he
    refine ⟨g ⁻¹ᵁ U, hxU, (he' _ le_rfl).1 ?_⟩
    dsimp only
    rw [zero_smul, res_self, ← hc, ← hhb, ← hha, ← hha, ← hhb, hab, sub_self]
  choose V hxV hV using hc₀
  have hc0 : c = 0 := TopCat.Sheaf.eq_of_locally_eq' X'.sheaf V ⊤
    (fun x => homOfLE le_top) (fun x _ => Opens.mem_iSup.2 ⟨x, hxV x⟩) _ _
    fun x => (hV x).trans (map_zero _).symm
  have h := hc W s
  rwa [hc0, map_zero, zero_smul, sub_eq_zero] at h

end AlgebraicGeometry.Scheme.Modules

end
