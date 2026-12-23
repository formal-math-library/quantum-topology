import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.BaseChange

/-!
# The base change map as a mate of composition of inverse images

For a commutative square the map `g^* f_* ⟶ f'_* g'^*` defined by the adjunctions along `g` and
`g'` is also the mate, for the adjunctions along `f` and `f'`, of the composition isomorphism
`f'^* g^* ≅ g'^* f^*`. The exchange maps of derived functors are mates of the second kind.

## Main results

* `Scheme.Modules.pullbackSquareIso`, `Scheme.Modules.unit_comp_pullbackSquareIso_comp_counit`
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

variable (f g f' g') in
/-- The isomorphism `f'^* g^* ≅ g'^* f^*` of a commutative square. -/
def pullbackSquareIso (w : g' ≫ f = f' ≫ g) :
    pullback g ⋙ pullback f' ≅ pullback f ⋙ pullback g' :=
  pullbackComp f' g ≪≫ pullbackCongr w.symm ≪≫ (pullbackComp g' f).symm

/-- The square isomorphism on pulled back sections. -/
lemma pullbackSquareIso_hom_pullbackSection (w : g' ≫ f = f' ≫ g) (N : Y.Modules) {V : Y.Opens}
    {V' : Y'.Opens} {U : X.Opens} {U' : X'.Opens} (h₁ : V' ≤ g ⁻¹ᵁ V) (h₂ : U' ≤ f' ⁻¹ᵁ V')
    (h₃ : U ≤ f ⁻¹ᵁ V) (h₄ : U' ≤ g' ⁻¹ᵁ U) (x : Γ(N, V)) :
    ((pullbackSquareIso f g f' g' w).hom.app N).app U'
        (pullbackSectionHom f' ((pullback g).obj N) h₂ (pullbackSectionHom g N h₁ x)) =
      pullbackSectionHom g' ((pullback f).obj N) h₄ (pullbackSectionHom f N h₃ x) := by
  have e := pullbackComp_hom_pullbackSection g' f N h₃ h₄ x
  have e' := congrArg (((pullbackComp g' f).inv.app N).app U') e
  have hi := ConcreteCategory.congr_hom
    (congr(($((pullbackComp g' f).hom_inv_id_app N)).app U'))
    (pullbackSectionHom g' ((pullback f).obj N) h₄ (pullbackSectionHom f N h₃ x))
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at hi
  refine Eq.trans ?_ (e'.symm.trans hi)
  simp only [pullbackSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Hom.comp_app,
    ConcreteCategory.comp_apply]
  rw [pullbackComp_hom_pullbackSection, pullbackCongr_hom_pullbackSection]

/-- **The two mates agree.** -/
theorem unit_comp_pullbackSquareIso_comp_counit (w : g' ≫ f = f' ≫ g) (M : X.Modules) :
    (pullbackPushforwardAdjunction f').unit.app ((pullback g).obj ((pushforward f).obj M)) ≫
        (pushforward f').map ((pullbackSquareIso f g f' g' w).hom.app ((pushforward f).obj M)) ≫
        (pushforward f').map
          ((pullback g').map ((pullbackPushforwardAdjunction f).counit.app M)) =
      (pushforwardBaseChangeMap f g f' g' w).app M := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine hom_ext _ _ fun V ↦ ?_
  ext (x : Γ((pushforward f).obj M, V))
  let N := (pushforward f).obj M
  let V' : Y'.Opens := g ⁻¹ᵁ V
  have hA : f' ⁻¹ᵁ V' ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ V) := by
    simp only [V', ← Scheme.Hom.comp_preimage, w, le_refl]
  have hu : pullbackSectionHom g N (le_refl V') x =
      ((pullbackPushforwardAdjunction g).unit.app N).app V x := res_self _
  have hr := ConcreteCategory.congr_hom
    (congr(($((pullbackPushforwardAdjunction f).right_triangle_components M)).app V)) x
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at hr
  refine Eq.trans ?_ ((pushforwardBaseChangeMap_pullbackSection w M le_rfl hA x).symm.trans
    (congrArg (((pushforwardBaseChangeMap f g f' g' w).app M).app V') hu))
  have hu' : pullbackSectionHom f' ((pullback g).obj N) (le_refl (f' ⁻¹ᵁ V'))
      (pullbackSectionHom g N (le_refl V') x) =
      ((pullbackPushforwardAdjunction f').unit.app ((pullback g).obj N)).app V'
        (((pullbackPushforwardAdjunction g).unit.app N).app V x) :=
    (res_self _).trans (congrArg
      (((pullbackPushforwardAdjunction f').unit.app ((pullback g).obj N)).app V') hu)
  change (((pullback g').map ((pullbackPushforwardAdjunction f).counit.app M)).app (f' ⁻¹ᵁ V'))
    (((pullbackSquareIso f g f' g' w).hom.app N).app (f' ⁻¹ᵁ V')
      (((pullbackPushforwardAdjunction f').unit.app ((pullback g).obj N)).app V'
        (((pullbackPushforwardAdjunction g).unit.app N).app V x))) = _
  refine (congrArg (fun y ↦ (((pullback g').map ((pullbackPushforwardAdjunction f).counit.app M)).app
    (f' ⁻¹ᵁ V')) (((pullbackSquareIso f g f' g' w).hom.app N).app (f' ⁻¹ᵁ V') y)) hu').symm.trans ?_
  refine (congrArg (((pullback g').map ((pullbackPushforwardAdjunction f).counit.app M)).app
    (f' ⁻¹ᵁ V')) (pullbackSquareIso_hom_pullbackSection w N le_rfl le_rfl (le_refl (f ⁻¹ᵁ V)) hA
      x)).trans ?_
  refine (pullbackSection_naturality _ hA _).trans (congrArg (pullbackSectionHom g' M hA) ?_)
  exact (congrArg (((pullbackPushforwardAdjunction f).counit.app M).app (f ⁻¹ᵁ V))
    (res_self _)).trans hr

end AlgebraicGeometry.Scheme.Modules
