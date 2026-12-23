/-
When the functions constant along the fibres are the inverse image of those of the base.
-/
import Canon.Lemmas.ClassicalLanglands.ConstantAlongFibres.Germs

/-!
# The functions constant along the fibres and the inverse image

For a map `q : Z ⟶ S` the functions locally pulled back from `S` are the inverse image `q⁻¹O_S`, by
pullback of functions, only if the stalk maps of `q` are injective.

## Main results

* `TopCat.Sheaf.isIso_stalk_of_isIso_mate`: the stalks of a map whose mate is an isomorphism.
* `ClassicalLanglands.stalkMap_injective_of_isIso_mate`: the stalk maps of `q` are injective where
  the comparison with the inverse image is an isomorphism.
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace TopCat.Sheaf

variable {X Y : TopCat.{u}} (g : X ⟶ Y)

/-- A map of sheaves of rings `F ⟶ g_* G` whose mate `g⁻¹ F ⟶ G` is an isomorphism gives
isomorphisms of the stalks `F_{g x} ⟶ G_x`. -/
theorem isIso_stalk_of_isIso_mate {F : Sheaf RingCat.{u} Y} {G : Sheaf RingCat.{u} X}
    (φ : F ⟶ (pushforward RingCat.{u} g).obj G)
    (h : IsIso (((pullbackPushforwardAdjunction RingCat.{u} g).homEquiv F G).symm φ)) (x : X) :
    IsIso ((Presheaf.stalkFunctor RingCat.{u} (g x)).map φ.hom ≫
      Presheaf.stalkPushforward RingCat.{u} g G.obj x) := by
  let adj := pullbackPushforwardAdjunction RingCat.{u} g
  let ψ := (adj.homEquiv F G).symm φ
  have hψ : φ.hom = (adj.unit.app F).hom ≫ (Presheaf.pushforward RingCat.{u} g).map ψ.hom :=
    congrArg (·.hom)
      ((adj.homEquiv_unit F G ψ).symm.trans ((adj.homEquiv F G).apply_symm_apply φ)).symm
  have e : (Presheaf.stalkFunctor RingCat.{u} (g x)).map φ.hom ≫
      Presheaf.stalkPushforward RingCat.{u} g G.obj x =
      ((Presheaf.stalkFunctor RingCat.{u} (g x)).map (adj.unit.app F).hom ≫
        Presheaf.stalkPushforward RingCat.{u} g ((pullback RingCat.{u} g).obj F).obj x) ≫
          (Presheaf.stalkFunctor RingCat.{u} x).map ψ.hom := by
    refine Presheaf.stalk_hom_ext _ fun U hU => ?_
    have h (Q : Presheaf RingCat.{u} X) (α : F.obj ⟶ (Presheaf.pushforward RingCat.{u} g).obj Q) :
        Presheaf.germ F.obj U (g x) hU ≫ (Presheaf.stalkFunctor RingCat.{u} (g x)).map α ≫
            Presheaf.stalkPushforward RingCat.{u} g Q x =
          α.app (op U) ≫ Q.germ ((Opens.map g).obj U) x hU :=
      (Presheaf.stalkFunctor_map_germ_assoc U (g x) hU α _).trans
        (congrArg (α.app (op U) ≫ ·) (Presheaf.stalkPushforward_germ RingCat.{u} g Q U x hU))
    refine (h _ φ.hom).trans (Eq.trans ?_ ((congrArg (· ≫ _)
      (h _ (adj.unit.app F).hom)).symm.trans (Category.assoc _ _ _)))
    rw [hψ]
    exact (Category.assoc _ _ _).trans ((congrArg ((adj.unit.app F).hom.app (op U) ≫ ·)
      (Presheaf.stalkFunctor_map_germ ((Opens.map g).obj U) x hU ψ.hom).symm).trans
        (Category.assoc _ _ _).symm)
  have : IsIso ψ := h
  exact e ▸ IsIso.comp_isIso' (isIso_stalk_unit g F x)
    (Functor.map_isIso (forget RingCat.{u} X ⋙ Presheaf.stalkFunctor RingCat.{u} x) ψ)

end TopCat.Sheaf

namespace ClassicalLanglands

variable {Z S : Scheme.{u}} (q : Z ⟶ S)

/-- If the functions locally pulled back along `q` are the inverse image of the functions of `S`, by
pullback of functions, then the stalk maps of `q` are injective. -/
theorem stalkMap_injective_of_isIso_mate
    (h : IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} q.base).homEquiv
      S.ringCatSheaf (pulledBackSheaf q)).symm (toPushforwardPulledBack q))) (z : Z) :
    Function.Injective (q.stalkMap z) := by
  let P : TopCat.Presheaf RingCat.{u} Z := (pulledBackSheaf q).obj
  let O : TopCat.Presheaf RingCat.{u} S := S.ringCatSheaf.obj
  let κ := (TopCat.Presheaf.stalkFunctor RingCat.{u} (q z)).map (toPushforwardPulledBack q).hom ≫
    TopCat.Presheaf.stalkPushforward RingCat.{u} q.base P z
  have hκ : Function.Bijective κ := (ConcreteCategory.isIso_iff_bijective κ).1
    (TopCat.Sheaf.isIso_stalk_of_isIso_mate q.base (toPushforwardPulledBack q) h z)
  have hgerm (W : S.Opens) (hW : q z ∈ W) (r : Γ(S, W)) :
      κ (O.germ W (q z) hW r) = P.germ (q ⁻¹ᵁ W) z hW ⟨q.app W r, app_mem_pulledBackSubring q W r⟩ :=
    ConcreteCategory.congr_hom
      ((TopCat.Presheaf.stalkFunctor_map_germ_assoc W (q z) hW (toPushforwardPulledBack q).hom
        _).trans (congrArg ((toPushforwardPulledBack q).hom.app (op W) ≫ ·)
          (TopCat.Presheaf.stalkPushforward_germ RingCat.{u} q.base P W z hW))) r
  refine (injective_iff_map_eq_zero (q.stalkMap z).hom).2 fun s hs => ?_
  obtain ⟨W, hW, r, rfl⟩ := S.presheaf.exists_germ_eq s
  obtain ⟨V, hV, i, j, e⟩ := Z.presheaf.germ_eq (U := q ⁻¹ᵁ W) (V := q ⁻¹ᵁ W) z hW hW
    (q.app W r) 0
    (((Scheme.Hom.germ_stalkMap_apply q W z hW r).symm.trans hs).trans (map_zero _).symm)
  have e₀ : P.map i.op ⟨q.app W r, app_mem_pulledBackSubring q W r⟩ =
      (0 : pulledBackSubring q V) := Subtype.ext (e.trans (map_zero _))
  have h₀ : O.germ W (q z) hW r = 0 := (injective_iff_map_eq_zero κ.hom).1 hκ.1 _ <|
    (hgerm W hW r).trans <| (P.germ_res_apply i z hV _).symm.trans <|
      (congrArg (P.germ V z hV) e₀).trans (map_zero (P.germ V z hV).hom)
  obtain ⟨W', hW', i', j', e'⟩ := O.germ_eq (q z) hW hW r 0
    (h₀.trans (map_zero (O.germ W (q z) hW).hom).symm)
  exact (S.presheaf.germ_res_apply i' (q z) hW' r).symm.trans
    ((congrArg (S.presheaf.germ W' (q z) hW') (e'.trans (map_zero _))).trans (map_zero _))

end ClassicalLanglands
