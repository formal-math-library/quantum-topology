import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedExchangeStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.SheafExchange
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact

/-!
# The projection formula along a closed embedding

Along a closed embedding the exchange map of sheaves of modules is an isomorphism as soon as the
map of bimodules is bijective, and the map of rings surjective, on the stalks at the points of the
closed set: outside the set both sides have no stalks. Nothing is assumed on the bimodules.

## Main results

* `ClassicalLanglands.isZero_stalk_pushforward`: direct images have no stalks off a closed image.
* `ClassicalLanglands.RelativeBimodule.isIso_sheafExchange_of_isClosedEmbedding`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Off a closed image the direct image of an abelian sheaf has no stalk. -/
theorem isZero_stalk_pushforward {F : TopCat.Presheaf AddCommGrpCat.{u} X}
    (hF : TopCat.Presheaf.IsSheaf F) (hf : IsClosed (Set.range f)) {y : Y}
    (hy : y ∉ Set.range f) :
    IsZero (TopCat.Presheaf.stalk ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj F) y) := by
  let G := (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj F
  have : ∀ t : ToType (TopCat.Presheaf.stalk G y), t = 0 := fun t => by
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G t
    let V' : Opens Y := V ⊓ ⟨(Set.range f)ᶜ, hf.isOpen_compl⟩
    have hV' : y ∈ V' := ⟨hV, hy⟩
    refine (TopCat.Presheaf.germ_res_apply G (homOfLE (inf_le_left : V' ≤ V)) y hV' s).symm.trans ?_
    refine (congrArg (G.germ V' y hV').hom ?_).trans (map_zero (G.germ V' y hV').hom)
    exact TopCat.Presheaf.section_ext (⟨F, hF⟩ : TopCat.Sheaf AddCommGrpCat.{u} X)
      ((Opens.map f).obj V') _ _ fun x hx => absurd (Set.mem_range_self x) hx.2
  exact (IsZero.iff_id_eq_zero _).2 (AddCommGrpCat.ext this)

namespace RelativeBimodule

open DerivedTensor (stalkObj moduleGerm)

variable {X Y : TopCat.{u}} {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  {S' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {R' : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {φ : R ⟶ (Opens.map f).op ⋙ R'}
  {ψ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj S'}
  {w : f ≫ 𝟙 Y = 𝟙 X ≫ f} {T : RelativeBimodule (𝟙 Y) S.obj R}
  {T' : RelativeBimodule (𝟙 X) S'.obj R'} (θ : SquareHom φ ψ.hom w T T')

/-- Off a closed image the tensor product with a direct image has no stalk. -/
theorem isZero_stalk_tensor_pushforward {M : PresheafOfModules.{u} R'}
    (hM : TopCat.Presheaf.IsSheaf M.presheaf) (hf : IsClosed (Set.range f)) {y : Y}
    (hy : y ∉ Set.range f) :
    IsZero (TopCat.Presheaf.stalk
      (T.tensor.obj ((PresheafOfModules.pushforward φ).obj M)).presheaf y) := by
  have hz := isZero_stalk_pushforward f hM hf hy
  have h0 : ∀ n : stalkObj ((PresheafOfModules.pushforward φ).obj M) ((𝟙 Y : Y ⟶ Y) y), n = 0 :=
    fun n => ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) n
  have hid : AddMonoidHom.id (T.StalkTensorObj (x := y)
      (stalkObj ((PresheafOfModules.pushforward φ).obj M) ((𝟙 Y : Y ⟶ Y) y))) = 0 :=
    T.stalkTensor_ext fun t n => (congrArg (T.stalkTmul t) (h0 n)).trans (map_zero _)
  let e := T.stalkTensorEquiv y ((PresheafOfModules.pushforward φ).obj M)
  exact (IsZero.iff_id_eq_zero _).2 (AddCommGrpCat.ext fun z =>
    e.injective ((DFunLike.congr_fun hid (e z)).trans (map_zero e).symm))

/-- **Projection formula along a closed embedding.** -/
theorem isIso_sheafExchange_of_isClosedEmbedding {M : PresheafOfModules.{u} R'}
    (hM : TopCat.Presheaf.IsSheaf M.presheaf) (hf : Topology.IsClosedEmbedding f)
    (hR : ∀ x, Function.Surjective (scalarStalk φ x))
    (hT : ∀ x, Function.Bijective (θ.stalkMap x)) : IsIso ((sheafExchange θ).app M) := by
  refine SheafOfModules.isIso_of_stalkAb _ fun y => ?_
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)
  let P := T.tensor.obj ((PresheafOfModules.pushforward φ).obj M)
  let Q := (PresheafOfModules.sheafification (𝟙 S'.obj)).obj (T'.tensor.obj M)
  let Z := (SheafOfModules.pushforward ψ).obj Q
  let F := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y
  let u := CategoryTheory.toSheafify (Opens.grothendieckTopology Y) P.presheaf
  have hu : IsIso (F.map u) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{u} P.presheaf
  have h : u ≫ ((SheafOfModules.toSheaf S).map ((sheafExchange θ).app M)).hom =
      (PresheafOfModules.toPresheaf S.obj).map
        ((exchange θ).app M ≫ pushforwardUnit (ψ := ψ) (T' := T') M) :=
    congrArg (PresheafOfModules.toPresheaf S.obj).map ((adj.homEquiv_unit _ _ _).symm.trans
      ((adj.homEquiv P Z).apply_symm_apply _))
  have key : F.map u ≫ (SheafOfModules.stalkAb S y).map ((sheafExchange θ).app M) =
      F.map ((PresheafOfModules.toPresheaf S.obj).map ((exchange θ).app M)) ≫
        F.map ((PresheafOfModules.toPresheaf S.obj).map
          (pushforwardUnit (ψ := ψ) (T' := T') M)) := by
    refine ((F.map_comp _ _).symm.trans (congrArg F.map h)).trans ?_
    exact (congrArg F.map ((PresheafOfModules.toPresheaf S.obj).map_comp _ _)).trans
      (F.map_comp _ _)
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    have h₁ : IsIso (F.map ((PresheafOfModules.toPresheaf S.obj).map ((exchange θ).app M))) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        (bijective_stalk_exchange θ hf.isInducing M x (hR x) (hT x))
    let v := CategoryTheory.toSheafify (Opens.grothendieckTopology X) (T'.tensor.obj M).presheaf
    have h₂ : IsIso (F.map ((PresheafOfModules.toPresheaf S.obj).map
        (pushforwardUnit (ψ := ψ) (T' := T') M))) := by
      have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u}
        (T'.tensor.obj M).presheaf
      have hn : F.map ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map v) ≫
          TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f _ x =
          TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f _ x ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map v :=
        TopCat.Presheaf.stalk_hom_ext _ fun U hU => AddCommGrpCat.ext fun s =>
          ((congrArg
              (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f
                (CategoryTheory.sheafify (Opens.grothendieckTopology X)
                  (T'.tensor.obj M).presheaf) x).hom
              (TopCat.Presheaf.stalkFunctor_map_germ_apply U (f x) hU
                ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map v) s)).trans
            (ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} f
              _ U x hU) _)).trans
          ((congrArg _ (ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ
            AddCommGrpCat.{u} f _ U x hU) s)).trans
            (TopCat.Presheaf.stalkFunctor_map_germ_apply ((Opens.map f).obj U) x hU v s)).symm
      have i₁ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
        AddCommGrpCat.{u} hf.isInducing (T'.tensor.obj M).presheaf x
      have i₂ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
        AddCommGrpCat.{u} hf.isInducing Q.val.presheaf x
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ i₂
        ((congrArg (fun q => IsIso q) hn).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _ i₁ this))
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hu
      ((congrArg (fun q => IsIso q) key).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂))
  · have hs := (isZero_stalk_tensor_pushforward (φ := φ) (T := T) hM hf.isClosed_range hy).of_iso
      (asIso (F.map u)).symm
    have ht := isZero_stalk_pushforward f Q.isSheaf hf.isClosed_range hy
    exact ⟨0, hs.eq_of_src _ _, ht.eq_of_src _ _⟩

end RelativeBimodule

end ClassicalLanglands
