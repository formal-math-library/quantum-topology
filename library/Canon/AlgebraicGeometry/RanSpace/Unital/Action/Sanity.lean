import Canon.AlgebraicGeometry.RanSpace.Unital.Structure
import Canon.Lemmas.ComplementaryLemmas.RanAction.FunctorCrystal
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.PrTensor.DeligneKelly.Sanity
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Actions of unital monoidal crystals

* The tensor product of a unital monoidal crystal and a lax action of it are linear over the
  `D-mod(S)` in both variables.
* The categories `𝒟 ⊗ D-mod(S)` are determined by `𝒟`, with the actions, the pullbacks and the
  objects `d ⊗ ω_S`; where two test spaces have the same D-modules, they are equivalent.
* An example over a discrete set `P` of points in place of the curve, where the D-modules on a set
  `S` are the families of vector spaces: the representations of the groups of maps from `x(s)` to a
  group `G` are a unital monoidal crystal on the unital Ran space, and their fibre functors are a
  local Ran-unital action of it on the category of vector spaces.
* A lax action that is not strict: functors on the subsets of `P`, evaluated at `x(s)`.
* The induced actions on `𝒟`: their values, and a case in which their conditions hold.
-/

namespace ComplementaryLemmas.RanAction

universe w v v₁ v₂ u u₁ u₂

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry PrTensor
open scoped MonoidalLeftAction

/-! ### Linearity over the D-modules -/

section Linear

variable {𝒜 : Type u} [Category.{v} 𝒜] {D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂}}
  [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)] [∀ S : 𝒜ᵒᵖ, SymmetricCategory (D.obj S)]
  [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal] {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}

/-- The tensor product of a unital monoidal crystal is linear over `D-mod(S)` in both variables:
`(N · a) ⊗ b ≅ N · (a ⊗ b) ≅ a ⊗ (N · b)`. -/
theorem nonempty_act_tensor_iso (A : UnitalMonoidalCrystal D Y) (i : Grothendieck Y)
    (N : D.obj i.base) (a b : A.cat.obj i) :
    letI : MonoidalLeftAction (D.obj i.base) (A.cat.obj i) := A.toUnitalCrystal.act i
    Nonempty ((N ⊙ₗ a) ⊗ b ≅ N ⊙ₗ (a ⊗ b)) ∧ Nonempty (N ⊙ₗ (a ⊗ b) ≅ a ⊗ (N ⊙ₗ b)) :=
  ⟨⟨α_ ((A.central i).obj N).1 a b⟩, ⟨(α_ ((A.central i).obj N).1 a b).symm ≪≫
    whiskerRightIso (((A.central i).obj N).2.β a) b ≪≫ α_ a ((A.central i).obj N).1 b⟩⟩

variable {A : UnitalMonoidalCrystal D Y} {M : UnitalCrystal D Y}

/-- A lax action is linear over `D-mod(S)` in both variables:
`(N · a) · m ≅ N · (a · m) ≅ a · (N · m)`. -/
theorem nonempty_act_act_iso (ρ : A.LaxAction M) (i : Grothendieck Y) (N : D.obj i.base)
    (a : A.cat.obj i) (m : M.cat.obj i) :
    letI : MonoidalLeftAction (D.obj i.base) (A.cat.obj i) := A.toUnitalCrystal.act i
    letI := ρ.act i; letI := M.act i
    Nonempty ((N ⊙ₗ a) ⊙ₗ m ≅ N ⊙ₗ a ⊙ₗ m) ∧ Nonempty (N ⊙ₗ a ⊙ₗ m ≅ a ⊙ₗ N ⊙ₗ m) := by
  let := ρ.act i; let := M.act i
  let e (m : M.cat.obj i) : N ⊙ₗ m ≅ ((A.central i).obj N).1 ⊙ₗ m := (ρ.linear i).app (N, m)
  exact ⟨⟨αₗ ((A.central i).obj N).1 a m ≪≫ (e (a ⊙ₗ m)).symm⟩,
    ⟨e (a ⊙ₗ m) ≪≫ (αₗ ((A.central i).obj N).1 a m).symm ≪≫
      asIso ((((A.central i).obj N).2.β a).hom ⊵ₗ m) ≪≫ αₗ a ((A.central i).obj N).1 m ≪≫
        asIso (a ⊴ₗ (e m).inv)⟩⟩

/-- The structure maps of a lax action are invertible at the objects `N · 1`: a lax action is a
strict one for the D-modules. -/
theorem isIso_laxMap_app (ρ : A.LaxAction M) {i j : Grothendieck Y} (φ : i ⟶ j)
    (N : D.obj i.base) (m : M.cat.obj i) :
    IsIso ((ρ.laxMap φ).app (((A.central i).obj N).1, m)) := by
  let := ρ.act j
  have key {C : Type u₂} [Category.{v₂} C] {X₁ X₂ X₃ X₄ X₅ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
      {h : X₃ ⟶ X₄} {p : X₁ ⟶ X₅} {q : X₅ ⟶ X₄} (e : f ≫ g ≫ h = p ≫ q) (_ : IsIso f)
      (_ : IsIso h) (_ : IsIso p) (_ : IsIso q) : IsIso g := by
    have : IsIso (f ≫ g ≫ h) := e ▸ inferInstance
    exact (isIso_comp_right_iff _ h).1 ((isIso_comp_left_iff f _).1 this)
  exact key (ρ.laxMap_linear φ N m)
    ((M.cat.map φ).toFunctor.mapIso ((ρ.linear i).app (N, m))).isIso_hom
    (MonoidalLeftAction.isIso_actionHomLeft ((A.centralMap φ).hom.app N) _) inferInstance
    ((ρ.linear j).app ((D.map φ.base).toFunctor.obj N, _)).isIso_hom

end Linear

section ActionMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₁} [Category.{v₁} M]
  {M' : Type u₂} [Category.{v₂} M']

/-- The action functor on a morphism of the first variable. -/
theorem leftActionFunctor_map_left (act : MonoidalLeftAction C M) {a b : C} (g : a ⟶ b) (m : M) :
    (leftActionFunctor act).map (Prod.mkHom g (𝟙 m)) = g ⊵ₗ m :=
  (congrArg (fun t => g ⊵ₗ m ≫ t) (MonoidalLeftAction.actionHomRight_id b m)).trans
    (Category.comp_id _)

/-- The action functor on a morphism of the second variable. -/
theorem leftActionFunctor_map_right (act : MonoidalLeftAction C M) (a : C) {m m' : M}
    (g : m ⟶ m') : (leftActionFunctor act).map (Prod.mkHom (𝟙 a) g) = a ⊴ₗ g :=
  (congrArg (fun t => t ≫ a ⊴ₗ g) (MonoidalLeftAction.id_actionHomLeft a m)).trans
    (Category.id_comp _)

/-- Over the identity functor of `C`, maps of actions are the oplax `C`-linear functors of
Mathlib. -/
theorem isActionMap_id_iff (act : MonoidalLeftAction C M) (act' : MonoidalLeftAction C M')
    (G : M ⥤ M') (L : leftActionFunctor act ⋙ G ⟶ (𝟭 C).prod G ⋙ leftActionFunctor act') :
    ComplementaryLemmas.IsActionMap (𝟭 C) act act' G L ↔
      ∃ h : G.OplaxLeftLinear C, ∀ a m, h.δₗ a m = L.app (a, m) := by
  have e₁ (a b : C) (m : M) : L.app (a ⊗ b, m) ≫
      Functor.OplaxMonoidal.δ (𝟭 C) a b ⊵ₗ G.obj m ≫ (αₗ a b (G.obj m)).hom =
        L.app (a ⊗ b, m) ≫ (αₗ a b (G.obj m)).hom :=
    congrArg (fun t => L.app (a ⊗ b, m) ≫ t) ((congrArg (fun t => t ≫ (αₗ a b (G.obj m)).hom)
      (MonoidalLeftAction.id_actionHomLeft (a ⊗ b) (G.obj m))).trans (Category.id_comp _))
  have e₂ (m : M) : L.app (𝟙_ C, m) ≫ Functor.OplaxMonoidal.η (𝟭 C) ⊵ₗ G.obj m =
      L.app (𝟙_ C, m) :=
    (congrArg (fun t => L.app (𝟙_ C, m) ≫ t)
      (MonoidalLeftAction.id_actionHomLeft (𝟙_ C) (G.obj m))).trans (Category.comp_id _)
  constructor
  · intro h
    exact ⟨{
      δₗ a m := L.app (a, m)
      δₗ_naturality_left g m := by
        have hn := L.naturality (Prod.mkHom g (𝟙 m))
        rw [Functor.comp_map, Functor.comp_map, leftActionFunctor_map_left] at hn
        refine hn.trans (congrArg (fun t => _ ≫ t) ?_)
        exact (congrArg (fun t => (leftActionFunctor act').map (Prod.mkHom g t))
          (CategoryTheory.Functor.map_id G m)).trans (leftActionFunctor_map_left act' g (G.obj m))
      δₗ_naturality_right a _ _ g := by
        have hn := L.naturality (Prod.mkHom (𝟙 a) g)
        rw [Functor.comp_map, Functor.comp_map, leftActionFunctor_map_right] at hn
        exact hn.trans (congrArg (fun t => _ ≫ t) (leftActionFunctor_map_right act' a (G.map g)))
      δₗ_associativity a b m := (e₁ a b m).symm.trans (h.assoc a b m)
      δₗ_unitality_inv m :=
        (h.unit m).trans (congrArg (fun t => G.map (λₗ m).inv ≫ t) (e₂ m)) }, fun _ _ => rfl⟩
  · rintro ⟨h, hL⟩
    refine ⟨fun a b m => (e₁ a b m).trans ?_, fun m =>
      Eq.trans ?_ (congrArg (fun t => G.map (λₗ m).inv ≫ t) (e₂ m)).symm⟩
    · rw [← hL, ← hL, ← hL]
      exact h.δₗ_associativity a b m
    · rw [← hL]
      exact h.δₗ_unitality_inv m

end ActionMap

/-! ### The tensor products with the D-modules -/

noncomputable section Tensor

open MonoidalLeftAction

/-- Two functors out of a tensor product that agree on the objects `d ⊗ M` are
isomorphic. -/
theorem nonempty_comp_iso {k : Type w} [Field k] {C C₁ Q P P' P₁ P₁' : Type (w + 1)}
    [Category.{w} C] [Preadditive C] [Linear k C] [Category.{w} C₁]
    [Category.{w} Q] [Preadditive Q] [Linear k Q] [Category.{w} P] [Preadditive P] [Linear k P]
    [Category.{w} P'] [Preadditive P'] [Linear k P']
    [Category.{w} P₁] [Preadditive P₁] [Linear k P₁]
    [Category.{w} P₁'] [Preadditive P₁'] [Linear k P₁'] [IsLocallyPresentable.{w} P₁']
    {T : Q ⥤ C ⥤ P} {T' : Q ⥤ C ⥤ P'} {T₁ : Q ⥤ C₁ ⥤ P₁} {T₁' : Q ⥤ C₁ ⥤ P₁'}
    (h : IsDeligneKellyProduct k T) (φ : C ⥤ C₁) {f : P ⥤ P₁} {f' : P' ⥤ P₁'} {e : P ⥤ P'}
    {e₁ : P₁ ⥤ P₁'} (hf : IsCocontinuousLinear k f) (hf' : IsCocontinuousLinear k f')
    (he : IsCocontinuousLinear k e) (he₁ : IsCocontinuousLinear k e₁)
    (s : T ⋙ (Functor.whiskeringRight _ _ _).obj f ≅ T₁ ⋙ (Functor.whiskeringLeft _ _ _).obj φ)
    (s' : T' ⋙ (Functor.whiskeringRight _ _ _).obj f' ≅ T₁' ⋙ (Functor.whiskeringLeft _ _ _).obj φ)
    (t : T ⋙ (Functor.whiskeringRight _ _ _).obj e ≅ T')
    (t₁ : T₁ ⋙ (Functor.whiskeringRight _ _ _).obj e₁ ≅ T₁') : Nonempty (f ⋙ e₁ ≅ e ⋙ f') :=
  h.nonempty_iso_of_comp_iso k (hf.comp k he₁) (he.comp k hf')
    (Functor.isoWhiskerRight s ((Functor.whiskeringRight _ _ _).obj e₁) ≪≫
      Functor.isoWhiskerRight t₁ ((Functor.whiskeringLeft _ _ _).obj φ) ≪≫ s'.symm ≪≫
        Functor.isoWhiskerRight t.symm ((Functor.whiskeringRight _ _ _).obj f'))

/-- `N · (M · c) ≅ (N ⊗ M) · c`. -/
def actionLeftIso {𝒞 : Type u₁} {ℳ : Type u₂} [Category.{v₁} 𝒞] [Category.{v₂} ℳ]
    [MonoidalCategory 𝒞] [MonoidalLeftAction 𝒞 ℳ] (N : 𝒞) :
    (curriedAction 𝒞 ℳ).flip ⋙ (Functor.whiskeringRight _ _ _).obj (actionLeft ℳ N) ≅
      (curriedAction 𝒞 ℳ).flip ⋙ (Functor.whiskeringLeft _ _ _).obj (tensorLeft N) :=
  NatIso.ofComponents
    (fun c => NatIso.ofComponents (fun M => (αₗ N M c).symm) fun {M M'} f => by
      change N ⊴ₗ f ⊵ₗ c ≫ (αₗ N M' c).inv = (αₗ N M c).inv ≫ (N ◁ f) ⊵ₗ c
      rw [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc])
    fun {c c'} f => NatTrans.ext (funext fun M => by
      change N ⊴ₗ M ⊴ₗ f ≫ (αₗ N M c').inv = (αₗ N M c).inv ≫ (N ⊗ M) ⊴ₗ f
      rw [tensor_actionHomRight, Iso.inv_hom_id_assoc])

variable {k : Type w} [Field k] {𝒜 : Type u} [Category.{v} 𝒜] {D : 𝒜ᵒᵖ ⥤ Cat.{w, w + 1}}
  [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)]
  [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]
  [∀ S : 𝒜ᵒᵖ, Preadditive (D.obj S)] [∀ S : 𝒜ᵒᵖ, Linear k (D.obj S)]
  {𝒟 : Type (w + 1)} [Category.{w} 𝒟] [Preadditive 𝒟] [Linear k 𝒟]

attribute [local instance] TensorDMod.preadditive TensorDMod.linear TensorDMod.act

/-- The functor `d ↦ d ⊗ ω_S`. -/
abbrev omegaAt (E : TensorDMod k D 𝒟) (S : 𝒜ᵒᵖ) : 𝒟 ⥤ E.obj.obj S :=
  E.dualizing ⋙ ObjectProperty.ι _ ⋙ ComplementaryLemmas.sectionAt E.obj S

/-- The functor of two variables `(d, M) ↦ M · (d ⊗ ω_S)`. -/
abbrev pure (E : TensorDMod k D 𝒟) (S : 𝒜ᵒᵖ) : 𝒟 ⥤ D.obj S ⥤ E.obj.obj S :=
  omegaAt E S ⋙ (curriedAction (D.obj S) (E.obj.obj S)).flip

/-- `f^!(M · c) ≅ f^! M · f^! c`. -/
def actionMapIso (E : TensorDMod k D 𝒟) {S S' : 𝒜ᵒᵖ} (f : S ⟶ S') :
    (curriedAction (D.obj S) (E.obj.obj S)).flip ⋙
        (Functor.whiskeringRight _ _ _).obj (E.obj.map f).toFunctor ≅
      (E.obj.map f).toFunctor ⋙ (curriedAction (D.obj S') (E.obj.obj S')).flip ⋙
        (Functor.whiskeringLeft _ _ _).obj (D.map f).toFunctor :=
  NatIso.ofComponents
    (fun c => NatIso.ofComponents (fun M => (E.actMap f).symm.app (M, c)) fun g => by
      have h := (E.actMap f).inv.naturality (Prod.mkHom g (𝟙 c))
      rw [Functor.comp_map, Functor.comp_map, leftActionFunctor_map_left] at h
      refine h.trans (congrArg (fun t => _ ≫ t) ?_)
      exact (congrArg (fun t => (leftActionFunctor (E.act S')).map (Prod.mkHom _ t))
        (CategoryTheory.Functor.map_id _ _)).trans (leftActionFunctor_map_left _ _ _))
    fun u => NatTrans.ext (funext fun M => by
      have h := (E.actMap f).inv.naturality (Prod.mkHom (𝟙 M) u)
      rw [Functor.comp_map, Functor.comp_map, leftActionFunctor_map_right] at h
      refine h.trans (congrArg (fun t => _ ≫ t) ?_)
      exact (congrArg (fun t => (leftActionFunctor (E.act S')).map (Prod.mkHom t _))
        (CategoryTheory.Functor.map_id _ _)).trans (leftActionFunctor_map_right _ _ _))

/-- `f^!(M · (d ⊗ ω_S)) ≅ f^! M · (d ⊗ ω_{S'})`. -/
def pureMap (E : TensorDMod k D 𝒟) {S S' : 𝒜ᵒᵖ} (f : S ⟶ S') :
    pure E S ⋙ (Functor.whiskeringRight _ _ _).obj (E.obj.map f).toFunctor ≅
      pure E S' ⋙ (Functor.whiskeringLeft _ _ _).obj (D.map f).toFunctor :=
  have e : omegaAt E S ⋙ (E.obj.map f).toFunctor ≅ omegaAt E S' :=
    NatIso.ofComponents
      (fun d => @asIso _ _ _ _ ((E.dualizing.obj d).obj.map f) ((E.dualizing.obj d).property f))
      fun u => ((E.dualizing.map u).hom.naturality f).symm
  Functor.isoWhiskerLeft (omegaAt E S) (actionMapIso E f) ≪≫
    Functor.isoWhiskerRight e ((curriedAction (D.obj S') (E.obj.obj S')).flip ⋙
      (Functor.whiskeringLeft _ _ _).obj (D.map f).toFunctor)

/-- The categories `𝒟 ⊗ D-mod(S)` are determined by `𝒟`: between any two choices of them there are
equivalences compatible with the objects `d ⊗ ω_S`, the actions of `D-mod(S)` and the pullbacks. -/
theorem exists_equivalence (E E' : TensorDMod k D 𝒟) :
    ∃ e : ∀ S, E.obj.obj S ≌ E'.obj.obj S,
      (∀ S, Nonempty (omegaAt E S ⋙ (e S).functor ≅ omegaAt E' S)) ∧
      (∀ (S) (N : D.obj S), Nonempty (actionLeft (E.obj.obj S) N ⋙ (e S).functor ≅
        (e S).functor ⋙ actionLeft (E'.obj.obj S) N)) ∧
      ∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), Nonempty ((E.obj.map f).toFunctor ⋙ (e S').functor ≅
        (e S).functor ⋙ (E'.obj.map f).toFunctor) := by
  have h S := (E.isTensor S).exists_equivalence k (E'.isTensor S)
  choose e he hT using h
  have hP S := (E'.isTensor S).isLocallyPresentable
  refine ⟨e, fun S => ?_, fun S N => ?_, fun {S S'} f => ?_⟩
  · obtain ⟨t⟩ := hT S
    exact ⟨Functor.isoWhiskerLeft (omegaAt E S)
      (Functor.isoWhiskerRight (actionUnitNatIso (D.obj S) (E.obj.obj S)).symm (e S).functor) ≪≫
        Functor.isoWhiskerRight t ((evaluation _ _).obj (𝟙_ (D.obj S))) ≪≫
          Functor.isoWhiskerLeft (omegaAt E' S) (actionUnitNatIso (D.obj S) (E'.obj.obj S))⟩
  · obtain ⟨t⟩ := hT S
    exact nonempty_comp_iso (T₁ := pure E S) (T₁' := pure E' S) (E.isTensor S) (tensorLeft N)
      ((E.isCocontinuousBilinear S).1 N) ((E'.isCocontinuousBilinear S).1 N) (he S) (he S)
      (Functor.isoWhiskerLeft (omegaAt E S) (actionLeftIso N))
      (Functor.isoWhiskerLeft (omegaAt E' S) (actionLeftIso N)) t t
  · obtain ⟨t⟩ := hT S
    obtain ⟨t'⟩ := hT S'
    exact nonempty_comp_iso (E.isTensor S) (D.map f).toFunctor (E.isCocontinuousLinear f)
      (E'.isCocontinuousLinear f) (he S) (he S') (pureMap E f) (pureMap E' f) t t'

/-- Any two choices of `𝒟 ⊗ D-mod(S)` are equivalent. -/
theorem nonempty_equivalence (E E' : TensorDMod k D 𝒟) (S : 𝒜ᵒᵖ) :
    Nonempty (E.obj.obj S ≌ E'.obj.obj S) :=
  (exists_equivalence E E').elim fun e _ => ⟨e S⟩

/-- If the pullback of D-modules from `S` to `S'` is an equivalence, then so is the pullback from
`𝒟 ⊗ D-mod(S)` to `𝒟 ⊗ D-mod(S')`: test spaces with the same D-modules give the same category. -/
theorem isEquivalence_map (E : TensorDMod k D 𝒟) {S S' : 𝒜ᵒᵖ} (f : S ⟶ S')
    [(D.map f).toFunctor.IsEquivalence] [(D.map f).toFunctor.Additive]
    [(D.map f).toFunctor.Linear k] : (E.obj.map f).toFunctor.IsEquivalence := by
  let a : 𝒟 ≌ 𝒟 := .refl
  let b := (D.map f).toFunctor.asEquivalence
  have : a.functor.Additive := inferInstanceAs (𝟭 𝒟).Additive
  have : a.functor.Linear k := inferInstanceAs ((𝟭 𝒟).Linear k)
  have : b.functor.Additive := inferInstanceAs (D.map f).toFunctor.Additive
  have : b.functor.Linear k := inferInstanceAs ((D.map f).toFunctor.Linear k)
  have h := (E.isTensor S').precomp_equivalence a b
  have := h.isLocallyPresentable
  obtain ⟨e, he, ⟨t⟩⟩ := (E.isTensor S).exists_equivalence k h
  obtain ⟨i⟩ := (E.isTensor S).nonempty_iso_of_comp_iso k he (E.isCocontinuousLinear f)
    (t ≪≫ (pureMap E f).symm)
  exact Functor.isEquivalence_of_iso i

/-! ### The induced actions -/

section Induced

variable [∀ S : 𝒜ᵒᵖ, SymmetricCategory (D.obj S)] {Y Y₀ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}
  {A : UnitalMonoidalCrystal D Y} {E : TensorDMod k D 𝒟}
  (ρ : A.LocalLaxRanUnitalAction E) {deRham : (E.crystal Y).LaxSections ⥤ 𝒟}
  (adj : deRham ⊣ TensorDMod.ComplementaryLemmas.omega E Y)

/-- If every lax section is some `d ⊗ ω`, as for a curve with a single point, then the conditions
for the induced actions hold. -/
theorem isIso_counit_and_isIso_map [(TensorDMod.ComplementaryLemmas.omega E Y).IsEquivalence] :
    IsIso adj.counit ∧ ∀ (a : LaxGlobalSections A.cat) m, letI := ρ.sectionMonoidalAction
      IsIso (deRham.map (a ⊴ₗ adj.unit.app m)) := by
  refine ⟨inferInstance, fun a m => ?_⟩
  let := ρ.sectionMonoidalAction
  infer_instance

variable [IsIso adj.counit]
  (h : ∀ (a : LaxGlobalSections A.cat) m, letI := ρ.sectionMonoidalAction
    IsIso (deRham.map (a ⊴ₗ adj.unit.app m)))

/-- The section `a` acts by `a · d = C·c(Ran^untl, a · (d ⊗ ω))`. -/
theorem inducedPointwiseAction_obj (a : LaxGlobalSections A.cat) (d : 𝒟) :
    (ρ.inducedPointwiseAction adj h).actionObj a d =
      deRham.obj (ρ.sectionAction.obj (a, (TensorDMod.ComplementaryLemmas.omega E Y).obj d)) :=
  rfl

/-- For the convolution product, `a` acts as `t_! a`, and `(a ⋆ b) · d ≅ a · (b · d)`. -/
theorem inducedConvolutionAction_obj (t : Y₀ ⟶ Y)
    {tShriek : LaxGlobalSections (A.restrict t).cat ⥤ LaxGlobalSections A.cat}
    (adj' : tShriek ⊣ LaxGlobalSections.pullback t A.cat)
    {T : NonUnitalTensor (LaxGlobalSections (A.restrict t).cat)} (δ : T.Monoidal tShriek)
    (a b : LaxGlobalSections (A.restrict t).cat) (d : 𝒟) :
    let F := (ρ.inducedConvolutionAction adj h t adj' δ).act
    (F.obj a).obj d = (ρ.inducedPointwiseAction adj h).actionObj (tShriek.obj a) d ∧
      Nonempty ((F.obj ((T.prod.obj a).obj b)).obj d ≅ (F.obj a).obj ((F.obj b).obj d)) :=
  ⟨rfl, ⟨(((ρ.inducedConvolutionAction adj h t adj' δ).assoc.app a).app b).app d⟩⟩

end Induced

end Tensor

/-! ### Representations of a group, over a discrete set of points -/

noncomputable section Rep

/-- Sets as discrete categories. -/
def sets : (Type w)ᵒᵖᵒᵖ ⥤ Cat.{w, w} := unopUnop (Type w) ⋙ typeToCat

/-- Functors to a thin category that agree on objects are equal. -/
theorem functor_ext_thin {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    (hD : Quiver.IsThin D) {F F' : C ⥤ D} (h : ∀ c, F.obj c = F'.obj c) : F = F' :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- Discrete categories are thin. -/
theorem isThin_discrete (S : Type w) : Quiver.IsThin (Discrete S) := fun _ _ => inferInstance

variable (P : Type w)

/-- The unital Ran space of a discrete set `P`: its points over a set `S` are the non-empty
finite sets of maps from `S` to `P`. -/
abbrev ran : (Type w)ᵒᵖ ⥤ Cat.{w, w} :=
  yoneda.obj P ⋙ Prestack.nonemptyFiniteSubsetsPreord ⋙ preordToCat

variable {P}

/-- The finite set of maps from `S` to `P` that is a point of the Ran space. -/
def maps (i : Grothendieck (ran P)) : Set (i.base.unop ⟶ P) := i.fiber.1

/-- The subset `x(s)` of `P` that consists of the values at `s`. -/
def subsetAt (i : Grothendieck (ran P)) (s : i.base.unop) : Set P := {p | ∃ f ∈ maps i, f s = p}

theorem subsetAt_le {i j : Grothendieck (ran P)} (φ : i ⟶ j) (s : j.base.unop) :
    subsetAt i (φ.base.unop s) ⊆ subsetAt j s := by
  rintro p ⟨f, hf, rfl⟩
  exact ⟨φ.base.unop ≫ f, CategoryTheory.leOfHom
    (X := {s : Set (j.base.unop ⟶ P) // s.Finite ∧ s.Nonempty}) φ.fiber ⟨f, hf, rfl⟩, rfl⟩

theorem le_subsetAt {i j : Grothendieck (ran P)} (φ : i ⟶ j) (hφ : IsIso φ.fiber)
    (s : j.base.unop) : subsetAt j s ⊆ subsetAt i (φ.base.unop s) := by
  rintro p ⟨f, hf, rfl⟩
  obtain ⟨g, hg, rfl⟩ := CategoryTheory.leOfHom
    (X := {s : Set (j.base.unop ⟶ P) // s.Finite ∧ s.Nonempty}) (@inv _ _ _ _ φ.fiber hφ) hf
  exact ⟨g, hg, rfl⟩

/-- The disjoint union, over the elements `s` of `S`, of the groups of maps from `x(s)` to
`G`, as categories with one object. The maps are extended by `1` to `P`. -/
@[ext]
structure Loc (G : Type w) (i : Grothendieck (ran P)) where
  /-- The element `s` of `S`. -/
  pt : i.base.unop

variable (G : Type w) [Group G]

instance (i : Grothendieck (ran P)) : Category (Loc G i) where
  Hom s s' := {g : P → G // s = s' ∧ g.mulSupport ⊆ subsetAt i s.pt}
  id _ := ⟨1, rfl, by rw [Function.mulSupport_one]; exact Set.empty_subset _⟩
  comp g g' := ⟨g'.1 * g.1, g.2.1.trans g'.2.1,
    (Function.mulSupport_mul _ _).trans (Set.union_subset (g.2.1 ▸ g'.2.2) g.2.2)⟩
  id_comp _ := Subtype.ext (mul_one _)
  comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm

/-- For `x ⊆ x'`, the projection from the maps on `x'(s)` to the maps on `x(s)`. -/
def locMap {i j : Grothendieck (ran P)} (φ : i ⟶ j) : Loc G j ⥤ Loc G i where
  obj s := ⟨φ.base.unop s.pt⟩
  map {s _} g := ⟨(subsetAt i (φ.base.unop s.pt)).mulIndicator g.1, by rw [g.2.1],
    Set.mulSupport_mulIndicator_subset⟩
  map_id _ := Subtype.ext (Set.mulIndicator_one _ _)
  map_comp {_ _ _} g g' := Subtype.ext (by
    obtain rfl := g.2.1
    exact Set.mulIndicator_mul _ _ _)

/-- These categories and projections, as a functor of `(S, x)`. -/
def loc : (Grothendieck (ran P))ᵒᵖ ⥤ Cat.{w, w} where
  obj i := Cat.of (Loc G i.unop)
  map φ := (locMap G φ.unop).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g => heq_of_eq
    (Subtype.ext (Set.mulIndicator_eq_self.2 g.2.2)))
  map_comp φ ψ := Cat.ext (CategoryTheory.Functor.hext (fun _ => rfl) fun s _ _ => heq_of_eq
    (Subtype.ext ((Set.mulIndicator_mulIndicator _ _ _).trans (congrArg (Set.mulIndicator · _)
      (Set.inter_eq_left.2 (subsetAt_le ψ.unop (φ.unop.base.unop s.pt))))).symm))

/-- The projection to the elements of `S`. -/
def locProj : loc G ⟶ (Grothendieck.forget (ran P)).op ⋙ sets where
  app i := Functor.toCatHom
    { obj s := Discrete.mk s.pt
      map g := Discrete.eqToHom (congrArg Loc.pt g.2.1) }
  naturality _ i _ := Cat.ext (functor_ext_thin (isThin_discrete i.unop.base.unop) fun _ => rfl)

/-- The inclusion of the elements of `S`. -/
def locUnit : (Grothendieck.forget (ran P)).op ⋙ sets ⟶ loc G where
  app i := Functor.toCatHom
    { obj s := (⟨s.as⟩ : Loc G i.unop)
      map f := ⟨1, congrArg Loc.mk (Discrete.eq_of_hom f), by
        rw [Function.mulSupport_one]; exact Set.empty_subset _⟩
      map_comp _ _ := Subtype.ext (mul_one _).symm }
  naturality _ _ _ := Cat.ext (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq (Subtype.ext (Set.mulIndicator_one _ _).symm))

theorem locUnit_comp_locProj : locUnit (P := P) G ≫ locProj G = 𝟙 _ :=
  NatTrans.ext (funext fun i =>
    Cat.ext (functor_ext_thin (isThin_discrete i.unop.base.unop) fun _ => rfl))

variable (k : Type w) [Field k]

variable (P) in
/-- A unital monoidal crystal on the unital Ran space of a discrete set `P`, where the D-modules on
a set `S` are the families of vector spaces `(V_s)`: the families of representations of the groups
of maps from `x(s)` to `G`. For `x ⊆ x'`, the unit is inserted by the pullback of representations
along the projection of the groups. -/
def repCrystal : UnitalMonoidalCrystal (functors sets (ModuleCat.{w} k)) (ran P) :=
  functorCrystal sets (loc G) (locProj G) (ModuleCat.{w} k)

/-- Restriction of the maps to `x(s)`. -/
def locRestrict (i : Grothendieck (ran P)) (s : i.base.unop) :
    Loc G i ⥤ SingleObj (subsetAt i s → G) where
  obj _ := SingleObj.star _
  map g := fun p => g.1 p
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Over a set `S` with one element `s`, the crystal consists of the representations of the group of
maps from `x(s)` to `G`. -/
theorem nonempty_repCrystal_equivalence (i : Grothendieck (ran P)) (s : i.base.unop)
    (hs : ∀ t, t = s) : Nonempty ((repCrystal P G k).cat.obj i ≌
      _root_.Action (ModuleCat.{w} k) (subsetAt i s → G)) := by
  have hs' {t t' : Loc G i} (g : t ⟶ t') {p : P} (hp : p ∉ subsetAt i s) : g.1 p = 1 :=
    Function.notMem_mulSupport.1 fun h => hp (hs t.pt ▸ g.2.2 h)
  have : (locRestrict G i s).IsEquivalence :=
    { faithful := ⟨fun {t t' g g'} h => Subtype.ext (funext fun p => by
        by_cases hp : p ∈ subsetAt i s
        · exact congrFun h ⟨p, hp⟩
        · rw [hs' g hp, hs' g' hp])⟩
      full := ⟨fun {t t'} g => ⟨⟨Function.extend Subtype.val g 1,
        Loc.ext ((hs t.pt).trans (hs t'.pt).symm), fun p hp => by
          by_contra h
          refine hp (Function.extend_apply' _ _ _ ?_)
          rintro ⟨q, rfl⟩
          exact h (hs t.pt ▸ q.2)⟩,
        funext fun p => Subtype.val_injective.extend_apply g 1 p⟩⟩
      essSurj := ⟨fun _ => ⟨⟨s⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact ⟨(locRestrict G i s).asEquivalence.congrLeft.trans
    (Action.functorCategoryEquivalence _ _).symm⟩

end Rep

/-! ### Actions on the category of vector spaces -/

noncomputable section Vect

variable (k : Type w) [Field k]

/-- The tensor product of families of vector spaces preserves colimits in each variable. -/
theorem isCocontinuousBilinear_tensor (S : Type w) :
    IsCocontinuousBilinear k (curriedTensor (Discrete S ⥤ ModuleCat.{w} k)) := by
  have h := isCocontinuousBilinear_curriedTensor_moduleCat k
  refine ⟨fun M => ⟨⟨fun {N N' f g} => ?_⟩, ⟨fun {N N'} f r => ?_⟩, ⟨fun {J} _ => ?_⟩⟩,
    fun N => ⟨⟨fun {M M' f g} => ?_⟩, ⟨fun {M M'} f r => ?_⟩, ⟨fun {J} _ => ?_⟩⟩⟩
  · ext s : 2
    exact (h.1 (M.obj s)).1.map_add
  · ext s : 2
    exact (h.1 (M.obj s)).2.1.map_smul _ _
  · refine preservesColimitsOfShape_of_evaluation _ _ fun s => ?_
    have := (h.1 (M.obj s)).2.2
    exact (inferInstance : PreservesColimitsOfShape J
      ((evaluation _ _).obj s ⋙ tensorLeft (M.obj s)))
  · ext s : 2
    exact (h.2 (N.obj s)).1.map_add
  · ext s : 2
    exact (h.2 (N.obj s)).2.1.map_smul _ _
  · refine preservesColimitsOfShape_of_evaluation _ _ fun s => ?_
    have := (h.2 (N.obj s)).2.2
    exact (inferInstance : PreservesColimitsOfShape J
      ((evaluation _ _).obj s ⋙ tensorRight (N.obj s)))

/-- The category of vector spaces, where the D-modules on a set `S` are the families of vector
spaces `(V_s)`: its tensor product with them consists of the families as well, and `d ⊗ ω_S` is the
constant family `d`. -/
def vect : TensorDMod k (functors sets.{w} (ModuleCat.{w} k)) (ModuleCat.{w} k) where
  obj := functors sets (ModuleCat k)
  preadditive := inferInstance
  linear := inferInstance
  isCocontinuousLinear f := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstanceAs
    (PreservesColimitsOfSize.{w, w} ((Functor.whiskeringLeft _ _ (ModuleCat.{w} k)).obj
      (sets.map f.op).toFunctor))⟩
  act S := selfLeftAction ((functors sets (ModuleCat.{w} k)).obj S)
  isCocontinuousBilinear S := isCocontinuousBilinear_tensor k S.unop
  actMap f := NatIso.ofComponents
    (fun X => Functor.Monoidal.μIso ((functors sets (ModuleCat.{w} k)).map f).toFunctor X.1 X.2)
    fun g => μIso_naturality ((functors sets (ModuleCat.{w} k)).map f).toFunctor g
  isActionMap_actMap f :=
    ⟨Functor.OplaxMonoidal.associativity ((functors sets (ModuleCat.{w} k)).map f).toFunctor,
      Functor.OplaxMonoidal.left_unitality ((functors sets (ModuleCat.{w} k)).map f).toFunctor⟩
  actMap_id _ _ := IsEqToHom.eq ⟨rfl, rfl⟩ ⟨_, rfl⟩
  actMap_comp _ _ _ := IsEqToHom.eq ⟨rfl, rfl⟩
    (.comp ⟨_, rfl⟩ (.comp ⟨rfl, rfl⟩ (.comp (.map _ ⟨rfl, rfl⟩) ⟨_, rfl⟩)))
  dualizing := ObjectProperty.lift _
    { obj d :=
        { obj _ := (Functor.const _).obj d
          map _ := 𝟙 _
          map_id _ := IsEqToHom.eq ⟨rfl, rfl⟩ ⟨_, rfl⟩
          map_comp _ _ := IsEqToHom.eq ⟨rfl, rfl⟩
            (.comp ⟨_, rfl⟩ (.comp (.map _ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩)) }
      map f := ⟨fun _ => (Functor.const _).map f,
        fun _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩
      map_id _ := rfl
      map_comp _ _ := rfl } fun _ _ _ _ => inferInstanceAs (IsIso (𝟙 _))
  isTensor S := .of_iso
    (NatIso.ofComponents
      (fun d => NatIso.ofComponents
        (fun M => NatIso.ofComponents (fun s => β_ d (M.obj s))
          fun f => BraidedCategory.braiding_naturality_right d (M.map f))
        fun f => NatTrans.ext (funext fun s =>
          BraidedCategory.braiding_naturality_right d (f.app s)))
      fun f => NatTrans.ext (funext fun M => NatTrans.ext (funext fun s =>
        BraidedCategory.braiding_naturality_left f (M.obj s))))
    ((isDeligneKellyProduct_curriedTensor_moduleCat k).family_right k S.unop)

variable (P : Type w) (G : Type w) [Group G]

/-- The fibre functors: the representations of the groups of maps from `x(s)` to `G` act on the
category of vector spaces by the tensor product with their underlying vector spaces, a local
Ran-unital action. -/
def fibreAction : (repCrystal P G k).LocalRanUnitalAction (vect k) :=
  functorStrictAction sets (loc G) (locProj G) (ModuleCat.{w} k) (locUnit G)
    (locUnit_comp_locProj G)

/-- At an element `s` of `S`, the action on a family of vector spaces is the tensor product with the
underlying vector space of the representation. -/
theorem fibreAction_obj_obj (i : Grothendieck (ran P)) (a : (repCrystal P G k).cat.obj i)
    (m : ((vect k).crystal (ran P)).cat.obj i) (s : i.base.unop) :
    ((leftActionFunctor ((fibreAction k P G).act i)).obj (a, m)).obj ⟨s⟩ =
      a.obj (⟨s⟩ : Loc G i) ⊗ m.obj ⟨s⟩ :=
  rfl

end Vect

/-! ### A lax action that is not strict -/

noncomputable section Filtered

variable {P : Type w}

/-- The elements of `S` and the subsets of `P`, ordered by inclusion. -/
abbrev Filt (i : Grothendieck (ran P)) : Type w := Discrete i.base.unop × Set P

theorem isThin_filt (i : Grothendieck (ran P)) : Quiver.IsThin (Filt i) :=
  fun _ _ => inferInstanceAs (Subsingleton (_ × _))

/-- A transformation of functors to a thin category is invertible if there are morphisms
back. -/
theorem isIso_of_thin {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    (hD : Quiver.IsThin D) {F F' : C ⥤ D} (τ : F ⟶ F') (h : ∀ c, F'.obj c ⟶ F.obj c) : IsIso τ :=
  have (c : C) : IsIso (τ.app c) := ⟨h c, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  NatIso.isIso_of_isIso_app _

variable (P)

/-- These categories as a functor of `(S, x)`. -/
def filt : (Grothendieck (ran P))ᵒᵖ ⥤ Cat.{w, w} where
  obj i := Cat.of (Filt i.unop)
  map φ := ((Discrete.functor (Discrete.mk ∘ φ.unop.base.unop)).prod (𝟭 (Set P))).toCatHom
  map_id i := Cat.ext (functor_ext_thin (isThin_filt i.unop) fun _ => rfl)
  map_comp {_ _ i} _ _ := Cat.ext (functor_ext_thin (isThin_filt i.unop) fun _ => rfl)

/-- The projection to the elements of `S`. -/
def filtProj : filt P ⟶ (Grothendieck.forget (ran P)).op ⋙ sets where
  app i := (CategoryTheory.Prod.fst (Discrete i.unop.base.unop) (Set P)).toCatHom
  naturality _ i _ := Cat.ext (functor_ext_thin (isThin_discrete i.unop.base.unop) fun _ => rfl)

variable (k : Type w) [Field k]

/-- The functors from the subsets of `P` to vector spaces act on vector spaces by their values at
`x(s)`. For `x ⊆ x'` the structure map is the value at the inclusion `x(s) ⊆ x'(s)`. -/
def filtAction : (functorCrystal sets (filt P) (filtProj P)
    (ModuleCat.{w} k)).LocalLaxRanUnitalAction (vect k) :=
  functorAction sets (filt P) (filtProj P) (ModuleCat.{w} k)
    (fun i => Discrete.functor fun s => (⟨s⟩, subsetAt i s))
    (fun φ => Discrete.natTrans fun s => (𝟙 _, homOfLE (subsetAt_le φ s.as)))
    (fun i => functor_ext_thin (isThin_discrete i.base.unop) fun _ => rfl)
    (fun i => ⟨functor_ext_thin (isThin_filt i) fun _ => rfl,
      NatTrans.ext (funext fun _ => (isThin_filt i _ _).elim _ _)⟩)
    (fun {i _ _} _ _ => ⟨functor_ext_thin (isThin_filt i) fun _ => rfl,
      functor_ext_thin (isThin_filt i) fun _ => rfl,
      NatTrans.ext (funext fun _ => (isThin_filt i _ _).elim _ _)⟩)
    (fun {i _} _ => ⟨functor_ext_thin (isThin_discrete i.base.unop) fun _ => rfl,
      NatTrans.ext (funext fun _ => (isThin_discrete i.base.unop _ _).elim _ _)⟩)
    (fun {i _} φ hφ => isIso_of_thin (isThin_filt i) _ fun s =>
      (𝟙 _, homOfLE (le_subsetAt φ hφ s.as)))

/-- The inclusion of the vector spaces with basis `K` and `K'` is not invertible if `K'` is
larger than `K`. -/
theorem not_isIso_free_map {K K' : Set P} (h : K ≤ K') {b : P} (hb : b ∉ K) (hb' : b ∈ K') :
    ¬ IsIso ((Set.functorToTypes ⋙ ModuleCat.free k).map (homOfLE h)) := by
  classical
  intro _
  let f : Set.functorToTypes.obj K' ⟶ ModuleCat.of k k := ↾fun p => if p.1 = b then (1 : k) else 0
  have hf : ModuleCat.freeDesc f = 0 :=
    (cancel_epi ((Set.functorToTypes ⋙ ModuleCat.free k).map (homOfLE h))).1
      (ModuleCat.free_hom_ext fun p => (congrArg (ModuleCat.freeDesc f)
        (ModuleCat.free_map_apply (Set.functorToTypes.map (homOfLE h)) p)).trans
          ((ModuleCat.freeDesc_apply f _).trans (if_neg fun e : p.1 = b => hb (e ▸ p.2))))
  have h₁ := congrArg (fun g => g.hom (ModuleCat.freeMk ⟨b, hb'⟩)) hf
  have h₂ : (1 : k) = 0 := (if_pos rfl).symm.trans ((ModuleCat.freeDesc_apply f _).symm.trans h₁)
  exact one_ne_zero h₂

/-- If `P` has two elements, this lax action is not strict. -/
theorem not_isStrict_filtAction [Nontrivial P] : ¬ (filtAction P k).IsStrict := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne P
  intro h
  let S : (Type w)ᵒᵖ := .op PUnit
  let c (p : P) : S.unop ⟶ P := ↾fun _ => p
  let x : (ran P).obj S := (⟨{c a}, Set.finite_singleton _, Set.singleton_nonempty _⟩ :
    {s : Set (S.unop ⟶ P) // s.Finite ∧ s.Nonempty})
  let y : (ran P).obj S := (⟨{c a, c b}, Set.toFinite _, Set.insert_nonempty _ _⟩ :
    {s : Set (S.unop ⟶ P) // s.Finite ∧ s.Nonempty})
  let α : x ⟶ y := homOfLE (X := {s : Set (S.unop ⟶ P) // s.Finite ∧ s.Nonempty})
    (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  let φ := (Grothendieck.ι (ran P) S).map α
  let F : Set P ⥤ ModuleCat.{w} k := Set.functorToTypes ⋙ ModuleCat.free k
  have h₁ := (NatTrans.isIso_iff_isIso_app _).1 (h φ)
    (CategoryTheory.Prod.snd _ _ ⋙ F, 𝟙_ (Discrete PUnit ⥤ ModuleCat.{w} k))
  have h₂ : IsIso (F.map (homOfLE (subsetAt_le φ PUnit.unit)) ▷ 𝟙_ (ModuleCat.{w} k)) :=
    (NatTrans.isIso_iff_isIso_app _).1 h₁ (Discrete.mk PUnit.unit)
  rw [whiskerRight_id, isIso_comp_left_iff, isIso_comp_right_iff] at h₂
  refine not_isIso_free_map P k (subsetAt_le φ PUnit.unit) (b := b) ?_
    ⟨c b, Set.mem_insert_of_mem _ rfl, rfl⟩ h₂
  rintro ⟨f, hf, hb⟩
  obtain rfl : f = c a := hf
  exact hab hb

end Filtered

end ComplementaryLemmas.RanAction
