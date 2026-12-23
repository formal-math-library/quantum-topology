import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad
import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian.Structure
import Canon.AlgebraicTopology.Operad.Colored
import Mathlib.CategoryTheory.Core

/-!
# Tensor products of infinity-operads

Bifunctors of infinity-operads, over the smash product of finite pointed sets, and the universal
ones among them. With several variables they are the operations of a simplicial coloured operad
whose colours are the small infinity-operads.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace CategoryTheory.FinPointed

variable {I : Type} [DecidableEq I]

/-- The functor that puts an object at the place `i` of the family `a`. -/
def insertAt (i : I) (a : I → FinPointed) : FinPointed ⥤ (I → FinPointed) :=
  Functor.pi' fun j => if j = i then 𝟭 FinPointed else (Functor.const FinPointed).obj (a j)

/-- The functor `F` preserves finite coproducts in every variable, and its value at the constant
family `⟨1⟩` is isomorphic to `⟨1⟩`. -/
def IsSmashProductFunctor (F : (I → FinPointed) ⥤ FinPointed) : Prop :=
  Nonempty (F.obj (fun _ => of 1) ≅ of 1) ∧
    ∀ (i : I) (a : I → FinPointed), PreservesFiniteCoproducts (insertAt i a ⋙ F)

variable (I) in
/-- The groupoid of these functors, with all natural isomorphisms. -/
abbrev SmashProductFunctors : Type :=
  Core (ObjectProperty.FullSubcategory (IsSmashProductFunctor (I := I)))

/-- The evaluation of these functors at families of finite pointed sets. -/
def smashEvaluation : SmashProductFunctors I × (I → FinPointed) ⥤ FinPointed :=
  (Core.inclusion _ ⋙ ObjectProperty.ι _).prod (𝟭 _) ⋙ Prod.swap _ _ ⋙ evaluationUncurried _ _

end CategoryTheory.FinPointed

namespace SSet

namespace InfinityOperad

/-- The map `f` lies over the smash product of finite pointed sets and takes pairs of inert edges to
inert edges. -/
def IsBifunctor {O O' O'' : InfinityOperad.{u}} (f : O.toSSet ⊗ O'.toSSet ⟶ O''.toSSet) : Prop :=
  f ≫ O''.proj = (O.proj ⊗ₘ O'.proj) ≫ Preoperad.finPointedSmash ∧
    ∀ (e : O.toSSet _⦋1⦌) (e' : O'.toSSet _⦋1⦌), IsInertOver O.proj e → IsInertOver O'.proj e' →
      IsInertOver O''.proj (f.app _ (e, e'))

/-- The simplicial set of such maps from `O × O'` to `O''`. -/
def bifunctors (O O' O'' : InfinityOperad.{u}) :
    (relativeFunctorSpace ((O.proj ⊗ₘ O'.proj) ≫ Preoperad.finPointedSmash) O''.proj).Subcomplex :=
  edgePreservingFunctors _ _ (fun e => IsInertOver O.proj e.1 ∧ IsInertOver O'.proj e.2)
    (IsInertOver O''.proj)

/-- The bifunctor `f` is universal: for every infinity-operad `C`, composition with `f` is a
categorical equivalence from the algebras over `O''` in `C` to the bifunctors from `O × O'` to `C`.
-/
def IsTensorProduct {O O' O'' : InfinityOperad.{u}} (f : O.toSSet ⊗ O'.toSSet ⟶ O''.toSSet) :
    Prop :=
  ∃ hf : f ≫ O''.proj = (O.proj ⊗ₘ O'.proj) ≫ Preoperad.finPointedSmash, IsBifunctor f ∧
    ∀ C : InfinityOperad.{u}, ∃ θ : (operadAlgebras O''.proj C.proj : SSet.{u}) ⟶ bifunctors O O' C,
      θ ≫ (bifunctors O O' C).ι =
        (operadAlgebras O''.proj C.proj).ι ≫ relativeFunctorSpace.precomp f hf C.proj ∧
      IsCategoricalEquivalence θ

variable {I : Type} [DecidableEq I]

variable (I) in
/-- The nerve of the groupoid of smash product functors in the variables `I`. -/
abbrev smashFunctorsNerve : SSet.{u} :=
  uliftFunctor.obj (nerve (FinPointed.SmashProductFunctors I))

/-- The evaluation of smash product functors at the finite pointed sets below the objects of the
`O i`. -/
def multiEvaluation (O : I → InfinityOperad.{u}) :
    (∏ᶜ fun i => (O i).toSSet) ⊗ smashFunctorsNerve.{u} I ⟶ finPointedNerve.{u} where
  app n := ↾fun x => ULift.up (x.2.down.prod' (Functor.pi' fun i =>
    ((O i).proj.app n ((Pi.π (fun i => (O i).toSSet) i).app n x.1)).down) ⋙
      FinPointed.smashEvaluation)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => by
    have h : (fun i => (O i).proj.app _ ((Pi.π (fun i => (O i).toSSet) i).app _
        ((∏ᶜ fun i => (O i).toSSet).map f x.1))) = fun i => finPointedNerve.{u}.map f
          ((O i).proj.app _ ((Pi.π (fun i => (O i).toSSet) i).app _ x.1)) :=
      funext fun i => NatTrans.naturality_apply (Pi.π (fun i => (O i).toSSet) i ≫ (O i).proj) f x.1
    exact congrArg (fun g : I → finPointedNerve.{u}.obj _ => ULift.up
      (((smashFunctorsNerve.{u} I).map f x.2).down.prod' (Functor.pi' fun i => (g i).down) ⋙
        FinPointed.smashEvaluation)) h

/-- The simplicial set of operations from the family `O` to `O'`: smash product functors with a map
over them, from the product of the `O i` to `O'`, that takes families of inert edges to inert edges.
-/
def multimorphismSpace (O : I → InfinityOperad.{u}) (O' : InfinityOperad.{u}) :
    (pullback ((ihom (∏ᶜ fun i => (O i).toSSet)).map O'.proj)
      (curry (multiEvaluation O))).Subcomplex :=
  Subcomplex.largestWith _ 1 fun s =>
    ∀ e : (∏ᶜ fun i => (O i).toSSet) _⦋1⦌,
      (∀ i, IsInertOver (O i).proj ((Pi.π (fun i => (O i).toSSet) i).app _ e)) →
      IsInertOver O'.proj ((uncurry (yonedaEquiv.symm ((pullback.fst
        ((ihom (∏ᶜ fun i => (O i).toSSet)).map O'.proj) (curry (multiEvaluation O))).app _
          s))).app _ (e, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))

/-- The smash product functor below an operation. -/
def multimorphismSpace.proj (O : I → InfinityOperad.{u}) (O' : InfinityOperad.{u}) :
    (multimorphismSpace O O' : SSet.{u}) ⟶ smashFunctorsNerve.{u} I :=
  (multimorphismSpace O O').ι ≫ pullback.snd _ _

end InfinityOperad

/-- The map `f` lies over the finite pointed sets and takes inert edges to inert edges. -/
def IsOperadMap {A B : SSet.{u}} (p : A ⟶ finPointedNerve.{u}) (q : B ⟶ finPointedNerve.{u})
    (f : A ⟶ B) : Prop :=
  f ≫ q = p ∧ ∀ e, IsInertOver p e → IsInertOver q (f.app _ e)

end SSet


section SimplicialColoredOperad

attribute [local instance 2000] Classical.decEq

namespace CategoryTheory.FinPointed

/-- The composite of `F` with the functors `G j`, in the variables of all the `G j`. -/
def sigmaComp {J : Type} {I : J → Type} (F : (J → FinPointed) ⥤ FinPointed)
    (G : ∀ j, (I j → FinPointed) ⥤ FinPointed) : ((Σ j, I j) → FinPointed) ⥤ FinPointed :=
  Functor.pi' (fun j => Functor.pi' (fun i => Pi.eval (fun _ => FinPointed) ⟨j, i⟩) ⋙ G j) ⋙ F

end CategoryTheory.FinPointed


section Plumbing

namespace CategoryTheory.FinPointed.Aux

/-- Relabelling of the places of a family. -/
def relabelFunctor {I I' : Type} (e : I ≃ I') : (I → FinPointed) ⥤ (I' → FinPointed) :=
  Functor.pi' fun i' => Pi.eval (fun _ => FinPointed) (e.symm i')

theorem insertAt_comp_eval_self {I : Type} [DecidableEq I] (i : I) (a : I → FinPointed) :
    Nonempty (insertAt i a ⋙ Pi.eval (fun _ => FinPointed) i ≅ 𝟭 FinPointed) :=
  ⟨Functor.pi'CompEval _ i ≪≫ eqToIso (if_pos rfl)⟩

theorem insertAt_comp_eval_of_ne {I : Type} [DecidableEq I] {i j : I} (h : j ≠ i)
    (a : I → FinPointed) :
    Nonempty (insertAt i a ⋙ Pi.eval (fun _ => FinPointed) j ≅ (Functor.const _).obj (a j)) :=
  ⟨Functor.pi'CompEval _ j ≪≫ eqToIso (if_neg h)⟩

theorem preservesFiniteCoproducts_of_nonempty_iso {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : Nonempty (F ≅ G)) [PreservesFiniteCoproducts F] :
    PreservesFiniteCoproducts G :=
  ⟨fun _ => preservesColimitsOfShape_of_natIso e.some⟩

theorem isSmashProductFunctor_eval_punit :
    IsSmashProductFunctor (Pi.eval (fun _ : PUnit => FinPointed) PUnit.unit) :=
  ⟨⟨Iso.refl _⟩, fun i a => by
    obtain rfl : i = PUnit.unit := rfl
    exact preservesFiniteCoproducts_of_nonempty_iso
      (F := 𝟭 FinPointed) ⟨(insertAt_comp_eval_self _ a).some.symm⟩⟩

theorem isSmashProductFunctor_relabel {I I' : Type} (e : I ≃ I')
    {F : (I' → FinPointed) ⥤ FinPointed} (hF : IsSmashProductFunctor F) :
    IsSmashProductFunctor (relabelFunctor e ⋙ F) := by
  refine ⟨hF.1, fun i a => ?_⟩
  have := hF.2 (e i) fun i' => a (e.symm i')
  refine preservesFiniteCoproducts_of_nonempty_iso
    (F := insertAt (e i) (fun i' => a (e.symm i')) ⋙ F)
    ⟨(Functor.isoWhiskerRight (NatIso.pi' (F := insertAt i a ⋙ relabelFunctor e)
      (G := insertAt (e i) (fun i' => a (e.symm i'))) fun i' => ?_) F).symm⟩
  refine (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.pi'CompEval _ i')).symm.trans ?_
  change insertAt i a ⋙ Pi.eval (fun _ => FinPointed) (e.symm i') ≅ _
  by_cases h : i' = e i
  · subst h
    rw [e.symm_apply_apply]
    exact (insertAt_comp_eval_self i a).some ≪≫ (insertAt_comp_eval_self (e i) _).some.symm
  · have h' : e.symm i' ≠ i := fun h'' => h (by rw [← h'', e.apply_symm_apply])
    exact (insertAt_comp_eval_of_ne h' a).some ≪≫
      (insertAt_comp_eval_of_ne h (fun i' => a (e.symm i'))).some.symm

theorem insertAt_sigma_comp_restrict_self {J : Type} {I : J → Type} [DecidableEq (Σ j, I j)]
    [∀ j, DecidableEq (I j)] (j : J) (i₀ : I j) (a : (Σ j, I j) → FinPointed) :
    Nonempty (insertAt ⟨j, i₀⟩ a ⋙ Functor.pi' (fun i => Pi.eval (fun _ => FinPointed) ⟨j, i⟩) ≅
      insertAt i₀ fun i => a ⟨j, i⟩) := by
  refine ⟨NatIso.pi' fun i => (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.pi'CompEval _ i)) ≪≫ ?_⟩
  change insertAt ⟨j, i₀⟩ a ⋙ Pi.eval (fun _ => FinPointed) ⟨j, i⟩ ≅ _
  by_cases h : i = i₀
  · subst h
    exact (insertAt_comp_eval_self _ a).some ≪≫ (insertAt_comp_eval_self i _).some.symm
  · have h' : (⟨j, i⟩ : Σ j, I j) ≠ ⟨j, i₀⟩ := fun h'' => h (eq_of_heq (Sigma.mk.inj h'').2)
    exact (insertAt_comp_eval_of_ne h' a).some ≪≫
      (insertAt_comp_eval_of_ne h (fun i => a ⟨j, i⟩)).some.symm

theorem insertAt_sigma_comp_restrict_of_ne {J : Type} {I : J → Type} [DecidableEq (Σ j, I j)]
    {j j₀ : J} (h : j ≠ j₀) (i₀ : I j₀) (a : (Σ j, I j) → FinPointed) :
    Nonempty (insertAt ⟨j₀, i₀⟩ a ⋙ Functor.pi' (fun i => Pi.eval (fun _ => FinPointed) ⟨j, i⟩) ≅
      (Functor.const _).obj fun i => a ⟨j, i⟩) :=
  ⟨NatIso.pi' fun i => (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.pi'CompEval _ i)) ≪≫
      (insertAt_comp_eval_of_ne (fun h' => h (congrArg Sigma.fst h')) a).some⟩

theorem isSmashProductFunctor_sigmaComp {J : Type} {I : J → Type}
    {F : (J → FinPointed) ⥤ FinPointed} {G : ∀ j, (I j → FinPointed) ⥤ FinPointed}
    (hF : IsSmashProductFunctor F) (hG : ∀ j, IsSmashProductFunctor (G j)) :
    IsSmashProductFunctor (sigmaComp F G) := by
  refine ⟨⟨F.mapIso (Pi.isoMk fun j => (hG j).1.some) ≪≫ hF.1.some⟩, fun q a => ?_⟩
  obtain ⟨j₀, i₀⟩ := q
  let b : J → FinPointed := fun j => (G j).obj fun i => a ⟨j, i⟩
  have := (hG j₀).2 i₀ fun i => a ⟨j₀, i⟩
  have := hF.2 j₀ b
  refine preservesFiniteCoproducts_of_nonempty_iso
    (F := (insertAt i₀ (fun i => a ⟨j₀, i⟩) ⋙ G j₀) ⋙ insertAt j₀ b ⋙ F) ⟨?_⟩
  change ((insertAt i₀ (fun i => a ⟨j₀, i⟩) ⋙ G j₀) ⋙ insertAt j₀ b) ⋙ F ≅
    (insertAt ⟨j₀, i₀⟩ a ⋙ Functor.pi' fun j =>
      Functor.pi' (fun i => Pi.eval (fun _ => FinPointed) ⟨j, i⟩) ⋙ G j) ⋙ F
  refine (Functor.isoWhiskerRight (NatIso.pi' fun j => ?_) F).symm
  refine (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.pi'CompEval _ j) ≪≫
    (Functor.associator _ _ _).symm).trans (Iso.trans ?_ (Functor.associator _ _ _).symm)
  by_cases h : j = j₀
  · subst h
    exact Functor.isoWhiskerRight (insertAt_sigma_comp_restrict_self j i₀ a).some (G j) ≪≫
      (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft _ (insertAt_comp_eval_self j b).some.symm
  · exact Functor.isoWhiskerRight (insertAt_sigma_comp_restrict_of_ne h i₀ a).some (G j) ≪≫
      Functor.constComp _ _ _ ≪≫
        (Iso.refl _ : _ ≅ (insertAt i₀ (fun i => a ⟨j₀, i⟩) ⋙ G j₀) ⋙
          (Functor.const _).obj (b j)) ≪≫
        Functor.isoWhiskerLeft _ (insertAt_comp_eval_of_ne h b).some.symm

/-- The composite `sigmaComp F G` as a functor in `F` and the `G j`. -/
def sigmaCompFunctor (J : Type) (I : J → Type) :
    ((J → FinPointed) ⥤ FinPointed) × (∀ j, (I j → FinPointed) ⥤ FinPointed) ⥤
      (((Σ j, I j) → FinPointed) ⥤ FinPointed) where
  obj p := sigmaComp p.1 p.2
  map {p p'} f :=
    { app := fun x => f.1.app _ ≫ p'.1.map fun j => (f.2 j).app fun i => x ⟨j, i⟩
      naturality := fun x y g => by
        change p.1.map _ ≫ f.1.app _ ≫ p'.1.map _ = (f.1.app _ ≫ p'.1.map _) ≫ p'.1.map _
        rw [f.1.naturality_assoc, Category.assoc]
        refine congrArg (f.1.app _ ≫ ·) ((p'.1.map_comp _ _).symm.trans
          (Eq.trans (congrArg p'.1.map ?_) (p'.1.map_comp _ _)))
        funext j
        exact (f.2 j).naturality _ }
  map_id p := NatTrans.ext <| funext fun _ => (Category.id_comp _).trans (p.1.map_id _)
  map_comp {X Y Z} f g := NatTrans.ext <| funext fun x => by
    change (f.1 ≫ g.1).app _ ≫ _ = (f.1.app _ ≫ _) ≫ (g.1.app _ ≫ _)
    exact (Category.assoc _ _ _).trans (congrArg (f.1.app _ ≫ ·)
      ((congrArg (g.1.app _ ≫ ·) (Z.1.map_comp _ _)).trans (g.1.naturality_assoc _ _).symm))

end CategoryTheory.FinPointed.Aux

end Plumbing

namespace CategoryTheory.FinPointed.SmashProductFunctors

/-- The composite of smash product functors, as a functor. -/
def comp (J : Type) (I : J → Type) :
    SmashProductFunctors J × (∀ j, SmashProductFunctors (I j)) ⥤
      SmashProductFunctors (Σ j, I j) :=
  Core.functorToCore (ObjectProperty.lift _ (((Core.inclusion _ ⋙ ObjectProperty.ι _).prod
    (Functor.pi fun _ => Core.inclusion _ ⋙ ObjectProperty.ι _)) ⋙ Aux.sigmaCompFunctor J I)
      fun p => Aux.isSmashProductFunctor_sigmaComp p.1.of.property fun j =>
        (p.2 j).of.property)

/-- Relabelling of the variables of a smash product functor. -/
def relabel {I I' : Type} (e : I ≃ I') : SmashProductFunctors I' ⥤ SmashProductFunctors I :=
  Core.functorToCore (ObjectProperty.lift _ (Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (Aux.relabelFunctor e))
      fun F => Aux.isSmashProductFunctor_relabel e F.of.property)

/-- The smash product functor of one variable that takes a family to its member. -/
def unit : SmashProductFunctors PUnit :=
  ⟨⟨Pi.eval _ PUnit.unit, Aux.isSmashProductFunctor_eval_punit⟩⟩

end CategoryTheory.FinPointed.SmashProductFunctors


section Plumbing

namespace CategoryTheory.FinPointed.Aux

theorem smashEvaluation_comp {C D : Type*} [Category C] [Category D] {J : Type} {I : J → Type}
    (A : C ⥤ D) (T : D ⥤ SmashProductFunctors J) (U : ∀ j, D ⥤ SmashProductFunctors (I j))
    (P : ∀ j, I j → C ⥤ FinPointed) :
    (A ⋙ T).prod' (Functor.pi' fun j => (A ⋙ U j).prod' (Functor.pi' (P j)) ⋙ smashEvaluation) ⋙
        smashEvaluation =
      (A ⋙ T.prod' (Functor.pi' U) ⋙ SmashProductFunctors.comp J I).prod'
        (Functor.pi' fun q : Σ j, I j => P q.1 q.2) ⋙ smashEvaluation := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  refine ((congrArg (· ≫ _) ((T.obj (A.obj a)).of.obj.map_comp _ _)).trans
    ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((T.map (A.map f)).iso.hom.hom.naturality _)))).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem smashProductFunctors_hom_ext {I : Type} [DecidableEq I] {F G : SmashProductFunctors I}
    {f g : F ⟶ G} (h : ∀ x, f.iso.hom.hom.app x = g.iso.hom.hom.app x) : f = g :=
  Core.hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext h)))

/-- The inclusion of the smash product functors in all functors. -/
abbrev smashProductFunctorsIncl (I : Type) [DecidableEq I] :
    SmashProductFunctors I ⥤ ((I → FinPointed) ⥤ FinPointed) :=
  Core.inclusion _ ⋙ ObjectProperty.ι _

theorem smashProductFunctors_functor_ext {C : Type*} [Category C] {I : Type} [DecidableEq I]
    {F G : C ⥤ SmashProductFunctors I}
    (h : F ⋙ smashProductFunctorsIncl I = G ⋙ smashProductFunctorsIncl I) : F = G := by
  have inj : ∀ A B : SmashProductFunctors I,
      (smashProductFunctorsIncl I).obj A = (smashProductFunctorsIncl I).obj B → A = B := by
    rintro ⟨⟨A, hA⟩⟩ ⟨⟨B, hB⟩⟩ h
    change A = B at h
    subst h
    rfl
  have hobj : ∀ a, F.obj a = G.obj a := fun a => inj _ _ (Functor.congr_obj h a)
  refine Functor.hext hobj fun a b f => ?_
  have key : ∀ {A A' B B' : SmashProductFunctors I} (f : A ⟶ B) (g : A' ⟶ B'), A = A' → B = B' →
      HEq ((smashProductFunctorsIncl I).map f) ((smashProductFunctorsIncl I).map g) →
        HEq f g := by
    rintro A A' B B' f g rfl rfl hfg
    exact heq_of_eq (smashProductFunctors_hom_ext fun x =>
      congrArg (fun t => NatTrans.app t x) (eq_of_heq hfg))
  exact key _ _ (hobj a) (hobj b) (Functor.hcongr_hom h f)

/-- For every object of `C` the composite of the value of `T` with those of the `Q j`. -/
def blockComp {C D : Type*} [Category C] [Category D] {J : Type}
    (T : C ⥤ ((J → FinPointed) ⥤ FinPointed)) (Q : J → C ⥤ (D ⥤ FinPointed)) :
    C ⥤ (D ⥤ FinPointed) where
  obj a := Functor.pi' (fun j => (Q j).obj a) ⋙ T.obj a
  map {a b} g :=
    { app := fun x => (T.map g).app _ ≫ (T.obj b).map fun j => ((Q j).map g).app x
      naturality := fun x y h => by
        change (T.obj a).map _ ≫ (T.map g).app _ ≫ (T.obj b).map _ =
          ((T.map g).app _ ≫ (T.obj b).map _) ≫ (T.obj b).map _
        rw [(T.map g).naturality_assoc, Category.assoc]
        refine congrArg ((T.map g).app _ ≫ ·) (((T.obj b).map_comp _ _).symm.trans
          (Eq.trans (congrArg (T.obj b).map ?_) ((T.obj b).map_comp _ _)))
        funext j
        exact ((Q j).map g).naturality h }
  map_id a := NatTrans.ext <| funext fun x => by
    change (T.map (𝟙 a)).app _ ≫ (T.obj a).map (fun j => ((Q j).map (𝟙 a)).app x) = 𝟙 _
    simp only [Functor.map_id, NatTrans.id_app]
    exact (Category.id_comp _).trans ((T.obj a).map_id _)
  map_comp {a b c} f g := NatTrans.ext <| funext fun x => by
    change (T.map (f ≫ g)).app _ ≫ (T.obj c).map (fun j => ((Q j).map (f ≫ g)).app x) =
      ((T.map f).app _ ≫ (T.obj b).map _) ≫ ((T.map g).app _ ≫ (T.obj c).map _)
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    refine congrArg ((T.map f).app _ ≫ ·) ?_
    exact (congrArg (_ ≫ ·) ((T.obj c).map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((T.map g).naturality _).symm).trans (Category.assoc _ _ _)))

end CategoryTheory.FinPointed.Aux

namespace SSet.InfinityOperad.Aux

open Opposite

variable {I : Type}

theorem mem_largestWith_of_forall {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {m : SimplexCategory}
    {s : X.obj (op m)} (h : ∀ g : ⦋n⦌ ⟶ m, R (X.map g.op s)) :
    s ∈ (Subcomplex.largestWith X n R).obj (op m) := by
  let A : X.Subcomplex :=
    { obj := fun U => {t | ∀ g : ⦋n⦌ ⟶ U.unop, R (X.map g.op t)}
      map := fun {U V} f t ht g => by
        have := ht (g ≫ f.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this }
  have hA : A ∈ Set.ofPred fun B : X.Subcomplex => ∀ t ∈ B.obj (op ⦋n⦌), R t := fun t ht => by
    simpa only [op_id, Functor.map_id_apply] using ht (𝟙 _)
  exact (le_sSup hA : A ≤ Subcomplex.largestWith X n R) (op m) h

theorem of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {s : X _⦋n⦌}
    (h : s ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R s := by
  rw [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at h
  obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h
  exact hA s hs

theorem uncurry_face_app (X : I → InfinityOperad.{u}) (Y : InfinityOperad.{u})
    {m : SimplexCategory} (s : (pullback ((ihom (∏ᶜ fun i => (X i).toSSet)).map Y.proj)
      (curry (multiEvaluation X))).obj (op m)) (β : ⦋1⦌ ⟶ m)
    (e : (∏ᶜ fun i => (X i).toSSet) _⦋1⦌) :
    (uncurry (yonedaEquiv.symm ((pullback.fst ((ihom (∏ᶜ fun i => (X i).toSSet)).map Y.proj)
      (curry (multiEvaluation X))).app _ ((pullback ((ihom (∏ᶜ fun i => (X i).toSSet)).map Y.proj)
        (curry (multiEvaluation X))).map β.op s)))).app _ (e, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      (uncurry (yonedaEquiv.symm s ≫ pullback.fst _ _)).app _
        (e, yonedaEquiv (SSet.stdSimplex.map β)) := by
  rw [NatTrans.naturality_apply, ← yonedaEquiv_symm_naturality_left, uncurry_natural_left]
  have : yonedaEquiv.symm ((pullback.fst ((ihom (∏ᶜ fun i => (X i).toSSet)).map Y.proj)
      (curry (multiEvaluation X))).app _ s) = yonedaEquiv.symm s ≫ pullback.fst _ _ := by
    rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [this]
  rfl

theorem mem_multimorphismSpace_iff (X : I → InfinityOperad.{u}) (Y : InfinityOperad.{u})
    {m : SimplexCategory} (s : (pullback ((ihom (∏ᶜ fun i => (X i).toSSet)).map Y.proj)
      (curry (multiEvaluation X))).obj (op m)) :
    s ∈ (multimorphismSpace X Y).obj (op m) ↔
      ∀ (e : (∏ᶜ fun i => (X i).toSSet) _⦋1⦌) (α : (SSet.stdSimplex.obj m : SSet.{u}) _⦋1⦌),
        (∀ i, IsInertOver (X i).proj ((Pi.π (fun i => (X i).toSSet) i).app _ e)) →
          IsInertOver Y.proj ((uncurry (yonedaEquiv.symm s ≫ pullback.fst _ _)).app _ (e, α)) := by
  constructor
  · intro hs e α he
    have h := of_mem_largestWith ((multimorphismSpace X Y).map
      (stdSimplex.objEquiv α).op hs) e he
    rwa [uncurry_face_app, yonedaEquiv_map, Equiv.symm_apply_apply] at h
  · intro h
    refine mem_largestWith_of_forall fun β e he => ?_
    rw [uncurry_face_app]
    exact h e _ he

theorem yonedaEquiv_symm_app_eq {A B : SSet.{u}} (g : A ⟶ B) {m : SimplexCategory}
    (s : A.obj (op m)) : yonedaEquiv.symm (g.app _ s) = yonedaEquiv.symm s ≫ g :=
  ((Equiv.eq_symm_apply yonedaEquiv).2
    ((yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))).symm

/-- A simplex of the space of operations from the family `X` to `Y`, written as a map out of the
product with the standard simplex. -/
@[ext]
structure MulSimplex (X : I → InfinityOperad.{u}) (Y : InfinityOperad.{u}) (m : SimplexCategory)
    where
  /-- The map. -/
  hom : (∏ᶜ fun i => (X i).toSSet) ⊗ SSet.stdSimplex.obj m ⟶ Y.toSSet
  /-- The smash product functors below it. -/
  fn : ComposableArrows (FinPointed.SmashProductFunctors I) m.len
  comm : hom ≫ Y.proj = ((∏ᶜ fun i => (X i).toSSet) ◁
    yonedaEquiv.symm (ULift.up fn : (smashFunctorsNerve.{u} I).obj (op m))) ≫ multiEvaluation X
  inert : ∀ (e : (∏ᶜ fun i => (X i).toSSet) _⦋1⦌) (α : (SSet.stdSimplex.obj m : SSet.{u}) _⦋1⦌),
    (∀ i, IsInertOver (X i).proj ((Pi.π (fun i => (X i).toSSet) i).app _ e)) →
      IsInertOver Y.proj (hom.app _ (e, α))

/-- The maps `g j` together, over `D`. -/
def compIn {J : Type} {I : J → Type} {X : ∀ j, I j → SSet.{u}} {Y : J → SSet.{u}} (D : SSet.{u})
    (g : ∀ j, (∏ᶜ X j) ⊗ D ⟶ Y j) : (∏ᶜ fun p : Σ j, I j => X p.1 p.2) ⊗ D ⟶ (∏ᶜ Y) ⊗ D :=
  lift (Pi.lift fun j => (Pi.lift fun i => Pi.π (fun p : Σ j, I j => X p.1 p.2) ⟨j, i⟩) ▷ D ≫ g j)
    (snd _ _)

@[reassoc]
theorem compIn_fst_π {J : Type} {I : J → Type} {X : ∀ j, I j → SSet.{u}} {Y : J → SSet.{u}}
    (D : SSet.{u}) (g : ∀ j, (∏ᶜ X j) ⊗ D ⟶ Y j) (j : J) :
    compIn D g ≫ fst _ D ≫ Pi.π Y j =
      ((Pi.lift fun i => Pi.π (fun p : Σ j, I j => X p.1 p.2) ⟨j, i⟩) ▷ D) ≫ g j := by
  simp only [compIn, lift_fst_assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]

@[reassoc]
theorem compIn_snd {J : Type} {I : J → Type} {X : ∀ j, I j → SSet.{u}} {Y : J → SSet.{u}}
    (D : SSet.{u}) (g : ∀ j, (∏ᶜ X j) ⊗ D ⟶ Y j) :
    compIn D g ≫ snd _ D = snd _ D := by
  simp only [compIn, lift_snd]

theorem compIn_assoc {K : Type} {J : K → Type} {I : ∀ k, J k → Type}
    {W : ∀ k j, I k j → SSet.{u}} {X : ∀ k, J k → SSet.{u}} {Y : K → SSet.{u}} (D : SSet.{u})
    (φ : ∀ k j, (∏ᶜ W k j) ⊗ D ⟶ X k j) (χ : ∀ k, (∏ᶜ X k) ⊗ D ⟶ Y k)
    (R : (∏ᶜ fun p : Σ k, Σ j, I k j => W p.1 p.2.1 p.2.2) ⟶
      ∏ᶜ fun q : Σ q : Σ k, J k, I q.1 q.2 => W q.1.1 q.1.2 q.2)
    (hR : ∀ k j i, R ≫ Pi.π (fun q : Σ q : Σ k, J k, I q.1 q.2 => W q.1.1 q.1.2 q.2)
      ⟨⟨k, j⟩, i⟩ = Pi.π (fun p : Σ k, Σ j, I k j => W p.1 p.2.1 p.2.2) ⟨k, j, i⟩) :
    compIn D (fun k => compIn D (φ k) ≫ χ k) =
      (R ▷ D) ≫ compIn D (fun q : Σ k, J k => φ q.1 q.2) ≫ compIn D χ := by
  apply CartesianMonoidalCategory.hom_ext
  · refine Pi.hom_ext _ _ fun k => ?_
    simp only [Category.assoc]
    rw [compIn_fst_π, compIn_fst_π]
    have key : ((Pi.lift fun j => Pi.π (fun p : Σ k, Σ j, I k j => W p.1 p.2.1 p.2.2) ⟨k, j⟩) ▷ D) ≫
        compIn D (φ k) = (R ▷ D) ≫ compIn D (fun q : Σ k, J k => φ q.1 q.2) ≫
            ((Pi.lift fun j => Pi.π (fun q : Σ k, J k => X q.1 q.2) ⟨k, j⟩) ▷ D) := by
      apply CartesianMonoidalCategory.hom_ext
      · refine Pi.hom_ext _ _ fun j => ?_
        simp only [Category.assoc]
        rw [compIn_fst_π, whiskerRight_fst_assoc, Pi.lift_π, compIn_fst_π]
        simp only [← Category.assoc, ← comp_whiskerRight]
        refine congrArg (fun t => t ▷ D ≫ φ k j) (Pi.hom_ext _ _ fun i => ?_)
        simp only [Category.assoc, Pi.lift_π]
        exact (hR k j i).symm
      · simp only [Category.assoc, compIn_snd, whiskerRight_snd]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ χ k) key).trans
      (by simp only [Category.assoc]))
  · simp only [Category.assoc, compIn_snd, whiskerRight_snd]

theorem compIn_relabel_inner {J : Type} {I I' : J → Type} {X : ∀ j, I j → SSet.{u}}
    {Y : J → SSet.{u}} (D : SSet.{u}) (e : ∀ j, I' j ≃ I j) (g : ∀ j, (∏ᶜ X j) ⊗ D ⟶ Y j)
    (Rj : ∀ j, (∏ᶜ fun i' => X j (e j i')) ⟶ ∏ᶜ X j)
    (hRj : ∀ j i', Rj j ≫ Pi.π (X j) (e j i') = Pi.π (fun i' => X j (e j i')) i')
    (R : (∏ᶜ fun p : Σ j, I' j => X p.1 (e p.1 p.2)) ⟶ ∏ᶜ fun p : Σ j, I j => X p.1 p.2)
    (hR : ∀ j i', R ≫ Pi.π (fun p : Σ j, I j => X p.1 p.2) ⟨j, e j i'⟩ =
      Pi.π (fun p : Σ j, I' j => X p.1 (e p.1 p.2)) ⟨j, i'⟩) :
    compIn D (fun j => (Rj j ▷ D) ≫ g j) = (R ▷ D) ≫ compIn D g := by
  apply CartesianMonoidalCategory.hom_ext
  · refine Pi.hom_ext _ _ fun j => ?_
    simp only [Category.assoc]
    rw [compIn_fst_π, compIn_fst_π]
    simp only [← Category.assoc, ← comp_whiskerRight]
    refine congrArg (fun t => t ▷ D ≫ g j) (Pi.hom_ext _ _ fun i => ?_)
    obtain ⟨i', rfl⟩ := (e j).surjective i
    simp only [Category.assoc]
    rw [hRj, Pi.lift_π, Pi.lift_π]
    exact (hR j i').symm
  · simp only [Category.assoc, compIn_snd, whiskerRight_snd]

theorem compIn_relabel_outer {J J' : Type} {I : J → Type} {X : ∀ j, I j → SSet.{u}}
    {Y : J → SSet.{u}} (D : SSet.{u}) (e : J' ≃ J) (g : ∀ j, (∏ᶜ X j) ⊗ D ⟶ Y j)
    (S : (∏ᶜ fun j' => Y (e j')) ⟶ ∏ᶜ Y)
    (hS : ∀ j', S ≫ Pi.π Y (e j') = Pi.π (fun j' => Y (e j')) j')
    (R : (∏ᶜ fun p : Σ j', I (e j') => X (e p.1) p.2) ⟶ ∏ᶜ fun p : Σ j, I j => X p.1 p.2)
    (hR : ∀ j' i, R ≫ Pi.π (fun p : Σ j, I j => X p.1 p.2) ⟨e j', i⟩ =
      Pi.π (fun p : Σ j', I (e j') => X (e p.1) p.2) ⟨j', i⟩) :
    compIn D (fun j' => g (e j')) ≫ (S ▷ D) = (R ▷ D) ≫ compIn D g := by
  apply CartesianMonoidalCategory.hom_ext
  · refine Pi.hom_ext _ _ fun j => ?_
    obtain ⟨j', rfl⟩ := e.surjective j
    simp only [Category.assoc]
    rw [whiskerRight_fst_assoc, hS, compIn_fst_π, compIn_fst_π]
    simp only [← Category.assoc, ← comp_whiskerRight]
    refine congrArg (fun t => t ▷ D ≫ g (e j')) (Pi.hom_ext _ _ fun i => ?_)
    simp only [Category.assoc]
    rw [Pi.lift_π, Pi.lift_π]
    exact (hR j' i).symm
  · simp only [Category.assoc, compIn_snd, whiskerRight_snd]

theorem whiskerLeft_compIn {J : Type} {I : J → Type} {X : ∀ j, I j → SSet.{u}}
    {Y : J → SSet.{u}} {D D' : SSet.{u}} (f : D' ⟶ D) (g : ∀ j, (∏ᶜ X j) ⊗ D ⟶ Y j) :
    (_ ◁ f) ≫ compIn D g = compIn D' (fun j => (_ ◁ f) ≫ g j) ≫ (_ ◁ f) := by
  apply CartesianMonoidalCategory.hom_ext
  · refine Pi.hom_ext _ _ fun j => ?_
    simp only [compIn, Category.assoc, Pi.lift_π, whiskerLeft_fst, lift_fst]
    rw [← Category.assoc, ← Category.assoc, whisker_exchange]
  · simp only [Category.assoc, compIn_snd, compIn_snd_assoc, whiskerLeft_snd]

namespace MulSimplex

variable {X : I → InfinityOperad.{u}} {Y : InfinityOperad.{u}} {m : SimplexCategory}

theorem comm_app (d : MulSimplex X Y m) {k : SimplexCategoryᵒᵖ}
    (x : (∏ᶜ fun i => (X i).toSSet).obj k) (α : (SSet.stdSimplex.obj m : SSet.{u}).obj k) :
    Y.proj.app k (d.hom.app k (x, α)) = ULift.up
      ((((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv α)).toFunctor ⋙ d.fn).prod'
        (Functor.pi' fun i => ((X i).proj.app k ((Pi.π (fun i => (X i).toSSet) i).app k x)).down)) ⋙
          FinPointed.smashEvaluation) :=
  congrArg (fun φ => φ.app k (x, α)) d.comm

/-- The simplex of the space of operations. -/
def toSimplex (d : MulSimplex X Y m) : (multimorphismSpace X Y : SSet.{u}).obj (op m) :=
  ⟨yonedaEquiv (pullback.lift (curry d.hom) (yonedaEquiv.symm (ULift.up d.fn :
    (smashFunctorsNerve.{u} I).obj (op m))) (by
      rw [← curry_natural_right, d.comm, curry_natural_left])), by
    rw [mem_multimorphismSpace_iff, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry]
    exact d.inert⟩

/-- The map that belongs to a simplex of the space of operations. -/
def ofSimplex (s : (multimorphismSpace X Y : SSet.{u}).obj (op m)) : MulSimplex X Y m where
  hom := uncurry (yonedaEquiv.symm s.1 ≫ pullback.fst _ _)
  fn := ((pullback.snd ((ihom (∏ᶜ fun i => (X i).toSSet)).map Y.proj)
    (curry (multiEvaluation X))).app _ s.1).down
  comm := by
    have h : yonedaEquiv.symm s.1 ≫ pullback.snd ((ihom (∏ᶜ fun i => (X i).toSSet)).map Y.proj)
        (curry (multiEvaluation X)) = yonedaEquiv.symm (ULift.up ((pullback.snd
          ((ihom (∏ᶜ fun i => (X i).toSSet)).map Y.proj) (curry (multiEvaluation X))).app _
            s.1).down : (smashFunctorsNerve.{u} I).obj (op m)) :=
      (yonedaEquiv_symm_app_eq _ _).symm
    apply curry_injective
    rw [curry_natural_right, curry_uncurry, curry_natural_left, ← h, Category.assoc,
      Category.assoc, pullback.condition]
  inert := ((mem_multimorphismSpace_iff X Y s.1).1 s.2)

@[simp]
theorem ofSimplex_toSimplex (d : MulSimplex X Y m) : ofSimplex d.toSimplex = d := by
  refine MulSimplex.ext ?_ ?_
  · change uncurry (yonedaEquiv.symm (yonedaEquiv _) ≫ _) = _
    rw [Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry]
  · change ((pullback.snd ((ihom (∏ᶜ fun i => (X i).toSSet)).map Y.proj)
      (curry (multiEvaluation X))).app _ (yonedaEquiv (pullback.lift _ _ _))).down = _
    rw [← yonedaEquiv_comp, pullback.lift_snd]
    exact congrArg ULift.down (Equiv.apply_symm_apply (yonedaEquiv (X := smashFunctorsNerve.{u} I)
      (n := m)) (ULift.up d.fn))

@[simp]
theorem toSimplex_ofSimplex (s : (multimorphismSpace X Y : SSet.{u}).obj (op m)) :
    (ofSimplex s).toSimplex = s := by
  refine Subtype.ext ((Equiv.eq_symm_apply yonedaEquiv).1 (pullback.hom_ext ?_ ?_))
  · rw [pullback.lift_fst]
    exact curry_uncurry _
  · rw [pullback.lift_snd]
    exact yonedaEquiv_symm_app_eq _ _

/-- The pull-back of a simplex along a map of standard simplices. -/
def pull (d : MulSimplex X Y m) {k : SimplexCategory} (f : k ⟶ m) : MulSimplex X Y k where
  hom := ((∏ᶜ fun i => (X i).toSSet) ◁ SSet.stdSimplex.map f) ≫ d.hom
  fn := (SimplexCategory.toCat.map f).toFunctor ⋙ d.fn
  comm := by
    rw [Category.assoc, d.comm, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (fun g => ((∏ᶜ fun i => (X i).toSSet) ◁ g) ≫ multiEvaluation X)
      (yonedaEquiv_symm_naturality_left f _)
  inert e α he := d.inert e _ he

theorem map_toSimplex (d : MulSimplex X Y m) {k : SimplexCategory} (f : k ⟶ m) :
    (multimorphismSpace X Y : SSet.{u}).map f.op d.toSimplex = (d.pull f).toSimplex := by
  apply Subtype.ext
  refine (yonedaEquiv_naturality f _).trans (congrArg yonedaEquiv (pullback.hom_ext ?_ ?_))
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    exact (curry_natural_left _ _).symm
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    exact yonedaEquiv_symm_naturality_left f _

theorem comm_of_app {hom : (∏ᶜ fun i => (X i).toSSet) ⊗ SSet.stdSimplex.obj m ⟶ Y.toSSet}
    {fn : ComposableArrows (FinPointed.SmashProductFunctors I) m.len}
    (h : ∀ (k : SimplexCategoryᵒᵖ) (x : (∏ᶜ fun i => (X i).toSSet).obj k)
      (α : (SSet.stdSimplex.obj m : SSet.{u}).obj k), Y.proj.app k (hom.app k (x, α)) = ULift.up
        ((((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv α)).toFunctor ⋙ fn).prod'
          (Functor.pi' fun i => ((X i).proj.app k ((Pi.π (fun i => (X i).toSSet) i).app k x)).down))
            ⋙ FinPointed.smashEvaluation)) :
    hom ≫ Y.proj = ((∏ᶜ fun i => (X i).toSSet) ◁
      yonedaEquiv.symm (ULift.up fn : (smashFunctorsNerve.{u} I).obj (op m))) ≫
        multiEvaluation X := by
  ext k ⟨x, α⟩
  exact h k x α

/-- The degenerate simplex on the identity operation of `Y`. -/
def identity (Y : InfinityOperad.{u}) (m : SimplexCategory) :
    MulSimplex (fun _ : PUnit => Y) Y m where
  hom := fst _ _ ≫ Pi.π (fun _ : PUnit => Y.toSSet) PUnit.unit
  fn := (Functor.const _).obj FinPointed.SmashProductFunctors.unit
  comm := comm_of_app fun _ _ _ => ULift.ext _ _
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => (Category.comp_id _).symm)
  inert _ _ he := he PUnit.unit

/-- Relabelling of the sources of the operations. -/
def relabel {I' : Type} {X : I' → InfinityOperad.{u}} (e : I ≃ I') (d : MulSimplex X Y m) :
    MulSimplex (X ∘ e) Y m where
  hom := ((Pi.reindex e fun i' => (X i').toSSet).hom ▷ _) ≫ d.hom
  fn := d.fn ⋙ FinPointed.SmashProductFunctors.relabel e
  comm := comm_of_app fun k x α => by
    refine (d.comm_app _ _).trans (congrArg ULift.up (congrArg (fun P =>
      (((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv α)).toFunctor ⋙ d.fn).prod'
        (Functor.pi' P)) ⋙ FinPointed.smashEvaluation) (funext fun i' => ?_)))
    obtain ⟨i, rfl⟩ := e.surjective i'
    change ((X (e i)).proj.app k (((Pi.reindex e fun i' => (X i').toSSet).hom ≫
      Pi.π (fun i' => (X i').toSSet) (e i)).app k x)).down = _
    rw [Pi.reindex_hom_π, e.symm_apply_apply]
    rfl
  inert x α hx := d.inert _ α fun i' => by
    obtain ⟨i, rfl⟩ := e.surjective i'
    change IsInertOver _ (((Pi.reindex e fun i' => (X i').toSSet).hom ≫
      Pi.π (fun i' => (X i').toSSet) (e i)).app _ x)
    rw [Pi.reindex_hom_π]
    exact hx i

/-- Composition of the operations. -/
def comp {J : Type} {I : J → Type} {X : ∀ j, I j → InfinityOperad.{u}}
    {Y : J → InfinityOperad.{u}} {Z : InfinityOperad.{u}} (φ : ∀ j, MulSimplex (X j) (Y j) m)
    (ω : MulSimplex Y Z m) : MulSimplex (fun p : Σ j, I j => X p.1 p.2) Z m where
  hom := lift (Pi.lift fun j => ((Pi.lift fun i => Pi.π (fun p : Σ j, I j => (X p.1 p.2).toSSet)
    ⟨j, i⟩) ▷ _) ≫ (φ j).hom) (snd _ _) ≫ ω.hom
  fn := (ω.fn.prod' (Functor.pi' fun j => (φ j).fn)) ⋙ FinPointed.SmashProductFunctors.comp J I
  comm := comm_of_app fun k x α => by
    refine (ω.comm_app _ _).trans (congrArg ULift.up (Eq.trans (congrArg (fun Q =>
      ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv α)).toFunctor ⋙ ω.fn).prod'
        (Functor.pi' Q) ⋙ FinPointed.smashEvaluation) (funext fun j => ?_))
          (FinPointed.Aux.smashEvaluation_comp
            (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv α)).toFunctor ω.fn
            (fun j => (φ j).fn) fun j i =>
            ((X j i).proj.app k ((Pi.π (fun p : Σ j, I j => (X p.1 p.2).toSSet) ⟨j, i⟩).app k
              x)).down)))
    change ((Y j).proj.app k ((Pi.lift (fun j => ((Pi.lift fun i => Pi.π (fun p : Σ j, I j =>
      (X p.1 p.2).toSSet) ⟨j, i⟩) ▷ _) ≫ (φ j).hom) ≫ Pi.π (fun j => (Y j).toSSet) j).app k
        (x, α))).down = _
    rw [Pi.lift_π]
    refine (congrArg ULift.down ((φ j).comm_app _ _)).trans (congrArg (fun Q =>
      ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv α)).toFunctor ⋙ (φ j).fn).prod'
        (Functor.pi' Q) ⋙ FinPointed.smashEvaluation) (funext fun i => ?_))
    change ((X j i).proj.app k (((Pi.lift fun i => Pi.π (fun p : Σ j, I j => (X p.1 p.2).toSSet)
      ⟨j, i⟩) ≫ Pi.π (fun i => (X j i).toSSet) i).app k x)).down = _
    rw [Pi.lift_π]
  inert x α hx := ω.inert _ α fun j => by
    change IsInertOver _ ((Pi.lift (fun j => ((Pi.lift fun i => Pi.π (fun p : Σ j, I j =>
      (X p.1 p.2).toSSet) ⟨j, i⟩) ▷ _) ≫ (φ j).hom) ≫ Pi.π (fun j => (Y j).toSSet) j).app _ (x, α))
    rw [Pi.lift_π]
    refine (φ j).inert _ α fun i => ?_
    change IsInertOver _ (((Pi.lift fun i => Pi.π (fun p : Σ j, I j => (X p.1 p.2).toSSet)
      ⟨j, i⟩) ≫ Pi.π (fun i => (X j i).toSSet) i).app _ x)
    rw [Pi.lift_π]
    exact hx ⟨j, i⟩

theorem relabel_refl (d : MulSimplex X Y m) : relabel (Equiv.refl I) d = d := by
  refine MulSimplex.ext ?_ rfl
  change ((Pi.reindex (Equiv.refl I) fun i => (X i).toSSet).hom ▷ _) ≫ d.hom = d.hom
  rw [show (Pi.reindex (Equiv.refl I) fun i => (X i).toSSet).hom = 𝟙 _ from
    Pi.hom_ext _ _ fun i => by simpa using Pi.reindex_hom_π (Equiv.refl I) _ i]
  exact (congrArg (· ≫ d.hom) (id_whiskerRight _ _)).trans (Category.id_comp _)

theorem id_comp {J : Type} {Y : J → InfinityOperad.{u}} {Z : InfinityOperad.{u}}
    (ω : MulSimplex Y Z m) :
    comp (fun j => identity (Y j) m) ω = relabel (Equiv.sigmaPUnit J) ω := by
  refine MulSimplex.ext ?_ (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f =>
    (FinPointed.Aux.smashProductFunctors_hom_ext fun x => ?_).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · change _ ≫ ω.hom = _ ≫ ω.hom
    congr 1
    dsimp only [identity]
    generalize (SSet.stdSimplex.obj m : SSet.{u}) = D
    apply CartesianMonoidalCategory.hom_ext
    · refine Pi.hom_ext _ _ fun j => ?_
      simp only [lift_fst, Pi.lift_π, whiskerRight_fst_assoc]
      exact (congrArg (fst (∏ᶜ fun p : Σ _ : J, PUnit => (Y p.1).toSSet) D ≫ ·)
        (Pi.reindex_hom_π (Equiv.sigmaPUnit J) (fun j => (Y j).toSSet) ⟨j, PUnit.unit⟩)).symm
    · simp only [lift_snd]
      exact (CartesianMonoidalCategory.whiskerRight_snd _ _).symm
  · exact (congrArg (_ ≫ ·) ((ω.fn.obj b).of.obj.map_id _)).trans (Category.comp_id _)

theorem relabel_trans {I' I'' : Type} {X : I'' → InfinityOperad.{u}} (e : I ≃ I') (f : I' ≃ I'')
    (d : MulSimplex X Y m) : relabel e (relabel f d) = relabel (e.trans f) d := by
  refine MulSimplex.ext ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ d.hom)
    ((MonoidalCategory.comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ _) ?_)))) rfl
  refine Pi.hom_ext _ _ fun i'' => ?_
  obtain ⟨i, rfl⟩ := (e.trans f).surjective i''
  rw [Category.assoc]
  erw [Pi.reindex_hom_π f (fun i => (X i).toSSet) (e i),
    Pi.reindex_hom_π e (fun i => (X (f i)).toSSet) i]
  exact (Pi.reindex_hom_π (e.trans f) (fun i => (X i).toSSet) i).symm

theorem comp_id {Z : InfinityOperad.{u}} (φ : MulSimplex X Z m) :
    comp (fun _ : PUnit => φ) (identity Z m) =
      relabel (⟨Sigma.snd, fun i ↦ ⟨⟨⟩, i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : (Σ _ : PUnit, I) ≃ I)
        φ := by
  refine MulSimplex.ext ?_ (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f =>
    (FinPointed.Aux.smashProductFunctors_hom_ext fun x => Category.id_comp _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  change _ ≫ fst _ _ ≫ Pi.π (fun _ : PUnit => Z.toSSet) PUnit.unit = _ ≫ φ.hom
  rw [lift_fst_assoc, Pi.lift_π]
  refine congrArg (· ≫ φ.hom) (congrArg (· ▷ _) (Pi.hom_ext _ _ fun i => ?_))
  exact (Pi.lift_π _ _).trans (Pi.reindex_hom_π (⟨Sigma.snd, fun i ↦ ⟨⟨⟩, i⟩, fun _ ↦ rfl,
    fun _ ↦ rfl⟩ : (Σ _ : PUnit, I) ≃ I) (fun i => (X i).toSSet) ⟨PUnit.unit, i⟩).symm

theorem comp_assoc {K : Type} {J : K → Type} {I : ∀ k, J k → Type}
    {W : ∀ k j, I k j → InfinityOperad.{u}} {X : ∀ k, J k → InfinityOperad.{u}}
    {Y : K → InfinityOperad.{u}} {Z : InfinityOperad.{u}}
    (φ : ∀ k j, MulSimplex (W k j) (X k j) m) (χ : ∀ k, MulSimplex (X k) (Y k) m)
    (ω : MulSimplex Y Z m) :
    comp (fun k ↦ comp (φ k) (χ k)) ω =
      relabel (Equiv.sigmaAssoc I).symm (comp (fun q ↦ φ q.1 q.2) (comp χ ω)) := by
  refine MulSimplex.ext ?_ (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f =>
    (FinPointed.Aux.smashProductFunctors_hom_ext fun x => ?_).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · have h := congrArg (· ≫ ω.hom) (compIn_assoc (SSet.stdSimplex.obj m : SSet.{u})
      (fun k j => (φ k j).hom) (fun k => (χ k).hom)
      (Pi.reindex (Equiv.sigmaAssoc I).symm fun q : Σ q : Σ k, J k, I q.1 q.2 =>
        (W q.1.1 q.1.2 q.2).toSSet).hom
      fun k j i => Pi.reindex_hom_π (Equiv.sigmaAssoc I).symm (fun q : Σ q : Σ k, J k,
        I q.1 q.2 => (W q.1.1 q.1.2 q.2).toSSet) ⟨k, j, i⟩)
    exact h.trans ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))
  · exact (congrArg ((ω.fn.map f).iso.hom.hom.app _ ≫ ·)
      ((ω.fn.obj b).of.obj.map_comp _ _)).trans (Category.assoc _ _ _).symm

theorem comp_relabel_inner {J : Type} {I I' : J → Type} {X : ∀ j, I j → InfinityOperad.{u}}
    {Y : J → InfinityOperad.{u}} {Z : InfinityOperad.{u}} (e : ∀ j, I' j ≃ I j)
    (φ : ∀ j, MulSimplex (X j) (Y j) m) (ω : MulSimplex Y Z m) :
    comp (fun j ↦ relabel (e j) (φ j)) ω = relabel (Equiv.sigmaCongrRight e) (comp φ ω) := by
  refine MulSimplex.ext ?_ rfl
  have h := congrArg (· ≫ ω.hom) (compIn_relabel_inner (SSet.stdSimplex.obj m : SSet.{u}) e
    (fun j => (φ j).hom) (fun j => (Pi.reindex (e j) fun i => (X j i).toSSet).hom)
    (fun j i' => Pi.reindex_hom_π (e j) (fun i => (X j i).toSSet) i')
    (Pi.reindex (Equiv.sigmaCongrRight e) fun p : Σ j, I j => (X p.1 p.2).toSSet).hom
    fun j i' => Pi.reindex_hom_π (Equiv.sigmaCongrRight e)
      (fun p : Σ j, I j => (X p.1 p.2).toSSet) ⟨j, i'⟩)
  exact h.trans (Category.assoc _ _ _)

theorem comp_relabel_outer {J J' : Type} {I : J → Type} {X : ∀ j, I j → InfinityOperad.{u}}
    {Y : J → InfinityOperad.{u}} {Z : InfinityOperad.{u}} (e : J' ≃ J)
    (φ : ∀ j, MulSimplex (X j) (Y j) m) (ω : MulSimplex Y Z m) :
    comp (fun j' ↦ φ (e j')) (relabel e ω) = relabel (Equiv.sigmaCongrLeft e) (comp φ ω) := by
  refine MulSimplex.ext ?_ ?_
  · have h := congrArg (· ≫ ω.hom) (compIn_relabel_outer (SSet.stdSimplex.obj m : SSet.{u}) e
      (fun j => (φ j).hom) (Pi.reindex e fun j => (Y j).toSSet).hom
      (fun j' => Pi.reindex_hom_π e (fun j => (Y j).toSSet) j')
      (Pi.reindex (Equiv.sigmaCongrLeft e) fun p : Σ j, I j => (X p.1 p.2).toSSet).hom
      fun j' i => Pi.reindex_hom_π (Equiv.sigmaCongrLeft e)
        (fun p : Σ j, I j => (X p.1 p.2).toSSet) ⟨j', i⟩)
    exact (Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _))
  · apply FinPointed.Aux.smashProductFunctors_functor_ext
    have hQ : ∀ (j' : J') (j : J) (h : e j' = j),
        (φ (e j')).fn ⋙ FinPointed.Aux.smashProductFunctorsIncl _ ⋙
          (Functor.whiskeringLeft _ _ FinPointed).obj
            (Functor.pi' fun i => Pi.eval (fun _ : (Σ j', I (e j')) => FinPointed) ⟨j', i⟩) =
        (φ j).fn ⋙ FinPointed.Aux.smashProductFunctorsIncl _ ⋙
          (Functor.whiskeringLeft _ _ FinPointed).obj
            (Functor.pi' fun i : I j => Pi.eval (fun _ : (Σ j', I (e j')) => FinPointed)
              ⟨j', h.symm ▸ i⟩) := by
      rintro j' j rfl
      rfl
    exact congrArg (FinPointed.Aux.blockComp (ω.fn ⋙ FinPointed.Aux.smashProductFunctorsIncl _))
      (funext fun j => hQ (e.symm j) j (e.right_inv' j))

theorem pull_identity (Y : InfinityOperad.{u}) {k : SimplexCategory} (f : k ⟶ m) :
    (identity Y m).pull f = identity Y k :=
  MulSimplex.ext (whiskerLeft_fst_assoc _ _ _) rfl

theorem pull_relabel {I' : Type} {X : I' → InfinityOperad.{u}} (e : I ≃ I') (d : MulSimplex X Y m)
    {k : SimplexCategory} (f : k ⟶ m) : (relabel e d).pull f = relabel e (d.pull f) := by
  have key : ∀ {A B C C' Z : SSet.{u}} (g : A ⟶ B) (h : C ⟶ C') (t : B ⊗ C' ⟶ Z),
      (A ◁ h) ≫ (g ▷ C') ≫ t = (g ▷ C) ≫ (B ◁ h) ≫ t := fun g h t => by
    rw [← Category.assoc, whisker_exchange, Category.assoc]
  exact MulSimplex.ext (key _ _ d.hom) rfl

theorem pull_comp {J : Type} {I : J → Type} {X : ∀ j, I j → InfinityOperad.{u}}
    {Y : J → InfinityOperad.{u}} {Z : InfinityOperad.{u}} (φ : ∀ j, MulSimplex (X j) (Y j) m)
    (ω : MulSimplex Y Z m) {k : SimplexCategory} (f : k ⟶ m) :
    (comp φ ω).pull f = comp (fun j => (φ j).pull f) (ω.pull f) :=
  MulSimplex.ext ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ω.hom)
    (whiskerLeft_compIn (SSet.stdSimplex.map f) fun j => (φ j).hom)).trans
      (Category.assoc _ _ _))) rfl

theorem ofSimplex_map {n n' : SimplexCategoryᵒᵖ} (s : (multimorphismSpace X Y : SSet.{u}).obj n)
    (f : n ⟶ n') :
    ofSimplex (m := n'.unop) ((multimorphismSpace X Y : SSet.{u}).map f s) =
      (ofSimplex (m := n.unop) s).pull f.unop := by
  conv_lhs => rw [← toSimplex_ofSimplex (m := n.unop) s]
  exact (congrArg ofSimplex (map_toSimplex (ofSimplex (m := n.unop) s) f.unop)).trans
    (ofSimplex_toSimplex _)

end MulSimplex

end SSet.InfinityOperad.Aux

end Plumbing

namespace SSet.InfinityOperad

open Aux Aux.MulSimplex in
/-- The simplicial coloured operad `Op∞^Δ` of small ∞-operads.  The space of operations from a
finite family `X i` to `Y` is `multimorphismSpace X Y`: a simplex of dimension `m` is a map from the
product of `Δ[m]` and the `X i` to `Y` that lies over a chain of smash product functors and takes
families of inert morphisms to inert morphisms.
See more: Lurie, Higher Algebra, Construction 2.2.5.12.
See more: lurie-ha p.222 -/
def simplicialColoredOperad : SimplicialColoredOperad.{u + 1, u} where
  Color := InfinityOperad.{u}
  Mul _ _ X Y := (multimorphismSpace X Y : SSet.{u})
  level n :=
    { relabel := fun e s => (relabel e (ofSimplex s)).toSimplex
      id := fun X => (identity X n.unop).toSimplex
      comp := fun φ ω => (comp (fun j => ofSimplex (φ j)) (ofSimplex ω)).toSimplex
      relabel_refl := @fun I _ X Y φ => by
        rw [MulSimplex.relabel_refl]
        exact toSimplex_ofSimplex (X := X) φ
      relabel_trans := fun e f φ => by
        rw [ofSimplex_toSimplex]
        exact congrArg toSimplex (MulSimplex.relabel_trans _ _ _)
      id_comp := fun ω => by
        simp only [ofSimplex_toSimplex]
        exact congrArg toSimplex (MulSimplex.id_comp _)
      comp_id := fun φ => by
        simp only [ofSimplex_toSimplex]
        exact congrArg toSimplex (MulSimplex.comp_id _)
      comp_assoc := fun φ χ ω => by
        simp only [ofSimplex_toSimplex]
        exact congrArg toSimplex (MulSimplex.comp_assoc (fun k j => ofSimplex (φ k j))
          (fun k => ofSimplex (χ k)) (ofSimplex ω))
      comp_relabel_outer := fun e φ ω => by
        simp only [ofSimplex_toSimplex]
        exact congrArg toSimplex (MulSimplex.comp_relabel_outer e (fun j => ofSimplex (φ j))
          (ofSimplex ω))
      comp_relabel_inner := fun e φ ω => by
        simp only [ofSimplex_toSimplex]
        exact congrArg toSimplex (MulSimplex.comp_relabel_inner e (fun j => ofSimplex (φ j))
          (ofSimplex ω)) }
  map_relabel f e φ := (map_toSimplex (relabel e (ofSimplex φ)) f.unop).trans
    (congrArg toSimplex ((pull_relabel e (ofSimplex φ) f.unop).trans
      (congrArg (relabel e) (ofSimplex_map φ f).symm)))
  map_id f X := (map_toSimplex _ f.unop).trans (congrArg toSimplex (pull_identity _ _))
  map_comp f φ ω := (map_toSimplex (comp (fun j => ofSimplex (φ j)) (ofSimplex ω)) f.unop).trans
    (congrArg toSimplex ((pull_comp (fun j => ofSimplex (φ j)) (ofSimplex ω) f.unop).trans
      (congrArg₂ comp (funext fun j => (ofSimplex_map (φ j) f).symm) (ofSimplex_map ω f).symm)))

end SSet.InfinityOperad

end SimplicialColoredOperad
