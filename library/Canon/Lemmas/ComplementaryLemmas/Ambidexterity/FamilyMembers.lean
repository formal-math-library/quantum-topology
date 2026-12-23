import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FamiliesBeckChevalley
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FiberTwoCells
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.NerveCells
import Canon.Lemmas.InfinityCat.LocalizationAdjunction

/-!
# The members of finite families

Consider the functor from finite families of objects of a category `V` to finite sets. Its fibre
over a set `x` consists of the functions from `x` to `V`, so every element of `x` gives a functor
from the fibre to `V`, the member at this element. The functor `f^*` along a map `f : x ⟶ y` of
finite sets restricts families: the member at `i` of a restriction is the member at `f i`.

## Main definitions

* `ComplementaryLemmas.FiniteFamily.member`: the member at an element of the index set.

## Main results

* `ComplementaryLemmas.FiniteFamily.isIso_toFiber`: the fibre consists of the functions on the index set.
* `ComplementaryLemmas.FiniteFamily.nonempty_pull_member_iso`: the members of a restriction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace ComplementaryLemmas.FiniteFamily

variable (V : Type u) [SmallCategory V] (x : FintypeCat.Skeleton.{u})

/-- The families over an index set are the functions on it. -/
def ofFun : (ULift.{u} (Fin x.len) → V) ⥤ FiniteFamily V where
  obj c := ⟨x, c⟩
  map φ := ⟨𝟙 x, φ⟩

variable {V x}

/-- A functor to finite families with constant index set is one to functions on this set. -/
theorem exists_comp_ofFun_eq {J : Type*} [Category J] (G : J ⥤ FiniteFamily V)
    (h : G ⋙ baseFunctor V = (Functor.const J).obj x) : ∃ F, F ⋙ ofFun V x = G := by
  obtain ⟨obj, map, map_id, map_comp⟩ := G
  obtain ⟨b, v, rfl⟩ : ∃ (b : J → FintypeCat.Skeleton.{u}) (v : ∀ j, ULift.{u} (Fin (b j).len) → V),
      obj = fun j => ⟨b j, v j⟩ := ⟨fun j => (obj j).base, fun j => (obj j).val, rfl⟩
  obtain rfl : b = fun _ => x := funext fun j => congrArg (fun F => F.obj j) h
  have key {j k : J} (f : j ⟶ k) : ∃ a : v j ⟶ v k, (ofFun V x).map a = map f := by
    have hm : (map f).map = 𝟙 x :=
      (Functor.congr_hom h f).trans ((Category.id_comp _).trans (Category.id_comp _))
    revert hm
    generalize map f = φ
    obtain ⟨m, a⟩ := φ
    rintro rfl
    exact ⟨a, rfl⟩
  choose a ha using @key
  have hf {j k : J} {p q : v j ⟶ v k} (h : (ofFun V x).map p = (ofFun V x).map q) : p = q :=
    funext fun i => Hom.app_eq h i
  refine ⟨⟨v, a, fun j => hf ?_, fun f g => hf ?_⟩, ?_⟩
  · exact (ha _).trans ((map_id j).trans ((ofFun V x).map_id (v j)).symm)
  · exact (ha _).trans ((map_comp f g).trans ((congrArg₂ (· ≫ ·) (ha f) (ha g)).symm.trans
      ((ofFun V x).map_comp _ _).symm))
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun j k f =>
      (ha f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Functors to functions on a set are determined by the functors to finite families. -/
theorem comp_ofFun_injective {J : Type*} [Category J] {F F' : J ⥤ (ULift.{u} (Fin x.len) → V)}
    (h : F ⋙ ofFun V x = F' ⋙ ofFun V x) : F = F' := by
  obtain ⟨v, a, a₁, a₂⟩ := F
  obtain ⟨v', a', a₁', a₂'⟩ := F'
  obtain rfl : v = v' := funext fun j =>
    eq_of_heq (FiniteFamily.mk.inj (congrArg (fun G => G.obj j) h)).2
  have ha {j k : J} (f : j ⟶ k) : a f = a' f := by
    have := (Functor.congr_hom h f).trans ((Category.id_comp _).trans (Category.comp_id _))
    exact funext fun i => Hom.app_eq this i
  obtain rfl : @a = @a' := by
    funext j k f
    exact ha f
  rfl

variable (V x) in
/-- The functions on a set, as a fibre of the functor from finite families to index sets. -/
noncomputable def toFiber : nerve (ULift.{u} (Fin x.len) → V) ⟶
    fiber (nerveMap (baseFunctor V)) (nerveEquiv.symm x) :=
  pullback.lift (nerveMap (ofFun V x)) (SSet.stdSimplex.isTerminalObj₀.from _)
    ((InfinityCat.nerveMap_const x).trans (SSet.comp_const _ _).symm)

/-- The map to the fibre is the inclusion of the functions in the finite families. -/
theorem toFiber_fst : toFiber V x ≫ pullback.fst _ _ = nerveMap (ofFun V x) :=
  pullback.lift_fst _ _ _

/-- **The fibre over a set consists of the functions on it.** -/
theorem isIso_toFiber : IsIso (toFiber V x) := by
  have hm : Mono (pullback.fst (nerveMap (baseFunctor V))
      (SSet.const (X := Δ[0]) (nerveEquiv.symm x))) := ⟨fun _ _ h => fiber_hom_ext h⟩
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2
    ⟨fun F F' h => comp_ofFun_injective ?_, fun z => ?_⟩
  · have k (F) : (pullback.fst (nerveMap (baseFunctor V)) _).app n ((toFiber V x).app n F) =
        F ⋙ ofFun V x := ConcreteCategory.congr_hom (NatTrans.congr_app toFiber_fst n) F
    exact (k F).symm.trans ((congrArg ((pullback.fst (nerveMap (baseFunctor V)) _).app n) h).trans
      (k F'))
  · have hz := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (baseFunctor V)) (g := SSet.const (X := Δ[0]) (nerveEquiv.symm x))) n) z
    obtain ⟨F, hF⟩ := exists_comp_ofFun_eq ((pullback.fst (nerveMap (baseFunctor V)) _).app n z)
      (x := x) (hz.trans rfl)
    refine ⟨F, (CategoryTheory.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hm n) ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app toFiber_fst n) F).trans hF

attribute [local instance] isIso_toFiber

/-- A family of maps to the nerve of a category is a map to the nerve of the functions. -/
theorem bijective_comp_nerveMap_eval {ι : Type u} (K : SSet.{u}) :
    Function.Bijective fun (h : K ⟶ nerve (ι → V)) i => h ≫ nerveMap (Pi.eval (fun _ => V) i) := by
  constructor
  · intro h h' e
    ext n s
    exact Functor.pi_ext _ _ fun i =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun e i) n) s
  · intro k
    refine ⟨{ app := fun n => ↾fun s => Functor.pi' fun i => (k i).app n s
              naturality := fun n m φ => ?_ }, funext fun i => ?_⟩
    · ext s
      refine Functor.pi_ext _ _ fun i => ?_
      exact ConcreteCategory.congr_hom ((k i).naturality φ) s
    · ext n s
      rfl

section Members

variable [InnerFibration (nerveMap (baseFunctor V))]

/-- The member of a family at an element of its index set. -/
noncomputable def member (i : ULift.{u} (Fin x.len)) :
    QCatHom (fiberQCat (nerveMap (baseFunctor V)) (nerveEquiv.symm x)) (InfinityCat.nerveQCat V) :=
  ObjectProperty.homMk (inv (toFiber V x) ≫ nerveMap (Pi.eval (fun _ => V) i))

/-- Families of maps to the nerve of `V` are maps to the fibre. -/
theorem bijective_comp_member (K : SSet.{u}) : Function.Bijective
    fun (h : K ⟶ fiber (nerveMap (baseFunctor V)) (nerveEquiv.symm x)) i => h ≫ (member i).hom := by
  constructor
  · intro h h' e
    refine (cancel_mono (inv (toFiber V x))).1
      ((bijective_comp_nerveMap_eval K).1 (funext fun i => ?_))
    exact (Category.assoc _ _ _).trans ((congrFun e i).trans (Category.assoc _ _ _).symm)
  · intro k
    obtain ⟨h, rfl⟩ := (bijective_comp_nerveMap_eval K).2 k
    refine ⟨h ≫ toFiber V x, funext fun i => ?_⟩
    exact (Category.assoc _ _ _).trans (congrArg (h ≫ ·) (IsIso.hom_inv_id_assoc _ _))

end Members

section Pull

open InfinityCat InfinityCat.TwoCells

variable {y : FintypeCat.Skeleton.{u}} {f : x ⟶ y} [InnerFibration (nerveMap (baseFunctor V))]
  (A : FiberAdjunction (nerveMap (baseFunctor V)) (nerve.edgeMk f))

/-- The functor along a map of index sets, on functions. -/
noncomputable def pullFunctor : (ULift.{u} (Fin y.len) → V) ⥤ (ULift.{u} (Fin x.len) → V) :=
  functorOfNerveMap (toFiber V y ≫ A.pull.hom ≫ inv (toFiber V x))

/-- The nerve of the functor on functions. -/
theorem nerveMap_pullFunctor :
    nerveMap (pullFunctor A) = toFiber V y ≫ A.pull.hom ≫ inv (toFiber V x) :=
  nerveMap_functorOfNerveMap _

/-- The functor along a map of index sets comes with Cartesian maps of families over this map. -/
theorem exists_cartesian : ∃ π : pullFunctor A ⋙ ofFun V x ⟶ ofFun V y,
    ∀ c, (π.app c).map = f ∧ ∀ i, IsIso ((π.app c).app i) := by
  obtain ⟨π, hπ⟩ : ∃ π : pullFunctor A ⋙ ofFun V x ⟶ ofFun V y,
      toFiber V y ▷ Δ[1] ≫ A.pullHomotopy = nerveHomotopy π := by
    refine ⟨_, eq_nerveHomotopy (F := pullFunctor A ⋙ ofFun V x) (F' := ofFun V y) _ ?_ ?_⟩
    · have h : ι₀ ≫ A.pullHomotopy = A.pull.hom ≫ pullback.fst _ _ := A.pullHomotopy_zero
      have e : nerveMap (pullFunctor A ⋙ ofFun V x) =
          nerveMap (pullFunctor A) ≫ nerveMap (ofFun V x) := rfl
      rw [ι₀_comp_assoc, h, e, nerveMap_pullFunctor, ← toFiber_fst]
      simp
    · have h : ι₁ ≫ A.pullHomotopy = pullback.fst _ _ := A.pullHomotopy_one
      rw [ι₁_comp_assoc, h, toFiber_fst]
  refine ⟨π, fun c => ?_⟩
  have hc : SSet.yonedaEquiv (lift (SSet.const ((toFiber V y).app _ (nerveEquiv.symm c))) (𝟙 Δ[1]) ≫
      A.pullHomotopy) = ComposableArrows.mk₁ (π.app c) := by
    refine (HoCat.component_whiskerRight _ _ _).symm.trans ?_
    rw [hπ]
    exact component_nerveHomotopy π c
  refine ⟨?_, isIso_app_of_existsUnique ((SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff _ _).1
    (hc ▸ A.pullHomotopy_cartesian _))⟩
  have h : ComposableArrows.mk₁ (π.app c).map = ComposableArrows.mk₁ f := by
    refine (nerveMap_app_mk₁ (baseFunctor V) (π.app c)).symm.trans ?_
    rw [← hc]
    refine (HoCat.component_comp_map A.pullHomotopy _ _).symm.trans ?_
    rw [A.pullHomotopy_over, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    rfl
  exact (((mk₁_eq_mk₁_iff _ _).1 h).2.2).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The member at `i` of the family along `f` is the member at `f i`, for functions. -/
theorem nonempty_pullFunctor_eval_iso (i : ULift.{u} (Fin x.len)) :
    Nonempty (pullFunctor A ⋙ Pi.eval (fun _ => V) i ≅ Pi.eval (fun _ => V) (f i)) := by
  obtain ⟨π, hπ⟩ := exists_cartesian A
  have key (c : ULift.{u} (Fin y.len) → V) : ∃ a : ∀ i, (pullFunctor A).obj c i ⟶ c (f i),
      π.app c = ⟨f, a⟩ ∧ ∀ i, IsIso (a i) := by
    have h := hπ c
    revert h
    generalize π.app c = φ
    obtain ⟨m, a⟩ := φ
    rintro ⟨hm, h⟩
    obtain rfl : f = m := hm.symm
    exact ⟨a, rfl, h⟩
  choose a ha h using key
  refine ⟨NatIso.ofComponents (fun c => @asIso _ _ _ _ (a c i) (h c i)) fun {c d} u => ?_⟩
  have hu := (congrArg ((ofFun V x).map ((pullFunctor A).map u) ≫ ·) (ha d)).symm.trans
    ((π.naturality u).trans (congrArg (· ≫ (ofFun V y).map u) (ha c)))
  exact Hom.app_eq hu i

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

/-- **The member at `i` of the family along `f` is the member at `f i`.** -/
theorem nonempty_pull_member_iso (i : ULift.{u} (Fin x.len)) :
    Nonempty (A.pull ≫ member i ≅ member (V := V) (f i)) := by
  obtain ⟨θ⟩ := nonempty_pullFunctor_eval_iso A i
  have hθ : IsIso (nerveTwoCell θ.hom) :=
    isIso_twoCell _ _ _ ((isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance)
  let φ : fiber (nerveMap (baseFunctor V)) (nerveEquiv.symm y) ⟶
      nerve (ULift.{u} (Fin y.len) → V) := inv (toFiber V y)
  let Φ : fiberQCat (nerveMap (baseFunctor V)) (nerveEquiv.symm y) ⟶
      nerveQCat (ULift.{u} (Fin y.len) → V) := ObjectProperty.homMk φ
  have h : A.pull ≫ member i =
      Φ ≫ nerveQCatMap (pullFunctor A ⋙ Pi.eval (fun _ => V) i) := by
    refine ObjectProperty.hom_ext _ ?_
    have e : nerveMap (pullFunctor A ⋙ Pi.eval (fun _ => V) i) =
        nerveMap (pullFunctor A) ≫ nerveMap (Pi.eval (fun _ => V) i) := rfl
    refine Eq.trans ?_ (congrArg (φ ≫ ·) e).symm
    rw [nerveMap_pullFunctor, Category.assoc, Category.assoc]
    exact (IsIso.inv_hom_id_assoc (toFiber V y) _).symm
  exact ⟨eqToIso h ≪≫ Bicategory.whiskerLeftIso Φ (@asIso _ _ _ _ _ hθ)⟩

end Pull

end ComplementaryLemmas.FiniteFamily
