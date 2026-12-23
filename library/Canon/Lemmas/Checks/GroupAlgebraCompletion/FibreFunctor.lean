import Canon.Lemmas.Checks.GroupAlgebraCompletion.Nilpotent
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The completed group algebra as the endomorphisms of the fibre functor

For a finitely generated group the completed group algebra is the algebra of natural
endomorphisms of the functor that forgets the action on a finite-dimensional nilpotent
representation, and its filtration is the one by the representations of bounded length.

## Main results

* `Checks.MalcevCompletion.fibreEquiv`, `Checks.MalcevCompletion.fibreEquiv_of`.
* `Checks.MalcevCompletion.mem_filtration_iff`.
-/

noncomputable section

namespace Checks.MalcevCompletion

open CategoryTheory Group Group.GroupAlgebraCompletion

section Regular

variable (k : Type*) [CommRing k] (G : Type*) [Group G]

/-- The representation of the group on the quotient by a power of the augmentation ideal. -/
def levelRep (m : ℕ) : Representation k G (Level k G m) :=
  ((Algebra.lmul k (Level k G m)).comp
    (Ideal.Quotient.mkₐ k (augIdeal k G ^ m)) : _ →* _).comp (MonoidAlgebra.of k G)

variable {k G}

/-- The group algebra acts on its quotient by multiplication. -/
theorem levelRep_asAlgebraHom (m : ℕ) (a : MonoidAlgebra k G) (x : Level k G m) :
    (levelRep k G m).asAlgebraHom a x = Ideal.Quotient.mk _ a * x := by
  have e : (levelRep k G m).asAlgebraHom = (Algebra.lmul k (Level k G m)).comp
      (Ideal.Quotient.mkₐ k (augIdeal k G ^ m)) := by
    refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
    rw [← MonoidAlgebra.of_apply, Representation.asAlgebraHom_of]
    rfl
  rw [e]
  rfl

/-- The quotient by the `m`-th power of the augmentation ideal has nilpotent length at most `m`. -/
theorem hasLength_levelRep (m : ℕ) : HasLength (levelRep k G m) m :=
  hasLength_iff.2 fun a ha => LinearMap.ext fun x => by
    rw [levelRep_asAlgebraHom, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_mul]
    rfl

/-- **An element acts on `1` in a quotient as its class.** -/
theorem action_levelRep_one {m n : ℕ} (h : HasLength (levelRep k G m) n)
    (x : GroupAlgebraCompletion k G) : action (levelRep k G m) h x 1 = proj k G m x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G (max m n) x)
  rw [action_eq h (le_max_right m n) ha.symm, levelRep_asAlgebraHom, mul_one,
    proj_eq_mk_of_le (le_max_left m n) ha.symm]

/-- The vector `v` of a representation of length at most `m` gives the equivariant map `[a] ↦ a v`
from the quotient by the `m`-th power of the augmentation ideal. -/
def orbitMap {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k G V) {m : ℕ}
    (h : HasLength ρ m) (v : V) : Level k G m →ₗ[k] V :=
  (LinearMap.applyₗ v).comp
    (Ideal.Quotient.liftₐ (augIdeal k G ^ m) ρ.asAlgebraHom (hasLength_iff.1 h)).toLinearMap

/-- The map `[a] ↦ a v` is equivariant. -/
theorem orbitMap_comm {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V} {m : ℕ}
    (h : HasLength ρ m) (v : V) (g : G) (x : Level k G m) :
    orbitMap ρ h v (levelRep k G m g x) = ρ g (orbitMap ρ h v x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ρ.asAlgebraHom (MonoidAlgebra.of k G g * a) v = ρ g (ρ.asAlgebraHom a v)
  rw [map_mul, Representation.asAlgebraHom_of]
  rfl

end Regular

section FibreFunctor

universe u

variable (k G : Type u) [Field k] [Group G]

/-- The finite-dimensional nilpotent representations. -/
def nilpotent : ObjectProperty (Rep.{u} k G) := fun V =>
  Module.Finite k V ∧ ∃ m, HasLength V.ρ m

/-- The fibre functor: it forgets the action on a finite-dimensional nilpotent representation. -/
abbrev fibre : (nilpotent k G).FullSubcategory ⥤ ModuleCat.{u} k :=
  (nilpotent k G).ι ⋙ forget₂ (Rep.{u} k G) (ModuleCat.{u} k)

variable {k G}

/-- A bound for the nilpotent length of an object. -/
theorem hasLength (V : (nilpotent k G).FullSubcategory) :
    HasLength V.obj.ρ V.property.2.choose :=
  V.property.2.choose_spec

/-- The action of an element on a finite-dimensional nilpotent representation. -/
def act (V : (nilpotent k G).FullSubcategory) :
    GroupAlgebraCompletion k G →ₐ[k] Module.End k V.obj :=
  action V.obj.ρ (hasLength V)

/-- Natural endomorphisms of the fibre functor with the same values are equal. -/
theorem end_ext {η θ : End (fibre k G)} (h : ∀ V v, (η.app V).hom v = (θ.app V).hom v) : η = θ :=
  NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext (h V)))

/-- The actions of an element are a natural endomorphism of the fibre functor. -/
def toEnd : GroupAlgebraCompletion k G →ₐ[k] End (fibre k G) where
  toFun x :=
    { app V := ModuleCat.ofHom (act V x)
      naturality V W f := by
        ext v
        exact (action_comm (f := f.hom.hom.toLinearMap)
          (fun g v => f.hom.hom.isIntertwining _ _ g v) (hasLength V) (hasLength W) x v).symm }
  map_one' := end_ext fun V v => by
    change act V 1 v = v
    rw [map_one]
    rfl
  map_mul' x y := end_ext fun V v => by
    change act V (x * y) v = act V x (act V y v)
    rw [map_mul]
    rfl
  map_zero' := end_ext fun V v => by
    change act V 0 v = 0
    rw [map_zero]
    rfl
  map_add' x y := end_ext fun V v => by
    change act V (x + y) v = act V x v + act V y v
    rw [map_add]
    rfl
  commutes' r := end_ext fun V v => by
    change act V (algebraMap k _ r) v = r • v
    rw [AlgHom.commutes]
    rfl

/-- Natural endomorphisms commute with equivariant maps. -/
theorem end_comm (η : End (fibre k G)) {V W : (nilpotent k G).FullSubcategory}
    (f : V.obj →ₗ[k] W.obj) (hf : ∀ g v, f (V.obj.ρ g v) = W.obj.ρ g (f v)) (v : V.obj) :
    f ((η.app V).hom v) = (η.app W).hom (f v) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (η.naturality (ObjectProperty.homMk
    (Rep.ofHom (f.intertwiningMap_of_isIntertwiningMap _ _ hf))))) v).symm

variable [Group.FG G]

/-- The quotient by a power of the augmentation ideal as an object. -/
def levelObj (k G : Type u) [Field k] [Group G] [Group.FG G] (m : ℕ) :
    (nilpotent k G).FullSubcategory where
  obj := Rep.of (levelRep k G m)
  property := ⟨finite_level k G m, m, hasLength_levelRep m⟩

/-- An element that acts as zero on every finite-dimensional nilpotent representation is zero. -/
theorem toEnd_injective : Function.Injective (toEnd (k := k) (G := G)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ext k G fun m => ?_
  have h : act (levelObj k G m) x (1 : Level k G m) = 0 :=
    congrArg (fun η : End (fibre k G) => (η.app (levelObj k G m)).hom (1 : Level k G m)) hx
  exact (action_levelRep_one _ x).symm.trans (h.trans (map_zero _).symm)

/-- Every natural endomorphism of the fibre functor is the action of an element. -/
theorem toEnd_surjective : Function.Surjective (toEnd (k := k) (G := G)) := by
  intro η
  have h : ∀ m, transition k G m ((η.app (levelObj k G (m + 1))).hom (1 : Level k G (m + 1))) =
      (η.app (levelObj k G m)).hom (1 : Level k G m) := by
    intro m
    refine (end_comm η (V := levelObj k G (m + 1)) (W := levelObj k G m)
      (transition k G m).toLinearMap (fun g x => ?_) (1 : Level k G (m + 1))).trans ?_
    · exact map_mul (transition k G m) (Ideal.Quotient.mk _ (MonoidAlgebra.of k G g)) x
    · exact congrArg _ (map_one (transition k G m))
  refine ⟨⟨fun m => (η.app (levelObj k G m)).hom (1 : Level k G m), h⟩, end_ext fun V v => ?_⟩
  have hV := hasLength V
  refine (end_comm η (V := levelObj k G _) (W := V) (orbitMap V.obj.ρ hV v) (orbitMap_comm hV v)
    (1 : Level k G _)).trans ?_
  refine congrArg _ ?_
  change V.obj.ρ.asAlgebraHom 1 v = v
  rw [map_one]
  rfl

/-- **The completed group algebra is the algebra of natural endomorphisms of the fibre functor.** -/
def fibreEquiv : GroupAlgebraCompletion k G ≃ₐ[k] End (fibre k G) :=
  AlgEquiv.ofBijective toEnd ⟨toEnd_injective, toEnd_surjective⟩

/-- An element of the group gives the family of its actions. -/
theorem fibreEquiv_of (g : G) (V : (nilpotent k G).FullSubcategory) :
    ((fibreEquiv (of k G (MonoidAlgebra.of k G g))).app V).hom = V.obj.ρ g := by
  refine (action_of (hasLength V) _).trans ?_
  rw [Representation.asAlgebraHom_of]

/-- **The filtration is by the representations of bounded length**: an element lies in the `m`-th
step exactly when it acts as zero on all representations of nilpotent length at most `m`. -/
theorem mem_filtration_iff {x : GroupAlgebraCompletion k G} {m : ℕ} :
    x ∈ filtration k G m ↔ ∀ V : (nilpotent k G).FullSubcategory, HasLength V.obj.ρ m →
      (fibreEquiv x).app V = 0 := by
  constructor
  · intro hx V hV
    refine ModuleCat.hom_ext ?_
    refine (DFunLike.congr_fun (action_congr (hasLength V) hV) x).trans ?_
    exact (congrArg _ (LinearMap.mem_ker.1 hx)).trans (map_zero _)
  · intro h
    refine LinearMap.mem_ker.2 ?_
    exact (action_levelRep_one (hasLength (levelObj k G m)) x).symm.trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (h (levelObj k G m) (hasLength_levelRep m))) (1 : Level k G m))

end FibreFunctor

end Checks.MalcevCompletion
