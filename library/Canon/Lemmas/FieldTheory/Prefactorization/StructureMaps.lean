/-
Prefactorization algebras with values in modules, by their structure maps.
-/
import Canon.FieldTheory.Prefactorization
import Mathlib.Algebra.Homology.Single
import Mathlib.Data.Finite.Sum
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Logic.Equiv.Bool

/-!
# The structure maps of a prefactorization algebra

Costello and Gwilliam define a prefactorization algebra with values in vector spaces by linear maps
out of the tensor products over finite families of pairwise disjoint opens. Here is that
definition, and the prefactorization algebra of complexes in degree zero that it gives.

## Main definitions

* `PrefactorizationAlgebra.StructureMaps M`: the structure maps of the source on modules `M U`.
* `PrefactorizationAlgebra.StructureMaps.toAlgebra`: their prefactorization algebra.
-/

universe v u w

open CategoryTheory TopologicalSpace PiTensorProduct
open scoped TensorProduct

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]

/-- The opens `U i` are pairwise disjoint and lie inside `V`. -/
structure IsDisjointIn {ι : Type} (U : ι → Opens X) (V : Opens X) : Prop where
  le (i : ι) : U i ≤ V
  disjoint : Pairwise fun i j => Disjoint (U i) (U j)

variable {ι κ : Type} {U : ι → Opens X} {V W : Opens X}

theorem IsDisjointIn.comp (h : IsDisjointIn U V) (e : κ ≃ ι) : IsDisjointIn (fun k => U (e k)) V :=
  ⟨fun k => h.le (e k), fun _ _ hkl => h.disjoint (e.injective.ne hkl)⟩

theorem IsDisjointIn.sigma {κ : ι → Type} {U : ∀ i, κ i → Opens X} {V : ι → Opens X}
    (hU : ∀ i, IsDisjointIn (U i) (V i)) (hV : IsDisjointIn V W) :
    IsDisjointIn (fun x : Σ i, κ i => U x.1 x.2) W := by
  refine ⟨fun x => ((hU x.1).le x.2).trans (hV.le x.1), ?_⟩
  rintro ⟨i, k⟩ ⟨j, l⟩ hne
  by_cases hij : i = j
  · subst hij
    exact (hU i).disjoint fun hkl => hne (congrArg (Sigma.mk i) hkl)
  · exact (hV.disjoint hij).mono ((hU i).le k) ((hU j).le l)

theorem isDisjointIn_unit (h : V ≤ W) : IsDisjointIn (fun _ : Unit => V) W :=
  ⟨fun _ => h, fun _ _ hij => (hij rfl).elim⟩

/-- **A prefactorization algebra as Costello and Gwilliam define it** (p. 1 and 2 of their survey):
on a family of modules `M U`, one for every open subset `U`, a linear map `⨂ i, M (U i) → M V` for
every finite family of pairwise disjoint opens `U i` inside `V`. The family is not ordered, an open
inside itself gives the identity, and the triangle of the source commutes: if the opens `U i k` lie
inside the members `V i` of a family inside `W`, then the map of all of them is the composite of the
maps of the families `U i` with that of `V`. -/
structure StructureMaps (M : Opens X → ModuleCat.{v} R) where
  /-- The structure map of a finite family. -/
  map {ι : Type} [Finite ι] {U : ι → Opens X} {V : Opens X} (h : IsDisjointIn U V) :
    (⨂[R] i, M (U i)) →ₗ[R] M V
  map_equiv {ι κ : Type} [Finite ι] [Finite κ] (e : κ ≃ ι) {U : ι → Opens X} {V : Opens X}
    (h : IsDisjointIn U V) (a : ∀ i, M (U i)) :
    map (h.comp e) (⨂ₜ[R] k, a (e k)) = map h (⨂ₜ[R] i, a i)
  map_self {U : Opens X} (a : M U) : map (isDisjointIn_unit (le_refl U)) (⨂ₜ[R] _, a) = a
  map_map {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)] {U : ∀ i, κ i → Opens X}
    {V : ι → Opens X} {W : Opens X} (hU : ∀ i, IsDisjointIn (U i) (V i)) (hV : IsDisjointIn V W)
    (a : ∀ i k, M (U i k)) :
    map hV (⨂ₜ[R] i, map (hU i) (⨂ₜ[R] k, a i k)) =
      map (IsDisjointIn.sigma hU hV) (⨂ₜ[R] x, a x.1 x.2)

namespace StructureMaps

variable {M : Opens X → ModuleCat.{v} R} (P : StructureMaps M) {U₁ U₂ V₁ V₂ S : Opens X}

/-- Families that agree up to their numbering have the same product. -/
theorem map_congr {ι κ : Type} [Finite ι] [Finite κ] (e : κ ≃ ι) {U : ι → Opens X}
    {U' : κ → Opens X} {h : IsDisjointIn U W} {h' : IsDisjointIn U' W} {a : ∀ i, M (U i)}
    {a' : ∀ k, M (U' k)} (hU : ∀ k, U' k = U (e k)) (ha : ∀ k, HEq (a' k) (a (e k))) :
    P.map h' (⨂ₜ[R] k, a' k) = P.map h (⨂ₜ[R] i, a i) := by
  obtain rfl : U' = fun k => U (e k) := funext hU
  obtain rfl : a' = fun k => a (e k) := funext fun k => eq_of_heq (ha k)
  exact P.map_equiv e h a

/-- The structure map of an inclusion. -/
noncomputable def extend (h : V ≤ W) : M V →ₗ[R] M W :=
  P.map (isDisjointIn_unit h) ∘ₗ (subsingletonEquiv (s := fun _ : Unit => M V) ()).symm.toLinearMap

theorem extend_apply (h : V ≤ W) (a : M V) :
    P.extend h a = P.map (isDisjointIn_unit h) (⨂ₜ[R] _, a) :=
  congrArg (P.map _) (subsingletonEquiv_symm_apply' () a)

theorem extend_map {ι : Type} [Finite ι] {U : ι → Opens X} (h : IsDisjointIn U V) (hV : V ≤ W)
    (h' : IsDisjointIn U W) (a : ∀ i, M (U i)) :
    P.extend hV (P.map h (⨂ₜ[R] i, a i)) = P.map h' (⨂ₜ[R] i, a i) :=
  (P.extend_apply hV _).trans
    ((P.map_map (fun _ : Unit => h) (isDisjointIn_unit hV) fun _ i => a i).trans
      (P.map_congr (Equiv.uniqueSigma fun _ : Unit => ι) (fun _ => rfl) fun _ => HEq.rfl))

/-- The two opens of a pair. -/
def pairOpen (U V : Opens X) (i : Bool) : Opens X :=
  bif i then V else U

/-- Two elements as a family. -/
def pairElement (a : M U₁) (b : M U₂) : ∀ i, M (pairOpen U₁ U₂ i)
  | false => a
  | true => b

theorem isDisjointIn_pair (h₁ : U₁ ≤ W) (h₂ : U₂ ≤ W) (h : Disjoint U₁ U₂) :
    IsDisjointIn (pairOpen U₁ U₂) W := by
  refine ⟨by rintro (_ | _) <;> assumption, ?_⟩
  rintro (_ | _) (_ | _) hij
  exacts [(hij rfl).elim, h, h.symm, (hij rfl).elim]

theorem isLinearMap_left (h : IsDisjointIn (pairOpen U₁ U₂) W) (b : M U₂) :
    IsLinearMap R fun a : M U₁ => P.map h (tprod R (pairElement a b)) := by
  have e (a : M U₁) : pairElement a b = Function.update (pairElement (0 : M U₁) b) false a := by
    refine Function.eq_update_iff.2 ⟨rfl, ?_⟩
    rintro (_ | _) hi
    exacts [(hi rfl).elim, rfl]
  rw [funext fun a => congrArg (fun z => P.map h (tprod R z)) (e a)]
  exact (P.map h ∘ₗ (tprod R).toLinearMap _ false).isLinear

theorem isLinearMap_right (h : IsDisjointIn (pairOpen U₁ U₂) W) (a : M U₁) :
    IsLinearMap R fun b : M U₂ => P.map h (tprod R (pairElement a b)) := by
  have e (b : M U₂) : pairElement a b = Function.update (pairElement a (0 : M U₂)) true b := by
    refine Function.eq_update_iff.2 ⟨rfl, ?_⟩
    rintro (_ | _) hi
    exacts [rfl, (hi rfl).elim]
  rw [funext fun b => congrArg (fun z => P.map h (tprod R z)) (e b)]
  exact (P.map h ∘ₗ (tprod R).toLinearMap _ true).isLinear

/-- The structure map of two opens. -/
noncomputable def pair (h₁ : U₁ ≤ W) (h₂ : U₂ ≤ W) (h : Disjoint U₁ U₂) :
    M U₁ →ₗ[R] M U₂ →ₗ[R] M W :=
  LinearMap.mk₂ R
    (fun a b => P.map (isDisjointIn_pair h₁ h₂ h) (tprod R (pairElement a b)))
    (fun a a' b => (P.isLinearMap_left _ b).1 a a') (fun c a b => (P.isLinearMap_left _ b).2 c a)
    (fun a b b' => (P.isLinearMap_right _ a).1 b b') fun c a b => (P.isLinearMap_right _ a).2 c b

theorem pair_apply (h₁ : U₁ ≤ W) (h₂ : U₂ ≤ W) (h : Disjoint U₁ U₂) (a : M U₁) (b : M U₂) :
    P.pair h₁ h₂ h a b = P.map (isDisjointIn_pair h₁ h₂ h) (tprod R (pairElement a b)) :=
  rfl

section Sum

variable {ι₁ ι₂ : Type} {F₁ : ι₁ → Opens X} {F₂ : ι₂ → Opens X}

/-- Two families of elements as one. -/
def sumElement (a₁ : ∀ i, M (F₁ i)) (a₂ : ∀ i, M (F₂ i)) : ∀ i, M (Sum.elim F₁ F₂ i)
  | .inl i => a₁ i
  | .inr i => a₂ i

theorem isDisjointIn_sum (h₁ : IsDisjointIn F₁ V₁) (h₂ : IsDisjointIn F₂ V₂) (hV₁ : V₁ ≤ W)
    (hV₂ : V₂ ≤ W) (h : Disjoint V₁ V₂) : IsDisjointIn (Sum.elim F₁ F₂) W := by
  refine ⟨?_, ?_⟩
  · rintro (i | i)
    exacts [(h₁.le i).trans hV₁, (h₂.le i).trans hV₂]
  · rintro (i | i) (j | j) hij
    exacts [h₁.disjoint fun e => hij (congrArg _ e), h.mono (h₁.le i) (h₂.le j),
      h.symm.mono (h₂.le i) (h₁.le j), h₂.disjoint fun e => hij (congrArg _ e)]

/-- The product of the products of two families. -/
theorem pair_map [Finite ι₁] [Finite ι₂] (h₁ : IsDisjointIn F₁ V₁) (h₂ : IsDisjointIn F₂ V₂)
    (hV₁ : V₁ ≤ W) (hV₂ : V₂ ≤ W) (h : Disjoint V₁ V₂) (a₁ : ∀ i, M (F₁ i)) (a₂ : ∀ i, M (F₂ i)) :
    P.pair hV₁ hV₂ h (P.map h₁ (tprod R a₁)) (P.map h₂ (tprod R a₂)) =
      P.map (isDisjointIn_sum h₁ h₂ hV₁ hV₂ h) (tprod R (sumElement a₁ a₂)) := by
  have (i : Bool) : Finite (bif i then ι₂ else ι₁) := by cases i <;> assumption
  have e := P.map_map (κ := fun i => bif i then ι₂ else ι₁) (V := pairOpen V₁ V₂)
    (U := fun i => i.rec F₁ F₂) (fun i => i.rec h₁ h₂) (isDisjointIn_pair hV₁ hV₂ h)
    fun i => i.rec a₁ a₂
  refine Eq.trans (congrArg (fun z => P.map (isDisjointIn_pair hV₁ hV₂ h) (tprod R z)) ?_)
    (e.trans (P.map_congr (Equiv.sumEquivSigmaBool ι₁ ι₂).symm ?_ ?_))
  · funext i
    cases i <;> rfl
  · rintro ⟨_ | _, i⟩ <;> rfl
  · rintro ⟨_ | _, i⟩ <;> exact HEq.rfl

end Sum

/-! ### The algebra of complexes in degree zero -/

/-- The complex with a module in degree zero. -/
noncomputable abbrev inDegreeZero (N : ModuleCat.{v} R) : CochainComplex (ModuleCat.{v} R) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N

/-- The element of the module that a homogeneous element of the complex is. -/
noncomputable def toBase (N : ModuleCat.{v} R) (p : ℤ) : (inDegreeZero N).X p →ₗ[R] N :=
  if hp : p = 0 then (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 N p hp).hom.hom else 0

/-- An element of the module as an element of the complex, zero in the degrees other than zero. -/
noncomputable def ofBase (N : ModuleCat.{v} R) (p : ℤ) : N →ₗ[R] (inDegreeZero N).X p :=
  if hp : p = 0 then (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 N p hp).inv.hom else 0

variable {N N' : ModuleCat.{v} R} {p q r : ℤ}

theorem toBase_of_ne (hp : p ≠ 0) (x : (inDegreeZero N).X p) : toBase N p x = 0 := by
  simp [toBase, hp]

theorem toBase_ofBase (a : N) : toBase N 0 (ofBase N 0 a) = a := by
  simp [toBase, ofBase]

theorem ofBase_toBase (x : (inDegreeZero N).X p) : ofBase N p (toBase N p x) = x := by
  by_cases hp : p = 0
  · subst hp
    simp [toBase, ofBase]
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 N p hp)
    exact Subsingleton.elim _ _

theorem single_map_ofBase (f : N ⟶ N') (a : N) :
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map f).f p (ofBase N p a) =
      ofBase N' p (f a) := by
  by_cases hp : p = 0
  · subst hp
    simp [ofBase, HomologicalComplex.single_map_f_self, HomologicalComplex.singleObjXSelf]
  · simp [ofBase, hp]

theorem toBase_single_map (f : N ⟶ N') (x : (inDegreeZero N).X p) :
    toBase N' p (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map f).f p x) =
      f (toBase N p x) := by
  by_cases hp : p = 0
  · subst hp
    conv_lhs => rw [← ofBase_toBase x, single_map_ofBase, toBase_ofBase]
  · rw [toBase_of_ne hp, toBase_of_ne hp, map_zero]

theorem extend_self (a : M V) : P.extend (le_refl V) a = a :=
  (P.extend_apply _ a).trans (P.map_self a)

theorem extend_extend (h : S ≤ V) (h' : V ≤ W) (a : M S) :
    P.extend h' (P.extend h a) = P.extend (h.trans h') a := by
  rw [P.extend_apply h, P.extend_apply (h.trans h')]
  exact P.extend_map _ _ _ _

theorem extend_pair (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (h : Disjoint U₁ U₂) (hV : V ≤ W) (a : M U₁)
    (b : M U₂) : P.extend hV (P.pair h₁ h₂ h a b) = P.pair (h₁.trans hV) (h₂.trans hV) h a b :=
  P.extend_map _ _ _ _

theorem pair_extend (h₁ : U₁ ≤ V₁) (h₂ : U₂ ≤ V₂) (hV₁ : V₁ ≤ W) (hV₂ : V₂ ≤ W)
    (h : Disjoint V₁ V₂) (a : M U₁) (b : M U₂) :
    P.pair hV₁ hV₂ h (P.extend h₁ a) (P.extend h₂ b) =
      P.pair (h₁.trans hV₁) (h₂.trans hV₂) (h.mono h₁ h₂) a b := by
  rw [P.extend_apply, P.extend_apply]
  refine (P.pair_map _ _ _ _ _ _ _).trans (P.map_congr
    ⟨Sum.elim (fun _ => false) fun _ => true, fun i => bif i then .inr () else .inl (), ?_, ?_⟩
    ?_ ?_)
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> exact HEq.rfl

theorem pair_comm (h₁ : U₁ ≤ W) (h₂ : U₂ ≤ W) (h : Disjoint U₁ U₂) (a : M U₁) (b : M U₂) :
    P.pair h₁ h₂ h a b = P.pair h₂ h₁ h.symm b a := by
  refine P.map_congr Equiv.boolNot ?_ ?_
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> exact HEq.rfl

theorem pair_assoc {U₃ : Opens X} (h₁ : U₁ ≤ S) (h₂ : U₂ ≤ S) (h₁₂ : Disjoint U₁ U₂) (hS : S ≤ W)
    (h₃ : U₃ ≤ W) (hS₃ : Disjoint S U₃) (h₂' : U₂ ≤ V) (h₃' : U₃ ≤ V) (h₂₃ : Disjoint U₂ U₃)
    (h₁' : U₁ ≤ W) (hV : V ≤ W) (h₁V : Disjoint U₁ V) (a : M U₁) (b : M U₂) (c : M U₃) :
    P.pair hS h₃ hS₃ (P.pair h₁ h₂ h₁₂ a b) c = P.pair h₁' hV h₁V a (P.pair h₂' h₃' h₂₃ b c) := by
  refine (congrArg (P.pair hS h₃ hS₃ _) (P.map_self c).symm).trans
    ((P.pair_map _ _ _ _ _ _ _).trans (Eq.trans (P.map_congr
    ⟨Sum.elim (fun i => bif i then .inr false else .inl ()) fun _ => .inr true,
      Sum.elim (fun _ => .inl false) fun i => bif i then .inr () else .inl true, ?_, ?_⟩ ?_ ?_)
    ((P.pair_map _ _ _ _ _ _ _).symm.trans
      (congrArg (fun z => P.pair h₁' hV h₁V z _) (P.map_self a)))))
  · rintro ((_ | _) | _) <;> rfl
  · rintro (_ | _ | _) <;> rfl
  · rintro ((_ | _) | _) <;> rfl
  · rintro ((_ | _) | _) <;> exact HEq.rfl

theorem isDisjointIn_empty : IsDisjointIn (Empty.elim : Empty → Opens X) W :=
  ⟨Empty.rec, Empty.rec⟩

/-- The structure map of no open, on the empty tensor product. -/
noncomputable def unit : M ⊥ :=
  P.map isDisjointIn_empty (tprod R Empty.rec)

theorem unit_pair (h : V ≤ W) (a : M V) :
    P.pair bot_le h disjoint_bot_left P.unit a = P.extend h a := by
  refine (congrArg (P.pair _ _ _ _) (P.map_self a).symm).trans
    ((P.pair_map _ _ _ _ _ _ _).trans (Eq.trans (P.map_congr (Equiv.emptySum Empty Unit) ?_ ?_)
      (P.extend_apply h a).symm))
  · rintro (_ | _)
    · contradiction
    · rfl
  · rintro (_ | _)
    · contradiction
    · exact HEq.rfl

theorem toBase_ofBase_pair (h₁ : U₁ ≤ W) (h₂ : U₂ ≤ W) (h : Disjoint U₁ U₂) (hr : p + q = r)
    (a : (inDegreeZero (M U₁)).X p) (b : (inDegreeZero (M U₂)).X q) :
    toBase _ r (ofBase _ r (P.pair h₁ h₂ h (toBase _ p a) (toBase _ q b))) =
      P.pair h₁ h₂ h (toBase _ p a) (toBase _ q b) := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · obtain rfl : r = 0 := by omega
      exact toBase_ofBase _
    · simp [toBase_of_ne hq]
  · simp [toBase_of_ne hp]

/-- **The prefactorization algebra of structure maps**, with its modules in degree zero. -/
noncomputable def toAlgebra : PrefactorizationAlgebra.{v} R X where
  obj U := inDegreeZero (M U)
  extend h := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (ModuleCat.ofHom (P.extend h))
  extend_refl U := by
    have : ModuleCat.ofHom (P.extend (le_refl U)) = 𝟙 (M U) := by
      ext a
      exact P.extend_self a
    rw [this, CategoryTheory.Functor.map_id]
  extend_trans h h' := by
    rw [← Functor.map_comp]
    congr 1
    ext a
    exact P.extend_extend h h' a
  mul {U V W} hU hV h {p q r} _ :=
    ((P.pair hU hV h).compl₁₂ (toBase _ p) (toBase _ q)).compr₂ (ofBase _ r)
  one := ofBase _ 0 P.unit
  d_mul {U V W} hU hV h {p q r} hr a b := by simp
  extend_mul {U V W W'} hU hV h hW {p q r} hr a b :=
    (single_map_ofBase _ _).trans (congrArg (ofBase _ r) (P.extend_pair hU hV h hW _ _))
  mul_extend {U' U V' V W} hU' hV' hU hV h {p q r} hr a b :=
    congrArg (ofBase _ r) ((congrArg₂ (fun x y => P.pair hU hV h x y) (toBase_single_map _ a)
      (toBase_single_map _ b)).trans (P.pair_extend hU' hV' hU hV h _ _))
  mul_comm {U V W} hU hV h {p q r} hr a b := by
    by_cases hp : p = 0
    · subst hp
      simpa using congrArg (ofBase _ r) (P.pair_comm hU hV h _ _)
    · simp [toBase_of_ne hp]
  mul_assoc {U V W S S' T} hU hV hUV hV' hW hVW hS hWT hSW hUT hS' hUS' {p q r pq qr t} hpq hqr ht
      a b c :=
    congrArg (ofBase _ t) ((congrArg (fun z => P.pair hS hWT hSW z _)
      (P.toBase_ofBase_pair hU hV hUV hpq a b)).trans
        ((P.pair_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
          (congrArg (P.pair hUT hS' hUS' _) (P.toBase_ofBase_pair hV' hW hVW hqr b c).symm)))
  one_mul {U W} hU {p} a := by
    refine (congrArg (ofBase _ p) ((congrArg (fun z => P.pair bot_le hU disjoint_bot_left z _)
      (toBase_ofBase _)).trans (P.unit_pair hU _))).trans ?_
    conv_rhs => rw [← ofBase_toBase a]
    exact (single_map_ofBase _ _).symm

/-! ### Products of finite families -/

theorem map_of_isEmpty {ι : Type} [Finite ι] [IsEmpty ι] {U : ι → Opens X} (h : IsDisjointIn U W)
    (a : ∀ i, M (U i)) : P.map h (tprod R a) = P.extend bot_le P.unit :=
  (P.map_congr (h := isDisjointIn_empty) (Equiv.equivOfIsEmpty ι Empty) isEmptyElim
    isEmptyElim).trans (P.extend_map isDisjointIn_empty bot_le isDisjointIn_empty _).symm

theorem map_succ {k : ℕ} {U : Fin (k + 1) → Opens X} (h : IsDisjointIn U W)
    (hS : IsDisjointIn (fun i : Fin k => U i.succ) S) (hW : S ≤ W) (hd : Disjoint (U 0) S)
    (a : ∀ i, M (U i)) : P.map h (tprod R a) =
      P.pair (h.le 0) hW hd (a 0) (P.map hS (⨂ₜ[R] i, a i.succ)) := by
  refine Eq.trans (P.map_congr ⟨Fin.cases (.inl ()) .inr, Sum.elim (fun _ => 0) Fin.succ, ?_, ?_⟩
    ?_ ?_) ((P.pair_map _ _ _ _ _ _ _).symm.trans
      (congrArg (fun z => P.pair (h.le 0) hW hd z _) (P.map_self (a 0))))
  · exact fun i => i.cases rfl fun _ => rfl
  · rintro (_ | _) <;> rfl
  · exact fun i => i.cases rfl fun _ => rfl
  · exact fun i => i.cases HEq.rfl fun _ => HEq.rfl

theorem toBase_ofBase_map {k : ℕ} {U : Fin k → Opens X} (h : IsDisjointIn U W) {p : Fin k → ℤ}
    (hr : ∑ i, p i = r) (a : ∀ i, (inDegreeZero (M (U i))).X (p i)) :
    toBase _ r (ofBase _ r (P.map h (⨂ₜ[R] i, toBase _ (p i) (a i)))) =
      P.map h (⨂ₜ[R] i, toBase _ (p i) (a i)) := by
  by_cases hp : ∀ i, p i = 0
  · obtain rfl : r = 0 := by simpa [hp] using hr.symm
    exact toBase_ofBase _
  · obtain ⟨i, hi⟩ := not_forall.1 hp
    rw [(tprod R).map_coord_zero i (toBase_of_ne hi (a i)), map_zero, map_zero, map_zero]

/-- The products of the algebra are the structure maps. -/
theorem prod_toAlgebra {k : ℕ} {U : Fin k → Opens X} (h : IsDisjointIn U W) {p : Fin k → ℤ}
    (hr : ∑ i, p i = r) (a : ∀ i, (P.toAlgebra.obj (U i)).X (p i)) :
    P.toAlgebra.prod U h.le h.disjoint hr a =
      ofBase (M W) r (P.map h (⨂ₜ[R] i, toBase (M (U i)) (p i) (a i))) := by
  induction k generalizing W r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr.symm
    refine Eq.trans ?_ (congrArg _ (P.map_of_isEmpty h _).symm)
    exact single_map_ofBase (ModuleCat.ofHom (P.extend bot_le)) P.unit
  | succ k ih =>
    have hS : IsDisjointIn (fun i : Fin k => U i.succ) (⨆ i : Fin k, U i.succ) :=
      ⟨fun i => le_iSup (fun j : Fin k => U j.succ) i,
        fun _ _ hij => h.disjoint fun e => hij (Fin.succ_injective _ e)⟩
    refine Eq.trans ?_ (congrArg _ (P.map_succ h hS (iSup_le fun i => h.le i.succ)
      (disjoint_iSup_iff.2 fun i => h.disjoint (Fin.succ_ne_zero i).symm) _).symm)
    exact congrArg (fun z => ofBase (M W) r (P.pair _ _ _ _ z))
      ((congrArg (toBase _ _) (ih hS rfl _)).trans (P.toBase_ofBase_map hS rfl _))

/-- Structure maps are determined by their algebra. -/
theorem toAlgebra_injective : Function.Injective (toAlgebra (M := M)) := by
  intro P Q h
  unfold toAlgebra at h
  injection h with _ he hm ho
  have he' {V W : Opens X} (h : V ≤ W) (a : M V) : P.extend h a = Q.extend h a := by
    have := ConcreteCategory.congr_hom congr(HomologicalComplex.Hom.f ($he h) 0) (ofBase _ 0 a)
    have := congrArg (toBase _ 0) this
    simpa [toBase_single_map, toBase_ofBase] using this
  have hm' {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) (a : M U) (b : M V) :
      P.pair hU hV h a b = Q.pair hU hV h a b := by
    have := congrArg (toBase _ 0) congr($hm hU hV h (zero_add 0) (ofBase _ 0 a) (ofBase _ 0 b))
    simpa [toBase_ofBase] using this
  have ho' : P.unit = Q.unit := by simpa [toBase_ofBase] using congrArg (toBase _ 0) ho
  have key {k : ℕ} {U : Fin k → Opens X} {W : Opens X} (h : IsDisjointIn U W) (a : ∀ i, M (U i)) :
      P.map h (tprod R a) = Q.map h (tprod R a) := by
    induction k generalizing W with
    | zero => rw [P.map_of_isEmpty, Q.map_of_isEmpty, he', ho']
    | succ k ih =>
      have hS : IsDisjointIn (fun i : Fin k => U i.succ) (⨆ i : Fin k, U i.succ) :=
        ⟨fun i => le_iSup (fun j : Fin k => U j.succ) i,
          fun _ _ hij => h.disjoint fun e => hij (Fin.succ_injective _ e)⟩
      have hW := iSup_le fun i : Fin k => h.le i.succ
      have hd := disjoint_iSup_iff.2 fun i : Fin k => h.disjoint (Fin.succ_ne_zero i).symm
      rw [P.map_succ h hS hW hd, Q.map_succ h hS hW hd, hm', ih]
  have key' {ι : Type} [Finite ι] {U : ι → Opens X} {W : Opens X} (h : IsDisjointIn U W) :
      P.map h = Q.map h := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    ext a
    exact (P.map_equiv e.symm h a).symm.trans ((key _ _).trans (Q.map_equiv e.symm h a))
  cases P
  cases Q
  congr
  funext ι _ U W h
  exact key' h

end StructureMaps

end PrefactorizationAlgebra
