import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# The simplicial module of a complex of length one

The Dold-Kan correspondence sends a complex `d : M₁ ⟶ M₀` of modules to a simplicial module whose
underlying simplicial set is the nerve of the action groupoid of `d`: its objects are the elements
of `M₀`, its maps `x ⟶ y` the `a` in `M₁` with `y = x + d a`.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
open AlgebraicTopology.NormalizedMooreComplex (objX objD)

noncomputable section

namespace ComplementaryLemmas

section Normalized

variable {R : Type v} [Ring R] (X : SimplicialObject (ModuleCat.{u} R))

/-- The differential of the normalised complex is the zeroth face. -/
theorem normalizedMooreComplex_d_arrow (n : ℕ) :
    ((normalizedMooreComplex (ModuleCat.{u} R)).obj X).d (n + 1) n ≫ (objX X n).arrow =
      (objX X (n + 1)).arrow ≫ X.δ 0 := by
  rw [show ((normalizedMooreComplex (ModuleCat.{u} R)).obj X).d (n + 1) n = objD X n from
    normalizedMooreComplex_objD X n]
  cases n with
  | zero =>
    change ((objX X 1).arrow ≫ X.δ (0 : Fin 2) ≫ inv (⊤ : Subobject (X _⦋0⦌)).arrow) ≫
      (⊤ : Subobject (X _⦋0⦌)).arrow = _
    simp
  | succ n =>
    dsimp only [objD]
    exact Subobject.factorThru_arrow _ _ _

/-- All faces but the zeroth of a normalised chain vanish. -/
theorem objX_arrow_δ_succ (n : ℕ) (k : Fin (n + 1)) :
    (objX X (n + 1)).arrow ≫ X.δ k.succ = 0 := by
  change (Finset.univ.inf fun j : Fin (n + 1) => kernelSubobject (X.δ j.succ)).arrow ≫ _ = 0
  rw [← Subobject.factorThru_arrow _ _ (Subobject.finset_inf_arrow_factors Finset.univ
    (fun j : Fin (n + 1) => kernelSubobject (X.δ j.succ)) k (Finset.mem_univ _)),
    Category.assoc, kernelSubobject_arrow_comp, comp_zero]

variable {X} {K : ChainComplex (ModuleCat.{u} R) ℕ} (f : ∀ n, K.X n ⟶ X _⦋n⦌)

/-- A complex is the normalised complex of a simplicial module if its terms are embedded as the
simplices whose faces but the zeroth vanish, and its differential is the zeroth face. -/
def normalizedIso (hf : ∀ n, Function.Injective (f n)) (h₀ : Function.Surjective (f 0))
    (hz : ∀ n (k : Fin (n + 1)), f (n + 1) ≫ X.δ k.succ = 0)
    (hs : ∀ n (s : X _⦋n + 1⦌), (∀ k : Fin (n + 1), X.δ k.succ s = 0) → ∃ c, f (n + 1) c = s)
    (hd : ∀ n, f (n + 1) ≫ X.δ 0 = K.d (n + 1) n ≫ f n) :
    K ≅ (normalizedMooreComplex (ModuleCat.{u} R)).obj X := by
  have hfac (n : ℕ) : (objX X n).Factors (f n) := by
    cases n with
    | zero => exact Subobject.top_factors _
    | succ n => exact (Subobject.finset_inf_factors _).2 fun k _ =>
        kernelSubobject_factors _ _ (hz n k)
  let g (n : ℕ) := (objX X n).factorThru (f n) (hfac n)
  have hg (n : ℕ) : g n ≫ (objX X n).arrow = f n := Subobject.factorThru_arrow _ _ _
  have hi (n : ℕ) : Function.Injective (objX X n).arrow :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hm (n : ℕ) : Function.Bijective (g n) := by
    refine ⟨fun a b h => hf n ?_, fun s => ?_⟩
    · rw [← hg]
      exact congrArg (objX X n).arrow h
    · obtain ⟨c, hc⟩ : ∃ c, f n c = (objX X n).arrow s := by
        cases n with
        | zero => exact h₀ _
        | succ n => exact hs n _ fun k => congr($(objX_arrow_δ_succ X n k) s)
      exact ⟨c, hi n ((congr($(hg n) c)).trans hc)⟩
  have (n : ℕ) : IsIso (g n) := (ConcreteCategory.isIso_iff_bijective _).2 (hm n)
  let e (n : ℕ) : K.X n ≅ (objX X n : ModuleCat.{u} R) := asIso (g n)
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  rintro _ n rfl
  refine (cancel_mono (objX X n).arrow).1 ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (g (n + 1) ≫ ·) (normalizedMooreComplex_d_arrow X n)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (K.d (n + 1) n ≫ ·) (hg n)).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.δ 0) (hg (n + 1))).trans (hd n))

/-- The simplicial module of a complex whose terms are embedded as the simplices whose faces but the
zeroth vanish. -/
def inverseIso (hf : ∀ n, Function.Injective (f n)) (h₀ : Function.Surjective (f 0))
    (hz : ∀ n (k : Fin (n + 1)), f (n + 1) ≫ X.δ k.succ = 0)
    (hs : ∀ n (s : X _⦋n + 1⦌), (∀ k : Fin (n + 1), X.δ k.succ s = 0) → ∃ c, f (n + 1) c = s)
    (hd : ∀ n, f (n + 1) ≫ X.δ 0 = K.d (n + 1) n ≫ f n) :
    Abelian.DoldKan.equivalence.inverse.obj K ≅ X :=
  Abelian.DoldKan.equivalence.inverse.mapIso (normalizedIso f hf h₀ hz hs hd) ≪≫
    Abelian.DoldKan.equivalence.unitIso.symm.app X

end Normalized

section Groupoid

variable {R : Type v} [Ring R] {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M]
  [Module R N]

/-- The action groupoid of a linear map `d : M → N`: its objects are the elements of `N`. -/
structure ActionGroupoid (_ : M →ₗ[R] N) where
  /-- The element of `N`. -/
  pt : N

variable (d : M →ₗ[R] N)

theorem eq_add_map_add {x y z : N} {a b : M} (ha : y = x + d a) (hb : z = y + d b) :
    z = x + d (a + b) := by
  rw [hb, ha, map_add, add_assoc]

theorem eq_add_map_neg {x y : N} {a : M} (ha : y = x + d a) : x = y + d (-a) := by
  rw [ha, map_neg, add_neg_cancel_right]

/-- The maps `x ⟶ y` of the action groupoid of `d` are the `a` with `y = x + d a`, composed by
addition. -/
instance : Groupoid (ActionGroupoid d) where
  Hom x y := {a : M // y.pt = x.pt + d a}
  id x := ⟨0, by simp⟩
  comp a b := ⟨a.1 + b.1, eq_add_map_add d a.2 b.2⟩
  id_comp a := Subtype.ext (zero_add a.1)
  comp_id a := Subtype.ext (add_zero a.1)
  assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  inv a := ⟨-a.1, eq_add_map_neg d a.2⟩
  inv_comp a := Subtype.ext (neg_add_cancel a.1)
  comp_inv a := Subtype.ext (add_neg_cancel a.1)

/-- The diagrams in the action groupoid of `d` with a vertex for each index and a map between any
two of them, as a module. -/
def simplices (ι : Type) : Submodule R ((ι → N) × (ι → ι → M)) where
  carrier := {s | (∀ i j k, s.2 i j + s.2 j k = s.2 i k) ∧ ∀ i j, s.1 j = s.1 i + d (s.2 i j)}
  add_mem' {s t} hs ht := ⟨fun i j k => by simp [← hs.1 i j k, ← ht.1 i j k]; abel,
    fun i j => by simp [hs.2 i j, ht.2 i j]; abel⟩
  zero_mem' := ⟨fun _ _ _ => add_zero 0, fun i j => by simp⟩
  smul_mem' c s hs := ⟨fun i j k => by simp [← hs.1 i j k],
    fun i j => by simp [hs.2 i j]⟩

/-- The restriction of a diagram along a map of indices. -/
def restrict {ι κ : Type} (θ : ι → κ) : simplices d κ →ₗ[R] simplices d ι where
  toFun s := ⟨(fun i => s.1.1 (θ i), fun i j => s.1.2 (θ i) (θ j)),
    fun _ _ _ => s.2.1 _ _ _, fun _ _ => s.2.2 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The nerve of the action groupoid of `d` as a simplicial module. -/
def nerveModule : SimplicialObject (ModuleCat.{u} R) where
  obj Δ := ModuleCat.of R (simplices d (Fin (Δ.unop.len + 1)))
  map θ := ModuleCat.ofHom (restrict d θ.unop.toOrderHom)

/-- The edge from the first vertex to another one. -/
def firstEdge {n : ℕ} (F : ComposableArrows (ActionGroupoid d) n) (i : Fin (n + 1)) : M :=
  (F.map (homOfLE (Fin.zero_le i))).1

theorem firstEdge_add {n : ℕ} (F : ComposableArrows (ActionGroupoid d) n) {i j : Fin (n + 1)}
    (h : i ≤ j) : firstEdge d F i + (F.map (homOfLE h)).1 = firstEdge d F j :=
  congrArg Subtype.val (F.map_comp (homOfLE (Fin.zero_le i)) (homOfLE h)).symm

theorem obj_eq {n : ℕ} (F : ComposableArrows (ActionGroupoid d) n) (i : Fin (n + 1)) :
    (F.obj i).pt = (F.obj 0).pt + d (firstEdge d F i) :=
  (F.map (homOfLE (Fin.zero_le i))).2

/-- The simplices of the simplicial module of `d` are those of the nerve of the action groupoid. -/
def simplicesEquiv (n : ℕ) : simplices d (Fin (n + 1)) ≃ ComposableArrows (ActionGroupoid d) n where
  toFun s :=
    { obj i := ⟨s.1.1 i⟩
      map {i j} _ := ⟨s.1.2 i j, s.2.2 i j⟩
      map_id i := Subtype.ext (add_eq_left.1 (s.2.1 i i i))
      map_comp {i j k} _ _ := Subtype.ext (s.2.1 i j k).symm }
  invFun F := ⟨(fun i => (F.obj i).pt, fun i j => firstEdge d F j - firstEdge d F i),
    fun i j k => by simp,
    fun i j => by simp [obj_eq d F i, obj_eq d F j]⟩
  left_inv s := Subtype.ext (Prod.ext rfl (funext fun i => funext fun j => by
    exact sub_eq_of_eq_add' (s.2.1 0 i j).symm))
  right_inv F := CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq (Subtype.ext
    (sub_eq_of_eq_add' (firstEdge_add d F (leOfHom h)).symm))

/-- The underlying simplicial set of the simplicial module of `d` is the nerve of the action
groupoid of `d`. -/
def nerveModuleIso : ((SimplicialObject.whiskering _ _).obj (forget (ModuleCat.{u} R))).obj
    (nerveModule d) ≅ nerve (ActionGroupoid d) :=
  NatIso.ofComponents (fun Δ => (simplicesEquiv d Δ.unop.len).toIso) fun _ => rfl

/-- Diagrams are equal if they have the same first vertex and the same edges from it. -/
theorem simplices_ext {n : ℕ} {s t : simplices d (Fin (n + 1))} (h : s.1.1 0 = t.1.1 0)
    (h' : ∀ i, s.1.2 0 i = t.1.2 0 i) : s = t := by
  have key (u : simplices d (Fin (n + 1))) (i j : Fin (n + 1)) :
      u.1.2 i j = u.1.2 0 j - u.1.2 0 i := (sub_eq_of_eq_add' (u.2.1 0 i j).symm).symm
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · rw [s.2.2 0 i, t.2.2 0 i, h, h']
  · rw [key s, key t, h', h']

/-- The diagram with given edges from a point over zero. -/
def ofEdges {n : ℕ} : M →ₗ[R] simplices d (Fin (n + 1)) where
  toFun a := ⟨(fun i => d ((i : ℕ) • a), fun i j => (j : ℕ) • a - (i : ℕ) • a), by simp, by simp⟩
  map_add' a b := simplices_ext d (by simp) (by simp)
  map_smul' c a := simplices_ext d (by simp) (by simp [smul_comm c])

/-- The diagram with one vertex. -/
def ofVertex : N →ₗ[R] simplices d (Fin 1) where
  toFun x := ⟨(fun _ => x, fun _ _ => 0), by simp, by simp⟩
  map_add' a b := simplices_ext d (by simp) (by simp)
  map_smul' c a := simplices_ext d (by simp) (by simp)

/-- The face of an edge from zero at its source. -/
theorem restrict_one_ofEdges (a : M) :
    restrict d (Fin.succAbove 1) (ofEdges d (n := 1) a) = (0 : simplices d (Fin (0 + 1))) :=
  simplices_ext d (by simp [restrict, ofEdges]) fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [restrict, ofEdges]

/-- The face of an edge from zero at its target. -/
theorem restrict_zero_ofEdges (a : M) :
    restrict d (Fin.succAbove 0) (ofEdges d (n := 1) a) = ofVertex d (d a) :=
  simplices_ext d (by simp [restrict, ofEdges, ofVertex])
    fun i => by simp [restrict, ofEdges, ofVertex]

/-- An edge from zero is given by its label. -/
theorem ofEdges_eq (s : simplices d (Fin (1 + 1)))
    (h : restrict d (Fin.succAbove 1) s = (0 : simplices d (Fin (0 + 1)))) :
    ofEdges d (s.1.2 0 1) = s := by
  have h₀ : s.1.1 0 = 0 := congrFun (congrArg (fun t => t.1.1) h) 0
  refine simplices_ext d ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [ofEdges, h₀]
  · simp [ofEdges, add_eq_left.1 (s.2.1 0 0 0)]
  · simp [ofEdges]

/-- A diagram with at least three vertices is zero if its faces but the zeroth are zero. -/
theorem eq_zero_of_restrict {n : ℕ} (s : simplices d (Fin (n + 3)))
    (h : ∀ k : Fin (n + 2), restrict d k.succ.succAbove s = (0 : simplices d (Fin (n + 2)))) :
    s = 0 := by
  refine simplices_ext d (congrFun (congrArg (fun t => t.1.1) (h 0)) 0) fun i => ?_
  cases i using Fin.cases with
  | zero => exact add_eq_left.1 (s.2.1 0 0 0)
  | succ j =>
    obtain ⟨k, hk⟩ := exists_ne j
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq fun e => hk (Fin.succ_injective _ e).symm
    have h' : s.1.2 (k.succ.succAbove 0) (k.succ.succAbove b) = 0 :=
      congrFun (congrFun (congrArg (fun t => t.1.2) (h k)) 0) b
    rwa [hb, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero k)] at h'

section Group

variable [Subsingleton N]

instance : Subsingleton (ActionGroupoid d) where
  allEq x y := congrArg ActionGroupoid.mk (Subsingleton.elim x.pt y.pt)

/-- The action groupoid of a map to zero is the group `M`, with one object. -/
def toGroup : ActionGroupoid d ⥤ SingleObj (Multiplicative M) where
  obj _ := SingleObj.star _
  map a := Multiplicative.ofAdd a.1
  map_comp a b := congrArg Multiplicative.ofAdd (add_comm a.1 b.1)

/-- The group `M` is the action groupoid of a map to zero. -/
def ofGroup : SingleObj (Multiplicative M) ⥤ ActionGroupoid d where
  obj _ := ⟨0⟩
  map a := ⟨Multiplicative.toAdd a, Subsingleton.elim _ _⟩
  map_comp a b := Subtype.ext (add_comm (Multiplicative.toAdd b) (Multiplicative.toAdd a))

theorem toGroup_ofGroup : toGroup d ⋙ ofGroup d = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => Subsingleton.elim _ _) fun x y a => by
    obtain rfl : x = ⟨0⟩ := Subsingleton.elim _ _
    obtain rfl : y = ⟨0⟩ := Subsingleton.elim _ _
    rfl

/-- The nerve of the action groupoid of a map to zero is the nerve of the group `M`. -/
def nerveGroupIso : nerve (ActionGroupoid d) ≅ nerve (SingleObj (Multiplicative M)) :=
  NatIso.ofComponents (fun Δ => Equiv.toIso
    { toFun (F : ComposableArrows _ Δ.unop.len) := F ⋙ toGroup d
      invFun (F : ComposableArrows _ Δ.unop.len) := F ⋙ ofGroup d
      left_inv F := congrArg (F ⋙ ·) (toGroup_ofGroup d) }) fun _ => rfl

end Group

end Groupoid

variable {R : Type v} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)

/-- The terms of a complex of length one, in the simplicial module of its differential. -/
def lengthOneMap : ∀ n, C.X n ⟶ (nerveModule (C.d 1 0).hom) _⦋n⦌
  | 0 => ModuleCat.ofHom (ofVertex _)
  | 1 => ModuleCat.ofHom (ofEdges _)
  | _ + 2 => 0

variable {C} (hC : ∀ n, 2 ≤ n → IsZero (C.X n))

include hC in
theorem lengthOneMap_injective (n : ℕ) : Function.Injective (lengthOneMap C n) :=
  match n with
  | 0 => fun _ _ h => congrFun (congrArg (fun s => s.1.1) h) 0
  | 1 => fun x y h => by
    have h' := congrFun (congrFun (congrArg (fun s => s.1.2) h) 0) 1
    change (1 : ℕ) • x - (0 : ℕ) • x = (1 : ℕ) • y - (0 : ℕ) • y at h'
    simpa using h'
  | n + 2 => fun _ _ _ =>
    (ModuleCat.subsingleton_of_isZero (hC (n + 2) (by omega))).elim _ _

theorem lengthOneMap_surjective : Function.Surjective (lengthOneMap C 0) := fun s =>
  ⟨s.1.1 0, simplices_ext _ rfl fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (add_eq_left.1 (s.2.1 0 0 0)).symm⟩

theorem lengthOneMap_δ_succ (n : ℕ) (k : Fin (n + 1)) :
    lengthOneMap C (n + 1) ≫ (nerveModule (C.d 1 0).hom).δ k.succ = 0 :=
  match n with
  | 0 => by
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ModuleCat.hom_ext (LinearMap.ext (restrict_one_ofEdges _))
  | _ + 1 => zero_comp

theorem exists_lengthOneMap_eq (n : ℕ) (s : (nerveModule (C.d 1 0).hom) _⦋n + 1⦌)
    (hs : ∀ k : Fin (n + 1), (nerveModule (C.d 1 0).hom).δ k.succ s = 0) :
    ∃ c, lengthOneMap C (n + 1) c = s :=
  match n with
  | 0 => ⟨_, ofEdges_eq _ s (hs 0)⟩
  | _ + 1 => ⟨0, (map_zero _).trans (eq_zero_of_restrict _ s hs).symm⟩

include hC in
theorem lengthOneMap_δ_zero (n : ℕ) :
    lengthOneMap C (n + 1) ≫ (nerveModule (C.d 1 0).hom).δ 0 = C.d (n + 1) n ≫ lengthOneMap C n :=
  match n with
  | 0 => ModuleCat.hom_ext (LinearMap.ext (restrict_zero_ofEdges _))
  | _ + 1 => (hC _ (by omega)).eq_of_src _ _

/-- The simplicial module of a complex of length one is that of its differential. -/
def lengthOneIso : Abelian.DoldKan.equivalence.inverse.obj C ≅ nerveModule (C.d 1 0).hom :=
  inverseIso (lengthOneMap C) (lengthOneMap_injective hC) lengthOneMap_surjective
    lengthOneMap_δ_succ exists_lengthOneMap_eq (lengthOneMap_δ_zero hC)

/-- The underlying simplicial set of the simplicial module of a complex of length one is the nerve
of the action groupoid of its differential. -/
def lengthOneNerveIso :
    ((SimplicialObject.whiskering _ _).obj (forget (ModuleCat.{u} R))).obj
      (Abelian.DoldKan.equivalence.inverse.obj C) ≅ nerve (ActionGroupoid (C.d 1 0).hom) :=
  ((SimplicialObject.whiskering _ _).obj (forget (ModuleCat.{u} R))).mapIso (lengthOneIso hC) ≪≫
    nerveModuleIso _

end ComplementaryLemmas
