import Canon.Lemmas.ComplementaryLemmas.Quasicategory.FunctorOfPoints
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProduct
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.SpacesComponentsAdjunction

/-!
# Abelian groups are commutative group objects in spaces

The powers of an abelian group form a functor on finite based sets: a map acts by sums over its
fibres.  As discrete spaces they are a commutative group object of the infinity-category of spaces,
because sending a set to its discrete space is a right adjoint, so it preserves products.

See more: Lurie, *Higher algebra*, Section 2.4.2.

## Main definitions and results

* `ComplementaryLemmas.powers`: the powers of a commutative monoid.
* `ComplementaryLemmas.discreteGroup`: the discrete spaces of the powers, on the nerve of finite based
  sets.
* `ComplementaryLemmas.isSegalCommGroup_discreteGroup`: they are a commutative group object.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas

/-- The image of an element under a map of based sets. -/
abbrev basedMap {m n : FinBasedSet.Skel} (f : m ⟶ n) : Option (Fin m) → Option (Fin n) :=
  f.hom.hom.toFun

/-- The powers of a commutative monoid `A`: the set `⟨n⟩` goes to the families of `n` elements, and
a map of based sets takes sums over its fibres. -/
def powers (A : Type w) [AddCommMonoid A] : FinBasedSet.Skel ⥤ Type w where
  obj n := Fin n → A
  map {m n} f := ↾fun (a : Fin m → A) (j : Fin n) => ∑ i with basedMap f (some i) = some j, a i
  map_id n := by
    ext a j
    change (∑ i with some i = some j, a i) = a j
    simp [Finset.sum_filter]
  map_comp {l m n} f g := by
    ext a k
    change (∑ i with basedMap g (basedMap f (some i)) = some k, a i) =
      ∑ j with basedMap g (some j) = some k, ∑ i with basedMap f (some i) = some j, a i
    rw [Finset.sum_comm' (t' := {i | basedMap g (basedMap f (some i)) = some k})
      (s' := fun i => {j | basedMap f (some i) = some j}) fun j i => ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨j, hj⟩ : ∃ j, basedMap f (some i) = some j := by
        refine Option.ne_none_iff_exists'.1 fun h => ?_
        rw [Finset.mem_filter, h] at hi
        exact Option.some_ne_none k (hi.2.symm.trans g.hom.hom.map_point)
      simp [hj, Finset.filter_eq]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.2 ▸ h.1⟩, fun h => ⟨h.1 ▸ h.2, h.1⟩⟩

/-- The powers of a commutative monoid, as discrete spaces. -/
def groupPowers (A : Type w) [AddCommMonoid A] : FinBasedSet.Skel ⥤ kanComplexNerve.KanCat.{w} :=
  powers A ⋙ discreteKanComplex

/-- The discrete space of a commutative monoid with its powers, on the nerve of finite based
sets. -/
def discreteGroup (A : Type w) [AddCommMonoid A] :
    nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⟶ kanComplexNerve.{w} :=
  segalNerve (groupPowers A) ≫ CoherentNerve.ofNerve _

section

variable {A : Type w}

/-- The inert maps take the members of a family. -/
theorem powers_map_rho [AddCommMonoid A] {n : ℕ} (i : Fin n) (a : Fin n → A) :
    (powers A).map (FinBasedSet.rho n i) a = fun _ => a i := by
  funext j
  change (∑ l with (if l = i then some 0 else none) = some j, a l) = a i
  obtain rfl := Subsingleton.elim j 0
  simp [Finset.sum_filter]

/-- The map that joins all points takes the sum of a family. -/
theorem powers_map_fold [AddCommMonoid A] {n : ℕ} (a : Fin n → A) :
    (powers A).map (FinBasedSet.fold n) a = fun _ => ∑ i, a i := by
  funext j
  change (∑ l with some 0 = some j, a l) = _
  obtain rfl := Subsingleton.elim j 0
  simp

/-- The families of `n` elements are the product of `n` copies of the monoid. -/
theorem nonempty_isLimit_powers [AddCommMonoid A] (n : ℕ) : Nonempty (IsLimit
    ((powers A).mapCone (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n)))) := by
  refine (nonempty_isLimit_iff_bijective _).2 fun z => ⟨fun f g h => ?_, fun m => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    have h' := congrFun (ConcreteCategory.congr_hom (congrFun h i) x) (0 : Fin 1)
    exact (congrFun (powers_map_rho i (f x)) (0 : Fin 1)).symm.trans
      (h'.trans (congrFun (powers_map_rho i (g x)) (0 : Fin 1)))
  · refine ⟨↾fun x i => m i x (0 : Fin 1), funext fun i => ?_⟩
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun (j : Fin 1) => ?_
    obtain rfl := Subsingleton.elim j 0
    exact congrFun (powers_map_rho i _) (0 : Fin 1)

/-- In a group a pair of elements is given by its first element and its sum. -/
theorem nonempty_isLimit_powers_fold [AddCommGroup A] : Nonempty (IsLimit (BinaryFan.mk
    ((powers A).map (FinBasedSet.rho 2 0)) ((powers A).map (FinBasedSet.fold 2)))) := by
  have h₀ (a : Fin 2 → A) : (powers A).map (FinBasedSet.rho 2 0) a (0 : Fin 1) = a 0 :=
    congrFun (powers_map_rho 0 a) (0 : Fin 1)
  have h₁ (a : Fin 2 → A) : (powers A).map (FinBasedSet.fold 2) a (0 : Fin 1) = a 0 + a 1 :=
    (congrFun (powers_map_fold a) (0 : Fin 1)).trans (Fin.sum_univ_two a)
  refine ⟨BinaryFan.isLimitMk (fun s => ↾fun x => ![s.fst x (0 : Fin 1),
    s.snd x (0 : Fin 1) - s.fst x (0 : Fin 1)]) (fun s => ?_) (fun s => ?_) fun s m e₀ e₁ => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => funext fun (j : Fin 1) => ?_
    obtain rfl := Subsingleton.elim j 0
    exact h₀ _
  · refine ConcreteCategory.hom_ext _ _ fun x => funext fun (j : Fin 1) => ?_
    obtain rfl := Subsingleton.elim j 0
    exact (h₁ _).trans (add_sub_cancel _ _)
  · refine ConcreteCategory.hom_ext _ _ fun x => funext fun (j : Fin 2) => ?_
    have k₀ := (h₀ (m x)).symm.trans (congrFun (ConcreteCategory.congr_hom e₀ x) (0 : Fin 1))
    have k₁ := (h₁ (m x)).symm.trans (congrFun (ConcreteCategory.congr_hom e₁ x) (0 : Fin 1))
    fin_cases j
    · exact k₀
    · exact eq_sub_of_add_eq' (k₀ ▸ k₁)

/-- Discrete spaces keep products. -/
theorem preservesProductCones_discreteMap : PreservesProductCones discreteMap.{w} := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  exact preservesProductCones_of_isLeftExact ((isLeftExact_iff_forall_mapsToLimit _).2
    fun K _ p c hc => componentsAdjunction.{w}.isLimitOfDiagram_map hc)

/-- **An abelian group is a commutative group object in spaces**, as a discrete space. -/
theorem isSegalCommGroup_discreteGroup [AddCommGroup A] : IsSegalCommGroup (discreteGroup A) := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  have e : discreteGroup A = segalNerve (powers A) ≫ discreteMap := rfl
  rw [e]
  exact isSegalCommGroup_segalNerve_comp.{w, w + 1} (powers A) preservesProductCones_discreteMap
    nonempty_isLimit_powers nonempty_isLimit_powers_fold

end

end ComplementaryLemmas

end
