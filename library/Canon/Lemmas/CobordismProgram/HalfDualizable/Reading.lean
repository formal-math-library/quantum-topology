import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.CobordismProgram.HalfDualizable.MaxPlus
import Canon.Lemmas.HigherCat.HoMonoidalBraided

/-!
# Tensor products of finite sets in the homotopy category

A symmetric monoidal Segal space read by the tuples of finite sets has, for disjoint finite sets,
the comparison of the tensor product with the union.  It is natural for bimodules, whose values
add, and associative.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.Reading`: a reading by tuples of finite sets.
* `CobordismProgram.HalfDualizableTarget.Reading.unionIso`
* `CobordismProgram.HalfDualizableTarget.Reading.tensorHom_unionIso`
* `CobordismProgram.HalfDualizableTarget.Reading.associator_unionIso`
-/

open CategoryTheory MonoidalCategory Finset HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace

namespace CobordismProgram.HalfDualizableTarget

namespace Colouring

variable {m n : ℕ}

/-- Colours with the same elements have the same distances. -/
theorem dist_congr {c : Colouring m} {d : Colouring n} {j : Fin (m + 1)} {k : Fin (n + 1)}
    (hj : j ≠ 0) (hk : k ≠ 0) (h : ∀ i, c.colour i = j ↔ d.colour i = k) (a b : ℕ → Fin 3) :
    c.dist j a b = d.dist k a b := by
  refine sum_bij_ne_zero (fun i _ _ => i) (fun i _ hi => mem_support.2 ?_)
    (fun _ _ _ _ _ _ h' => h') (fun i _ hi => ⟨i, mem_support.2 ?_, ?_, rfl⟩) fun i _ _ => ?_
  · have : c.colour i = j := by_contra fun h' => hi (if_neg fun h'' => h' h''.1)
    rw [(h i).1 this]
    exact hk
  · have : d.colour i = k := by_contra fun h' => hi (if_neg fun h'' => h' h''.1)
    rw [(h i).2 this]
    exact hj
  · simpa only [h i] using hi
  · simp only [h i]

/-- One finite set. -/
def single (S : Finset ℕ) : Colouring 1 where
  colour i := if i ∈ S then 1 else 0
  finite := S.finite_toSet.subset fun i hi => by
    by_contra h
    exact hi (if_neg h)

/-- The elements of a single set have colour `1`. -/
theorem colour_single_eq_one {S : Finset ℕ} {i : ℕ} : (single S).colour i = 1 ↔ i ∈ S := by
  simp [single]

/-- Two finite sets, the first one winning on common elements. -/
def pair (S T : Finset ℕ) : Colouring 2 where
  colour i := if i ∈ S then 1 else if i ∈ T then 2 else 0
  finite := (S ∪ T).finite_toSet.subset fun i hi => by
    by_contra h
    simp only [coe_union, Set.mem_union, mem_coe, not_or] at h
    exact hi (by simp [h.1, h.2])

/-- Three finite sets. -/
def triple (S T U : Finset ℕ) : Colouring 3 where
  colour i := if i ∈ S then 1 else if i ∈ T then 2 else if i ∈ U then 3 else 0
  finite := (S ∪ T ∪ U).finite_toSet.subset fun i hi => by
    by_contra h
    simp only [coe_union, Set.mem_union, mem_coe, not_or] at h
    exact hi (by simp [h.1.1, h.1.2, h.2])

/-- A morphism moved along equalities of tuples has the same values. -/
theorem eqToHom_conj_val {c c' d d' : Colouring m} (h : c' = c) (h' : d = d') (f : c ⟶ d) :
    (eqToHom h ≫ f ≫ eqToHom h').val = f.val := by
  subst h h'
  simp

section

variable {S T S' T' : Finset ℕ} (hd : Disjoint S T)

include hd in
/-- The elements of the second of two disjoint sets have colour `2`. -/
theorem colour_pair_eq_two {i : ℕ} : (pair S T).colour i = 2 ↔ i ∈ T := by
  have : i ∈ S → i ∉ T := fun a => Finset.disjoint_left.1 hd a
  by_cases i ∈ S <;> by_cases i ∈ T <;> simp_all [pair]

/-- The elements of the first of two sets have colour `1`. -/
theorem colour_pair_eq_one {i : ℕ} : (pair S T).colour i = 1 ↔ i ∈ S := by
  by_cases i ∈ S <;> by_cases i ∈ T <;> simp_all [pair]

/-- Identifying the two colours of a pair gives the union. -/
theorem push_fold_pair :
    (pair S T).push (n := 1) (SegalGamma.ofFun ![1, 1]).hom.toFun rfl = single (S ∪ T) := by
  ext i : 2
  by_cases i ∈ S <;> by_cases i ∈ T <;> simp_all [pair, single, push, SegalGamma.ofFun] <;> rfl

variable (hd' : Disjoint S' T')

/-- Two bimodules, as one of pairs. -/
def pairHom (f : single S ⟶ single S') (g : single T ⟶ single T') : pair S T ⟶ pair S' T' where
  val := Fin.cases (fun _ _ => 0) ![f.val 1, g.val 1]
  val_zero _ _ := rfl
  le_add_dist j a a' b b' := by
    refine Fin.cases (by simp) (fun k => Fin.cases ?_ (fun l => ?_) k) j
    · rw [show Fin.succ (0 : Fin 2) = 1 from rfl,
        dist_congr (c := pair S T) (d := single S) (k := 1) (by decide) (by decide)
          (fun i => colour_pair_eq_one.trans colour_single_eq_one.symm),
        dist_congr (c := pair S' T') (d := single S') (k := 1) (by decide) (by decide)
          (fun i => colour_pair_eq_one.trans colour_single_eq_one.symm)]
      exact f.le_add_dist 1 a a' b b'
    · obtain rfl : l = 0 := Fin.fin_one_eq_zero l
      rw [show Fin.succ (Fin.succ (0 : Fin 1)) = (2 : Fin 3) from rfl,
        dist_congr (c := pair S T) (d := single T) (k := 1) (by decide) (by decide)
          (fun i => (colour_pair_eq_two hd).trans colour_single_eq_one.symm),
        dist_congr (c := pair S' T') (d := single T') (k := 1) (by decide) (by decide)
          (fun i => (colour_pair_eq_two hd').trans colour_single_eq_one.symm)]
      exact g.le_add_dist 1 a a' b b'

/-- The bimodule of the sums on the unions. -/
noncomputable def sumHom (f : single S ⟶ single S') (g : single T ⟶ single T') :
    single (S ∪ T) ⟶ single (S' ∪ T') :=
  eqToHom push_fold_pair.symm ≫
    pushHom (n := 1) (SegalGamma.ofFun ![1, 1]).hom.toFun rfl (pairHom hd hd' f g) ≫
      eqToHom push_fold_pair

/-- The bimodule of the sums has the sums as values. -/
theorem sumHom_val (f : single S ⟶ single S') (g : single T ⟶ single T') (a b : ℕ → Fin 3) :
    (sumHom hd hd' f g).val 1 a b = f.val 1 a b + g.val 1 a b := by
  rw [sumHom, eqToHom_conj_val]
  refine (pushHom_val _ _ _ (show (1 : Fin 2) ≠ 0 by decide) a b).trans ?_
  rw [show univ.filter (fun j => (SegalGamma.ofFun (m' := 1) ![(1 : Fin 2), 1]).hom.toFun j = 1) =
    ({1, 2} : Finset (Fin 3)) from by decide]
  exact sum_pair (by decide)

end

end Colouring

/-- A reading of the homotopy categories of a symmetric monoidal Segal space by tuples of finite
sets, compatible with the maps of Segal's category. -/
structure Reading (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) where
  /-- The tuples as objects and their bimodules as morphisms. -/
  obj : ∀ m : ℕ, Colouring m ⥤ hoCat (A.obj m)
  /-- The functors of the diagram are unions. -/
  comp_map : ∀ {m n : ℕ} (f : @Quiver.Hom SegalGamma _ m n),
    obj m ⋙ hoCat.map (A.map f) =
      (Colouring.pushFunctor f.hom.toFun f.hom.map_point).functor ⋙ obj n

namespace Reading

open Colouring

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (R : Reading A)

/-- A finite set as an object. -/
noncomputable abbrev ofSet (S : Finset ℕ) : hoCat (A.obj (1 : ℕ)) :=
  (R.obj 1).obj (Colouring.single S)

/-- The image of a tuple under a map of Segal's category. -/
theorem map_obj {m n : ℕ} (f : @Quiver.Hom SegalGamma _ m n) (c : Colouring m) {d : Colouring n}
    (h : c.push f.hom.toFun f.hom.map_point = d) :
    (hoCat.map (A.map f)).obj ((R.obj m).obj c) = (R.obj n).obj d :=
  (Functor.congr_obj (R.comp_map f) c).trans (congrArg (R.obj n).obj h)

/-- The image of a bimodule under a map to `⟨1⟩` of Segal's category. -/
theorem map_map {m : ℕ} (f : @Quiver.Hom SegalGamma _ m (1 : ℕ)) {c c' : Colouring m}
    (u : c ⟶ c') {d d' : Colouring 1} (g : d ⟶ d')
    (h : c.push f.hom.toFun f.hom.map_point = d) (h' : c'.push f.hom.toFun f.hom.map_point = d')
    (hg : ∀ a b, (pushHom _ f.hom.map_point u).val 1 a b = g.val 1 a b) :
    (hoCat.map (A.map f)).map ((R.obj m).map u) =
      eqToHom (R.map_obj f c h) ≫ (R.obj 1).map g ≫ eqToHom (R.map_obj f c' h').symm := by
  subst h h'
  refine (Functor.congr_hom (R.comp_map f) u).trans ?_
  rw [show g = pushHom _ f.hom.map_point u from
    Hom.ext <| funext <| Fin.forall_fin_two.2 ⟨funext fun a => funext fun b =>
      (g.val_zero a b).trans (Hom.val_zero _ a b).symm, funext fun a => funext fun b =>
        (hg a b).symm⟩]
  rfl

section Monoidal

variable [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  (h : InducedComparisons A)

/-- The first set of a pair. -/
theorem push_segal_zero (S T : Finset ℕ) :
    (pair S T).push (n := 1) (SegalGamma.segalMorphism 2 0).hom.toFun
      (SegalGamma.segalMorphism 2 0).hom.map_point = single S := by
  ext i : 2
  by_cases i ∈ S <;> by_cases i ∈ T <;> simp_all [pair, single, push, SegalGamma.segalMorphism]

/-- The second set of a pair. -/
theorem push_segal_one {S T : Finset ℕ} (hd : Disjoint S T) :
    (pair S T).push (n := 1) (SegalGamma.segalMorphism 2 1).hom.toFun
      (SegalGamma.segalMorphism 2 1).hom.map_point = single T := by
  ext i : 2
  have : i ∈ S → i ∉ T := fun a => Finset.disjoint_left.1 hd a
  by_cases i ∈ S <;> by_cases i ∈ T <;> simp_all [pair, single, push, SegalGamma.segalMorphism]

/-- The tensor product of two disjoint sets is the union. -/
noncomputable def unionIso {S T : Finset ℕ} (hd : Disjoint S T) :
    R.ofSet S ⊗ R.ofSet T ≅ R.ofSet (S ∪ T) :=
  (eqToIso (R.map_obj _ _ (push_segal_zero S T)).symm ⊗ᵢ
      eqToIso (R.map_obj _ _ (push_segal_one hd)).symm) ≪≫
    h.tensorIso.app ((R.obj 2).obj (pair S T)) ≪≫
      eqToIso (R.map_obj (SegalGamma.ofFun ![1, 1]) _ push_fold_pair)

/-- The comparison is natural: values add. -/
theorem tensorHom_unionIso {S T S' T' : Finset ℕ} (hd : Disjoint S T) (hd' : Disjoint S' T')
    (f : single S ⟶ single S') (g : single T ⟶ single T') :
    ((R.obj 1).map f ⊗ₘ (R.obj 1).map g) ≫ (R.unionIso h hd').hom =
      (R.unionIso h hd).hom ≫ (R.obj 1).map (sumHom hd hd' f g) := by
  let u := pairHom hd hd' f g
  have h₀ := R.map_map (SegalGamma.segalMorphism 2 0) u f (push_segal_zero S T)
    (push_segal_zero S' T') fun a b => by
      rw [pushHom_val _ _ _ (show (1 : Fin 2) ≠ 0 by decide), show univ.filter (fun j =>
        (SegalGamma.segalMorphism 2 0).hom.toFun j = (1 : Fin 2)) = ({1} : Finset (Fin 3)) from
          by decide, sum_singleton]
      rfl
  have h₁ := R.map_map (SegalGamma.segalMorphism 2 1) u g (push_segal_one hd)
    (push_segal_one hd') fun a b => by
      rw [pushHom_val _ _ _ (show (1 : Fin 2) ≠ 0 by decide), show univ.filter (fun j =>
        (SegalGamma.segalMorphism 2 1).hom.toFun j = (1 : Fin 2)) = ({2} : Finset (Fin 3)) from
          by decide, sum_singleton]
      rfl
  have h₂ := R.map_map (SegalGamma.ofFun ![1, 1]) u (sumHom hd hd' f g)
    push_fold_pair push_fold_pair fun a b => by rw [sumHom, eqToHom_conj_val]
  have n := h.tensorIso.hom.naturality ((R.obj 2).map u)
  simp only [Functor.comp_map, Functor.prod'_map] at n
  change (_ ⊗ₘ _) ≫ _ = _ at n
  rw [h₀, h₁, h₂] at n
  simp only [unionIso, Iso.trans_hom, tensorIso_hom, eqToIso.hom, Iso.app_hom, Category.assoc]
  have e := congrArg (fun t =>
    (eqToHom (R.map_obj _ _ (push_segal_zero S T)).symm ⊗ₘ
      eqToHom (R.map_obj _ _ (push_segal_one hd)).symm) ≫
      t ≫ eqToHom (R.map_obj (SegalGamma.ofFun ![1, 1]) _ push_fold_pair)) n
  simpa [tensorHom_comp_tensorHom_assoc] using e

/-- The comparison is the one along any map to `⟨2⟩` whose value at a tuple is the pair. -/
theorem unionIso_eq_tensorIsoAt {m : ℕ} (f : @Quiver.Hom SegalGamma _ m (2 : ℕ))
    {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
    (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
    {S T : Finset ℕ} (hd : Disjoint S T) {W : hoCat (A.obj m)}
    (hW : (hoCat.map (A.map f)).obj W = (R.obj 2).obj (pair S T))
    (ea : R.ofSet S = (hoCat.map (A.map a)).obj W)
    (eb : R.ofSet T = (hoCat.map (A.map b)).obj W)
    (ec : R.ofSet (S ∪ T) = (hoCat.map (A.map c)).obj W) :
    (R.unionIso h hd).hom =
      (eqToHom ea ⊗ₘ eqToHom eb) ≫ (tensorIsoAt A h.tensorIso f ha hb hc W).hom ≫
        eqToHom ec.symm := by
  simp only [unionIso, tensorIsoAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom, eqToIso.hom,
    Iso.app_hom, Iso.symm_hom, eqToIso.inv, Category.assoc, eqToHom_trans,
    tensorHom_comp_tensorHom_assoc]
  exact tensor_app_of_eq h.tensorIso hW.symm _ _ _ _ _ _

/-- The comparison is associative. -/
theorem associator_unionIso {S T U : Finset ℕ} (hST : Disjoint S T) (hSU : Disjoint S U)
    (hTU : Disjoint T U) :
    (α_ (R.ofSet S) (R.ofSet T) (R.ofSet U)).hom ≫ R.ofSet S ◁ (R.unionIso h hTU).hom ≫
        (R.unionIso h (disjoint_union_right.2 ⟨hST, hSU⟩)).hom ≫
          eqToHom (congrArg R.ofSet (union_assoc S T U).symm) =
      (R.unionIso h hST).hom ▷ R.ofSet U ≫
        (R.unionIso h (disjoint_union_left.2 ⟨hSU, hTU⟩)).hom := by
  have k : ∀ i,
      ((triple S T U).colour i = 1 ∧ i ∈ S ∧ i ∉ T ∧ i ∉ U) ∨
      ((triple S T U).colour i = 2 ∧ i ∉ S ∧ i ∈ T ∧ i ∉ U) ∨
      ((triple S T U).colour i = 3 ∧ i ∉ S ∧ i ∉ T ∧ i ∈ U) ∨
      ((triple S T U).colour i = 0 ∧ i ∉ S ∧ i ∉ T ∧ i ∉ U) := fun i => by
    have h₁ : i ∈ S → i ∉ T := fun a => Finset.disjoint_left.1 hST a
    have h₂ : i ∈ S → i ∉ U := fun a => Finset.disjoint_left.1 hSU a
    have h₃ : i ∈ T → i ∉ U := fun a => Finset.disjoint_left.1 hTU a
    by_cases i ∈ S <;> by_cases i ∈ T <;> by_cases i ∈ U <;> simp_all [triple]
  have p : ∀ (g : Fin 3 → Fin 3) (P Q : Finset ℕ),
      (∀ i, ((SegalGamma.ofFun g).hom.toFun ((triple S T U).colour i) : Fin 3) =
        (pair P Q).colour i) →
      (hoCat.map (A.map (SegalGamma.ofFun g))).obj ((R.obj 3).obj (triple S T U)) =
        (R.obj 2).obj (pair P Q) :=
    fun g P Q hg => R.map_obj _ _ (Colouring.ext (funext hg))
  have s : ∀ (g : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ)) (P : Finset ℕ),
      (∀ i, (g.hom.toFun ((triple S T U).colour i) : Fin 2) = (single P).colour i) →
      R.ofSet P = (hoCat.map (A.map g)).obj ((R.obj 3).obj (triple S T U)) :=
    fun g P hg => (R.map_obj _ _ (Colouring.ext (funext hg))).symm
  have hS := s (SegalGamma.segalMorphism 3 0) S fun i => by
    rcases k i with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ <;> rw [e] <;>
      simp [single, a] <;> rfl
  have hT := s (SegalGamma.segalMorphism 3 1) T fun i => by
    rcases k i with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ <;> rw [e] <;>
      simp [single, b] <;> rfl
  have hU := s (SegalGamma.segalMorphism 3 2) U fun i => by
    rcases k i with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ <;> rw [e] <;>
      simp [single, c] <;> rfl
  have hTU' := s (SegalGamma.ofFun ![0, 1, 1]) (T ∪ U) fun i => by
    rcases k i with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ <;> rw [e] <;>
      simp [single, b, c] <;> rfl
  have hST' := s (SegalGamma.ofFun ![1, 1, 0]) (S ∪ T) fun i => by
    rcases k i with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ <;> rw [e] <;>
      simp [single, a, b] <;> rfl
  have hA := s (SegalGamma.ofFun ![1, 1, 1]) (S ∪ T ∪ U) fun i => by
    rcases k i with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ <;> rw [e] <;>
      simp [single, a, b, c] <;> rfl
  rw [R.unionIso_eq_tensorIsoAt h (SegalGamma.ofFun ![0, 1, 2])
      (a := SegalGamma.segalMorphism 3 1) (b := SegalGamma.segalMorphism 3 2)
      (c := SegalGamma.ofFun ![0, 1, 1]) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) hTU
      (p ![0, 1, 2] T U fun i => by
        rcases k i with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ <;> rw [e] <;>
          simp [pair, b, c] <;> rfl) hT hU hTU',
    R.unionIso_eq_tensorIsoAt h (SegalGamma.ofFun ![1, 2, 2])
      (a := SegalGamma.segalMorphism 3 0) (b := SegalGamma.ofFun ![0, 1, 1])
      (c := SegalGamma.ofFun ![1, 1, 1]) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) _
      (p ![1, 2, 2] S (T ∪ U) fun i => by
        rcases k i with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ <;> rw [e] <;>
          simp [pair, a, b, c] <;> rfl) hS hTU'
      ((congrArg R.ofSet (union_assoc S T U).symm).trans hA),
    R.unionIso_eq_tensorIsoAt h (SegalGamma.ofFun ![1, 2, 0])
      (a := SegalGamma.segalMorphism 3 0) (b := SegalGamma.segalMorphism 3 1)
      (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) hST
      (p ![1, 2, 0] S T fun i => by
        rcases k i with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ <;> rw [e] <;>
          simp [pair, a, b] <;> rfl) hS hT hST',
    R.unionIso_eq_tensorIsoAt h (SegalGamma.ofFun ![1, 1, 2])
      (a := SegalGamma.ofFun ![1, 1, 0]) (b := SegalGamma.segalMorphism 3 2)
      (c := SegalGamma.ofFun ![1, 1, 1]) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) _
      (p ![1, 1, 2] (S ∪ T) U fun i => by
        rcases k i with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ <;> rw [e] <;>
          simp [pair, a, b, c] <;> rfl) hST' hU hA]
  have key := assoc_of_eq hS hT hU hST' hTU' hA _ _ _ _
    (h.associator_eq ((R.obj 3).obj (triple S T U)))
  simpa using key

end Monoidal

end Reading

end CobordismProgram.HalfDualizableTarget
