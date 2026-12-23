/-
Tensor products over subsets, determined by their pure tensors.
-/
import Canon.Comodule.Symmetric
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Interval.Finset.Fin

/-!
# Functors on subsets of the variables that multiply like the tensor product

Suppose that for every subset of finitely many variables a functor is given, the empty subset
giving the unit, a subset with one member its variable and a partition into two parts the tensor
product, compatibly with the associator, the braiding, the unitor and substitution.  Then every
subset has a pure tensor of given vectors, which all these isomorphisms respect.

## Main definitions

* `FactorizationHomology.Bridge.SubsetTensor`: these data.
* `SubsetTensor.pure`: the pure tensors.

## Main results

* `SubsetTensor.split_pure`: a partition takes pure tensors to pure tensors.
* `SubsetTensor.substitute_pure`: so does a substitution.
* `SubsetTensor.map_pure`: pure tensors are natural.
* `SubsetTensor.hom_ext`: a linear map out of the value is determined by the pure tensors.
-/

universe w

open CategoryTheory MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- The indices that a partial map sends into `S`. -/
def preimageFinset {l m : ℕ} (f : Fin l → Option (Fin m)) (S : Finset (Fin m)) :
    Finset (Fin l) :=
  Finset.univ.filter fun i => ∃ j ∈ S, f i = some j

theorem preimageFinset_union {l m : ℕ} (f : Fin l → Option (Fin m)) (A B : Finset (Fin m)) :
    preimageFinset f A ∪ preimageFinset f B = preimageFinset f (A ∪ B) := by
  ext i
  simp only [preimageFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  aesop

theorem disjoint_preimageFinset {l m : ℕ} (f : Fin l → Option (Fin m)) {A B : Finset (Fin m)}
    (h : Disjoint A B) : Disjoint (preimageFinset f A) (preimageFinset f B) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [preimageFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
  obtain ⟨a, ha, hfa⟩ := hi
  obtain ⟨b, hb, hfb⟩ := hi'
  rw [hfa, Option.some.injEq] at hfb
  exact Finset.disjoint_left.1 h ha (hfb ▸ hb)

theorem preimageFinset_empty {l m : ℕ} (f : Fin l → Option (Fin m)) :
    preimageFinset f ∅ = ∅ := by
  simp [preimageFinset]

/-- The tensor product of the values of two functors. -/
abbrev tensorValues {A : Type*} [Category A] (F G : A ⥤ Comod.{w, w, w} k H) :
    A ⥤ Comod.{w, w, w} k H :=
  Functor.prod' F G ⋙ MonoidalCategory.tensor (Comod.{w, w, w} k H)

set_option linter.checkUnivs false in
/-- Functors on the subsets of finitely many variables that multiply like the tensor product. -/
structure SubsetTensor where
  /-- The functor of a subset. -/
  value : ∀ {l : ℕ}, Finset (Fin l) → ((Fin l → Comod.{w, w, w} k H) ⥤ Comod.{w, w, w} k H)
  /-- One variable. -/
  single : ∀ {l : ℕ} (i : Fin l), value {i} ≅ Pi.eval _ i
  /-- No variable. -/
  empty : ∀ {l : ℕ} (R : Finset (Fin l)), R = ∅ →
    (value R ≅ (Functor.const _).obj (𝟙_ (Comod.{w, w, w} k H)))
  /-- A partition into two parts. -/
  split : ∀ {l : ℕ} (R A B : Finset (Fin l)), Disjoint A B → A ∪ B = R →
    (value R ≅ tensorValues k H (value A) (value B))
  /-- Substitution along a partial map. -/
  substitute : ∀ {l m : ℕ} (f : Fin l → Option (Fin m)) (S : Finset (Fin m)),
    value (preimageFinset f S) ≅
      Functor.pi' (fun j => value (preimageFinset f {j})) ⋙ value S
  split_assoc : ∀ {l : ℕ} (R AB BC A B C : Finset (Fin l)) (h₁ : Disjoint AB C)
    (e₁ : AB ∪ C = R) (h₂ : Disjoint A B) (e₂ : A ∪ B = AB) (h₃ : Disjoint A BC)
    (e₃ : A ∪ BC = R) (h₄ : Disjoint B C) (e₄ : B ∪ C = BC) (x : Fin l → Comod.{w, w, w} k H),
    (split R AB C h₁ e₁).hom.app x ≫ ((split AB A B h₂ e₂).hom.app x ▷ (value C).obj x) ≫
        (α_ ((value A).obj x) ((value B).obj x) ((value C).obj x)).hom =
      (split R A BC h₃ e₃).hom.app x ≫ ((value A).obj x ◁ (split BC B C h₄ e₄).hom.app x)
  split_comm : ∀ {l : ℕ} (R A B : Finset (Fin l)) (h : Disjoint A B) (e : A ∪ B = R)
    (h' : Disjoint B A) (e' : B ∪ A = R) (x : Fin l → Comod.{w, w, w} k H),
    (split R A B h e).hom.app x ≫ (β_ ((value A).obj x) ((value B).obj x)).hom =
      (split R B A h' e').hom.app x
  split_empty : ∀ {l : ℕ} (R E : Finset (Fin l)) (hE : E = ∅) (h : Disjoint R E) (e : R ∪ E = R)
    (x : Fin l → Comod.{w, w, w} k H),
    (split R R E h e).hom.app x ≫ ((value R).obj x ◁ (empty E hE).hom.app x) ≫
      (ρ_ ((value R).obj x)).hom = 𝟙 _
  substitute_single : ∀ {l m : ℕ} (f : Fin l → Option (Fin m)) (j : Fin m)
    (x : Fin l → Comod.{w, w, w} k H),
    (substitute f {j}).hom.app x ≫
      (single j).hom.app ((Functor.pi' fun j => value (preimageFinset f {j})).obj x) = 𝟙 _
  substitute_empty : ∀ {l m : ℕ} (f : Fin l → Option (Fin m)) (x : Fin l → Comod.{w, w, w} k H),
    (substitute f ∅).hom.app x ≫
        (empty ∅ rfl).hom.app ((Functor.pi' fun j => value (preimageFinset f {j})).obj x) =
      (empty (preimageFinset f ∅) (preimageFinset_empty f)).hom.app x
  substitute_split : ∀ {l m : ℕ} (f : Fin l → Option (Fin m)) (S A B : Finset (Fin m))
    (h : Disjoint A B) (e : A ∪ B = S) (x : Fin l → Comod.{w, w, w} k H),
    (substitute f S).hom.app x ≫
        (split S A B h e).hom.app ((Functor.pi' fun j => value (preimageFinset f {j})).obj x) =
      (split _ _ _ (disjoint_preimageFinset f h)
          ((preimageFinset_union f A B).trans (congrArg _ e))).hom.app x ≫
        ((substitute f A).hom.app x ▷ (value (preimageFinset f B)).obj x) ≫
          (_ ◁ (substitute f B).hom.app x)

namespace SubsetTensor

variable {k H} (T : SubsetTensor k H) {l m : ℕ}

theorem disjoint_min' {R : Finset (Fin l)} (h : R.Nonempty) :
    Disjoint {R.min' h} (R.erase (R.min' h)) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)

theorem union_min' {R : Finset (Fin l)} (h : R.Nonempty) :
    {R.min' h} ∪ R.erase (R.min' h) = R := by
  rw [← Finset.insert_eq, Finset.insert_erase (R.min'_mem h)]

/-- The pure tensor of vectors over a subset, first member first. -/
def pure (x : Fin l → Comod.{w, w, w} k H) (v : ∀ i, (x i).carrier) :
    ∀ R : Finset (Fin l), ((T.value R).obj x).carrier
  | R =>
    if h : R.Nonempty then
      Comod.Hom.toLinearMap ((T.split R _ _ (disjoint_min' h) (union_min' h)).inv.app x)
        ((Comod.Hom.toLinearMap ((T.single (R.min' h)).inv.app x) (v (R.min' h))) ⊗ₜ[k]
          pure x v (R.erase (R.min' h)))
    else Comod.Hom.toLinearMap ((T.empty R (Finset.not_nonempty_iff_eq_empty.1 h)).inv.app x)
      (1 : k)
  termination_by R => R.card
  decreasing_by exact Finset.card_erase_lt_of_mem (R.min'_mem h)

theorem inv_hom_apply {M N : Comod.{w, w, w} k H} (e : M ≅ N) (a : N.carrier) :
    Comod.Hom.toLinearMap e.hom (Comod.Hom.toLinearMap e.inv a) = a :=
  LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap e.inv_hom_id) a

theorem injective_toLinearMap {M N : Comod.{w, w, w} k H} (f : M ⟶ N) [IsIso f] :
    Function.Injective (Comod.Hom.toLinearMap f) :=
  Function.LeftInverse.injective (g := Comod.Hom.toLinearMap (inv f)) fun a =>
    LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap (IsIso.hom_inv_id f)) a

theorem toLinearMap_whiskerLeft_tmul {M N : Comod.{w, w, w} k H} (X : Comod.{w, w, w} k H)
    (g : M ⟶ N) (a : X.carrier) (b : M.carrier) :
    Comod.Hom.toLinearMap (X ◁ g) (a ⊗ₜ[k] b) = a ⊗ₜ[k] Comod.Hom.toLinearMap g b :=
  rfl

theorem toLinearMap_whiskerRight_tmul {M N : Comod.{w, w, w} k H} (g : M ⟶ N)
    (X : Comod.{w, w, w} k H) (a : M.carrier) (b : X.carrier) :
    Comod.Hom.toLinearMap (g ▷ X) (a ⊗ₜ[k] b) = Comod.Hom.toLinearMap g a ⊗ₜ[k] b :=
  rfl

theorem empty_pure (x : Fin l → Comod.{w, w, w} k H) (v : ∀ i, (x i).carrier)
    (R : Finset (Fin l)) (hR : R = ∅) :
    Comod.Hom.toLinearMap ((T.empty R hR).hom.app x) (T.pure x v R) = (1 : k) := by
  rw [pure, dif_neg (Finset.not_nonempty_iff_eq_empty.2 hR)]
  exact inv_hom_apply ((T.empty R hR).app x) _

theorem first_pure (x : Fin l → Comod.{w, w, w} k H) (v : ∀ i, (x i).carrier)
    {R : Finset (Fin l)} {a : Fin l} {R' : Finset (Fin l)} (h : R.Nonempty) (ha : R.min' h = a)
    (hR : R.erase a = R') (hd : Disjoint {a} R') (hu : {a} ∪ R' = R) :
    Comod.Hom.toLinearMap ((T.split R {a} R' hd hu).hom.app x) (T.pure x v R) =
      (Comod.Hom.toLinearMap ((T.single a).inv.app x) (v a)) ⊗ₜ[k] T.pure x v R' := by
  subst ha hR
  conv_lhs => rw [pure, dif_pos h]
  exact inv_hom_apply ((T.split R _ _ hd hu).app x) _

theorem split_pure_empty (x : Fin l → Comod.{w, w, w} k H) (v : ∀ i, (x i).carrier)
    (R E : Finset (Fin l)) (hE : E = ∅) (h : Disjoint R E) (e : R ∪ E = R) :
    Comod.Hom.toLinearMap ((T.split R R E h e).hom.app x) (T.pure x v R) =
      T.pure x v R ⊗ₜ[k] T.pure x v E := by
  have h1 := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap (T.split_empty R E hE h e x))
    (T.pure x v R)
  let g := ((T.value R).obj x ◁ (T.empty E hE).hom.app x) ≫ (ρ_ ((T.value R).obj x)).hom
  have hg : Comod.Hom.toLinearMap g (T.pure x v R ⊗ₜ[k] T.pure x v E) = T.pure x v R := by
    show TensorProduct.rid k _ (T.pure x v R ⊗ₜ[k]
      Comod.Hom.toLinearMap ((T.empty E hE).hom.app x) (T.pure x v E)) = _
    rw [T.empty_pure x v E hE]
    exact (TensorProduct.rid_tmul _ _).trans (one_smul k _)
  exact injective_toLinearMap g (h1.trans hg.symm)

/-- A partition takes pure tensors to pure tensors. -/
theorem split_pure (x : Fin l → Comod.{w, w, w} k H) (v : ∀ i, (x i).carrier) :
    ∀ (R A B : Finset (Fin l)) (h : Disjoint A B) (e : A ∪ B = R),
      Comod.Hom.toLinearMap ((T.split R A B h e).hom.app x) (T.pure x v R) =
        T.pure x v A ⊗ₜ[k] T.pure x v B := by
  intro R
  induction hn : R.card using Nat.strong_induction_on generalizing R with | _ n ih => ?_
  intro A B h e
  subst hn
  -- it is enough to treat the partitions with the first member in the first part
  suffices key : ∀ A B (h : Disjoint A B) (e : A ∪ B = R) (hR : R.Nonempty), R.min' hR ∈ A →
      Comod.Hom.toLinearMap ((T.split R A B h e).hom.app x) (T.pure x v R) =
        T.pure x v A ⊗ₜ[k] T.pure x v B by
    rcases R.eq_empty_or_nonempty with hR | hR
    · subst hR
      obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.1 e
      exact T.split_pure_empty x v ∅ ∅ rfl h e
    · have hm : R.min' hR ∈ A ∪ B := by
        rw [e]
        exact R.min'_mem hR
      rcases Finset.mem_union.1 hm with ha | hb
      · exact key A B h e hR ha
      · have h1 := key B A h.symm ((Finset.union_comm _ _).trans e) hR hb
        rw [← T.split_comm R B A h.symm ((Finset.union_comm _ _).trans e) h e x,
          Comod.toLinearMap_comp]
        exact (congrArg _ h1).trans (TensorProduct.comm_tmul k _ _ _ _)
  clear h e A B
  intro A B h e hR hA
  set a := R.min' hR
  rcases eq_or_ne B ∅ with hB | hB
  · obtain rfl : A = R := by rw [← e, hB, Finset.union_empty]
    exact T.split_pure_empty x v A B hB h e
  have hAR : A ⊆ R := e ▸ Finset.subset_union_left
  have hAlt : A.card < R.card := Finset.card_lt_card (hAR.ssubset_of_ne fun hc =>
    hB (Finset.disjoint_self_iff_empty _ |>.1
      (h.mono_left (by rw [hc, ← e]; exact Finset.subset_union_right))))
  have ha : a ∉ B := Finset.disjoint_left.1 h hA
  have hd₂ : Disjoint {a} (A.erase a) := Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
  have hu₂ : {a} ∪ A.erase a = A := by rw [← Finset.insert_eq, Finset.insert_erase hA]
  have hd₃ : Disjoint {a} (R.erase a) := disjoint_min' hR
  have hu₃ : {a} ∪ R.erase a = R := union_min' hR
  have hd₄ : Disjoint (A.erase a) B := h.mono_left (Finset.erase_subset _ _)
  have hu₄ : A.erase a ∪ B = R.erase a := by
    rw [← e, Finset.erase_union_distrib, Finset.erase_eq_of_notMem ha]
  have ih₁ := ih _ (Finset.card_erase_lt_of_mem (R.min'_mem hR)) (R.erase a) rfl _ _ hd₄ hu₄
  have ih₂ := ih _ hAlt A rfl _ _ hd₂ hu₂
  have hfirstA : Comod.Hom.toLinearMap ((T.split A {a} (A.erase a) hd₂ hu₂).hom.app x)
      (T.pure x v A) =
        Comod.Hom.toLinearMap ((T.single a).inv.app x) (v a) ⊗ₜ[k] T.pure x v (A.erase a) := by
    refine T.first_pure x v ⟨a, hA⟩ (le_antisymm (Finset.min'_le _ _ hA) ?_) rfl hd₂ hu₂
    exact Finset.min'_le _ _ (hAR (Finset.min'_mem A _))
  have hassoc := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap
    (T.split_assoc R A (R.erase a) {a} (A.erase a) B h e hd₂ hu₂ hd₃ hu₃ hd₄ hu₄ x))
    (T.pure x v R)
  let g := ((T.split A {a} (A.erase a) hd₂ hu₂).hom.app x ▷ (T.value B).obj x) ≫
    (α_ _ _ ((T.value B).obj x)).hom
  have hg : Comod.Hom.toLinearMap g (T.pure x v A ⊗ₜ[k] T.pure x v B) =
      Comod.Hom.toLinearMap ((T.single a).inv.app x) (v a) ⊗ₜ[k]
        (T.pure x v (A.erase a) ⊗ₜ[k] T.pure x v B) := by
    show Comod.Hom.toLinearMap (α_ ((T.value {a}).obj x) ((T.value (A.erase a)).obj x)
      ((T.value B).obj x)).hom (Comod.Hom.toLinearMap
      ((T.split A {a} (A.erase a) hd₂ hu₂).hom.app x) (T.pure x v A) ⊗ₜ[k] T.pure x v B) = _
    rw [hfirstA]
    rfl
  refine injective_toLinearMap g (hassoc.trans (Eq.trans ?_ hg.symm))
  rw [Comod.toLinearMap_comp, LinearMap.comp_apply, T.first_pure x v hR rfl rfl hd₃ hu₃,
    toLinearMap_whiskerLeft_tmul, ih₁]

/-- One variable goes to its vector. -/
theorem single_pure (x : Fin l → Comod.{w, w, w} k H) (v : ∀ i, (x i).carrier) (i : Fin l) :
    Comod.Hom.toLinearMap ((T.single i).hom.app x) (T.pure x v {i}) = v i := by
  have hd : Disjoint ({i} : Finset (Fin l)) ∅ := Finset.disjoint_empty_right _
  have hu : ({i} : Finset (Fin l)) ∪ ∅ = {i} := Finset.union_empty _
  have h1 := (T.first_pure x v (Finset.singleton_nonempty i) (Finset.min'_singleton i)
    (Finset.erase_singleton i) hd hu).symm.trans (T.split_pure_empty x v {i} ∅ rfl hd hu)
  have h2 := congrArg (fun z => TensorProduct.rid k _
    (LinearMap.lTensor ((T.value {i}).obj x).carrier
      (Comod.Hom.toLinearMap ((T.empty ∅ rfl).hom.app x)) z)) h1
  simp only [LinearMap.lTensor_tmul, T.empty_pure x v ∅ rfl] at h2
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, one_smul] at h2
  rw [← h2]
  exact inv_hom_apply ((T.single i).app x) _

/-- A substitution takes pure tensors to pure tensors. -/
theorem substitute_pure (f : Fin l → Option (Fin m)) (x : Fin l → Comod.{w, w, w} k H)
    (v : ∀ i, (x i).carrier) : ∀ S : Finset (Fin m),
      Comod.Hom.toLinearMap ((T.substitute f S).hom.app x) (T.pure x v (preimageFinset f S)) =
        T.pure ((Functor.pi' fun j => T.value (preimageFinset f {j})).obj x)
          (fun j => T.pure x v (preimageFinset f {j})) S := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with | _ n ih => ?_
  subst hn
  set y := (Functor.pi' fun j => T.value (preimageFinset f {j})).obj x
  set u : ∀ j, (y j).carrier := fun j => T.pure x v (preimageFinset f {j})
  have hsingle : ∀ j, Comod.Hom.toLinearMap ((T.substitute f {j}).hom.app x)
      (T.pure x v (preimageFinset f {j})) = T.pure y u {j} := fun j => by
    have h1 := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap (T.substitute_single f j x))
      (T.pure x v (preimageFinset f {j}))
    exact injective_toLinearMap _ (h1.trans (T.single_pure y u j).symm)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h1 := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap (T.substitute_empty f x))
      (T.pure x v (preimageFinset f ∅))
    exact injective_toLinearMap _ (h1.trans ((T.empty_pure x v _ (preimageFinset_empty f)).trans
      (T.empty_pure y u ∅ rfl).symm))
  set a := S.min' hS
  have hd := disjoint_min' hS
  have hu := union_min' hS
  have h1 := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap
    (T.substitute_split f S _ _ hd hu x)) (T.pure x v (preimageFinset f S))
  simp only [Comod.toLinearMap_comp, LinearMap.comp_apply] at h1
  rw [T.split_pure] at h1
  refine injective_toLinearMap _ (h1.trans ?_)
  rw [T.split_pure, toLinearMap_whiskerRight_tmul, toLinearMap_whiskerLeft_tmul, hsingle a, ih _ (Finset.card_erase_lt_of_mem (S.min'_mem hS)) (S.erase a) rfl]

/-- Pure tensors are natural. -/
theorem map_pure {x x' : Fin l → Comod.{w, w, w} k H} (φ : x ⟶ x') (v : ∀ i, (x i).carrier) :
    ∀ R : Finset (Fin l), Comod.Hom.toLinearMap ((T.value R).map φ) (T.pure x v R) =
      T.pure x' (fun i => Comod.Hom.toLinearMap (φ i) (v i)) R := by
  intro R
  induction hn : R.card using Nat.strong_induction_on generalizing R with | _ n ih => ?_
  subst hn
  rcases R.eq_empty_or_nonempty with rfl | hR
  · have h1 := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap
      ((T.empty ∅ rfl).hom.naturality φ)) (T.pure x v ∅)
    exact injective_toLinearMap _ (h1.trans ((T.empty_pure x v ∅ rfl).trans (T.empty_pure x' _ ∅ rfl).symm))
  set a := R.min' hR
  have hd := disjoint_min' hR
  have hu := union_min' hR
  have hs : Comod.Hom.toLinearMap ((T.value {a}).map φ) (T.pure x v {a}) =
      T.pure x' (fun i => Comod.Hom.toLinearMap (φ i) (v i)) {a} := by
    have h1 := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap
      ((T.single a).hom.naturality φ)) (T.pure x v {a})
    exact injective_toLinearMap _ (h1.trans ((congrArg _ (T.single_pure x v a)).trans
      (T.single_pure x' (fun i => Comod.Hom.toLinearMap (φ i) (v i)) a).symm))
  have h1 := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap
    ((T.split R _ _ hd hu).hom.naturality φ)) (T.pure x v R)
  simp only [Comod.toLinearMap_comp, LinearMap.comp_apply] at h1
  rw [T.split_pure] at h1
  refine injective_toLinearMap _ (h1.trans ?_)
  rw [T.split_pure]
  show Comod.Hom.toLinearMap ((T.value {a}).map φ) (T.pure x v {a}) ⊗ₜ[k]
    Comod.Hom.toLinearMap ((T.value (R.erase a)).map φ) (T.pure x v (R.erase a)) = _
  rw [hs, ih _ (Finset.card_erase_lt_of_mem (R.min'_mem hR)) (R.erase a) rfl]

theorem pure_congr (x : Fin l → Comod.{w, w, w} k H) {v v' : ∀ i, (x i).carrier} :
    ∀ R : Finset (Fin l), (∀ i ∈ R, v i = v' i) → T.pure x v R = T.pure x v' R := by
  intro R
  induction hn : R.card using Nat.strong_induction_on generalizing R with | _ n ih => ?_
  subst hn
  intro hv
  rcases R.eq_empty_or_nonempty with rfl | hR
  · rw [pure, pure, dif_neg (by simp), dif_neg (by simp)]
  · rw [pure, dif_pos hR]
    conv_rhs => rw [pure, dif_pos hR]
    rw [hv _ (R.min'_mem hR), ih _ (Finset.card_erase_lt_of_mem (R.min'_mem hR)) (R.erase _) rfl
      fun i hi => hv i (Finset.mem_of_mem_erase hi)]

/-- A linear map out of the value at a subset is determined by the pure tensors. -/
theorem hom_ext (x : Fin l → Comod.{w, w, w} k H) : ∀ (R : Finset (Fin l))
    {M : Type w} [AddCommGroup M] [Module k M] {g g' : ((T.value R).obj x).carrier →ₗ[k] M},
      (∀ v, g (T.pure x v R) = g' (T.pure x v R)) → g = g' := by
  intro R
  induction hn : R.card using Nat.strong_induction_on generalizing R with | _ n ih => ?_
  subst hn
  intro M _ _ g g' hgg
  rcases R.eq_empty_or_nonempty with rfl | hR
  · let e := Comod.Hom.toLinearMap ((T.empty ∅ rfl).hom.app x)
    let e' : k →ₗ[k] ((T.value (∅ : Finset (Fin l))).obj x).carrier :=
      Comod.Hom.toLinearMap ((T.empty ∅ rfl).inv.app x)
    have he : ∀ a, e' (e a) = a := fun a =>
      LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap ((T.empty ∅ rfl).app x).hom_inv_id) a
    have h1 : g ∘ₗ e' = g' ∘ₗ e' := LinearMap.ext_ring (by
      have := hgg fun _ => 0
      rwa [pure, dif_neg (by simp)] at this)
    exact LinearMap.ext fun a => by rw [← he a]; exact LinearMap.congr_fun h1 _
  set a := R.min' hR
  have hd := disjoint_min' hR
  have hu := union_min' hR
  let e : ((T.value R).obj x).carrier →ₗ[k] TensorProduct k ((T.value {a}).obj x).carrier
      ((T.value (R.erase a)).obj x).carrier :=
    Comod.Hom.toLinearMap ((T.split R _ _ hd hu).hom.app x)
  let e' : TensorProduct k ((T.value {a}).obj x).carrier ((T.value (R.erase a)).obj x).carrier →ₗ[k]
      ((T.value R).obj x).carrier :=
    Comod.Hom.toLinearMap ((T.split R _ _ hd hu).inv.app x)
  have he : ∀ z, e' (e z) = z := fun z =>
    LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap ((T.split R _ _ hd hu).app x).hom_inv_id) z
  suffices h1 : g ∘ₗ e' = g' ∘ₗ e' from
    LinearMap.ext fun z => by rw [← he z]; exact LinearMap.congr_fun h1 _
  refine TensorProduct.ext' fun p q => ?_
  let f := (g ∘ₗ e') ∘ₗ TensorProduct.mk k _ _ p
  let f' := (g' ∘ₗ e') ∘ₗ TensorProduct.mk k _ _ p
  show f q = f' q
  refine LinearMap.congr_fun (ih _ (Finset.card_erase_lt_of_mem (R.min'_mem hR)) (R.erase a) rfl
    fun v => ?_) q
  classical
  set v' := Function.update v a (Comod.Hom.toLinearMap ((T.single a).hom.app x) p)
  have hp : Comod.Hom.toLinearMap ((T.single a).inv.app x) (v' a) = p := by
    simp only [v']
    erw [Function.update_self]
    exact LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap ((T.single a).app x).hom_inv_id) p
  have hv : T.pure x v (R.erase a) = T.pure x v' (R.erase a) :=
    T.pure_congr x _ fun i hi => (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm
  have h2 := hgg v'
  rw [← he (T.pure x v' R)] at h2
  show g (e' (p ⊗ₜ[k] T.pure x v (R.erase a))) = g' (e' (p ⊗ₜ[k] T.pure x v (R.erase a)))
  rw [hv, ← hp]
  rwa [show e (T.pure x v' R) = _ from T.first_pure x v' hR rfl rfl hd hu] at h2

end SubsetTensor

end FactorizationHomology.Bridge

end
