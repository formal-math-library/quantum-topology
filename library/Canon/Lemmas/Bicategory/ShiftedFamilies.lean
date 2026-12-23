/-
Sums of shifted 1-morphisms of a graded bicategory are families of 1-morphisms.
-/
import Canon.Bicategory.Shifted
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Sums of shifted 1-morphisms as families of 1-morphisms

Let `B` be a graded bicategory and `D` the category of its 1-morphisms from `a` to `b`, which is
enriched in graded abelian groups.  Such a category gives a category with a translation: the
objects are the families `{Vᵢ}` of objects of `D`, zero for almost all `i`, the morphisms from
`{Vᵢ}` to `{Wᵢ}` are the direct sum over `i` and `j` of the morphisms `Vᵢ ⟶ Wⱼ` of degree `j - i`,
and the translation is `(T V)ᵢ = Vᵢ₊₁`.  When `D` is additive, this is the category of formal
direct sums of the shifted 1-morphisms `f{t}` of `Shifted.bicategory`.

* `Shifted.Family a b`, `Shifted.Family.category`: the families and their category.
* `Shifted.Family.translation`: the translation of families.
* `Shifted.Family.sum`: the family `{Vᵢ}` as the sum of the `Vᵢ{-i}`.
* `Shifted.Family.exists_equivalence`: this is an equivalence that carries one translation to the
  other.
-/

namespace CategoryTheory.Bicategory.Shifted

universe w v u

open Bicategory Limits Grading
open scoped DirectSum ZeroObject

variable {B : Type u} [Bicategory.{w, v} B]

/-- A family `{Vᵢ}` of 1-morphisms from `a` to `b`, indexed by the integers, with `Vᵢ` zero for
almost all `i`.

See more: rouquier-2-kac-moody p.7 -/
structure Family (a b : Shifted B) where
  /-- The 1-morphism with the index `i`. -/
  obj : ℤ → (a.as ⟶ b.as)
  /-- Almost all of them are zero. -/
  finite : {i | ¬IsZero (obj i)}.Finite

namespace Family

variable {a b : Shifted B}

/-- The indices of the 1-morphisms of a family that are not zero. -/
noncomputable def support (V : Family a b) : Finset ℤ :=
  V.finite.toFinset

theorem mem_support {V : Family a b} {i : ℤ} : i ∈ V.support ↔ ¬IsZero (V.obj i) :=
  V.finite.mem_toFinset

theorem isZero_of_notMem {V : Family a b} {i : ℤ} (h : i ∉ V.support) : IsZero (V.obj i) :=
  not_not.1 fun h' => h (mem_support.2 h')

/-- The translation of a family `{Vᵢ}`: the 1-morphism with the index `i` is `Vᵢ₊₁`. -/
def next (V : Family a b) : Family a b where
  obj i := V.obj (i + 1)
  finite := V.finite.preimage (add_left_injective 1).injOn

/-- The family with the 1-morphism `f` at the index `i` and with zeros elsewhere. -/
noncomputable def single [HasZeroObject (a.as ⟶ b.as)] (f : a.as ⟶ b.as) (i : ℤ) :
    Family a b where
  obj j := if j = i then f else 0
  finite := (Set.finite_singleton i).subset fun j hj => by
    by_contra h
    exact hj (by simpa [show j ≠ i from h] using isZero_zero _)

theorem eq_of_mem_support [HasZeroObject (a.as ⟶ b.as)] {f : a.as ⟶ b.as} {i j : ℤ}
    (h : j ∈ (single f i : Family a b).support) : j = i := by
  by_contra h'
  exact mem_support.1 h (by simpa [single, h'] using isZero_zero _)

variable [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The morphisms between two families: the direct sum over `i` and `j` of the 2-morphisms
`Vᵢ ⟶ Wⱼ` of degree `j - i`. -/
abbrev Hom (V W : Family a b) : Type w :=
  ⨁ p : ℤ × ℤ, deg (V.obj p.1) (W.obj p.2) (p.2 - p.1)

/-- The entry `Vᵢ ⟶ Wⱼ` of a morphism of families. -/
abbrev entry {V W : Family a b} (η : Hom V W) (i j : ℤ) : V.obj i ⟶ W.obj j :=
  (η (i, j)).1

theorem hom_ext {V W : Family a b} {η θ : Hom V W} (h : ∀ i ∈ V.support, ∀ j ∈ W.support,
    entry η i j = entry θ i j) : η = θ := by
  refine DFinsupp.ext fun p => Subtype.ext ?_
  by_cases h1 : p.1 ∈ V.support
  · by_cases h2 : p.2 ∈ W.support
    · exact h _ h1 _ h2
    · exact (isZero_of_notMem h2).eq_of_tgt _ _
  · exact (isZero_of_notMem h1).eq_of_src _ _

/-- The morphism of families with given entries. -/
noncomputable def homMk {V W : Family a b}
    (η : ∀ i j, deg (V.obj i) (W.obj j) (j - i)) : Hom V W :=
  DFinsupp.mk (V.support ×ˢ W.support) fun p => η p.1.1 p.1.2

theorem entry_homMk {V W : Family a b} (η : ∀ i j, deg (V.obj i) (W.obj j) (j - i)) (i j : ℤ) :
    entry (homMk η) i j = (η i j).1 := by
  by_cases h1 : i ∈ V.support
  · by_cases h2 : j ∈ W.support
    · simp [entry, homMk, h1, h2]
    · exact (isZero_of_notMem h2).eq_of_tgt _ _
  · exact (isZero_of_notMem h1).eq_of_src _ _

/-- A family of 2-morphisms `Vᵢ ⟶ Wᵢ` of degree zero is a morphism of families. -/
noncomputable def diag {V W : Family a b} (φ : ∀ i, V.obj i ⟶ W.obj i)
    (h : ∀ i, φ i ∈ deg (V.obj i) (W.obj i) 0) : Hom V W :=
  homMk fun i j => if e : i = j then
    ⟨φ i ≫ eqToHom (congrArg W.obj e), by subst e; simpa using h i⟩ else 0

theorem entry_diag_self {V W : Family a b} (φ : ∀ i, V.obj i ⟶ W.obj i)
    (h : ∀ i, φ i ∈ deg (V.obj i) (W.obj i) 0) (i : ℤ) : entry (diag φ h) i i = φ i := by
  simp [diag, entry_homMk]

theorem entry_diag_of_ne {V W : Family a b} (φ : ∀ i, V.obj i ⟶ W.obj i)
    (h : ∀ i, φ i ∈ deg (V.obj i) (W.obj i) 0) {i j : ℤ} (e : i ≠ j) :
    entry (diag φ h) i j = 0 := by
  simp [diag, entry_homMk, e]

/-- The composite of two morphisms of families is the product of their matrices. -/
noncomputable def comp {V W X : Family a b} (η : Hom V W) (θ : Hom W X) : Hom V X :=
  homMk fun i k => ⟨∑ j ∈ W.support, entry η i j ≫ entry θ j k,
    sum_mem fun j _ => mem_of_eq (by ring) (comp_mem (η (i, j)).2 (θ (j, k)).2)⟩

theorem entry_comp {V W X : Family a b} (η : Hom V W) (θ : Hom W X) (i k : ℤ) :
    entry (comp η θ) i k = ∑ j ∈ W.support, entry η i j ≫ entry θ j k :=
  entry_homMk ..

/-- The category of families. -/
noncomputable instance category : Category (Family a b) where
  Hom := Hom
  id V := diag (fun i => 𝟙 (V.obj i)) fun i => id_mem _
  comp := comp
  id_comp {V W} η := hom_ext fun i hi j _ => by
    rw [entry_comp, Finset.sum_eq_single i, entry_diag_self, Category.id_comp]
    · intro k _ hk
      rw [entry_diag_of_ne _ _ hk.symm, zero_comp]
    · exact fun h => absurd hi h
  comp_id {V W} η := hom_ext fun i _ j hj => by
    rw [entry_comp, Finset.sum_eq_single j, entry_diag_self, Category.comp_id]
    · intro k _ hk
      rw [entry_diag_of_ne _ _ hk, comp_zero]
    · exact fun h => absurd hj h
  assoc {V W X Y} η θ κ := hom_ext fun i _ l _ => by
    simp only [entry_comp, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    exact Finset.sum_comm

theorem entry_comp' {V W X : Family a b} (η : V ⟶ W) (θ : W ⟶ X) (i k : ℤ) :
    entry (η ≫ θ) i k = ∑ j ∈ W.support, entry η i j ≫ entry θ j k :=
  entry_comp ..

instance (V W : Family a b) : AddCommGroup (V ⟶ W) :=
  inferInstanceAs (AddCommGroup (Hom V W))

@[simp]
theorem entry_add {V W : Family a b} (η θ : V ⟶ W) (i j : ℤ) :
    entry (η + θ) i j = entry η i j + entry θ i j :=
  rfl

noncomputable instance : Preadditive (Family a b) where
  add_comp _ _ _ η θ κ := hom_ext fun i _ j _ => by
    simp [entry_comp', Finset.sum_add_distrib]
  comp_add _ _ _ η θ κ := hom_ext fun i _ j _ => by
    simp [entry_comp', Finset.sum_add_distrib]

theorem diag_comp {V W X : Family a b} (φ : ∀ i, V.obj i ⟶ W.obj i)
    (h : ∀ i, φ i ∈ deg (V.obj i) (W.obj i) 0) (ψ : ∀ i, W.obj i ⟶ X.obj i)
    (h' : ∀ i, ψ i ∈ deg (W.obj i) (X.obj i) 0) :
    (diag φ h ≫ diag ψ h' : V ⟶ X) =
      diag (fun i => φ i ≫ ψ i) fun i => mem_of_eq (add_zero 0) (comp_mem (h i) (h' i)) := by
  refine hom_ext fun i _ k _ => ?_
  rw [entry_comp', Finset.sum_eq_single i]
  · rw [entry_diag_self]
    by_cases e : i = k
    · subst e
      rw [entry_diag_self, entry_diag_self]
    · rw [entry_diag_of_ne _ _ e, entry_diag_of_ne _ _ e, comp_zero]
  · intro j _ hj
    rw [entry_diag_of_ne _ _ hj.symm, zero_comp]
  · intro hi
    rw [entry_diag_self, (isZero_of_notMem hi).eq_of_tgt (φ i) 0, zero_comp]

theorem diag_add {V W : Family a b} (φ ψ : ∀ i, V.obj i ⟶ W.obj i)
    (h : ∀ i, φ i ∈ deg (V.obj i) (W.obj i) 0) (h' : ∀ i, ψ i ∈ deg (V.obj i) (W.obj i) 0) :
    (diag φ h + diag ψ h' : V ⟶ W) =
      diag (fun i => φ i + ψ i) fun i => add_mem (h i) (h' i) := by
  refine hom_ext fun i _ k _ => ?_
  rw [entry_add]
  by_cases e : i = k
  · subst e
    rw [entry_diag_self, entry_diag_self, entry_diag_self]
  · rw [entry_diag_of_ne _ _ e, entry_diag_of_ne _ _ e, entry_diag_of_ne _ _ e, add_zero]

theorem diag_eq_zero {V W : Family a b} {φ : ∀ i, V.obj i ⟶ W.obj i}
    (h : ∀ i, φ i ∈ deg (V.obj i) (W.obj i) 0) (h' : ∀ i, φ i = 0) :
    (diag φ h : V ⟶ W) = 0 := by
  refine hom_ext fun i _ k _ => ?_
  by_cases e : i = k
  · subst e
    rw [entry_diag_self, h']
    rfl
  · rw [entry_diag_of_ne _ _ e]
    rfl

variable (a b) in
/-- Direct sums in degree zero of the 1-morphisms give direct sums of families. -/
theorem hasFiniteBiproducts (h₀ : HasZeroObject (a.as ⟶ b.as))
    (h : ∀ f g : a.as ⟶ b.as, ∃ c : BinaryBicone f g, Nonempty c.IsBilimit ∧
      c.inl ∈ deg f c.pt 0 ∧ c.inr ∈ deg g c.pt 0 ∧ c.fst ∈ deg c.pt f 0 ∧
        c.snd ∈ deg c.pt g 0) : HasFiniteBiproducts (Family a b) := by
  obtain ⟨Z, hZ⟩ := h₀
  have : HasZeroObject (Family a b) :=
    ⟨⟨⟨fun _ => Z, by simp [hZ]⟩, (IsZero.iff_id_eq_zero _).2 (hom_ext fun i _ j _ =>
      hZ.eq_of_src _ _)⟩⟩
  choose c hc h1 h2 h3 h4 using h
  have ht (f g : a.as ⟶ b.as) : (c f g).fst ≫ (c f g).inl + (c f g).snd ≫ (c f g).inr =
      𝟙 (c f g).pt := IsBilimit.binary_total (hc f g).some
  have : HasBinaryBiproducts (Family a b) := by
    refine ⟨fun V W => ?_⟩
    let P : Family a b :=
      { obj i := (c (V.obj i) (W.obj i)).pt
        finite := (V.finite.union W.finite).subset fun i hi => by
          by_contra h'
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h'
          refine hi ((IsZero.iff_id_eq_zero _).2 ?_)
          rw [← ht, h'.1.eq_of_tgt (c (V.obj i) (W.obj i)).fst 0,
            h'.2.eq_of_tgt (c (V.obj i) (W.obj i)).snd 0, zero_comp, zero_comp, add_zero] }
    let k : BinaryBicone V W :=
      { pt := P
        inl := diag (fun i => (c (V.obj i) (W.obj i)).inl) fun i => h1 _ _
        inr := diag (fun i => (c (V.obj i) (W.obj i)).inr) fun i => h2 _ _
        fst := diag (fun i => (c (V.obj i) (W.obj i)).fst) fun i => h3 _ _
        snd := diag (fun i => (c (V.obj i) (W.obj i)).snd) fun i => h4 _ _
        inl_fst := by
          rw [diag_comp]
          simp only [BinaryBicone.inl_fst]
          rfl
        inl_snd := by
          rw [diag_comp]
          exact diag_eq_zero _ fun i => BinaryBicone.inl_snd _
        inr_fst := by
          rw [diag_comp]
          exact diag_eq_zero _ fun i => BinaryBicone.inr_fst _
        inr_snd := by
          rw [diag_comp]
          simp only [BinaryBicone.inr_snd]
          rfl }
    refine ⟨⟨⟨k, isBinaryBilimitOfTotal k ?_⟩⟩⟩
    dsimp only [k]
    rw [diag_comp, diag_comp, diag_add]
    simp only [ht]
    rfl
  have := hasFiniteProducts_of_has_binary_and_terminal (C := Family a b)
  exact HasFiniteBiproducts.of_hasFiniteProducts

theorem entry_mem {V W : Family a b} (η : V ⟶ W) (i j : ℤ) :
    entry η i j ∈ deg (V.obj i) (W.obj j) (j - i) :=
  (DFinsupp.toFun η (i, j)).2

theorem entry_id_self (V : Family a b) (i : ℤ) : entry (𝟙 V) i i = 𝟙 (V.obj i) :=
  entry_diag_self ..

theorem entry_id_of_ne (V : Family a b) {i j : ℤ} (h : i ≠ j) : entry (𝟙 V) i j = 0 :=
  entry_diag_of_ne _ _ h

theorem val_comp_apply {M N K : Mat_ (Shifted.Hom a b)} (f : M ⟶ N) (g : N ⟶ K) (i : M.ι)
    (k : K.ι) : ((f ≫ g) i k).1 = ∑ j, (f i j).1 ≫ (g j k).1 := by
  rw [Mat_.comp_apply]
  exact map_sum (AddSubgroup.subtype _) _ _

variable (a b) in
/-- The sum of the shifted 1-morphisms `Vᵢ{-i}` of a family. -/
noncomputable def sum : Family a b ⥤ Mat_ (Shifted.Hom a b) where
  obj V := ⟨V.support, fun i => .mk (V.obj i) (-i)⟩
  map η i j := ⟨entry η i.1 j.1, mem_of_eq (by dsimp only; ring) (entry_mem η i.1 j.1)⟩
  map_id V := by
    ext i j
    refine Subtype.ext ?_
    by_cases e : i = j
    · subst e
      rw [Mat_.id_apply_self]
      exact entry_id_self V i.1
    · rw [Mat_.id_apply_of_ne _ _ _ e]
      exact entry_id_of_ne V fun h => e (Subtype.ext h)
  map_comp {V W X} η θ := by
    ext i k
    refine Subtype.ext (Eq.trans ?_ (val_comp_apply _ _ i k).symm)
    exact (entry_comp' η θ i.1 k.1).trans (Finset.sum_coe_sort W.support _).symm

instance : (sum a b).Additive where

instance : (sum a b).Faithful where
  map_injective {V W} _ _ h := hom_ext fun i hi j hj =>
    congrArg (fun f : (sum a b).obj V ⟶ (sum a b).obj W => (f ⟨i, hi⟩ ⟨j, hj⟩).1) h

instance : (sum a b).Full where
  map_surjective {V W} f := by
    refine ⟨homMk fun i j => if h : i ∈ V.support ∧ j ∈ W.support then
      ⟨(f ⟨i, h.1⟩ ⟨j, h.2⟩).1, mem_of_eq (by dsimp only [sum]; ring) (f ⟨i, h.1⟩ ⟨j, h.2⟩).2⟩
      else 0, ?_⟩
    ext i j
    exact Subtype.ext ((entry_homMk ..).trans (congrArg Subtype.val (dif_pos ⟨i.2, j.2⟩)))

/-- The family with `f` at the index `-t` is the shifted 1-morphism `f{t}`. -/
theorem nonempty_sum_single_iso [HasZeroObject (a.as ⟶ b.as)] (f : a.as ⟶ b.as) (t : ℤ) :
    Nonempty ((sum a b).obj (single f (-t)) ≅
      (Mat_.embedding (Shifted.Hom a b)).obj (.mk f t)) := by
  have h (x : (single f (-t) : Family a b).support) :
      (Hom.mk ((single f (-t)).obj x.1) (-x.1) : Shifted.Hom a b) = .mk f t := by
    rw [eq_of_mem_support x.2, neg_neg]
    exact Hom.ext (if_pos rfl) rfl
  refine ⟨⟨fun x _ => eqToHom (h x), fun _ x => eqToHom (h x).symm, ?_, ?_⟩⟩
  · refine Mat_.hom_ext _ _ fun x y => (Mat_.comp_apply _ _ x y).trans ?_
    have e : x = y := Subtype.ext ((eq_of_mem_support x.2).trans (eq_of_mem_support y.2).symm)
    subst e
    exact ((Fintype.sum_eq_single PUnit.unit fun z hz => absurd rfl hz).trans
      (eqToHom_trans _ _)).trans (Mat_.id_apply_self _ x).symm
  · refine Mat_.hom_ext _ _ fun x y => (Mat_.comp_apply _ _ x y).trans ?_
    by_cases hf : -t ∈ (single f (-t)).support
    · exact ((Fintype.sum_eq_single ⟨-t, hf⟩ fun z hz =>
        absurd (Subtype.ext (eq_of_mem_support z.2)) hz).trans (eqToHom_trans _ _)).trans
          (Mat_.id_apply_self _ x).symm
    · have h0 : IsZero f := by simpa [single] using isZero_of_notMem hf
      exact Subtype.ext (h0.eq_of_src _ _)

variable (a b) in
/-- When the 1-morphisms have direct sums in degree zero, every sum of shifted 1-morphisms comes
from a family. -/
theorem isEquivalence_sum (h₀ : HasZeroObject (a.as ⟶ b.as))
    (h : ∀ f g : a.as ⟶ b.as, ∃ c : BinaryBicone f g, Nonempty c.IsBilimit ∧
      c.inl ∈ deg f c.pt 0 ∧ c.inr ∈ deg g c.pt 0 ∧ c.fst ∈ deg c.pt f 0 ∧
        c.snd ∈ deg c.pt g 0) : (sum a b).IsEquivalence where
  essSurj := ⟨fun M => by
    have := hasFiniteBiproducts a b h₀ h
    exact ⟨⨁ fun i => single (M.X i).hom (-(M.X i).shift),
      ⟨(sum a b).mapBiproduct _ ≪≫ biproduct.mapIso (fun i =>
        (nonempty_sum_single_iso (M.X i).hom (M.X i).shift).some) ≪≫
          M.isoBiproductEmbedding.symm⟩⟩⟩

/-- A morphism of families translated by one. -/
noncomputable def nextHom {V W : Family a b} (η : V ⟶ W) : V.next ⟶ W.next :=
  homMk fun i j => ⟨entry η (i + 1) (j + 1),
    mem_of_eq (add_sub_add_right_eq_sub j i 1) (entry_mem η _ _)⟩

theorem entry_nextHom {V W : Family a b} (η : V ⟶ W) (i j : ℤ) :
    entry (nextHom η) i j = entry η (i + 1) (j + 1) :=
  entry_homMk ..

variable (a b) in
/-- The translation of families: `(T V)ᵢ = Vᵢ₊₁`. -/
noncomputable def translation : Family a b ⥤ Family a b where
  obj := next
  map := nextHom
  map_id V := hom_ext fun i _ j _ => by
    rw [entry_nextHom]
    by_cases e : i = j
    · subst e
      exact (entry_id_self V _).trans (entry_id_self V.next i).symm
    · exact (entry_id_of_ne V fun h => e (add_right_cancel h)).trans (entry_id_of_ne V.next e).symm
  map_comp {V W X} η θ := hom_ext fun i _ k _ => by
    rw [entry_nextHom, entry_comp', entry_comp']
    refine (Finset.sum_equiv (Equiv.addRight 1) (fun j => ?_) fun j _ => ?_).symm
    · simp [mem_support, next]
    · rw [entry_nextHom, entry_nextHom]
      rfl

theorem sum_support {V W X : Family a b} (η : V ⟶ W) (θ : W ⟶ X) (i k : ℤ) :
    ∑ j : W.support, entry η i j ≫ entry θ j k = entry (η ≫ θ) i k :=
  (Finset.sum_coe_sort W.support fun j => entry η i j ≫ entry θ j k).trans (entry_comp' ..).symm

theorem sum_support_next {V W X : Family a b} (η : V ⟶ W) (θ : W ⟶ X) (i k : ℤ) :
    ∑ j : W.next.support, entry η i (j + 1) ≫ entry θ (j + 1) k = entry (η ≫ θ) i k := by
  rw [← sum_support]
  exact Fintype.sum_equiv ((Equiv.addRight 1).subtypeEquiv fun j => by simp [mem_support, next])
    _ _ fun j => rfl

variable (a b) in
/-- The translation of families is that of the sums of shifted 1-morphisms. -/
theorem nonempty_translation_iso : Nonempty (translation a b ⋙ sum a b ≅
    sum a b ⋙ (Shifted.translation a b 1).mapMat_) := by
  refine ⟨NatIso.ofComponents (fun V => ⟨fun i j => ⟨entry (𝟙 V) (i.1 + 1) j.1, ?_⟩,
    fun j i => ⟨entry (𝟙 V) j.1 (i.1 + 1), ?_⟩, ?_, ?_⟩) fun {V W} η => ?_⟩
  · exact mem_of_eq (show j.1 - (i.1 + 1) = -i.1 - (-j.1 + 1) by ring) (entry_mem (𝟙 V) _ _)
  · exact mem_of_eq (show i.1 + 1 - j.1 = -j.1 + 1 - -i.1 by ring) (entry_mem (𝟙 V) _ _)
  · refine Mat_.hom_ext _ _ fun i i' => Subtype.ext ((val_comp_apply _ _ i i').trans ?_)
    rw [← Functor.map_id]
    exact ((sum_support ..).trans (by rw [Category.comp_id])).trans (entry_nextHom ..).symm
  · refine Mat_.hom_ext _ _ fun i i' => Subtype.ext ((val_comp_apply _ _ i i').trans ?_)
    rw [← Functor.map_id]
    exact (sum_support_next ..).trans (by rw [Category.comp_id]; rfl)
  · refine Mat_.hom_ext _ _ fun i j => Subtype.ext ((val_comp_apply _ _ i j).trans
      (Eq.trans ?_ (val_comp_apply _ _ i j).symm))
    refine (Fintype.sum_congr _ _ fun k => congrArg (· ≫ _) (entry_nextHom η i.1 k.1)).trans ?_
    refine (sum_support_next η (𝟙 W) (i.1 + 1) j.1).trans (Eq.trans ?_
      (sum_support (𝟙 V) η (i.1 + 1) j.1).symm)
    rw [Category.comp_id, Category.id_comp]

variable (a b) in
/-- **Sums of shifted 1-morphisms are families of 1-morphisms.** Suppose that the 1-morphisms from
`a` to `b` have a zero object and direct sums with injections and projections of degree zero, so
that they form an additive category enriched in graded abelian groups.  Then the category of the
families `{Vᵢ}` is equivalent to that of the formal direct sums of shifted 1-morphisms.  The
equivalence carries the translation `(T V)ᵢ = Vᵢ₊₁` to the translation `f{t} ↦ f{t + 1}` of
`Shifted.bicategory`, and the family with `f` at the index `-t` to `f{t}`. -/
theorem exists_equivalence [HasZeroObject (a.as ⟶ b.as)]
    (h : ∀ f g : a.as ⟶ b.as, ∃ c : BinaryBicone f g, Nonempty c.IsBilimit ∧
      c.inl ∈ deg f c.pt 0 ∧ c.inr ∈ deg g c.pt 0 ∧ c.fst ∈ deg c.pt f 0 ∧
        c.snd ∈ deg c.pt g 0) :
    ∃ E : Family a b ≌ Mat_ (Shifted.Hom a b), E.functor.Additive ∧
      Nonempty (translation a b ⋙ E.functor ≅
        E.functor ⋙ ((bicategory B).2.2 a b).2.2.2 1) ∧
      ∀ (f : a.as ⟶ b.as) (t : ℤ),
        Nonempty (E.functor.obj (single f (-t)) ≅ (Mat_.embedding _).obj (.mk f t)) :=
  have := isEquivalence_sum a b ‹_› h
  ⟨(sum a b).asEquivalence, inferInstanceAs (sum a b).Additive, nonempty_translation_iso a b,
    nonempty_sum_single_iso⟩

end Family

end CategoryTheory.Bicategory.Shifted
