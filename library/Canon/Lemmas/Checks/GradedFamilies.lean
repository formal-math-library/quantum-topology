/-
Rouquier's families of objects are the formal direct sums of shifted 1-morphisms.
-/
import Canon.Bicategory.Shifted
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Graded categories as families of objects

Rouquier passes from a category `D` enriched in graded modules to a graded category, that is a
category with a self-equivalence `T`.  Its objects are the families `V` of objects of `D` indexed
by the integers, almost all of them zero, a morphism from `V` to `W` is a matrix whose entry
from `V i` to `W j` has degree `j - i`, and `(T V) n = V (n + 1)`.

The definition `CategoryTheory.Bicategory.Shifted.bicategory` uses formal direct sums of symbols
`f{t}` instead.  Here Rouquier's category is written down for the category of 1-morphisms from `a`
to `b` of a graded bicategory, and the two are compared.

* `Checks.GradedFamilies.Family a b`: the families, with the category structure and the
  translation `Checks.GradedFamilies.Family.translation`.
* `Checks.GradedFamilies.toSums`: the functor that takes a family to the formal direct sum of the
  `V i` with the shift `-i`; it is fully faithful.
* `Checks.GradedFamilies.isEquivalence_toSums`: it is an equivalence of categories if the graded
  category of 1-morphisms has a zero object and direct sums with maps of degree zero.
* `Checks.GradedFamilies.nonempty_translation_iso`: it takes the translation of families to the
  translation of formal direct sums by `1`.
-/

universe w v u

namespace Checks.GradedFamilies

open CategoryTheory Bicategory Bicategory.Grading Limits

variable {B : Type u} [Bicategory.{w, v} B]

/-- A family of 1-morphisms from `a` to `b`, indexed by the integers, with finitely many members
that are not zero. -/
structure Family (a b : B) where
  /-- The members of the family. -/
  obj : ℤ → (a ⟶ b)
  /-- All but finitely many members are zero objects. -/
  finite : {i | ¬IsZero (obj i)}.Finite

variable {a b : B}

namespace Family

/-- The finite set of the indices at which a family is not zero. -/
noncomputable def support (V : Family a b) : Finset ℤ :=
  V.finite.toFinset

/-- The support of a family consists of the indices of its members that are not zero. -/
theorem mem_support {V : Family a b} {i : ℤ} : i ∈ V.support ↔ ¬IsZero (V.obj i) :=
  V.finite.mem_toFinset

/-- The members outside the support are zero objects. -/
theorem isZero_of_notMem {V : Family a b} {i : ℤ} (h : i ∉ V.support) : IsZero (V.obj i) :=
  not_not.1 fun h' => h (mem_support.2 h')

variable [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- A morphism of families: a matrix whose entry from the member of index `i` to the member of
index `j` is homogeneous of degree `j - i`. -/
def Hom (V W : Family a b) : Type w :=
  {f : ∀ i j : ℤ, V.obj i ⟶ W.obj j // ∀ i j, f i j ∈ deg (V.obj i) (W.obj j) (j - i)}

/-- An identity between equal 1-morphisms has degree zero. -/
theorem eqToHom_mem {f g : a ⟶ b} (h : f = g) : eqToHom h ∈ deg f g 0 := by
  subst h
  exact id_mem f

open Classical in
/-- The diagonal matrix of a family of 2-morphisms of degree zero. -/
noncomputable def diag {V W : Family a b} (f : ∀ i, V.obj i ⟶ W.obj i)
    (hf : ∀ i, f i ∈ deg (V.obj i) (W.obj i) 0) : Hom V W :=
  ⟨fun i j => if h : i = j then f i ≫ eqToHom (congrArg W.obj h) else 0, fun i j => by
    dsimp only
    split_ifs with h
    · exact mem_of_eq (by omega) (comp_mem (hf i) (eqToHom_mem (congrArg W.obj h)))
    · exact zero_mem _⟩

/-- The category of families: matrices are multiplied. -/
noncomputable instance category : Category (Family a b) where
  Hom := Hom
  id V := diag (fun i => 𝟙 (V.obj i)) fun i => id_mem (V.obj i)
  comp {_ W _} f g := ⟨fun i k => ∑ j ∈ W.support, f.1 i j ≫ g.1 j k, fun i k =>
    sum_mem fun j _ => mem_of_eq (by ring) (comp_mem (f.2 i j) (g.2 j k))⟩
  id_comp {V W} f := Subtype.ext <| funext₂ fun i k => by
    classical
    change ∑ j ∈ V.support, (dite _ _ _) ≫ f.1 j k = f.1 i k
    by_cases hi : i ∈ V.support
    · rw [Finset.sum_eq_single i (fun j _ hj => by rw [dif_neg hj.symm, zero_comp])
        fun h => absurd hi h]
      simp
    · exact (isZero_of_notMem hi).eq_of_src _ _
  comp_id {V W} f := Subtype.ext <| funext₂ fun i k => by
    classical
    change ∑ j ∈ W.support, f.1 i j ≫ (dite _ _ _) = f.1 i k
    by_cases hk : k ∈ W.support
    · rw [Finset.sum_eq_single k (fun j _ hj => by rw [dif_neg hj, comp_zero])
        fun h => absurd hk h]
      simp
    · exact (isZero_of_notMem hk).eq_of_tgt _ _
  assoc {V W X Y} f g h := Subtype.ext <| funext₂ fun i l => by
    change ∑ k ∈ X.support, (∑ j ∈ W.support, f.1 i j ≫ g.1 j k) ≫ h.1 k l =
      ∑ j ∈ W.support, f.1 i j ≫ ∑ k ∈ X.support, g.1 j k ≫ h.1 k l
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    exact Finset.sum_comm

/-- Two matrices with the same entries are equal. -/
@[ext]
theorem hom_ext {V W : Family a b} {f g : V ⟶ W} (h : ∀ i j, f.1 i j = g.1 i j) : f = g :=
  Subtype.ext (funext₂ h)

/-- The morphisms between two families form an additive group, with the entrywise addition. -/
instance addCommGroupHom (V W : Family a b) : AddCommGroup (V ⟶ W) :=
  AddSubgroup.toAddCommGroup
    ({ carrier := {f | ∀ i j, f i j ∈ deg (V.obj i) (W.obj j) (j - i)}
       zero_mem' := fun _ _ => zero_mem _
       add_mem' := fun hf hg i j => add_mem (hf i j) (hg i j)
       neg_mem' := fun hf i j => neg_mem (hf i j) } :
      AddSubgroup (∀ i j : ℤ, V.obj i ⟶ W.obj j))

/-- The category of families is preadditive. -/
instance preadditive : Preadditive (Family a b) where
  homGroup := addCommGroupHom
  add_comp V W X f f' g := hom_ext fun i k => by
    change ∑ j ∈ W.support, (f.1 i j + f'.1 i j) ≫ g.1 j k =
      ∑ j ∈ W.support, f.1 i j ≫ g.1 j k + ∑ j ∈ W.support, f'.1 i j ≫ g.1 j k
    simp only [Preadditive.add_comp, Finset.sum_add_distrib]
  comp_add V W X f g g' := hom_ext fun i k => by
    change ∑ j ∈ W.support, f.1 i j ≫ (g.1 j k + g'.1 j k) =
      ∑ j ∈ W.support, f.1 i j ≫ g.1 j k + ∑ j ∈ W.support, f.1 i j ≫ g'.1 j k
    simp only [Preadditive.comp_add, Finset.sum_add_distrib]

/-- The translation of families: `(T V) n = V (n + 1)`, and the same for the matrices. -/
noncomputable def translation (a b : B) : Family a b ⥤ Family a b where
  obj V :=
    { obj := fun n => V.obj (n + 1)
      finite := V.finite.preimage (add_left_injective 1).injOn }
  map f := ⟨fun i j => f.1 (i + 1) (j + 1), fun i j => mem_of_eq (by ring) (f.2 (i + 1) (j + 1))⟩
  map_id V := hom_ext fun i j => by
    classical
    change (dite _ _ _) = (dite _ _ _)
    by_cases h : i = j
    · subst h
      simp
    · rw [dif_neg h, dif_neg (by omega)]
  map_comp {V W X} f g := hom_ext fun i k => by
    change ∑ j ∈ W.support, f.1 (i + 1) j ≫ g.1 j (k + 1) =
      ∑ j ∈ Set.Finite.toFinset _, f.1 (i + 1) (j + 1) ≫ g.1 (j + 1) (k + 1)
    refine (Finset.sum_nbij (· + 1) (fun j hj => ?_) (add_left_injective 1).injOn
      (fun j hj => ⟨j - 1, ?_, by simp⟩) fun _ _ => rfl).symm
    · simpa [mem_support] using hj
    · simpa [mem_support] using hj

end Family

open Family

variable [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The 2-morphism of `B` under an identity of shifted 1-morphisms. -/
theorem eqToHom_val {x y : Shifted B} {f g : Shifted.Hom x y} (h : f = g) :
    (eqToHom h : f ⟶ g).1 = eqToHom (congrArg Prod.fst h) := by
  subst h
  rfl

/-- The entries of a product of matrices of 2-morphisms that preserve the degree. -/
theorem mat_comp_val {x y : Shifted B} {M N K : Mat_ (Shifted.Hom x y)} (φ : M ⟶ N) (ψ : N ⟶ K)
    (i : M.ι) (k : K.ι) : ((φ ≫ ψ) i k).1 = ∑ j, (φ i j).1 ≫ (ψ j k).1 := by
  rw [Mat_.comp_apply]
  exact map_sum (deg (M.X i).1 (K.X k).1 ((M.X i).2 - (K.X k).2)).subtype _ _

/-- The formal direct sum of the members `V i` of a family, for the indices `i` at which it is not
zero, with the shifts `-i`. -/
noncomputable abbrev sumOf (V : Family a b) : Mat_ (Shifted.Hom (B := B) ⟨a⟩ ⟨b⟩) :=
  ⟨V.support, fun i => Shifted.Hom.mk (V.obj i) (-i)⟩

/-- The matrix between the formal direct sums that a matrix between the families gives. -/
noncomputable def sumMap {V W : Family a b} (f : V ⟶ W) : sumOf V ⟶ sumOf W :=
  fun (i : V.support) (j : W.support) =>
    ⟨f.1 i j, mem_of_eq (show (j : ℤ) - i = -i - -j by ring) (f.2 i j)⟩

/-- The functor from families to formal direct sums of shifted 1-morphisms: a family `V` goes to
the direct sum of the `V i`, for the indices `i` at which `V` is not zero, with the shifts
`-i`. -/
noncomputable def toSums (a b : B) : Family a b ⥤ Mat_ (Shifted.Hom (B := B) ⟨a⟩ ⟨b⟩) where
  obj := sumOf
  map := sumMap
  map_id V := Mat_.hom_ext _ _ fun (i j : V.support) => by
    classical
    refine Eq.trans (Subtype.ext ?_) (Mat_.id_apply (sumOf V) i j).symm
    change (dite _ _ _) = _
    by_cases h : i = j
    · subst h
      rw [dif_pos rfl, dif_pos rfl, eqToHom_val]
      simp
    · rw [dif_neg fun h' => h (Subtype.ext h'), dif_neg h]
      rfl
  map_comp {V W X} f g := Mat_.hom_ext _ _ fun (i : V.support) (k : X.support) => Subtype.ext <|
    (Finset.sum_coe_sort W.support fun j => f.1 i j ≫ g.1 j k).symm.trans
      (mat_comp_val (sumMap f) (sumMap g) i k).symm

/-- The functor `toSums` is additive. -/
instance : (toSums a b).Additive where
  map_add := rfl

/-- The functor `toSums` is faithful: the entries at zero members carry nothing. -/
instance : (toSums a b).Faithful where
  map_injective {V W f g} h := hom_ext fun i j => by
    by_cases hi : i ∈ V.support
    · by_cases hj : j ∈ W.support
      · exact congrArg Subtype.val (congrFun (congrFun h (⟨i, hi⟩ : V.support))
          (⟨j, hj⟩ : W.support))
      · exact (isZero_of_notMem hj).eq_of_tgt _ _
    · exact (isZero_of_notMem hi).eq_of_src _ _

/-- The functor `toSums` is full. -/
instance : (toSums a b).Full where
  map_surjective {V W} g := by
    classical
    let g' (i : V.support) (j : W.support) : deg (V.obj i) (W.obj j) (-i - -j) := g i j
    let e (i j : ℤ) : deg (V.obj i) (W.obj j) (j - i) :=
      if h : i ∈ V.support ∧ j ∈ W.support then
        ⟨(g' ⟨i, h.1⟩ ⟨j, h.2⟩).1, mem_of_eq (show -i - -j = j - i by ring)
          (g' ⟨i, h.1⟩ ⟨j, h.2⟩).2⟩
      else 0
    refine ⟨⟨fun i j => (e i j).1, fun i j => (e i j).2⟩,
      Mat_.hom_ext _ _ fun (i : V.support) (j : W.support) => ?_⟩
    have h : e i j = ⟨(g' i j).1, mem_of_eq (by ring) (g' i j).2⟩ := dif_pos ⟨i.2, j.2⟩
    apply Subtype.ext
    change (e i j).1 = _
    rw [h]

namespace Family

/-- Two 1-morphisms have a direct sum whose four structure maps have degree zero. -/
def HasDegreeZeroSums (a b : B) : Prop :=
  ∀ f g : a ⟶ b, ∃ c : BinaryBicone f g, Nonempty c.IsBilimit ∧ c.inl ∈ deg f c.pt 0 ∧
    c.inr ∈ deg g c.pt 0 ∧ c.fst ∈ deg c.pt f 0 ∧ c.snd ∈ deg c.pt g 0

/-- The diagonal matrix of a family of 2-morphisms of degree zero, as a morphism of families. -/
noncomputable def diagonal {V W : Family a b} (f : ∀ i, V.obj i ⟶ W.obj i)
    (hf : ∀ i, f i ∈ deg (V.obj i) (W.obj i) 0) : V ⟶ W :=
  diag f hf

/-- Diagonal matrices are multiplied entrywise. -/
theorem diagonal_comp_diagonal {V W X : Family a b} (f : ∀ i, V.obj i ⟶ W.obj i)
    (hf : ∀ i, f i ∈ deg (V.obj i) (W.obj i) 0) (g : ∀ i, W.obj i ⟶ X.obj i)
    (hg : ∀ i, g i ∈ deg (W.obj i) (X.obj i) 0) : diagonal f hf ≫ diagonal g hg =
      diagonal (fun i => f i ≫ g i) fun i =>
        mem_of_eq (zero_add 0) (comp_mem (hf i) (hg i)) := by
  classical
  refine hom_ext fun i k => ?_
  change ∑ j ∈ W.support, (dite _ _ _) ≫ (dite _ _ _) = (dite _ _ _)
  by_cases hi : i ∈ W.support
  · rw [Finset.sum_eq_single i (fun j _ hj => by rw [dif_neg hj.symm, zero_comp])
      fun h => absurd hi h]
    by_cases h : i = k
    · subst h
      simp
    · simp [h]
  · have h0 : f i = 0 := (isZero_of_notMem hi).eq_of_tgt _ _
    rw [Finset.sum_eq_zero fun j hj => by
      rw [dif_neg fun h : i = j => hi (h ▸ hj), zero_comp]]
    simp [h0]

/-- The direct sum of two families, for chosen direct sums of their members. -/
noncomputable def sumObj {V W : Family a b} (c : ∀ i, BinaryBicone (V.obj i) (W.obj i))
    (hc : ∀ i, (c i).IsBilimit) : Family a b where
  obj i := (c i).pt
  finite := (V.finite.union W.finite).subset fun i hi => by
    by_contra h
    obtain ⟨hV, hW⟩ := not_or.1 h
    refine hi ((IsZero.iff_id_eq_zero _).2 ?_)
    have h1 : (c i).fst = 0 := (not_not.1 hV).eq_of_tgt _ _
    have h2 : (c i).snd = 0 := (not_not.1 hW).eq_of_tgt _ _
    rw [← IsBilimit.binary_total (hc i), h1, h2, zero_comp, zero_comp, add_zero]

/-- Diagonal matrices with the same entries are equal. -/
theorem diagonal_congr {V W : Family a b} {f g : ∀ i, V.obj i ⟶ W.obj i} (h : ∀ i, f i = g i)
    (hf : ∀ i, f i ∈ deg (V.obj i) (W.obj i) 0) (hg : ∀ i, g i ∈ deg (V.obj i) (W.obj i) 0) :
    diagonal f hf = diagonal g hg := by
  obtain rfl : f = g := funext h
  rfl

/-- Diagonal matrices are added entrywise. -/
theorem diagonal_add {V W : Family a b} (f g : ∀ i, V.obj i ⟶ W.obj i)
    (hf : ∀ i, f i ∈ deg (V.obj i) (W.obj i) 0) (hg : ∀ i, g i ∈ deg (V.obj i) (W.obj i) 0) :
    diagonal f hf + diagonal g hg =
      diagonal (fun i => f i + g i) fun i => add_mem (hf i) (hg i) := by
  classical
  refine hom_ext fun i k => ?_
  change ((diag f hf).1 i k + (diag g hg).1 i k : V.obj i ⟶ W.obj k) = (dite (i = k) _ _)
  simp only [diag]
  by_cases h : i = k
  · subst h
    simp
  · simp [h]

/-- With direct sums of degree zero, families have direct sums, formed memberwise. -/
theorem hasBinaryBiproducts (h : HasDegreeZeroSums a b) : HasBinaryBiproducts (Family a b) := by
  refine ⟨fun V W => ?_⟩
  choose c hc hl hr hf hs using fun i => h (V.obj i) (W.obj i)
  let P : Family a b := sumObj c fun i => (hc i).some
  have hid {X : Family a b} : 𝟙 X = diagonal (fun i => 𝟙 (X.obj i)) fun i => id_mem _ := rfl
  have h0 {X Y : Family a b} : (0 : X ⟶ Y) = diagonal (fun _ => 0) fun _ => zero_mem _ := by
    classical
    refine hom_ext fun i k => ?_
    change 0 = (dite _ _ _)
    simp
  let t : BinaryBicone V W :=
    { pt := P
      fst := diagonal (fun i => (c i).fst) hf
      snd := diagonal (fun i => (c i).snd) hs
      inl := diagonal (fun i => (c i).inl) hl
      inr := diagonal (fun i => (c i).inr) hr
      inl_fst := (diagonal_comp_diagonal _ _ _ _).trans <|
        (diagonal_congr (fun i => (c i).inl_fst) _ _).trans hid.symm
      inl_snd := (diagonal_comp_diagonal _ _ _ _).trans <|
        (diagonal_congr (fun i => (c i).inl_snd) _ _).trans h0.symm
      inr_fst := (diagonal_comp_diagonal _ _ _ _).trans <|
        (diagonal_congr (fun i => (c i).inr_fst) _ _).trans h0.symm
      inr_snd := (diagonal_comp_diagonal _ _ _ _).trans <|
        (diagonal_congr (fun i => (c i).inr_snd) _ _).trans hid.symm }
  refine hasBinaryBiproduct_of_total t ?_
  have h1 := diagonal_comp_diagonal (V := P) (W := V) (X := P) (fun i => (c i).fst) hf
    (fun i => (c i).inl) hl
  have h2 := diagonal_comp_diagonal (V := P) (W := W) (X := P) (fun i => (c i).snd) hs
    (fun i => (c i).inr) hr
  refine (congrArg₂ (· + ·) h1 h2).trans ((diagonal_add _ _ _ _).trans (Eq.trans ?_ hid.symm))
  exact diagonal_congr (fun i => IsBilimit.binary_total (hc i).some) _ _

end Family

section Translation

/-- The support of the translate of a family. -/
theorem mem_support_translation {V : Family a b} {i : ℤ} :
    i ∈ ((translation a b).obj V).support ↔ i + 1 ∈ V.support := by
  rw [mem_support, mem_support]
  rfl

/-- Two shifted members of a family are equal when their indices are. -/
theorem mk_congr (V : Family a b) {i j : ℤ} (h : i + 1 = j) :
    Shifted.Hom.mk (a := (⟨a⟩ : Shifted B)) (b := ⟨b⟩) (((translation a b).obj V).obj i) (-i) =
      Shifted.Hom.mk (V.obj j) (-j + 1) := by
  subst h
  exact Prod.ext rfl (by simp)

/-- The formal direct sum of the members of a family, with the shifts raised by `1`. -/
noncomputable abbrev nextSum (V : Family a b) : Mat_ (Shifted.Hom (B := B) ⟨a⟩ ⟨b⟩) :=
  ⟨V.support, fun j => Shifted.Hom.mk (V.obj j) (-j + 1)⟩

open Classical in
/-- The permutation matrix from the formal direct sum of the translate of a family to that of the
family with the shifts raised by `1`. -/
noncomputable def toNext (V : Family a b) : sumOf ((translation a b).obj V) ⟶ nextSum V :=
  fun i j => if h : i.1 + 1 = j.1 then eqToHom (mk_congr V h) else 0

open Classical in
/-- The inverse of the permutation matrix `toNext`. -/
noncomputable def ofNext (V : Family a b) : nextSum V ⟶ sumOf ((translation a b).obj V) :=
  fun j i => if h : i.1 + 1 = j.1 then eqToHom (mk_congr V h).symm else 0

/-- The entries of `toNext` at the places `(i, i + 1)`. -/
theorem toNext_apply (V : Family a b) {i : ((translation a b).obj V).support} {j : V.support}
    (h : i.1 + 1 = j.1) : toNext V i j = eqToHom (mk_congr V h) :=
  dif_pos h

/-- The other entries of `toNext` are zero. -/
theorem toNext_apply_of_ne (V : Family a b) {i : ((translation a b).obj V).support}
    {j : V.support} (h : i.1 + 1 ≠ j.1) : toNext V i j = 0 :=
  dif_neg h

/-- The entries of `ofNext` at the places `(i + 1, i)`. -/
theorem ofNext_apply (V : Family a b) {i : ((translation a b).obj V).support} {j : V.support}
    (h : i.1 + 1 = j.1) : ofNext V j i = eqToHom (mk_congr V h).symm :=
  dif_pos h

/-- The other entries of `ofNext` are zero. -/
theorem ofNext_apply_of_ne (V : Family a b) {i : ((translation a b).obj V).support}
    {j : V.support} (h : i.1 + 1 ≠ j.1) : ofNext V j i = 0 :=
  dif_neg h

/-- The index `i + 1` of a family, for an index `i` of its translate. -/
noncomputable def next {V : Family a b} (i : ((translation a b).obj V).support) : V.support :=
  ⟨i.1 + 1, mem_support_translation.1 i.2⟩

/-- The index `i - 1` of the translate of a family, for an index `i` of the family. -/
noncomputable def prev {V : Family a b} (i : V.support) : ((translation a b).obj V).support :=
  ⟨i.1 - 1, mem_support_translation.2 (by simp)⟩

/-- `ofNext` is inverse to `toNext` on one side. -/
theorem toNext_comp_ofNext (V : Family a b) : toNext V ≫ ofNext V = 𝟙 _ := by
  refine Mat_.hom_ext _ _ fun i k => (Mat_.comp_apply _ _ i k).trans ?_
  refine (Fintype.sum_eq_single (next i) fun j hj => ?_).trans ?_
  · rw [toNext_apply_of_ne V fun h => hj (Subtype.ext h.symm), zero_comp]
  · have hi : i.1 + 1 = (next i).1 := rfl
    rw [toNext_apply V hi]
    by_cases h : i = k
    · subst h
      rw [ofNext_apply V hi, Mat_.id_apply_self, eqToHom_trans, eqToHom_refl]
    · rw [ofNext_apply_of_ne V fun h' => h (Subtype.ext (add_left_injective 1 h').symm), comp_zero,
        Mat_.id_apply_of_ne _ _ _ h]

/-- `ofNext` is inverse to `toNext` on the other side. -/
theorem ofNext_comp_toNext (V : Family a b) : ofNext V ≫ toNext V = 𝟙 _ := by
  refine Mat_.hom_ext _ _ fun i k => (Mat_.comp_apply _ _ i k).trans ?_
  have hi : (prev i).1 + 1 = i.1 := sub_add_cancel _ _
  refine (Fintype.sum_eq_single (prev i) fun j hj => ?_).trans ?_
  · rw [ofNext_apply_of_ne V fun h => hj (Subtype.ext (eq_sub_of_add_eq h)), zero_comp]
  · rw [ofNext_apply V hi]
    by_cases h : i = k
    · subst h
      rw [toNext_apply V hi, Mat_.id_apply_self, eqToHom_trans, eqToHom_refl]
    · rw [toNext_apply_of_ne V fun h' => h (Subtype.ext (hi.symm.trans h')), comp_zero,
        Mat_.id_apply_of_ne _ _ _ h]

/-- A matrix between families, as a matrix between the formal direct sums with the shifts raised by
`1`. -/
noncomputable def nextMap {V W : Family a b} (f : V ⟶ W) : nextSum V ⟶ nextSum W :=
  fun i j => ⟨f.1 i j, mem_of_eq (show (j : ℤ) - i = -i + 1 - (-j + 1) by ring) (f.2 i j)⟩

/-- The permutation matrices `toNext` are natural. -/
theorem sumMap_comp_toNext {V W : Family a b} (f : V ⟶ W) :
    sumMap ((translation a b).map f) ≫ toNext W = toNext V ≫ nextMap f := by
  refine Mat_.hom_ext _ _ fun i k => (Mat_.comp_apply _ _ i k).trans
    (Eq.trans ?_ (Mat_.comp_apply _ _ i k).symm)
  have hi : i.1 + 1 = (next i).1 := rfl
  have hk : (prev k).1 + 1 = k.1 := sub_add_cancel _ _
  refine (Fintype.sum_eq_single (prev k) fun j hj => ?_).trans
    (Eq.trans ?_ (Fintype.sum_eq_single (next i) fun j hj => ?_).symm)
  · rw [toNext_apply_of_ne W fun h => hj (Subtype.ext (eq_sub_of_add_eq h)), comp_zero]
  · rw [toNext_apply W hk, toNext_apply V hi]
    apply Subtype.ext
    have key {i j k : ℤ} (h : j = k) : f.1 i j ≫ eqToHom (congrArg W.obj h) = f.1 i k := by
      subst h
      simp
    refine (congrArg (f.1 (i.1 + 1) ((prev k).1 + 1) ≫ ·) (eqToHom_val _)).trans ((key hk).trans ?_)
    exact ((congrArg (· ≫ f.1 (i.1 + 1) k) (eqToHom_val _)).trans (Category.id_comp _)).symm
  · rw [toNext_apply_of_ne V fun h => hj (Subtype.ext h.symm), zero_comp]

/-- The functor `toSums` takes the translation of families to the translation by `1` of formal
direct sums, which takes `f{t}` to `f{t + 1}`. -/
theorem nonempty_translation_iso : Nonempty (translation a b ⋙ toSums a b ≅
    toSums a b ⋙ (Shifted.translation (B := B) ⟨a⟩ ⟨b⟩ 1).mapMat_) :=
  ⟨NatIso.ofComponents
    (fun V => ⟨toNext V, ofNext V, toNext_comp_ofNext V, ofNext_comp_toNext V⟩)
    fun f => sumMap_comp_toNext f⟩

end Translation

section Equivalence

variable [HasZeroObject (a ⟶ b)]

open ZeroObject

open Classical in
omit [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] in
/-- The members of a concentrated family at the other indices are zero. -/
theorem isZero_ite (f : a ⟶ b) {i n : ℤ} (h : i ≠ n) : IsZero (if i = n then f else 0) := by
  rw [if_neg h]
  exact isZero_zero _

open Classical in
/-- The family with the member `f` at the index `n` and zero objects elsewhere. -/
noncomputable def concentrated (f : a ⟶ b) (n : ℤ) : Family a b where
  obj i := if i = n then f else 0
  finite := (Set.finite_singleton n).subset fun _ hi => not_imp_comm.1 (isZero_ite f) hi

omit [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] in
/-- The member of a concentrated family at its index. -/
theorem concentrated_obj_self (f : a ⟶ b) (n : ℤ) : (concentrated f n).obj n = f :=
  if_pos rfl

omit [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] in
/-- The support of a concentrated family has at most one element. -/
theorem eq_of_mem_support_concentrated {f : a ⟶ b} {i n : ℤ} (h : i ∈ (concentrated f n).support) :
    i = n :=
  not_imp_comm.1 (isZero_ite f) (mem_support.1 h)

/-- The formal direct sum of a concentrated family is its member with a shift. -/
theorem nonempty_sumOf_concentrated_iso (f : a ⟶ b) (n : ℤ) :
    Nonempty (sumOf (concentrated f n) ≅
      (Mat_.embedding (Shifted.Hom (B := B) ⟨a⟩ ⟨b⟩)).obj (Shifted.Hom.mk f (-n))) := by
  have key (i : (concentrated f n).support) :
      Shifted.Hom.mk (a := (⟨a⟩ : Shifted B)) (b := ⟨b⟩) ((concentrated f n).obj i) (-i) =
        Shifted.Hom.mk f (-n) := by
    obtain ⟨i, hi⟩ := i
    obtain rfl := eq_of_mem_support_concentrated hi
    exact Prod.ext (concentrated_obj_self f i) rfl
  let u : sumOf (concentrated f n) ⟶
      (Mat_.embedding (Shifted.Hom (B := B) ⟨a⟩ ⟨b⟩)).obj (Shifted.Hom.mk f (-n)) :=
    fun i _ => eqToHom (key i)
  let w : (Mat_.embedding (Shifted.Hom (B := B) ⟨a⟩ ⟨b⟩)).obj (Shifted.Hom.mk f (-n)) ⟶
      sumOf (concentrated f n) := fun _ i => eqToHom (key i).symm
  refine ⟨⟨u, w, Mat_.hom_ext _ _ fun i j => ?_, Mat_.hom_ext _ _ fun i j => ?_⟩⟩
  · have hij : i = j := Subtype.ext ((eq_of_mem_support_concentrated i.2).trans
      (eq_of_mem_support_concentrated j.2).symm)
    subst hij
    rw [Mat_.comp_apply, Mat_.id_apply_self]
    exact (Fintype.sum_eq_single PUnit.unit fun x hx => absurd rfl hx).trans (eqToHom_trans _ _)
  · rw [Mat_.comp_apply]
    by_cases hf : IsZero f
    · exact Subtype.ext (hf.eq_of_src _ _)
    · have hn : n ∈ (concentrated f n).support := by
        rw [mem_support, concentrated_obj_self]
        exact hf
      have huniq (i : (concentrated f n).support) : i = ⟨n, hn⟩ :=
        Subtype.ext (eq_of_mem_support_concentrated i.2)
      refine (Fintype.sum_eq_single (⟨n, hn⟩ : (concentrated f n).support) fun i hi =>
        absurd (huniq i) hi).trans ?_
      exact (eqToHom_trans _ _).trans (Mat_.id_apply_self _ _).symm

/-- Families have a zero object: the family of zero objects. -/
instance : HasZeroObject (Family a b) where
  zero :=
    ⟨{ obj := fun _ => 0, finite := (Set.finite_empty).subset fun _ hi => hi (isZero_zero _) },
      (IsZero.iff_id_eq_zero _).2 (hom_ext fun _ _ => (isZero_zero _).eq_of_src _ _)⟩

/-- **Rouquier's families are the formal direct sums of shifted 1-morphisms.**  If the category of
1-morphisms from `a` to `b` has a zero object and direct sums of degree zero, then the functor
`toSums` is an equivalence of categories. -/
theorem isEquivalence_toSums (h : HasDegreeZeroSums a b) : (toSums a b).IsEquivalence where
  essSurj :=
    { mem_essImage := fun F => by
        have := hasBinaryBiproducts h
        have : HasFiniteProducts (Family a b) := hasFiniteProducts_of_has_binary_and_terminal
        have := HasFiniteBiproducts.of_hasFiniteProducts (C := Family a b)
        let V (i : F.ι) : Family a b := concentrated (F.X i).1 (-(F.X i).2)
        have e (i : F.ι) : (toSums a b).obj (V i) ≅ (Mat_.embedding _).obj (F.X i) :=
          (nonempty_sumOf_concentrated_iso (F.X i).1 (-(F.X i).2)).some ≪≫
            (Mat_.embedding _).mapIso (eqToIso (Prod.ext rfl (neg_neg _)))
        exact ⟨⨁ V, ⟨(toSums a b).mapBiproduct V ≪≫ biproduct.mapIso e ≪≫
          (Mat_.isoBiproductEmbedding F).symm⟩⟩ }

end Equivalence

end Checks.GradedFamilies
