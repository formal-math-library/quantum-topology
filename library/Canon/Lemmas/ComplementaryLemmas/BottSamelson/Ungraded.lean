import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Soundness
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The Soergel calculus without its grading

The category whose morphisms between colour sequences are the combinations of Soergel graphs of all
degrees, modulo the relations. It has no grading shifts, and polynomials of every degree act on its
objects, so it is not the diagrammatic Bott–Samelson category. It serves in counter-proofs.

## Main definitions

* `ComplementaryLemmas.UngradedBottSamelson`: the category.
-/

noncomputable section

open Module CategoryTheory
open CoxeterMatrix CoxeterMatrix.Realization

namespace ComplementaryLemmas

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]

/-- The colour sequences, as objects of the ungraded category. -/
structure UngradedBottSamelson {B : Type*} [Finite B] {M : CoxeterMatrix B} {k h : Type*}
    [CommRing k] [IsDomain k] [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
    (P : M.Realization k h) {W : Type*} [Group W] (cs : CoxeterSystem M W) (hb : P.IsBalanced)
    (hd : P.IsDemazureSurjective) where
  /-- The colour sequence. -/
  word : List B

namespace UngradedBottSamelson

variable (P : M.Realization k h) {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The combinations of graphs of all degrees. -/
def graphs (x y : List B) : Submodule k P.LayerAlgebra :=
  ⨆ n, P.graphCombinations x y n

/-- The combinations of relations of all degrees. -/
def relations (x y : List B) : Submodule k P.LayerAlgebra :=
  ⨆ n, P.relationCombinations cs x y n

variable {P cs} {x y z : List B} {c d : P.LayerAlgebra}

omit [IsDomain k] in
lemma mem_graphs {n : ℤ} (hc : c ∈ P.graphCombinations x y n) : c ∈ graphs P x y :=
  Submodule.mem_iSup_of_mem n hc

omit [IsDomain k] in
lemma mul_mem_graphs (hc : c ∈ graphs P x y) (hd : d ∈ graphs P y z) : c * d ∈ graphs P x z := by
  refine Submodule.iSup_induction _ (motive := fun c => c * d ∈ graphs P x z) hc
    (fun m c hc => ?_) (by simp) fun a b ha hb => by rw [add_mul]; exact add_mem ha hb
  refine Submodule.iSup_induction _ (motive := fun d => c * d ∈ graphs P x z) hd
    (fun n d hd => ?_) (by simp) fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
  exact mem_graphs (mul_mem_graphCombinations hc hd rfl)

lemma mul_mem_relations_left (hc : c ∈ graphs P x y) (hd : d ∈ relations P cs y z) :
    c * d ∈ relations P cs x z := by
  refine Submodule.iSup_induction _ (motive := fun c => c * d ∈ relations P cs x z) hc
    (fun m c hc => ?_) (by simp) fun a b ha hb => by rw [add_mul]; exact add_mem ha hb
  refine Submodule.iSup_induction _ (motive := fun d => c * d ∈ relations P cs x z) hd
    (fun n d hd => ?_) (by simp) fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
  exact Submodule.mem_iSup_of_mem _ (mul_mem_relationCombinations_left hc hd rfl)

lemma mul_mem_relations_right (hc : c ∈ relations P cs x y) (hd : d ∈ graphs P y z) :
    c * d ∈ relations P cs x z := by
  refine Submodule.iSup_induction _ (motive := fun c => c * d ∈ relations P cs x z) hc
    (fun m c hc => ?_) (by simp) fun a b ha hb => by rw [add_mul]; exact add_mem ha hb
  refine Submodule.iSup_induction _ (motive := fun d => c * d ∈ relations P cs x z) hd
    (fun n d hd => ?_) (by simp) fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
  exact Submodule.mem_iSup_of_mem _ (mul_mem_relationCombinations_right hc hd rfl)

variable (P cs) in
/-- The combinations of graphs of all degrees modulo the relations. -/
def Space (x y : List B) : Type _ :=
  graphs P x y ⧸ (relations P cs x y).comap (graphs P x y).subtype

instance (x y : List B) : AddCommGroup (Space P cs x y) :=
  inferInstanceAs (AddCommGroup (graphs P x y ⧸ _))

instance (x y : List B) : Module k (Space P cs x y) :=
  inferInstanceAs (Module k (graphs P x y ⧸ _))

variable (cs) in
/-- The class of a combination of graphs. -/
def cls (c : P.LayerAlgebra) (hc : c ∈ graphs P x y) : Space P cs x y :=
  Submodule.Quotient.mk ⟨c, hc⟩

lemma cls_eq_cls_iff {hc : c ∈ graphs P x y} {hd : d ∈ graphs P x y} :
    cls cs c hc = cls cs d hd ↔ c - d ∈ relations P cs x y := by
  rw [cls, cls]
  exact (Submodule.Quotient.eq _).trans Iff.rfl

lemma exists_cls (f : Space P cs x y) : ∃ c hc, cls cs c hc = f := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact ⟨c, hc, rfl⟩

lemma cls_congr {hc : c ∈ graphs P x y} {hd : d ∈ graphs P x y} (h : c = d) :
    cls cs c hc = cls cs d hd := by
  subst h; rfl

/-- Stacking two combinations of graphs and taking the class. -/
def compAux : graphs P y z →ₗ[k] graphs P x y →ₗ[k] Space P cs x z :=
  LinearMap.mk₂ k (fun d c => cls cs (c.1 * d.1) (mul_mem_graphs c.2 d.2))
    (fun a b c => congrArg Submodule.Quotient.mk (Subtype.ext (mul_add c.1 a.1 b.1)))
    (fun t a c => congrArg Submodule.Quotient.mk (Subtype.ext (mul_smul_comm t c.1 a.1)))
    (fun d a b => congrArg Submodule.Quotient.mk (Subtype.ext (add_mul a.1 b.1 d.1)))
    (fun t d a => congrArg Submodule.Quotient.mk (Subtype.ext (smul_mul_assoc t a.1 d.1)))

/-- Stacking, the second argument on top. -/
def comp : Space P cs x y →ₗ[k] Space P cs y z →ₗ[k] Space P cs x z :=
  Submodule.liftQ _
    (Submodule.liftQ _ compAux fun _ hd => LinearMap.ext fun c =>
      (Submodule.Quotient.mk_eq_zero _).2 (mul_mem_relations_left c.2 hd)).flip
    fun _ hc => Submodule.linearMap_qext _ <| LinearMap.ext fun d =>
      (Submodule.Quotient.mk_eq_zero _).2 (mul_mem_relations_right hc d.2)

lemma add_comp (f f' : Space P cs x y) (g : Space P cs y z) :
    comp (f + f') g = comp f g + comp f' g :=
  LinearMap.map_add₂ comp f f' g

lemma comp_add (f : Space P cs x y) (g g' : Space P cs y z) :
    comp f (g + g') = comp f g + comp f g' :=
  map_add (comp f) g g'

/-- The relations have zero localization matrix in every degree. -/
lemma matrixEntry_eq_zero (hd : P.IsDemazureSurjective) (hc : c ∈ relations P cs x y)
    {e f : List Bool} (he : e.length = x.length) (hf : f.length = y.length) :
    matrixEntry cs e f c = 0 :=
  Submodule.iSup_induction _ (motive := fun c => matrixEntry cs e f c = 0) hc
    (fun _ _ hc => matrixEntry_eq_zero_of_mem_relationCombinations hd hc he hf) (map_zero _)
    fun _ _ ha hb => by rw [map_add, ha, hb, add_zero]

variable [Finite B] {hb : P.IsBalanced} {hd : P.IsDemazureSurjective}

instance : Category (UngradedBottSamelson P cs hb hd) where
  Hom X Y := Space P cs X.word Y.word
  id X := cls cs 1 (mem_graphs (one_mem_graphCombinations X.word))
  comp f g := comp f g
  id_comp f := by
    obtain ⟨c, hc, rfl⟩ := exists_cls f
    exact cls_congr (one_mul c)
  comp_id f := by
    obtain ⟨c, hc, rfl⟩ := exists_cls f
    exact cls_congr (mul_one c)
  assoc f g j := by
    obtain ⟨c, hc, rfl⟩ := exists_cls f
    obtain ⟨d, hd, rfl⟩ := exists_cls g
    obtain ⟨e, he, rfl⟩ := exists_cls j
    exact cls_congr (mul_assoc c d e)

instance (X Y : UngradedBottSamelson P cs hb hd) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Space P cs X.word Y.word))

instance : Preadditive (UngradedBottSamelson P cs hb hd) where
  homGroup _ _ := inferInstance
  add_comp _ _ _ f f' g := add_comp f f' g
  comp_add _ _ _ f g g' := comp_add f g g'

variable (cs hb hd) in
/-- A polynomial of any degree, as an endomorphism of the empty colour sequence. -/
def boxEnd {i : ℤ} (a : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    (⟨[]⟩ : UngradedBottSamelson P cs hb hd) ⟶ ⟨[]⟩ :=
  cls cs (Realization.word [(⟨[], .box i a, []⟩ : P.Layer)]) (mem_graphs (word_mem (IsGraph.single _)))

/-- Polynomials of all degrees act faithfully on the empty colour sequence. -/
lemma coe_eq_of_boxEnd_eq {i j : ℤ} {a : SymmetricAlgebra.doubledIntGrading k (Dual k h) i}
    {b : SymmetricAlgebra.doubledIntGrading k (Dual k h) j}
    (hab : boxEnd cs hb hd a = boxEnd cs hb hd b) :
    (a : SymmetricAlgebra k (Dual k h)) = b := by
  have h₁ := matrixEntry_eq_zero hd (cls_eq_cls_iff.mp hab) (e := []) (f := []) rfl rfl
  rw [map_sub, sub_eq_zero, matrixEntry_word, matrixEntry_word] at h₁
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, wordEntry, Layer.top, Generator.top,
    List.append_nil, List.length_nil, bitLists, Finset.sum_singleton, Layer.entry_box,
    List.take_nil, List.drop_nil, subexpression, fractionAction_one, RingHom.id_apply] at h₁
  simpa [Generator.entry] using h₁

/-- The identity of the empty colour sequence is the box that holds `1`. -/
lemma boxEnd_one : boxEnd cs hb hd ⟨1, SetLike.one_mem_graded _⟩ =
    𝟙 (⟨[]⟩ : UngradedBottSamelson P cs hb hd) :=
  cls_eq_cls_iff.mpr (Submodule.mem_iSup_of_mem 0 (relation_mem_relationCombinations .boxOne))

/-- The box that holds `0` is zero. -/
lemma boxEnd_zero (i : ℤ) :
    boxEnd cs hb hd (0 : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) = 0 := by
  have h₁ := relation_mem_relationCombinations (cs := cs) (.boxSMul (P := P) i 0 0)
  rw [zero_smul, zero_smul, sub_zero] at h₁
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_iSup_of_mem i h₁)

/-- A linear form on `𝔥` that is not zero is an endomorphism other than `0` and the identity. -/
lemma exists_end [IsEmpty B] (X : UngradedBottSamelson P cs hb hd)
    (v : h) (a : Dual k h) (ha : a v = 1) : ∃ f : X ⟶ X, f ≠ 0 ∧ f ≠ 𝟙 X := by
  obtain ⟨w⟩ := X
  obtain rfl := Subsingleton.elim w []
  have h₁ : SymmetricAlgebra.ι k _ a ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) 2 :=
    Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by norm_num)
      (by rw [pow_one]; exact LinearMap.mem_range_self _ _))
  refine ⟨boxEnd cs hb hd ⟨_, h₁⟩, fun h₂ => ?_, fun h₂ => ?_⟩
  · have h₃ := coe_eq_of_boxEnd_eq (h₂.trans (boxEnd_zero 2).symm)
    have h₄ := congrArg (SymmetricAlgebra.lift (Dual.eval k h v)) h₃
    simp [ha] at h₄
  · have h₃ := coe_eq_of_boxEnd_eq (h₂.trans boxEnd_one.symm)
    have h₄ := congrArg SymmetricAlgebra.algebraMapInv h₃
    simp [SymmetricAlgebra.algebraMapInv_ι] at h₄

end UngradedBottSamelson

end ComplementaryLemmas
