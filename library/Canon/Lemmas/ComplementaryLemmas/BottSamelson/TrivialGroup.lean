import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Soundness

/-!
# The unit of the diagrammatic Bott–Samelson category

For the trivial Coxeter group the graphs of the Soergel calculus are products of boxes, so the
endomorphisms of the unit are the polynomials of degree zero, that is, the scalars.

## Main results

* `exists_smul_id_eq`: for the trivial group, every endomorphism of the unit is a scalar.
* `smul_id_injective`: for every group, different scalars are different endomorphisms of the unit.
* `id_ne_zero`: for every group, no object is zero.
* `comp_comm_of_word_eq_nil`: for every group, the endomorphisms of a shift of the unit commute.
-/

noncomputable section

open Module CategoryTheory MonoidalCategory
open CoxeterMatrix CoxeterMatrix.Realization CoxeterMatrix.Realization.DiagrammaticBottSamelsonCategory

namespace ComplementaryLemmas.BottSamelson

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- The realization of the trivial group on a free module: there are no roots. -/
def torusRealization [IsEmpty B] (M : CoxeterMatrix B) (k h : Type*) [CommRing k]
    [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] : M.Realization k h where
  coroot := isEmptyElim
  root := isEmptyElim
  root_coroot := isEmptyElim
  isLiftable := isEmptyElim
  twoColorQuantum_eq_zero := isEmptyElim

omit [IsDomain k] in
lemma torusRealization_isBalanced [IsEmpty B] : (torusRealization M k h).IsBalanced :=
  isEmptyElim

omit [IsDomain k] in
lemma torusRealization_isDemazureSurjective [IsEmpty B] :
    (torusRealization M k h).IsDemazureSurjective :=
  isEmptyElim

/-- For the trivial group, every graph is a box modulo the relations. -/
theorem exists_word_sub_box_mem [IsEmpty B] {ls : List P.Layer} {x y : List B} {n : ℤ}
    (hls : IsGraph ls x y n) : ∃ a : SymmetricAlgebra.doubledIntGrading k (Dual k h) n,
      word ls - word [(⟨[], .box n a, []⟩ : P.Layer)] ∈ P.relationCombinations cs x y n := by
  induction hls using IsGraph.induction with
  | nil x =>
    obtain rfl := Subsingleton.elim x []
    refine ⟨⟨1, SetLike.one_mem_graded _⟩, ?_⟩
    rw [word_nil, ← neg_sub]
    exact neg_mem (relation_mem_relationCombinations .boxOne)
  | @cons a ls y n _ ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨l, g, r⟩ := a
    obtain rfl := Subsingleton.elim l []
    obtain rfl := Subsingleton.elim r []
    obtain rfl := Subsingleton.elim y []
    cases g with
    | box i f =>
      refine ⟨⟨(f : SymmetricAlgebra k (Dual k h)) * b, SetLike.mul_mem_graded f.2 b.2⟩, ?_⟩
      have h₁ := mul_mem_relationCombinations_left (cs := cs)
        (word_mem (IsGraph.single (⟨[], .box i f, []⟩ : P.Layer))) hb rfl
      have h₂ := relation_mem_relationCombinations (cs := cs)
        (IsDefiningRelation.boxMul (P := P) i n f b)
      have h₃ := sub_mem h₁ h₂
      rw [mul_sub, ← word_append, ← word_append] at h₃
      convert h₃ using 1
      simp only [List.cons_append, List.nil_append]
      abel
    | _ s => exact (IsEmpty.false s).elim

omit [IsDomain k] [Module.Free k h] [Module.Finite k h] in
/-- The polynomials of degree zero are the scalars. -/
theorem exists_smul_one_eq (a : SymmetricAlgebra.doubledIntGrading k (Dual k h) 0) :
    ∃ t : k, a = t • ⟨1, SetLike.one_mem_graded _⟩ := by
  have h₁ : SymmetricAlgebra.doubledIntGrading k (Dual k h) 0 ≤ 1 := iSup₂_le fun n hn => by
    obtain rfl : n = 0 := by omega
    rw [pow_zero]
  obtain ⟨t, ht⟩ := Submodule.mem_one.mp (h₁ a.2)
  exact ⟨t, Subtype.ext (ht.symm.trans (Algebra.algebraMap_eq_smul_one t))⟩

/-- For the trivial group, every combination of graphs of degree zero is a scalar modulo the
relations. -/
theorem exists_sub_smul_one_mem [IsEmpty B] {c : P.LayerAlgebra}
    (hc : c ∈ P.graphCombinations [] [] 0) :
    ∃ t : k, c - t • 1 ∈ P.relationCombinations cs [] [] 0 := by
  induction hc using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨t, ha⟩ := ha
    obtain ⟨u, hb⟩ := hb
    refine ⟨t + u, ?_⟩
    rw [add_smul, add_sub_add_comm]
    exact add_mem ha hb
  | smul u a _ ha =>
    obtain ⟨t, ha⟩ := ha
    refine ⟨u * t, ?_⟩
    rw [mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ u ha
  | mem a ha =>
    obtain ⟨ls, hls, rfl⟩ := ha
    obtain ⟨a, ha⟩ := exists_word_sub_box_mem (cs := cs) hls
    obtain ⟨t, rfl⟩ := exists_smul_one_eq a
    have h₁ := relation_mem_relationCombinations (cs := cs)
      (.boxSMul (P := P) 0 t ⟨1, SetLike.one_mem_graded _⟩)
    have h₂ := Submodule.smul_mem _ t
      (relation_mem_relationCombinations (cs := cs) (.boxOne (P := P)))
    refine ⟨t, ?_⟩
    convert add_mem ha (add_mem h₁ h₂) using 1
    rw [smul_sub]
    abel

variable [Finite B] {hb : P.IsBalanced} {hd : P.IsDemazureSurjective}

/-- A scalar multiple of the empty graph is a combination of graphs from an object to itself. -/
theorem smul_one_mem (X : DiagrammaticBottSamelsonCategory P cs hb hd) (t : k) :
    t • (1 : P.LayerAlgebra) ∈ P.graphCombinations X.word X.word (X.shift - X.shift) := by
  rw [sub_self]
  exact Submodule.smul_mem _ t (one_mem_graphCombinations X.word)

/-- A scalar on an object is the class of that multiple of the empty graph. -/
theorem smul_id_eq (X : DiagrammaticBottSamelsonCategory P cs hb hd) (t : k) :
    t • 𝟙 X = homMk X X (t • 1) (smul_one_mem X t) :=
  rfl

/-- For the trivial group, every endomorphism of the unit is a scalar. -/
theorem exists_smul_id_eq [IsEmpty B]
    (f : 𝟙_ (DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ 𝟙_ _) : ∃ t : k, t • 𝟙 _ = f := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  obtain ⟨t, ht⟩ := exists_sub_smul_one_mem (cs := cs) (c := c) (by simpa [tensorUnit_eq] using hc)
  refine ⟨t, ?_⟩
  rw [smul_id_eq, eq_comm, homMk_eq_homMk_iff]
  simpa [tensorUnit_eq] using ht

/-- No object is zero, and neither is a non-zero scalar on it: the diagonal entries of its
localization matrix are that scalar. -/
theorem smul_id_ne_zero (X : DiagrammaticBottSamelsonCategory P cs hb hd) {t : k} (ht : t ≠ 0) :
    t • 𝟙 X ≠ 0 := by
  intro h₁
  have he : (X.word.map fun _ => false).length = X.word.length := List.length_map _
  have h₂ : t • 1 ∈ P.relationCombinations cs X.word X.word (X.shift - X.shift) := by
    rw [smul_id_eq] at h₁
    simpa using homMk_eq_homMk_iff.mp (h₁.trans
      (rfl : (0 : X ⟶ X) = homMk X X 0 (Submodule.zero_mem _)))
  have h₃ := matrixEntry_eq_zero_of_mem_relationCombinations hd h₂ he he
  rw [map_smul, ← word_nil, matrixEntry_word, wordEntry, if_pos rfl,
    ← algebraMap_smul (SymmetricAlgebra k (Dual k h)), Algebra.smul_def, mul_one] at h₃
  exact ht ((SymmetricAlgebra.algebraMap_eq_zero_iff _ _).mp
    ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h₃))

/-- No object is zero. -/
theorem id_ne_zero (X : DiagrammaticBottSamelsonCategory P cs hb hd) : 𝟙 X ≠ 0 := by
  simpa using smul_id_ne_zero X (one_ne_zero (α := k))

/-- Different scalars are different endomorphisms of an object. -/
theorem smul_id_injective (X : DiagrammaticBottSamelsonCategory P cs hb hd) :
    Function.Injective fun t : k => t • 𝟙 X := by
  intro t u h₁
  by_contra h₂
  exact smul_id_ne_zero X (sub_ne_zero.mpr h₂) (by rw [sub_smul, sub_eq_zero]; exact h₁)

/-- The endomorphisms of a shift of the unit commute. -/
theorem comp_comm_of_word_eq_nil {X : DiagrammaticBottSamelsonCategory P cs hb hd}
    (hX : X.word = []) (f g : X ⟶ X) : f ≫ g = g ≫ f := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  obtain ⟨d, hd', rfl⟩ := exists_homMk g
  rw [homMk_comp, homMk_comp, homMk_eq_homMk_iff]
  rw [hX] at hc hd' ⊢
  have h₁ := interchange_mem_relationCombinations (cs := cs) hc hd'
    (p := X.shift - X.shift) (by ring)
  simpa using h₁

end ComplementaryLemmas.BottSamelson
