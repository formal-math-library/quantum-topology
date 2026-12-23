import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphCategory

/-!
# Classes of combinations of graphs

The morphisms of the category of graphs of the Soergel calculus are classes of combinations of
graphs. Here is how the classes of combinations of one degree compose, and when two agree.

## Main definitions

* `ComplementaryLemmas.GraphModel.IsClass`: a morphism is the class of a combination of graphs of degree
  `n`.
-/

universe u v w

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.GraphModel

open GraphCategory hiding word

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} {h : Type w} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- The morphism `f` is the class of the combination `c` of graphs of degree `n`. -/
structure IsClass {X Y : GraphCategory P cs} (f : X ⟶ Y) (n : ℤ) (c : P.LayerAlgebra) : Prop where
  mem : c ∈ P.graphCombinations X.word Y.word n
  eq : f = graph X Y c (mem_combinations mem)

omit [IsDomain k] in
/-- Equal colour sequences are equal objects. -/
theorem ext_word {X Y : GraphCategory P cs} (e : X.word = Y.word) : X = Y := by
  cases X; cases Y; exact congrArg _ e

/-- An identification of two objects is the class of the empty graph. -/
theorem isClass_eqToHom {X Y : GraphCategory P cs} (e : X = Y) : IsClass (eqToHom e) 0 1 := by
  subst e
  exact ⟨one_mem_graphCombinations X.word, eqToHom_eq rfl⟩

namespace IsClass

variable {X Y Z : GraphCategory P cs} {f : X ⟶ Y} {g : Y ⟶ Z} {m n : ℤ} {c d : P.LayerAlgebra}

/-- A combination of graphs of one degree has a class. -/
theorem of_mem (hc : c ∈ P.graphCombinations X.word Y.word n) :
    IsClass (graph X Y c (mem_combinations hc)) n c :=
  ⟨hc, rfl⟩

/-- Degrees and combinations may be replaced by equal ones. -/
theorem of_eq (hf : IsClass f m c) (hn : m = n) (hc : c = d) : IsClass f n d := by
  subst hn; subst hc; exact hf

/-- Stacking graphs composes their classes. -/
theorem comp (hf : IsClass f m c) (hg : IsClass g n d) : IsClass (f ≫ g) (m + n) (c * d) := by
  obtain ⟨hc, rfl⟩ := hf
  obtain ⟨hd, rfl⟩ := hg
  exact ⟨mul_mem_graphCombinations hc hd rfl, graph_comp c d _ _⟩

/-- Strands may be placed on the left of a graph. -/
theorem whiskerLeft (hf : IsClass f n c) (T : GraphCategory P cs) :
    IsClass (T ◁ f) n (whisker T.word [] c) := by
  obtain ⟨hc, rfl⟩ := hf
  exact ⟨by simpa [tensor_word] using whisker_mem_graphCombinations T.word [] hc,
    whiskerLeft_graph T c _⟩

/-- Strands may be placed on the right of a graph. -/
theorem whiskerRight (hf : IsClass f n c) (T : GraphCategory P cs) :
    IsClass (f ▷ T) n (whisker [] T.word c) := by
  obtain ⟨hc, rfl⟩ := hf
  exact ⟨whisker_mem_graphCombinations [] T.word hc, graph_whiskerRight T c _⟩

/-- The class of a sum is the sum of the classes. -/
theorem add {f g : X ⟶ Y} (hf : IsClass f n c) (hg : IsClass g n d) :
    IsClass (f + g) n (c + d) := by
  obtain ⟨hc, rfl⟩ := hf
  obtain ⟨hd, rfl⟩ := hg
  exact ⟨add_mem hc hd, graph_add c d _ _⟩

/-- The class of a multiple is the multiple of the class. -/
theorem smul (t : k) (hf : IsClass f n c) : IsClass (t • f) n (t • c) := by
  obtain ⟨hc, rfl⟩ := hf
  exact ⟨Submodule.smul_mem _ t hc, smul_graph t c _⟩

/-- The class of a difference is the difference of the classes. -/
theorem sub {f g : X ⟶ Y} (hf : IsClass f n c) (hg : IsClass g n d) :
    IsClass (f - g) n (c - d) := by
  have h := hf.add (hg.smul (-1 : k))
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-- The zero morphism is the class of the zero combination, in any degree. -/
theorem zero (X Y : GraphCategory P cs) (n : ℤ) : IsClass (0 : X ⟶ Y) n 0 :=
  ⟨zero_mem _, (graph_zero X Y).symm⟩

/-- The class of a finite sum is the sum of the classes. -/
theorem sum {ι : Type*} (S : Finset ι) {f : ι → (X ⟶ Y)} {c : ι → P.LayerAlgebra}
    (hf : ∀ i, IsClass (f i) n (c i)) : IsClass (∑ i ∈ S, f i) n (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact zero X Y n
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf i).add ih

/-- An identity is the class of the empty graph. -/
theorem id (X : GraphCategory P cs) : IsClass (𝟙 X) 0 1 :=
  ⟨one_mem_graphCombinations X.word, id_eq X⟩

/-- The left unitor is the class of the empty graph. -/
theorem leftUnitor (X : GraphCategory P cs) :
    IsClass (λ_ X).hom 0 1 ∧ IsClass (λ_ X).inv 0 1 :=
  ⟨isClass_eqToHom (ext_word (List.nil_append X.word)),
    isClass_eqToHom (ext_word (List.nil_append X.word).symm)⟩

/-- The right unitor is the class of the empty graph. -/
theorem rightUnitor (X : GraphCategory P cs) :
    IsClass (ρ_ X).hom 0 1 ∧ IsClass (ρ_ X).inv 0 1 :=
  ⟨isClass_eqToHom (ext_word (List.append_nil X.word)),
    isClass_eqToHom (ext_word (List.append_nil X.word).symm)⟩

/-- The associator is the class of the empty graph. -/
theorem associator (X Y Z : GraphCategory P cs) :
    IsClass (α_ X Y Z).hom 0 1 ∧ IsClass (α_ X Y Z).inv 0 1 :=
  ⟨isClass_eqToHom (ext_word (List.append_assoc X.word Y.word Z.word)),
    isClass_eqToHom (ext_word (List.append_assoc X.word Y.word Z.word).symm)⟩

/-- A class is zero if its combination follows from the relations. -/
theorem eq_zero (hf : IsClass f n c) (e : c ∈ P.relationCombinations cs X.word Y.word n) :
    f = 0 := by
  obtain ⟨hc, rfl⟩ := hf
  rw [← graph_zero, graph_eq_graph_iff, sub_zero]
  exact mem_consequences e

/-- Two classes are equal if their difference follows from the relations. -/
theorem eq_of_sub_mem {f g : X ⟶ Y} (hf : IsClass f m c) (hg : IsClass g n d) (hn : m = n)
    (e : c - d ∈ P.relationCombinations cs X.word Y.word n) : f = g := by
  subst hn
  exact sub_eq_zero.1 ((hf.sub hg).eq_zero e)

/-- Classes of equal combinations are equal. -/
theorem congr {f g : X ⟶ Y} (hf : IsClass f m c) (hg : IsClass g n d) (e : c = d) : f = g := by
  rw [hf.eq, hg.eq]
  exact graph_congr e

end IsClass

end ComplementaryLemmas.GraphModel
