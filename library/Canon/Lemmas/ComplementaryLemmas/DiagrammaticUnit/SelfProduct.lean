import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory
import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Coordinates

/-!
# The square of a Bott–Samelson object of one colour

In the diagrammatic Bott–Samelson category of a realization the object `B_s ⊗ B_s` is the direct sum
of `B_s(1)` and `B_s(-1)`.
-/

noncomputable section

open Module CategoryTheory CoxeterMatrix CoxeterMatrix.Realization

namespace ComplementaryLemmas.DiagrammaticUnit

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- A relation with strands at its sides and with combinations of graphs below and above. -/
theorem mul_whisker_mul_mem {u v x y : List B} {m m₁ m₂ n : ℤ} (l r : List B)
    {a b c : P.LayerAlgebra} (ha : a ∈ P.graphCombinations x (l ++ (u ++ r)) m₁)
    (hc : P.IsDefiningRelation cs u v m c) (hb : b ∈ P.graphCombinations (l ++ (v ++ r)) y m₂)
    (hn : m₁ + m + m₂ = n) :
    a * Realization.whisker l r c * b ∈ P.relationCombinations cs x y n :=
  Submodule.subset_span ⟨u, v, l, r, m, m₁, m₂, c, a, b, hc, ha, hb, hn, rfl⟩

/-- A box between the two strands of a bubble is the box with its divided difference. -/
theorem split_box_merge_mem (s : B) (hs : P.root s ≠ 0) {i : ℤ}
    (f f' : SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
    (g : SymmetricAlgebra.doubledIntGrading k (Dual k h) (i - 2))
    (hf : (f' : SymmetricAlgebra k (Dual k h)) = P.polyAction cs (cs.simple s) f)
    (hg : SymmetricAlgebra.ι k _ (P.root s) * (g : SymmetricAlgebra k (Dual k h)) = f - f') :
    (Realization.word [⟨[], .split s, []⟩, ⟨[s], .box i f, [s]⟩, ⟨[], .merge s, []⟩] -
      Realization.word [⟨[], .box (i - 2) g, [s]⟩] : P.LayerAlgebra) ∈
        P.relationCombinations cs [s] [s] (i - 2) := by
  have hff : (f : SymmetricAlgebra k (Dual k h)) = P.polyAction cs (cs.simple s) f' := by
    rw [hf, ← polyAction_mul_apply, cs.simple_mul_simple_self, polyAction_one_apply]
  have h1 := mul_whisker_mul_mem (P := P) (cs := cs) [] [s] (n := i - 2)
    (a := Realization.word [⟨[], .split s, []⟩]) (b := Realization.word [⟨[], .merge s, []⟩])
    (m₁ := -1) (m₂ := -1) (word_mem (IsGraph.single _))
    (IsDefiningRelation.forcing s i f' f ((-1 : k) • g) hs hff (by
      rw [Submodule.coe_smul, mul_smul_comm, hg, neg_one_smul, neg_sub]))
    (word_mem (IsGraph.single _)) (by ring)
  have h2 := mul_whisker_mul_mem (P := P) (cs := cs) [] [] (n := i - 2)
    (a := 1) (b := Realization.word [⟨[], .merge s, []⟩]) (m₁ := 0) (m₂ := -1)
    (one_mem_graphCombinations _)
    (IsDefiningRelation.interchange (.box i f' : P.Generator) (.split s) [])
    (word_mem (IsGraph.single _)) (by simp [Generator.degree]; ring)
  have h3 := mul_whisker_mul_mem (P := P) (cs := cs) [] [] (n := i - 2)
    (a := Realization.word [⟨[], .box i f', [s]⟩]) (b := 1) (m₁ := i) (m₂ := 0)
    (word_mem (IsGraph.single _)) (IsDefiningRelation.needle s)
    (one_mem_graphCombinations _) (by ring)
  have h4 := mul_whisker_mul_mem (P := P) (cs := cs) [] [] (n := i - 2) (a := 1)
    (b := Realization.word [⟨[], .box (i - 2) ((-1 : k) • g), [s]⟩] *
      (Realization.word [⟨[], .startDot s, [s]⟩] * Realization.word [⟨[], .merge s, []⟩]))
    (m₁ := 0) (m₂ := i - 2) (one_mem_graphCombinations _) (IsDefiningRelation.counitLeft s)
    (mul_mem_graphCombinations (word_mem (IsGraph.single _)) (mul_mem_graphCombinations
      (word_mem (IsGraph.single _)) (word_mem (IsGraph.single _)) rfl)
        (by simp [Generator.degree])) (by ring)
  have h5 := mul_whisker_mul_mem (P := P) (cs := cs) [] [] (n := i - 2)
    (a := Realization.word [⟨[], .box (i - 2) ((-1 : k) • g), [s]⟩]) (b := 1) (m₁ := i - 2)
    (m₂ := 0) (word_mem (IsGraph.single _)) (IsDefiningRelation.unitLeft s)
    (one_mem_graphCombinations _) (by ring)
  have h6 := mul_whisker_mul_mem (P := P) (cs := cs) [] [s] (n := i - 2) (a := 1) (b := 1) (m₁ := 0)
    (m₂ := 0) (one_mem_graphCombinations _) (IsDefiningRelation.boxSMul (P := P) (i - 2) (-1) g)
    (one_mem_graphCombinations _) (by ring)
  have key := sub_mem (sub_mem (sub_mem (sub_mem (sub_mem h3 h2) h4) h5) h6) h1
  refine (congrArg (· ∈ P.relationCombinations cs [s] [s] (i - 2)) ?_).mp key
  simp only [map_sub, map_neg, map_one, whisker_word, Layer.whisker, Layer.left_mk, Layer.gen_mk,
    Layer.right_mk, Generator.bottom, Generator.top, List.map_cons, List.map_nil, mul_sub, sub_mul,
    mul_one, one_mul, ← word_append, List.cons_append, List.nil_append, List.append_nil, neg_smul,
    one_smul]
  abel

/-- A box holding a constant is a multiple of the identity. -/
theorem constant_box_mem (l r : List B) (c : k) {j : ℤ} (hj : j = 0)
    (g : SymmetricAlgebra.doubledIntGrading k (Dual k h) j)
    (hg : (g : SymmetricAlgebra k (Dual k h)) = algebraMap k _ c) :
    (Realization.word [⟨l, .box j g, r⟩] - c • 1 : P.LayerAlgebra) ∈
      P.relationCombinations cs (l ++ r) (l ++ r) 0 := by
  subst hj
  have h1 := mul_whisker_mul_mem (P := P) (cs := cs) l r (n := 0) (a := 1) (b := 1) (m₁ := 0)
    (m₂ := 0) (one_mem_graphCombinations _) (IsDefiningRelation.boxSMul (P := P) 0 c
      ⟨1, SetLike.one_mem_graded _⟩) (one_mem_graphCombinations _) (by ring)
  have h2 := mul_whisker_mul_mem (P := P) (cs := cs) l r (n := 0) (a := 1) (b := 1) (m₁ := 0)
    (m₂ := 0) (one_mem_graphCombinations _) (IsDefiningRelation.boxOne (P := P))
      (one_mem_graphCombinations _) (by ring)
  have h3 : c • (⟨1, SetLike.one_mem_graded _⟩ :
      SymmetricAlgebra.doubledIntGrading k (Dual k h) 0) = g :=
    Subtype.ext (by rw [hg, Submodule.coe_smul, Algebra.smul_def, mul_one])
  rw [h3] at h1
  have key := add_mem h1 (Submodule.smul_mem _ c h2)
  refine (congrArg (· ∈ P.relationCombinations cs (l ++ r) (l ++ r) 0) ?_).mp key
  simp only [map_sub, map_smul, map_one, whisker_word, Layer.whisker, Layer.left_mk, Layer.gen_mk,
    Layer.right_mk, List.map_cons, List.map_nil, mul_one, one_mul, List.nil_append, List.append_nil,
    smul_sub]
  abel

/-- A linear form between the two strands of a bubble. -/
theorem split_linear_merge_mem (s : B) (hs : P.root s ≠ 0) (c : k)
    (f f' : SymmetricAlgebra.doubledIntGrading k (Dual k h) 2)
    (hf : (f' : SymmetricAlgebra k (Dual k h)) = P.polyAction cs (cs.simple s) f)
    (hc : c • SymmetricAlgebra.ι k _ (P.root s) = f - f') :
    (Realization.word [⟨[], .split s, []⟩, ⟨[s], .box 2 f, [s]⟩, ⟨[], .merge s, []⟩] - c • 1 :
      P.LayerAlgebra) ∈ P.relationCombinations cs [s] [s] 0 := by
  have hmem : algebraMap k (SymmetricAlgebra k (Dual k h)) c ∈
      SymmetricAlgebra.doubledIntGrading k (Dual k h) (2 - 2) := by
    rw [sub_self]
    exact SetLike.algebraMap_mem_graded _ c
  have h1 := split_box_merge_mem (cs := cs) s hs f f' ⟨_, hmem⟩ hf (by
    rw [← hc, Algebra.smul_def, mul_comm])
  have h2 := constant_box_mem (P := P) (cs := cs) [] [s] c (sub_self 2) ⟨_, hmem⟩ rfl
  have key := add_mem h1 h2
  refine (congrArg (· ∈ P.relationCombinations cs [s] [s] 0) ?_).mp key
  abel

/-- An invariant polynomial between the two strands of a bubble. -/
theorem split_invariant_merge_mem (s : B) (hs : P.root s ≠ 0) {i : ℤ}
    (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
    (hf : (f : SymmetricAlgebra k (Dual k h)) = P.polyAction cs (cs.simple s) f) :
    (Realization.word [⟨[], .split s, []⟩, ⟨[s], .box i f, [s]⟩, ⟨[], .merge s, []⟩] :
      P.LayerAlgebra) ∈ P.relationCombinations cs [s] [s] (i - 2) := by
  have h1 := split_box_merge_mem (cs := cs) s hs f f 0 hf (by simp)
  have h2 := mul_whisker_mul_mem (P := P) (cs := cs) [] [s] (n := i - 2) (a := 1) (b := 1)
    (m₁ := 0) (m₂ := 0) (one_mem_graphCombinations _)
    (IsDefiningRelation.boxSMul (P := P) (i - 2) 0 0) (one_mem_graphCombinations _) (by ring)
  have key := add_mem h1 h2
  refine (congrArg (· ∈ P.relationCombinations cs [s] [s] (i - 2)) ?_).mp key
  simp only [zero_smul, sub_zero, whisker_word, Layer.whisker, Layer.left_mk, Layer.gen_mk,
    Layer.right_mk, List.map_cons, List.map_nil, mul_one, one_mul, List.nil_append]
  abel

/-- The identity of two strands of one colour as a difference of two graphs with a box and a merge
and a split vertex, for a linear form `f` with `f - s(f) = α_s`. -/
theorem two_strands_mem (s : B) (hs : P.root s ≠ 0)
    (f f' : SymmetricAlgebra.doubledIntGrading k (Dual k h) 2)
    (hf : (f' : SymmetricAlgebra k (Dual k h)) = P.polyAction cs (cs.simple s) f)
    (hα : SymmetricAlgebra.ι k _ (P.root s) = (f - f' : SymmetricAlgebra k (Dual k h))) :
    (Realization.word [⟨[], .merge s, []⟩, ⟨[], .split s, []⟩, ⟨[s], .box 2 f, [s]⟩] -
      Realization.word [⟨[s], .box 2 f', [s]⟩, ⟨[], .merge s, []⟩, ⟨[], .split s, []⟩] - 1 :
        P.LayerAlgebra) ∈ P.relationCombinations cs [s, s] [s, s] 0 := by
  have hmem : (1 : SymmetricAlgebra k (Dual k h)) ∈
      SymmetricAlgebra.doubledIntGrading k (Dual k h) (2 - 2) := by
    rw [sub_self]
    exact SetLike.one_mem_graded _
  have a₁ := mul_whisker_mul_mem (P := P) (cs := cs) [] [] (n := 0) (a := 1)
    (b := Realization.word [⟨[s], .box 2 f, [s]⟩]) (m₁ := 0) (m₂ := 2)
    (one_mem_graphCombinations _) (IsDefiningRelation.frobeniusLeft s)
    (word_mem (IsGraph.single _)) (by ring)
  have a₂ := mul_whisker_mul_mem (P := P) (cs := cs) [] [] (n := 0)
    (a := Realization.word [⟨[s], .box 2 f', [s]⟩]) (b := 1) (m₁ := 2) (m₂ := 0)
    (word_mem (IsGraph.single _)) (IsDefiningRelation.frobeniusLeft s)
    (one_mem_graphCombinations _) (by ring)
  have a₃ := mul_whisker_mul_mem (P := P) (cs := cs) [s] [] (n := 0)
    (a := Realization.word [⟨[], .split s, [s]⟩]) (b := 1) (m₁ := -1) (m₂ := 0)
    (word_mem (IsGraph.single _))
    (IsDefiningRelation.interchange (.box 2 f : P.Generator) (.merge s) [])
    (one_mem_graphCombinations _) (by simp [Generator.degree])
  have a₄ := mul_whisker_mul_mem (P := P) (cs := cs) [] [s] (n := 0) (a := 1)
    (b := Realization.word [⟨[s], .merge s, []⟩]) (m₁ := 0) (m₂ := -1)
    (one_mem_graphCombinations _)
    (IsDefiningRelation.interchange (.split s : P.Generator) (.box 2 f') [])
    (word_mem (IsGraph.single _)) (by simp [Generator.degree])
  have a₅ := mul_whisker_mul_mem (P := P) (cs := cs) [s] [s] (n := 0)
    (a := Realization.word [⟨[], .split s, [s]⟩]) (b := Realization.word [⟨[s], .merge s, []⟩])
    (m₁ := -1) (m₂ := -1) (word_mem (IsGraph.single _))
    (IsDefiningRelation.forcing s 2 f f' ⟨1, hmem⟩ hs hf (by rw [mul_one]; exact hα))
    (word_mem (IsGraph.single _)) (by ring)
  have hLE : (Realization.word [⟨[], .split s, [s]⟩, ⟨[s], .endDot s, [s]⟩] : P.LayerAlgebra) ∈
      P.graphCombinations [s, s] [s, s] 0 := word_mem (by
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree])
  have hSR : (Realization.word [⟨[s], .startDot s, [s]⟩, ⟨[s], .merge s, []⟩] : P.LayerAlgebra) ∈
      P.graphCombinations [s, s] [s, s] 0 := word_mem (by
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree])
  have a₆ := mul_mem_relationCombinations_right (mul_mem_relationCombinations_left hLE
    (constant_box_mem (cs := cs) [s] [s] 1 (sub_self 2) ⟨1, hmem⟩ (map_one _).symm)
      (p := 0) (by ring)) hSR (p := 0) (by ring)
  have a₇ := mul_whisker_mul_mem (P := P) (cs := cs) [] [s] (n := 0) (a := 1)
    (b := Realization.word [⟨[s], .startDot s, [s]⟩, ⟨[s], .merge s, []⟩]) (m₁ := 0) (m₂ := 0)
    (one_mem_graphCombinations _) (IsDefiningRelation.counitRight s) hSR (by ring)
  have a₈ := mul_whisker_mul_mem (P := P) (cs := cs) [s] [] (n := 0) (a := 1) (b := 1) (m₁ := 0)
    (m₂ := 0) (one_mem_graphCombinations _) (IsDefiningRelation.unitLeft s)
    (one_mem_graphCombinations _) (by ring)
  have key := add_mem (add_mem (sub_mem (sub_mem a₅ a₃) a₁) (add_mem a₄ a₂))
    (add_mem a₆ (add_mem a₇ a₈))
  refine (congrArg (· ∈ P.relationCombinations cs [s, s] [s, s] 0) ?_).mp key
  simp only [map_sub, map_one, whisker_word, Layer.whisker, Layer.left_mk, Layer.gen_mk,
    Layer.right_mk, Generator.bottom, Generator.top, List.map_cons, List.map_nil, mul_sub, sub_mul,
    mul_one, one_mul, ← word_append, List.cons_append, List.nil_append, List.append_nil, one_smul]
  abel

variable [Finite B] {hb : P.IsBalanced} {hd : P.IsDemazureSurjective}

open DiagrammaticBottSamelsonCategory Limits

/-- A combination of graphs which follows from the relations defines the morphism zero. -/
theorem homMk_eq_zero {X Y : DiagrammaticBottSamelsonCategory P cs hb hd} {c : P.LayerAlgebra}
    (hc : c ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift))
    (h0 : c ∈ P.relationCombinations cs X.word Y.word (Y.shift - X.shift)) :
    homMk X Y c hc = 0 := by
  have h1 : homMk X Y 0 (zero_mem _) = 0 := rfl
  rw [← h1, homMk_eq_homMk_iff, sub_zero]
  exact h0

/-- Two composites of classes of combinations of graphs whose sum is the identity. -/
theorem homMk_comp_add_homMk_comp {X Y Z : DiagrammaticBottSamelsonCategory P cs hb hd}
    {a b c d : P.LayerAlgebra} (ha : a ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift))
    (hb' : b ∈ P.graphCombinations Y.word X.word (X.shift - Y.shift))
    (hc : c ∈ P.graphCombinations X.word Z.word (Z.shift - X.shift))
    (hd' : d ∈ P.graphCombinations Z.word X.word (X.shift - Z.shift))
    (h1 : a * b + c * d - 1 ∈ P.relationCombinations cs X.word X.word (X.shift - X.shift)) :
    homMk X Y a ha ≫ homMk Y X b hb' + homMk X Z c hc ≫ homMk Z X d hd' = 𝟙 X := by
  have h2 : homMk X Y a ha ≫ homMk Y X b hb' + homMk X Z c hc ≫ homMk Z X d hd' =
      homMk X X (a * b + c * d) (add_mem (mul_mem_graphCombinations ha hb' (by ring))
        (mul_mem_graphCombinations hc hd' (by ring))) := rfl
  rw [h2, DiagrammaticBottSamelsonCategory.id_eq, homMk_eq_homMk_iff]
  exact h1

/-- The object `B_s ⊗ B_s` is a direct sum of `B_s(1)` and `B_s(-1)`. -/
theorem exists_isBilimit_square (s : B) :
    ∃ b : BinaryBicone (DiagrammaticBottSamelsonCategory.mk [s] 1 :
        DiagrammaticBottSamelsonCategory P cs hb hd) (DiagrammaticBottSamelsonCategory.mk [s] (-1)),
      b.pt = DiagrammaticBottSamelsonCategory.mk [s, s] 0 ∧ Nonempty b.IsBilimit := by
  obtain ⟨δ, hδ⟩ := (hd s).2 1
  replace hδ : δ (P.coroot s) = 1 := hδ
  have hs := hd.root_ne_zero s
  have hι : ∀ μ : Dual k h, SymmetricAlgebra.ι k _ μ ∈
      SymmetricAlgebra.doubledIntGrading k (Dual k h) 2 := fun μ =>
    Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by norm_num)
      (by rw [pow_one]; exact LinearMap.mem_range_self _ _)
  set f : SymmetricAlgebra.doubledIntGrading k (Dual k h) 2 := ⟨_, hι δ⟩
  set f' : SymmetricAlgebra.doubledIntGrading k (Dual k h) 2 :=
    ⟨_, polyAction_mem P cs (cs.simple s) (hι δ)⟩
  have hff' : SymmetricAlgebra.ι k _ (P.root s) = (f - f' : SymmetricAlgebra k (Dual k h)) := by
    simp only [f, f']
    rw [polyAction_simple_ι, hδ, one_smul, sub_sub_cancel]
  have hf'f : (f : SymmetricAlgebra k (Dual k h)) = P.polyAction cs (cs.simple s) f' := by
    simp only [f, f']
    rw [← polyAction_mul_apply, cs.simple_mul_simple_self, polyAction_one_apply]
  have h1 := split_linear_merge_mem (cs := cs) s hs (-1) f' f hf'f (by
    rw [neg_one_smul, hff', neg_sub])
  have h2 := split_linear_merge_mem (cs := cs) s hs 1 f f' rfl (by rw [one_smul, hff'])
  have h3 := split_invariant_merge_mem (cs := cs) s hs
    (⟨_, SetLike.mul_mem_graded f.2 f'.2⟩ : SymmetricAlgebra.doubledIntGrading k (Dual k h) (2 + 2))
    (by
      change (f : SymmetricAlgebra k (Dual k h)) * f' = P.polyAction cs (cs.simple s) (f * f')
      rw [map_mul, ← hf'f]
      exact mul_comm _ _)
  have h4 := mul_whisker_mul_mem (P := P) (cs := cs) [s] [s] (n := 2)
    (a := Realization.word [⟨[], .split s, []⟩]) (b := Realization.word [⟨[], .merge s, []⟩])
    (m₁ := -1) (m₂ := -1) (word_mem (IsGraph.single _)) (IsDefiningRelation.boxMul 2 2 f f')
    (word_mem (IsGraph.single _)) (by ring)
  have h5 := two_strands_mem (cs := cs) s hs f f' rfl hff'
  refine ⟨⟨DiagrammaticBottSamelsonCategory.mk [s, s] 0,
    homMk _ _ (-Realization.word [⟨[s], .box 2 f', [s]⟩, ⟨[], .merge s, []⟩]) ?_,
    homMk _ _ (Realization.word [⟨[], .merge s, []⟩]) ?_,
    homMk _ _ (Realization.word [⟨[], .split s, []⟩]) ?_,
    homMk _ _ (Realization.word [⟨[], .split s, []⟩, ⟨[s], .box 2 f, [s]⟩]) ?_, ?_, ?_, ?_, ?_⟩,
    rfl, ⟨isBinaryBilimitOfTotal _ ?_⟩⟩
  · refine neg_mem (word_mem ?_)
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]
  · refine word_mem ?_
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]
  · refine word_mem ?_
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]
  · refine word_mem ?_
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]
  · rw [homMk_comp, DiagrammaticBottSamelsonCategory.id_eq, homMk_eq_homMk_iff]
    refine (congrArg (· ∈ P.relationCombinations cs [s] [s] 0) ?_).mp (neg_mem h1)
    rw [mul_neg, ← word_append, neg_one_smul]
    simp only [List.cons_append, List.nil_append]
    abel
  · rw [homMk_comp]
    refine homMk_eq_zero _ ?_
    rw [← word_append]
    exact relation_mem_relationCombinations (IsDefiningRelation.needle s)
  · rw [homMk_comp]
    refine homMk_eq_zero _ ?_
    refine (congrArg (· ∈ P.relationCombinations cs [s] [s] 2) ?_).mp (sub_mem h4 h3)
    rw [mul_neg, ← word_append]
    simp only [map_sub, whisker_word, Layer.whisker, Layer.left_mk, Layer.gen_mk, Layer.right_mk,
      List.map_cons, List.map_nil, mul_sub, sub_mul, ← word_append, List.cons_append,
      List.nil_append, List.append_nil]
    abel
  · rw [homMk_comp, DiagrammaticBottSamelsonCategory.id_eq, homMk_eq_homMk_iff]
    refine (congrArg (· ∈ P.relationCombinations cs [s] [s] 0) ?_).mp h2
    rw [← word_append, one_smul]
    rfl
  · refine homMk_comp_add_homMk_comp _ _ _ _ ?_
    refine (congrArg (· ∈ P.relationCombinations cs [s, s] [s, s] 0) ?_).mp h5
    rw [neg_mul, ← word_append, ← word_append]
    simp only [List.cons_append, List.nil_append]
    abel

end ComplementaryLemmas.DiagrammaticUnit
