import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.LowDegree
import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.TwoElements
import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphCategory.Model

/-!
# Endomorphisms of degree zero of the colour sequence `sts`

For two colours `s ≠ t` and no finite bond, the category of graphs modulo the relations has, in
degree zero, exactly two endomorphisms of `sts` up to combinations: the identity and the graph in
which the strand `t` ends and begins again inside of the merged strands `s` (`homogeneous_triple`).
The second one is the composite of `closing : sts → s` and `opening : s → sts`, and the composite in
the other order is zero when the root of `t` is invariant under `s` (`opening_closing`).
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization LaurentPolynomial Idempotents

namespace ComplementaryLemmas.GraphModel

open GraphCategory hiding word

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}

variable (P) in
/-- The graph from `sts` to `s` in which the strand `t` ends and the two others merge. -/
def closing (s t : B) : List P.Layer := [([s], .endDot t, [s]), ([], .merge s, [])]

variable (P) in
/-- The graph from `s` to `sts` in which the strand splits around a new strand `t`. -/
def opening (s t : B) : List P.Layer := [([], .split s, []), ([s], .startDot t, [s])]

omit [IsDomain k] in
/-- The degree of the closing graph is zero. -/
theorem isGraph_closing (s t : B) : IsGraph (closing P s t) [s, t, s] [s] 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [IsDomain k] in
/-- The degree of the opening graph is zero. -/
theorem isGraph_opening (s t : B) : IsGraph (opening P s t) [s] [s, t, s] 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The identity of every object is not zero. -/
theorem id_ne_zero (hd : P.IsDemazureSurjective) (X : GraphCategory P cs) : 𝟙 X ≠ 0 := by
  intro h0
  let e := List.replicate X.word.length false
  have he : e.length = X.word.length := List.length_replicate ..
  have h1 := congrArg (entry hd e e he he) h0
  rw [map_zero, (IsClass.id X).entry_eq hd he he, ← word_nil, matrixEntry_word] at h1
  simp [wordEntry] at h1

/-- The closing graph is not zero. -/
theorem closing_ne_zero (hd : P.IsDemazureSurjective) {s t : B} {X Y : GraphCategory P cs}
    (hX : X.word = [s, t, s]) (hY : Y.word = [s]) {a : X ⟶ Y}
    (ha : IsClass a 0 (word (closing P s t))) : ¬ a = 0 := by
  intro h0
  have he : [false, false, false].length = X.word.length := by rw [hX]; rfl
  have hf : [false].length = Y.word.length := by rw [hY]; rfl
  have h1 := ha.entry_eq hd he hf
  rw [h0, map_zero, matrixEntry_word] at h1
  have h2 : wordEntry cs (closing P s t) [false, false, false] [false] = (P.fractionRoot s)⁻¹ := by
    simp only [closing, wordEntry]
    rw [Finset.sum_eq_single [false, false], Finset.sum_eq_single [false]]
    · simp [Layer.entry, Generator.bottom, Generator.top, Generator.entry, subexpression,
        fractionAction_one]
    · intro g hg hne
      rw [if_neg hne, mul_zero]
    · intro hg
      exact (hg (mem_bitLists.2 rfl)).elim
    · intro g hg hne
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 (mem_bitLists.1 hg)
      rw [Layer.entry, if_neg, zero_mul]
      rintro ⟨h₁, h₂⟩
      simp only [Layer.left_mk, Layer.gen_mk, Generator.bottom, Generator.top, List.length_cons,
        List.length_nil, List.take, List.drop, List.cons.injEq, and_true] at h₁ h₂
      exact hne (by rw [← h₁, ← h₂])
    · intro hg
      exact (hg (mem_bitLists.2 rfl)).elim
  exact fractionRoot_ne_zero hd s (inv_eq_zero.1 (h2.symm.trans h1.symm))

/-- A polynomial at the left is the class of one layer. -/
theorem isClass_polyLeft {i : ℤ} (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
    (X : GraphCategory P cs) :
    IsClass ((generators P cs).polyLeft f X) i (word [([], .box i f, X.word)]) :=
  ((IsClass.leftUnitor X).2.comp (((isClass_box f).whiskerRight X).comp
    (IsClass.leftUnitor X).1)).of_eq (by simp) (by simp [whisker_word, Layer.whisker])

/-- If the root of `t` is invariant under `s`, a strand `s` that is opened around `t` and closed
again is zero. -/
theorem opening_closing (hd : P.IsDemazureSurjective) {s t : B} (h0 : P.root t (P.coroot s) = 0)
    {X Y : GraphCategory P cs} (hY : Y.word = [s]) {a : X ⟶ Y}
    (ha : IsClass a 0 (word (closing P s t))) {b : Y ⟶ X}
    (hb : IsClass b 0 (word (opening P s t))) : b ≫ a = 0 := by
  refine (hb.comp ha).eq_zero ?_
  rw [hY]
  have h1 := SoergelCalculus.split_polyLeft_merge (GraphCategory.model P cs hd) (s := s)
    (f := SymmetricAlgebra.ι k _ (P.root t)) (g := 0) (by
      rw [polyAction_simple_linear, h0, zero_smul, sub_zero, sub_self, mul_zero])
  have h2 : (generators P cs).polyLeft 0 ((generators P cs).obj s) = 0 := by
    have := SoergelCalculus.polyLeft_algebraMap (D := GraphCategory.model P cs hd) 0
      ((generators P cs).obj s)
    rw [map_zero] at this
    exact this.trans (zero_smul k (𝟙 ((generators P cs).obj s)))
  let f : SymmetricAlgebra.doubledIntGrading k (Dual k h) 2 := ⟨_, P.root_mem_doubledIntGrading t⟩
  have h3 : IsClass ((generators P cs).split s ≫ (generators P cs).obj s ◁
      (generators P cs).polyLeft f ((generators P cs).obj s) ≫ (generators P cs).merge s) 0
      (word [([], .split s, []), ([s], .box 2 f, [s]), ([], .merge s, [])]) :=
    ((isClass_split s).comp (((isClass_polyLeft f _).whiskerLeft _).comp
      (isClass_merge s))).of_eq (by norm_num)
        (by simp [whisker_word, Layer.whisker, obj_word, ← word_append])
  have h4 := h3.eq_zero_iff.1 (h1.trans h2)
  have h5 := mul_mem_relationCombinations_left (x := [s]) (word_mem (IsGraph.single
    (([], .split s, []) : P.Layer))) (mul_mem_relationCombinations_right (z := [s])
      (whisker_mem (cs := cs) (IsDefiningRelation.barbell (P := P) t) [s] [s])
        (word_mem (IsGraph.single (([], .merge s, []) : P.Layer))) rfl) (p := 0) rfl
  have h6 : word (opening P s t) * word (closing P s t) -
      word [([], .split s, []), ([s], .box 2 f, [s]), ([], .merge s, [])] ∈
        P.relationCombinations cs [s] [s] 0 := by
    simpa [opening, closing, whisker_word, Layer.whisker, ← word_append, mul_sub, sub_mul]
      using h5
  simpa using add_mem h6 h4

omit [IsDomain k] in
/-- Layers that make strands do not lower their number. -/
theorem length_le_of_isUp {ls : List P.Layer} (h : ∀ a ∈ ls, IsUp a.gen) {x y : List B} {n : ℤ}
    (hg : IsGraph ls x y n) : x.length ≤ y.length := by
  induction hg using IsGraph.induction with
  | nil x => exact le_rfl
  | cons a _ ih =>
    refine le_trans ?_ (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a (List.mem_cons_self ..)
    obtain ⟨l, g, r⟩ := a
    cases ha <;> simp [Layer.bottom, Layer.top, Generator.bottom, Generator.top]

section Morphisms

variable (hd : P.IsDemazureSurjective) (hM : ∀ s t, s ≠ t → M s t = 0) {s t : B} (hst : s ≠ t)
  {X Y : GraphCategory P cs} (hX : X.word = [s, t, s]) (hY : Y.word = [s]) {a : X ⟶ Y}
  (ha : IsClass a 0 (word (closing P s t))) {b : Y ⟶ X} (hb : IsClass b 0 (word (opening P s t)))

include hd hM hst hX

include hY ha in
/-- In degree zero, the morphisms from `sts` to `s` are the multiples of the closing graph. -/
theorem homogeneous_closing : homogeneous X Y 0 ≤ Submodule.span k {a} := by
  refine homogeneous_le hd hM fun ls ls' φ h₁ h₂ hg hφ => ?_
  obtain ⟨z, m, h₃, h₄⟩ := isGraph_append_iff.1 hg
  rw [hX] at h₃
  rw [hY] at h₄
  have h₅ := repeats_le_of_isUp h₂ h₄
  have h₆ := repeats_nonneg z
  have h₇ : repeats [s] = 0 := rfl
  obtain ⟨rfl, rfl⟩ := eq_of_isUp_single h₂ h₄ (by
    have := repeats_le_of_isDown h₁ h₃
    simp [repeats, hst, hst.symm] at this
    omega)
  rcases eq_of_isDown_triple hst h₁ h₃ (by omega) with ⟨-, h⟩ | ⟨rfl, -⟩
  · simp at h
  · rw [List.append_nil] at hφ
    exact Submodule.subset_span (hφ.congr ha rfl)

include ha hb in
/-- In degree zero, the endomorphisms of `sts` are spanned by the identity and one more. -/
theorem homogeneous_triple : homogeneous X X 0 ≤ Submodule.span k {𝟙 X, a ≫ b} := by
  refine homogeneous_le hd hM fun ls ls' φ h₁ h₂ hg hφ => ?_
  obtain ⟨z, m, h₃, h₄⟩ := isGraph_append_iff.1 hg
  rw [hX] at h₃ h₄
  have h₅ := repeats_le_of_isUp h₂ h₄
  have h₆ := repeats_le_of_isDown h₁ h₃
  have h₇ := repeats_nonneg z
  have h₈ : repeats [s, t, s] = 0 := by simp [repeats, hst, hst.symm]
  obtain rfl : m = 0 := by omega
  rcases eq_of_isDown_triple hst h₁ h₃ le_rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases eq_of_isUp_triple hst h₂ h₄ (by simp) with ⟨rfl, -⟩ | ⟨-, h⟩
    · exact Submodule.subset_span (Or.inl (hφ.congr (IsClass.id X) word_nil))
    · simp at h
  · rcases eq_of_isUp_triple hst h₂ h₄ (by simp) with ⟨-, h⟩ | ⟨rfl, -⟩
    · simp at h
    · exact Submodule.subset_span (Or.inr (hφ.congr (ha.comp hb) (word_append _ _)))

include ha hb in
/-- An endomorphism of `sts` of degree zero that first ends a strand is a multiple of one. -/
theorem comp_mem_span {b' : P.Layer} (hb' : IsDown b'.gen) {Z : GraphCategory P cs}
    {β : X ⟶ Z} (hβ : IsClass β b'.gen.degree (word [b'])) (h₀ : b'.bottom = [s, t, s])
    (hZ : Z.word = b'.top) {φ : Z ⟶ X} (hφ : φ ∈ homogeneous Z X (-b'.gen.degree)) :
    β ≫ φ ∈ Submodule.span k {a ≫ b} := by
  refine homogeneous_le (N := (Submodule.span k {a ≫ b}).comap (Linear.leftComp k X β)) hd hM
    (fun ls ls' φ h₁ h₂ hg hφ => ?_) hφ
  change β ≫ φ ∈ Submodule.span k {a ≫ b}
  obtain ⟨z, m, h₃, h₄⟩ := isGraph_append_iff.1 hg
  have h₅ : IsGraph (b' :: ls) [s, t, s] z (b'.gen.degree + m) := by
    rw [← h₀]
    exact .cons b' (hZ ▸ h₃)
  have h₆ : ∀ a ∈ b' :: ls, IsDown a.gen := by simpa [hb'] using h₁
  rw [hX] at h₄
  have h₇ := repeats_le_of_isUp h₂ h₄
  have h₈ := repeats_le_of_isDown h₆ h₅
  have h₉ := repeats_nonneg z
  have h₁₀ : repeats [s, t, s] = 0 := by simp [repeats, hst, hst.symm]
  rcases eq_of_isDown_triple hst h₆ h₅ (by omega) with ⟨h, -⟩ | ⟨h, rfl⟩
  · simp at h
  · rcases eq_of_isUp_triple hst h₂ h₄ (by omega) with ⟨-, h'⟩ | ⟨rfl, -⟩
    · simp at h'
    · refine Submodule.subset_span ((hβ.comp hφ).congr (ha.comp hb) ?_)
      rw [← word_append, ← word_append]
      exact congrArg (fun ls => word (ls ++ opening P s t)) h

include ha hb in
/-- An endomorphism of `sts` of degree zero that factors through a shorter colour sequence is a
multiple of one. -/
theorem factor_mem_span {Z : GraphCategory P cs} (hZ : Z.word.length < 3) {d : ℤ} {i : X ⟶ Z}
    (hi : i ∈ homogeneous X Z d) {p : Z ⟶ X} (hp : p ∈ homogeneous Z X (-d)) :
    i ≫ p ∈ Submodule.span k {a ≫ b} := by
  refine homogeneous_le (N := (Submodule.span k {a ≫ b}).comap (Linear.rightComp k X p)) hd hM
    (fun ls ls' φ h₁ h₂ hg hφ => ?_) hi
  change φ ≫ p ∈ Submodule.span k {a ≫ b}
  cases ls with
  | nil =>
    have := length_le_of_isUp h₂ hg
    rw [hX] at this
    exact absurd hZ (not_lt.2 this)
  | cons b' ls =>
    obtain ⟨h₃, h₄⟩ := hg
    have h₅ : word [b'] ∈ P.graphCombinations X.word (mk (cs := cs) (P := P) b'.top).word
        b'.gen.degree := by
      rw [h₃]; exact word_mem (IsGraph.single b')
    have h₆ : word (ls ++ ls') ∈ P.graphCombinations (mk (cs := cs) (P := P) b'.top).word Z.word
        (d - b'.gen.degree) := word_mem h₄
    have h₇ := (IsClass.of_mem h₅).comp (IsClass.of_mem h₆)
    rw [hφ.congr h₇ (word_append [b'] (ls ++ ls')), Category.assoc]
    refine comp_mem_span hd hM hst hX ha hb (h₁ b' (List.mem_cons_self ..)) (IsClass.of_mem h₅)
      (h₃.symm.trans hX) rfl ?_
    have := comp_mem (IsClass.of_mem h₆).mem_homogeneous hp
    rwa [sub_add_eq_add_sub, add_neg_cancel, zero_sub] at this

end Morphisms

end ComplementaryLemmas.GraphModel
