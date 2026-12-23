import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.BruhatWords
import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.TripleEnd

/-!
# The coefficient of `s` in the character of `sts`

For two colours `s ≠ t` and no finite bond, the morphisms from the Bott–Samelson object of `sts` to
that of `s`, modulo those through objects that are not above `s`, have a graded rank with constant
term one: in degree zero there is the graph in which the strand `t` ends and the two others merge.

## Main results

* `ComplementaryLemmas.GraphModel.coeff_gradedRank_triple`
-/

noncomputable section

universe u

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization LaurentPolynomial Idempotents

namespace ComplementaryLemmas.SoergelCalculus

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W} (D : P.DiagrammaticHeckeModel cs) {X Y : D.C} {I : Set W}
  (hI : cs.IsBruhatIdeal I) (h1 : 1 ∈ I)

/-- A morphism followed by a polynomial of positive degree at the left. -/
theorem comp_polyLeft_mem {r : SymmetricAlgebra k (Dual k h)}
    (hr : SymmetricAlgebra.algebraMapInv r = 0) (φ : X ⟶ Y) :
    φ ≫ D.gens.polyLeft r Y ∈ D.augmentationMultiples X Y ⊔ D.cellularIdeal I hI X Y := by
  refine Submodule.mem_sup_left ?_
  have := polyLeft_comp_sub_mem (D := D) r φ
  rwa [hr, zero_smul, sub_zero, polyLeft_comp] at this

include h1

/-- A morphism through the unit. -/
theorem comp_unit_mem (φ : X ⟶ 𝟙_ D.C) (ψ : 𝟙_ D.C ⟶ Y) :
    φ ≫ ψ ∈ D.augmentationMultiples X Y ⊔ D.cellularIdeal I hI X Y :=
  Submodule.mem_sup_right (Submodule.subset_span
    ⟨[], cs.length_one, by rwa [cs.wordProd_nil], φ, ψ, rfl⟩)

/-- A morphism followed by a polynomial of positive degree at the right of a strand. -/
theorem comp_polyRight_mem {s : B} {i : ℤ} (hi : 0 < i) {r : SymmetricAlgebra k (Dual k h)}
    (hr : r ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) (φ : X ⟶ D.gens.obj s) :
    φ ≫ D.gens.polyRight r (D.gens.obj s) ∈
      D.augmentationMultiples X (D.gens.obj s) ⊔ D.cellularIdeal I hI X (D.gens.obj s) := by
  rw [polyRight_eq D (root_mul_demazure P cs s r), Preadditive.comp_add]
  refine add_mem (comp_polyLeft_mem D hI (algebraMapInv_of_mem
    (GraphModel.polyAction_mem_doubledIntGrading _ hr) hi.ne') φ) ?_
  rw [← Category.assoc]
  exact comp_unit_mem D hI h1 _ _

end ComplementaryLemmas.SoergelCalculus

namespace ComplementaryLemmas.GraphModel

open GraphCategory hiding word
open SoergelCalculus BruhatWords

section Words

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- A reduced word has no repetitions. -/
theorem repeats_eq_zero {x : List B} (hx : cs.IsReduced x) : repeats x = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      have hab : a ≠ b := by
        rintro rfl
        have := (hx.take 2).eq
        simp [CoxeterSystem.wordProd_cons] at this
      simp [repeats, hab, ih (hx.drop 1)]

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h] {P : M.Realization k h}

/-- Layers that end strands make no new colours. -/
theorem subset_of_isDown {ls : List P.Layer} (h : ∀ a ∈ ls, IsDown a.gen) {x y : List B} {n : ℤ}
    (hg : IsGraph ls x y n) : y ⊆ x := by
  induction hg using IsGraph.induction with
  | nil x => exact fun _ h => h
  | cons a _ ih =>
    refine fun i hi => ?_
    have h₁ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) hi
    have ha := h a (List.mem_cons_self ..)
    obtain ⟨l, g, r⟩ := a
    cases ha <;> simp [Layer.bottom, Layer.top, Generator.bottom, Generator.top] at h₁ ⊢ <;> tauto

end Words

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- A strand arises in degree zero only from a word in which its colour occurs. -/
theorem homogeneous_single_eq_bot (hd : P.IsDemazureSurjective) (hM : ∀ s t, s ≠ t → M s t = 0)
    {s : B} {Z Y : GraphCategory P cs} (hZ : cs.IsReduced Z.word) (hs : s ∉ Z.word)
    (hY : Y.word = [s]) : homogeneous Z Y 0 = ⊥ := by
  refine eq_bot_iff.2 (homogeneous_le hd hM fun ls ls' φ h₁ h₂ hg _ => ?_)
  obtain ⟨z, m, h₃, h₄⟩ := isGraph_append_iff.1 hg
  have h₅ := repeats_le_of_isDown h₁ h₃
  have h₆ := repeats_nonneg z
  rw [repeats_eq_zero hZ] at h₅
  rw [hY] at h₄
  obtain ⟨rfl, rfl⟩ := eq_of_isUp_single h₂ h₄ (by omega)
  exact absurd (subset_of_isDown h₁ h₃ (List.mem_singleton_self s)) hs

/-- A polynomial at the right of a strand is the class of one layer. -/
theorem isClass_polyRight {i : ℤ} (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) (s : B) :
    IsClass ((generators P cs).polyRight f ((generators P cs).obj s)) i
      (word [(([s], .box i f, []) : P.Layer)]) :=
  ((IsClass.rightUnitor _).2.comp (((isClass_box (cs := cs) f).whiskerLeft
    ((generators P cs).obj s)).comp (IsClass.rightUnitor _).1)).of_eq (by simp)
      (by simp [whisker_word, Layer.whisker, obj_word])

omit [IsDomain k] in
/-- Ending strands has at most the degree of their number. -/
theorem abs_le_of_isDown {ls : List P.Layer} (h : ∀ a ∈ ls, IsDown a.gen) {x y : List B} {n : ℤ}
    (hg : IsGraph ls x y n) : |n| + y.length ≤ x.length := by
  induction hg using IsGraph.induction with
  | nil x => simp
  | cons a _ ih =>
    have h₁ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h₂ : |a.gen.degree| + a.top.length ≤ (a.bottom.length : ℤ) := by
      have ha := h a (List.mem_cons_self ..)
      obtain ⟨l, g, r⟩ := a
      cases ha <;> simp [Layer.bottom, Layer.top, Generator.bottom, Generator.top,
        Generator.degree] <;> omega
    exact (add_le_add_left (abs_add_le _ _) _).trans (by omega)

/-- A graph factors through its last layer. -/
theorem exists_comp_eq {X Y Z : GraphCategory P cs} {ls : List P.Layer} {b : P.Layer} {φ : X ⟶ Y}
    {n : ℤ} (hg : IsGraph (ls ++ [b]) X.word Y.word n) (hφ : IsClass φ n (word (ls ++ [b])))
    (hZ : Z.word = b.bottom) {β : Z ⟶ Y} (hβ : IsClass β b.gen.degree (word [b])) :
    ∃ ψ : X ⟶ Z, ψ ≫ β = φ := by
  obtain ⟨_, m, h₁, rfl, -⟩ := isGraph_append_iff.1 hg
  rw [← hZ] at h₁
  exact ⟨_, ((IsClass.of_mem (word_mem h₁)).comp hβ).congr hφ (word_append ls [b]).symm⟩

/-- No composite of degree zero from `sts` to `s` passes a word in which `s` does not occur. -/
theorem comp_eq_zero_of_notMem (hd : P.IsDemazureSurjective) (hM : ∀ s t, s ≠ t → M s t = 0)
    {s t : B} (hst : s ≠ t) {X Y Z : GraphCategory P cs} (hX : X.word = [s, t, s])
    (hY : Y.word = [s]) (hZ : cs.IsReduced Z.word) (hs : s ∉ Z.word) {i : ℤ} {a : X ⟶ Z}
    (ha : a ∈ homogeneous X Z i) {b : Z ⟶ Y} (hb : b ∈ homogeneous Z Y (-i)) : a ≫ b = 0 := by
  have hr : repeats [s, t, s] = 0 := by simp [repeats, hst, hst.symm]
  have hr' : repeats [s] = 0 := rfl
  have hZ' := repeats_eq_zero hZ
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · rw [homogeneous_eq_bot hd hM (by rw [hX, hr, hZ']; omega), Submodule.mem_bot] at ha
    rw [ha, Limits.zero_comp]
  · rw [neg_zero, homogeneous_single_eq_bot hd hM hZ hs hY, Submodule.mem_bot] at hb
    rw [hb, Limits.comp_zero]
  · rw [homogeneous_eq_bot hd hM (by rw [hY, hr', hZ']; omega), Submodule.mem_bot] at hb
    rw [hb, Limits.comp_zero]

section Character

variable (hd : P.IsDemazureSurjective) (hM : ∀ s t, s ≠ t → M s t = 0) {s : B}
  {X Y : GraphCategory P cs} (hY : Y.word = [s])

include hM hY

/-- Modulo polynomials of positive degree and the morphisms that factor through the unit, the
morphisms to a strand are spanned by graphs that only end strands. -/
theorem homogeneous_le_of_lt {n : ℤ} (hn : (X.word.length : ℤ) < |n|) {I : Set W}
    {hI : cs.IsBruhatIdeal I} (h1 : 1 ∈ I) : homogeneous X Y n ≤
      (GraphCategory.model P cs hd).augmentationMultiples X Y ⊔
        (GraphCategory.model P cs hd).cellularIdeal I hI X Y := by
  refine homogeneous_le hd hM fun ls ls' φ h₁ h₂ hg hφ => ?_
  obtain ⟨z, m, h₃, h₄⟩ := isGraph_append_iff.1 hg
  obtain rfl : Y = (generators P cs).obj s := ext_word hY
  change IsGraph ls' z [s] (n - m) at h₄
  rcases exists_last h₂ h₄ with ⟨rfl, rfl, h₅⟩ | ⟨ls'', ⟨l, g, r⟩, rfl, h₅, h₆, h₇, h₈⟩
  · have := abs_le_of_isDown h₁ h₃
    obtain rfl : n = m := by omega
    rw [List.length_singleton] at this
    omega
  · rw [← List.append_assoc] at hg hφ
    cases h₆ with
    | startDot u =>
      have h₉ : l.length + (r.length + 1) = 1 := by
        simpa [Layer.top, Generator.top] using congrArg List.length h₇
      obtain rfl := List.length_eq_zero_iff.1 (show l.length = 0 by omega)
      obtain rfl := List.length_eq_zero_iff.1 (show r.length = 0 by omega)
      obtain rfl : u = s := by simpa [Layer.top, Generator.top] using h₇
      obtain ⟨ψ, rfl⟩ := exists_comp_eq (Z := 𝟙_ _) hg hφ rfl (isClass_startDot u)
      exact comp_unit_mem (GraphCategory.model P cs hd) hI h1 ψ ((generators P cs).startDot u)
    | split u =>
      have := congrArg List.length h₇
      simp [Layer.top, Generator.top] at this
      omega
    | box f hi =>
      rcases List.append_eq_singleton_iff.1 (show l ++ r = [s] from h₇) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨ψ, rfl⟩ := exists_comp_eq (Z := (generators P cs).obj s) hg hφ rfl
          (isClass_polyLeft f _)
        exact comp_polyLeft_mem (GraphCategory.model P cs hd) hI (algebraMapInv_of_mem f.2 hi.ne') ψ
      · obtain ⟨ψ, rfl⟩ := exists_comp_eq (Z := (generators P cs).obj s) hg hφ rfl
          (isClass_polyRight f s)
        exact comp_polyRight_mem (GraphCategory.model P cs hd) hI h1 hi f.2 ψ

end Character

end ComplementaryLemmas.GraphModel

namespace ComplementaryLemmas.GraphModel

open GraphCategory hiding word
open SoergelCalculus BruhatWords

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k]
  [AddCommGroup h] [Module k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}
  (hd : P.IsDemazureSurjective) (hM : ∀ s t, s ≠ t → M s t = 0) {s t : B} (hst : s ≠ t)

include hM hst

/-- The morphisms from `sts` to `s`, modulo those through objects not above `s`, have a graded rank
with constant term one. -/
theorem coeff_gradedRank_triple {X Y : GraphCategory P cs} (hX : X.word = [s, t, s])
    (hY : Y.word = [s]) :
    ((GraphCategory.model P cs hd).gradedRank (GraphCategory.grading P cs hd) (X := X) (Y := Y) ⊤
      ((GraphCategory.model P cs hd).cellularIdeal {y | ¬cs.BruhatLE (cs.simple s) y}
        (isBruhatIdeal_compl_ge cs (cs.simple s)) X Y)).coeff 0 = 1 := by
  have hs : ¬cs.BruhatLE (cs.simple s) 1 := fun h1 => by
    simpa [eq_one_of_bruhatLE cs h1] using cs.length_simple s
  have hr : repeats [s, t, s] = 0 := by simp [repeats, hst, hst.symm]
  have hr' : repeats [s] = 0 := rfl
  have hg : word (closing P s t) ∈ P.graphCombinations X.word Y.word 0 := by
    rw [hX, hY]; exact word_mem (isGraph_closing s t)
  have ha := IsClass.of_mem (cs := cs) hg
  have h₁ := le_antisymm (homogeneous_closing hd hM hst hX hY ha)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ha.mem_homogeneous)
  refine coeff_gradedRank_zero (GraphCategory.grading P cs hd)
    ((Set.finite_Icc (-3) 3).subset fun i hi => ?_) (closing_ne_zero hd hX hY ha) h₁
    fun φ h₀ hφ => eq_zero_of_mem_lower _ (fun i hi => ?_) (fun y hy hyI i a ha b hb => ?_) h₀ hφ
  · by_contra h0
    refine hi (homogeneous_le_of_lt hd hM hY ?_ hs)
    rw [hX]
    rw [Set.mem_Icc, ← abs_le] at h0
    exact not_le.1 h0
  · exact homogeneous_eq_bot hd hM (by rw [hX, hY, hr, hr']; omega)
  · have hy' : ((generators P cs).wordObj y).word = y := wordObj_word y
    exact comp_eq_zero_of_notMem hd hM hst hX hY (Z := (generators P cs).wordObj y)
      (by rwa [hy']) (fun h => hyI (simple_bruhatLE_of_mem cs hy (hy' ▸ h))) ha hb

end ComplementaryLemmas.GraphModel
