/-
Tests of the sl_n foam 2-category.
-/
import Canon.FoamCategories.NFoam
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.FoamCategories.Foam.Relations.Sanity
import Canon.FoamCategories.Foam.Web.Sanity
import Canon.Lemmas.FurtherTheory.Foam.IdentityEnd
import Canon.Lemmas.FurtherTheory.Foam.SchurSheets
import Canon.Lemmas.FurtherTheory.FoamCategories.DigonPartitions
import Canon.Lemmas.FurtherTheory.FoamCategories.ExtremalLadder
import Canon.Lemmas.FurtherTheory.FoamCategories.NFoam.BulletWebs
import Canon.Lemmas.FurtherTheory.FoamCategories.NFoam.CupsCaps
import Canon.Lemmas.FurtherTheory.FoamCategories.NFoam.Digon
import Canon.Lemmas.FurtherTheory.FoamCategories.NFoam.EmptyWeb
import Canon.Lemmas.FurtherTheory.FoamCategories.NFoam.StrandEnd
import Canon.Lemmas.FoamCategories.BulletClosed.SheetRing
import Canon.Lemmas.FoamCategories.Comparison.WhiskerBimodules
import Canon.Lemmas.FoamCategories.Foamation.BubbleFoams
import Canon.Lemmas.FoamCategories.Foamation.ZeroObject
import Canon.Lemmas.FoamCategories.FoamCalculus.Seams
import Canon.Lemmas.FoamCategories.FoamCalculus.SlideVertex
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint

/-!
# Tests for `Canon.FoamCategories.NFoam`

* the objects: labels up to `n`; zeros count for the objects and are invisible to webs; sums
  are conserved;
* webs: composition reads words from the right; edges `a` and `b` merge exactly when both are
  non-zero and `a + b ≤ n`, and an edge `c` splits off `a` exactly when `0 < a < c`; up to
  isomorphism distant vertices exchange heights, seams cross and an edge `n` passes its neighbour;
* `none` is a zero object on both sides, the only one; a web is zero exactly when it leaves the
  labels `{1, …, n}`, and any two objects are joined by such a web;
* foams: they compose by glueing, vertically and horizontally; outside the combinations between
  two webs the value is zero, an undecorated digon is zero, `n` dots vanish in `nFoam•`;
* the identity web of a sequence is not zero, in `nFoam` and in `nFoam•`; its endomorphisms are the
  combinations of decorated sheets, and on `(n, …, n)` in `nFoam•` the scalars alone;
* the strand `1` has nothing in negative degree, and in `nFoam•` its endomorphisms have the
  degrees and ranks of `H^*(ℙⁿ⁻¹)`;
* the endomorphisms of a strand `a` are the symmetric functions in `a` variables in `nFoam`, and
  `H^*(Gr_a(ℂⁿ))`, with its basis of Schur functions and its graded dimension, in `nFoam•`;
* non-degeneracy: in `nFoam` a web between sequences is not zero and neither is a facet with
  any number of dots, so that `nFoam•` is a proper quotient;
* degrees, and the shift: a dot goes from `1{2}` to `1{0}`, also between formal sums, and is
  non-zero in the bicategories that `nFoam` and `nFoam•` carry;
* horizontal composition of matrices of foams is linear and the sums are direct sums;
* the degrees at all labels, each generator having no degree but its own: dots `2(j + 1)`, cups
  and caps `-ab`, zips and unzips `ab`, seam crossings `0`; they are the values of the weighted
  Euler characteristic; on any sequence the identity web has nothing in negative degree and only
  the scalars in degree `0`;
* the sequences of one length `m` and one sum `N` give the 2-category of the source back: they are
  distinct non-zero objects and every web from them to a sequence of another sum is zero;
* on the strand `1` the endomorphisms of degree zero are the scalars, and so are all those of
  the empty sequence; a zip and an unzip are not zero, and a seam crossing is an isomorphism;
* the 2-morphisms at `foamRel` are the combinations of foams modulo the relations;
* each kind of relation on foams that are not zero: the zigzags of cups, caps, zips and unzips, the
  passage of a cup past a distant merge, the crossings of merges, the dots at a split and on a
  blister, the two ways of cutting a digon, and a zip followed by its unzip;
* the blisters are `0`, `1` and `-1`, a digon is a sum of shifted identities, the seam crossing and
  its reverse are inverse, the dot of a thin edge is a root of the polynomial of the thick edge
  beside it, and in `nFoam•` an `a`-facet carries no Schur function with a part above `n - a`.
-/

namespace FoamCat.NFoamTest

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory FoamTwoCategory FoamHomogeneous

universe u

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The object of a sequence. -/
abbrev seq (v : Bool) (l : List (Fin (n + 1))) : FoamTwoCategory k n v := obj (some l)

/-- The zero object. -/
abbrev zeroObj (v : Bool) : FoamTwoCategory k n v := obj none

/-! ### Objects -/

theorem object_labels : ∃ o : FoamObject 2, eraseObject o = some [2] :=
  ⟨some [2], rfl⟩

theorem eraseObject_values :
    eraseObject (n := 2) (some [0, 2, 0, 1]) = some [2, 1] ∧
      eraseObject (n := 2) (some [0, 0]) = some [] ∧ eraseObject (n := 2) none = none ∧
      (some [0] : FoamObject 2) ≠ some [] := by
  decide

/-- Sequences that differ by zeros are joined by a web without vertices, with inverse the web
without vertices. -/
theorem zeros_invisible (v : Bool) :
    ∃ (f : (seq v [1, 0, 1] : FoamTwoCategory k 2 v) ⟶ seq v [1, 1])
      (g : (seq v [1, 1] : FoamTwoCategory k 2 v) ⟶ seq v [1, 0, 1]),
      f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ :=
  ⟨web [] rfl, web [] rfl, word_injective rfl, word_injective rfl⟩

/-- Two sequences are joined by inverse webs exactly when they agree up to zeros. -/
theorem zeros_inserted (v : Bool) (l l' : List (Fin (n + 1))) :
    (∃ (f : (seq v l : FoamTwoCategory k n v) ⟶ seq v l') (g : seq v l' ⟶ seq v l),
      f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _) ↔ l.filter (· ≠ 0) = l'.filter (· ≠ 0) := by
  have e (l : List (Fin (n + 1))) :
      eraseZeros (l.map Fin.val) = (l.filter (· ≠ 0)).map Fin.val := by
    rw [eraseZeros, List.filter_map]
    exact congrArg _ (List.filter_congr fun i _ =>
      decide_eq_decide.2 (not_congr Fin.val_eq_zero_iff))
  have key : eraseObject (some l) = eraseObject (some l') ↔
      l.filter (· ≠ 0) = l'.filter (· ≠ 0) := by
    simp only [eraseObject, Option.map_some, Option.some_inj, e,
      (List.map_injective_iff.2 Fin.val_injective).eq_iff]
  rw [← key]
  refine ⟨fun ⟨f, g, h, _⟩ => ?_, fun h =>
    ⟨web [] h, web [] h.symm, word_injective rfl, word_injective rfl⟩⟩
  have hw : word g ++ word f = [] := congrArg word h
  have hf := wordAct_word f
  rw [(List.append_eq_nil_iff.1 hw).2] at hf
  exact hf.resolve_right (Option.some_ne_none _)

/-- Every web from a sequence to one with another sum is zero. -/
theorem zero_between_sums (v : Bool) (f : (seq v [1] : FoamTwoCategory k 2 v) ⟶ seq v [2]) :
    Limits.IsZero f :=
  isZero_of_wordAct ((wordAct_word f).resolve_left fun h =>
    absurd (sum_eq_of_wordAct_webAct (l := [1]) (l' := [2]) h) (by decide))

/-- The 2-category of the source for sequences of length `m`: these are objects, one for each
sequence, other than the zero object, and the webs between sequences of different sums are zero. -/
theorem source_recovered (v : Bool) (m : ℕ) :
    Function.Injective (fun a : Fin m → Fin (n + 1) =>
        (seq v (List.ofFn a) : FoamTwoCategory k n v)) ∧
      (∀ a : Fin m → Fin (n + 1), (seq v (List.ofFn a) : FoamTwoCategory k n v) ≠ zeroObj v) ∧
      ∀ (a b : Fin m → Fin (n + 1))
        (f : (seq v (List.ofFn a) : FoamTwoCategory k n v) ⟶ seq v (List.ofFn b)),
        ∑ i, (b i : ℕ) ≠ ∑ i, (a i : ℕ) → Limits.IsZero f := by
  refine ⟨fun a b h => List.ofFn_injective (Option.some.inj h),
    fun a h => Option.some_ne_none _ h, fun a b f hab => isZero_of_wordAct
      ((wordAct_word f).resolve_left fun hf => hab ?_)⟩
  have e : ∀ l : List ℕ, (eraseZeros l).sum = l.sum := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simpa [eraseZeros_cons_zero] using ih
      · simp [eraseZeros_cons hx.ne', ih]
  have h := sum_eq_of_wordAct_webAct hf
  rw [e, e, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn] at h
  exact h

/-! ### Webs -/

/-- The labels that a word of vertices leads to lie in `{1, …, n}` again and have the same sum. -/
theorem wordAct_sum {l : List ℕ} (hl : ∀ x ∈ l, 0 < x ∧ x ≤ n) :
    ∀ (w : List WebStep) {l' : List ℕ}, wordAct (webAct n) w (some l) = some l' →
      l'.sum = l.sum ∧ ∀ x ∈ l', 0 < x ∧ x ≤ n
  | [], l', h => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, hl⟩
  | s :: w, l', h => by
    rw [wordAct_cons] at h
    cases hm : wordAct (webAct n) w (some l) with
    | none => simp [hm, webAct] at h
    | some m =>
      obtain ⟨h₁, h₂⟩ := wordAct_sum hl w hm
      rw [hm] at h
      obtain ⟨h₃, h₄⟩ := WebTest.webAct_flow h₂ h
      exact ⟨h₃.trans h₁, h₄⟩

/-- A split followed by a merge is the word merge, split. -/
theorem comp_order (v : Bool) :
    word ((web [.split 0 1] rfl : (seq v [2] : FoamTwoCategory k 2 v) ⟶ seq v [1, 1]) ≫
        web [.merge 0] rfl : seq v [2] ⟶ seq v [2]) = [.merge 0, .split 0 1] :=
  rfl

/-- The word of a web is the one given, its last vertex met first. -/
theorem web_order (a b : NFoamDiagrams k 3) (v w : WebStep)
    (_h : wordAct (webAct 3) [v, w] (eraseObject (label a)) = eraseObject (label b))
    (_h' : wordAct (webAct 3) [w, v] (eraseObject (label a)) = eraseObject (label b)) :
    word (web [v, w] (by assumption) : a ⟶ b) = [v, w] :=
  rfl

/-- Two successive vertices make the word with the later one first. -/
theorem web_comp (a b c : NFoamDiagrams k 3) (v w : WebStep)
    (_h₁ : wordAct (webAct 3) [v] (eraseObject (label a)) = eraseObject (label b))
    (_h₂ : wordAct (webAct 3) [w] (eraseObject (label b)) = eraseObject (label c))
    (_h₃ : wordAct (webAct 3) [w, v] (eraseObject (label a)) = eraseObject (label c))
    (_h₄ : wordAct (webAct 3) [v, w] (eraseObject (label a)) = eraseObject (label c)) :
    (web [v] (by assumption) : a ⟶ b) ≫ web [w] (by assumption) = web [w, v] (by assumption) :=
  word_injective rfl

/-- A web is zero exactly when it leaves the labels `{1, …, n}`. -/
theorem isZero_iff {K : Type u} [Field K] [CharZero K] {a b : NFoamDiagrams K n} (f : a ⟶ b) :
    Limits.IsZero f ↔ wordAct (webAct n) (word f) (eraseObject (label a)) = none :=
  ⟨fun h => by
    by_contra hf
    exact NFoamDiagrams.id_ne_zero f hf ((Limits.IsZero.iff_id_eq_zero f).1 h), isZero_of_wordAct⟩

/-- Neighbouring edges `a` and `b` merge exactly when both are non-zero and `a + b ≤ n`: otherwise
it is zero to merge them and to split them again. -/
theorem merge_split_iff {K : Type u} [Field K] [CharZero K] (a b : Fin (n + 1)) :
    (∃ f : (seq false [a, b] : NFoamDiagrams K n) ⟶ seq false [a, b],
        word f = [.split 0 a, .merge 0] ∧ ¬Limits.IsZero f) ↔
      0 < (a : ℕ) ∧ 0 < (b : ℕ) ∧ (a : ℕ) + b ≤ n := by
  have key : wordAct (webAct n) [.split 0 a, .merge 0] (some (eraseZeros [(a : ℕ), b])) =
      some (eraseZeros [(a : ℕ), b]) ↔ 0 < (a : ℕ) ∧ 0 < (b : ℕ) ∧ (a : ℕ) + b ≤ n := by
    by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0 <;> by_cases hab : (a : ℕ) + b ≤ n <;>
      simp [ha, hb, hab, eraseZeros, webAct, WebStep.apply, WebStep.mergeLabels,
        WebStep.splitLabels, Nat.pos_iff_ne_zero]
  exact ⟨fun ⟨f, hf, h⟩ =>
      key.1 (hf ▸ (wordAct_word f).resolve_right fun e => h (isZero_of_wordAct e)),
    fun h => ⟨web _ (key.2 h), rfl, fun h0 =>
      Option.some_ne_none _ ((key.2 h).symm.trans ((isZero_iff _).1 h0))⟩⟩

/-- An edge `c` splits off an edge `a` exactly when `0 < a < c`: otherwise it is zero to split them
and to merge them again. -/
theorem split_merge_iff {K : Type u} [Field K] [CharZero K] (c : Fin (n + 1)) (a : ℕ) :
    (∃ f : (seq false [c] : NFoamDiagrams K n) ⟶ seq false [c],
        word f = [.merge 0, .split 0 a] ∧ ¬Limits.IsZero f) ↔ 0 < a ∧ a < c := by
  have key : wordAct (webAct n) [.merge 0, .split 0 a] (some (eraseZeros [(c : ℕ)])) =
      some (eraseZeros [(c : ℕ)]) ↔ 0 < a ∧ a < c := by
    have := c.isLt
    by_cases hc : (c : ℕ) = 0 <;> by_cases ha : 0 < a ∧ a < c <;>
      simp [hc, ha, eraseZeros, webAct, WebStep.apply, WebStep.mergeLabels, WebStep.splitLabels]
    omega
  exact ⟨fun ⟨f, hf, h⟩ =>
      key.1 (hf ▸ (wordAct_word f).resolve_right fun e => h (isZero_of_wordAct e)),
    fun h => ⟨web _ (key.2 h), rfl, fun h0 =>
      Option.some_ne_none _ ((key.2 h).symm.trans ((isZero_iff _).1 h0))⟩⟩

/-- A merge above the bound, and splits with an edge labelled `0` or with a first edge above the
whole, are zero, whatever the target. -/
theorem zero_webs (v : Bool) (b : FoamTwoCategory k 3 v) :
    (∀ f : seq v [2, 2] ⟶ b, word f = [.merge 0] → Limits.IsZero f) ∧
      (∀ f : seq v [2] ⟶ b, word f = [.split 0 2] → Limits.IsZero f) ∧
      ∀ f : seq v [2] ⟶ b, word f = [.split 0 3] → Limits.IsZero f := by
  refine ⟨?_, ?_, ?_⟩ <;> intro f hf <;> refine isZero_of_wordAct ?_ <;> rw [hf] <;> rfl

/-- A combination and one that is inverse to it modulo the relations give foams that compose to the
identity. -/
theorem comp_eq_id {v : Bool} {a b : FoamTwoCategory k n v} {f g : a ⟶ b} {ρ σ : FoamCell k}
    (hρ : ρ ∈ cellsBetween f g) (hσ : σ ∈ cellsBetween g f)
    (h : ρ * σ - 1 ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (variantRel k n v)
      (eraseObject (label a)) (word f) (word f)) : foam f g ρ ≫ foam g f σ = 𝟙 f :=
  (foam_comp hρ hσ).trans (((foam_eq_foam_iff (mul_mem_cells hρ hσ) (one_mem_cells _ _)).2 h).trans
    (foam_one f))

/-- Combinations inverse modulo the relations give isomorphic webs. -/
theorem nonempty_iso {v : Bool} {a b : FoamTwoCategory k n v} {f g : a ⟶ b}
    {ρ σ : FoamCell k} (hρ : ρ ∈ cellsBetween f g) (hσ : σ ∈ cellsBetween g f)
    (h₁ : ρ * σ - 1 ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (variantRel k n v)
      (eraseObject (label a)) (word f) (word f))
    (h₂ : σ * ρ - 1 ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (variantRel k n v)
      (eraseObject (label a)) (word g) (word g)) : Nonempty (f ≅ g) :=
  ⟨⟨foam f g ρ, foam g f σ, comp_eq_id hρ hσ h₁, comp_eq_id hσ hρ h₂⟩⟩

/-- Exchanging the heights of two distant merges is an isomorphism of webs. -/
theorem interchange_iso :
    let o := (seq false [1, 1, 1, 1] : NFoamDiagrams k 3)
    let p := (seq false [2, 2] : NFoamDiagrams k 3)
    Nonempty ((web [.merge 0, .merge 2] rfl : o ⟶ p) ≅ web [.merge 1, .merge 0] rfl) := by
  intro o p
  have hl : eraseObject (label o) = some [1, 1, 1, 1] := rfl
  obtain ⟨h1, h2⟩ := interchange_mul_interchangeInv (k := k) (n := 3) (u := .merge 1 1)
    (v := .merge 1 1) [] [] [] rfl rfl
  have hg : FreeAlgebra.ι k ([], (⟨[], .interchange (.merge 1 1) [] (.merge 1 1), []⟩ : FoamGen),
      []) ∈ foamCells k 3 (some [1, 1, 1, 1]) [.merge 0, .merge 2] [.merge 1, .merge 0] :=
    layer_mem_cells rfl rfl rfl rfl
  have hg' : FreeAlgebra.ι k ([], (⟨[], .interchangeInv (.merge 1 1) [] (.merge 1 1), []⟩ :
      FoamGen), []) ∈ foamCells k 3 (some [1, 1, 1, 1]) [.merge 1, .merge 0] [.merge 0, .merge 2] :=
    layer_mem_cells rfl rfl rfl rfl
  exact nonempty_iso (n := 3) (v := false) (f := (web [.merge 0, .merge 2] rfl : o ⟶ p))
    (g := web [.merge 1, .merge 0] rfl) hg hg' h1 h2

/-- By the Matveev–Piergallini relations the two ways of splitting `3` into three strands are
isomorphic webs. -/
theorem seam_iso :
    let o := (seq false [3] : NFoamDiagrams k 3)
    let p := (seq false [1, 1, 1] : NFoamDiagrams k 3)
    Nonempty ((web [.split 0 1, .split 0 2] rfl : o ⟶ p) ≅ web [.split 1 1, .split 0 1] rfl) := by
  intro o p
  exact nonempty_iso (n := 3) (v := false)
    (f := (web [.split 0 1, .split 0 2] rfl : o ⟶ p)) (g := web [.split 1 1, .split 0 1] rfl)
    (pieceCell_assoc_mem (k := k) (n := 3) [] 1 1 1 [])
    (pieceCell_coassoc_mem (k := k) (n := 3) [] 1 1 1 [])
    (assoc_mul_coassoc (k := k) (n := 3) [] 1 1 1 [] le_rfl)
    (coassoc_mul_assoc (k := k) (n := 3) [] 1 1 1 [] le_rfl)

/-- By isotopy the same holds for the two ways of merging three strands into `3`. -/
theorem merge_seam_iso :
    let o := (seq false [1, 1, 1] : NFoamDiagrams k 3)
    let p := (seq false [3] : NFoamDiagrams k 3)
    Nonempty ((web [.merge 0, .merge 0] rfl : o ⟶ p) ≅ web [.merge 0, .merge 1] rfl) := by
  intro o p
  exact nonempty_iso (n := 3) (v := false)
    (f := (web [.merge 0, .merge 0] rfl : o ⟶ p)) (g := web [.merge 0, .merge 1] rfl)
    (mergeCoassoc_mem (k := k) (n := 3) [] 1 1 1 [] le_rfl)
    (mergeAssoc_mem (k := k) (n := 3) [] 1 1 1 [] le_rfl)
    (mergeCoassoc_mul_mergeAssoc (k := k) (n := 3) [] 1 1 1 [] le_rfl)
    (mergeAssoc_mul_mergeCoassoc (k := k) (n := 3) [] 1 1 1 [] le_rfl)

/-- An edge `n` and an edge `c < n` in front of it are isomorphic to the ladder of two rungs
`n - c`; for `c = 1` this is the web isomorphism of p. 178 of the source. -/
theorem top_edge_iso {K : Type u} [Field K] {c : ℕ} (hc : c < n) (x : NFoamDiagrams K n)
    (hx : eraseObject (label x) = some [n, c]) :
    ∃ h, Nonempty ((web [.merge 0, .split 1 (n - c), .merge 1, .split 0 c] h : x ⟶ x) ≅ 𝟙 x) :=
  FurtherTheory.ThickWebs.nonempty_topLadder_iso (A := []) (B := []) hc hx

/-! ### The zero object -/

/-- Every web out of the zero object or into it is a zero 1-morphism: its only 2-morphism to
itself is zero. -/
theorem none_zero (v : Bool) (a b : FoamTwoCategory k n v) (f : a ⟶ b)
    (h : eraseObject (label a) = none ∨ eraseObject (label b) = none) : 𝟙 f = 0 := by
  refine (Limits.IsZero.iff_id_eq_zero f).1 (isZero_of_wordAct ?_)
  rcases h with ha | hb
  · rw [ha]
    exact wordAct_webAct_none _
  · exact (wordAct_word f).elim (·.trans hb) id

/-- `none` is a zero object of the pre-additive 2-categories: there is one 1-morphism from each
object to it and one from it to each object, up to a unique isomorphism. -/
theorem none_isZeroObject (v : Bool) (a : FoamTwoCategory k n v) :
    Nonempty ((a ⟶ zeroObj v) ≌ Discrete PUnit.{1}) ∧
      Nonempty (((zeroObj v : FoamTwoCategory k n v) ⟶ a) ≌ Discrete PUnit.{1}) := by
  have key {b c : FoamTwoCategory k n v} (h : eraseObject (label b) = none ∨
      eraseObject (label c) = none) (f : b ⟶ c) : Limits.IsZero f :=
    (Limits.IsZero.iff_id_eq_zero f).2 (none_zero v b c f h)
  obtain ⟨w, hw⟩ := exists_wordAct_eq_none n (eraseObject (label a))
  obtain ⟨f, -⟩ := exists_word_eq (a := (zeroObj v : FoamTwoCategory k n v)) (b := a) [] (.inr rfl)
  exact ⟨(equiv_punit_iff_unique _).2 ⟨⟨web w hw⟩, fun f g => (key (.inr rfl) f).unique_to g⟩,
    (equiv_punit_iff_unique _).2 ⟨⟨f⟩, fun f g => (key (.inl rfl) f).unique_to g⟩⟩

/-- No other object is a zero object: the only one is `none`. -/
theorem zero_object_unique {K : Type u} [Field K] [CharZero K] (z : NFoamDiagrams K n)
    (hz : Nonempty ((z ⟶ z) ≌ Discrete PUnit.{1})) : z = zeroObj false := by
  obtain ⟨u⟩ := ((equiv_punit_iff_unique _).1 hz).2 (𝟙 z) (𝟙 z)
  by_contra hne
  exact NFoamDiagrams.id_ne_zero (𝟙 z) (fun e => hne (Option.map_eq_none_iff.1 e))
    ((u.uniq _).trans (u.uniq _).symm)

/-- Between any two objects there is a web that is zero, and every composite through the zero object
is isomorphic to it. -/
theorem exists_zero_web (v : Bool) (a b : FoamTwoCategory k n v) :
    ∃ f : a ⟶ b, Limits.IsZero f ∧
      ∀ (g : a ⟶ zeroObj v) (h : zeroObj v ⟶ b), Nonempty (g ≫ h ≅ f) := by
  obtain ⟨w, hw⟩ := exists_wordAct_eq_none n (eraseObject (label a))
  obtain ⟨f, rfl⟩ := exists_word_eq (b := b) w (.inr hw)
  refine ⟨f, isZero_of_wordAct hw, fun g h => ⟨Limits.IsZero.iso ?_ (isZero_of_wordAct hw)⟩⟩
  rw [Limits.IsZero.iff_id_eq_zero, ← id_whiskerRight, none_zero v _ _ g (.inr rfl),
    ← foam_zero g g, foam_whiskerRight h (zero_mem _), map_zero, foam_zero]

/-- Merging `1, 1` above the bound `n = 1` is a zero 1-morphism, to the zero object and to every
other. -/
theorem merge_out_of_range (b : NFoamDiagrams k 1) :
    ∃ f : (seq false [1, 1] : NFoamDiagrams k 1) ⟶ b, word f = [.merge 0] ∧ 𝟙 f = 0 := by
  obtain ⟨f, hf⟩ := exists_word_eq (a := (seq false [1, 1] : NFoamDiagrams k 1)) (b := b)
    [.merge 0] (.inr rfl)
  exact ⟨f, hf, (Limits.IsZero.iff_id_eq_zero f).1 (isZero_of_wordAct (by rw [hf]; rfl))⟩

/-- In `nFoam` the object `none` is a zero object: there are 1-morphisms to it and from it, and
every one of them is a zero object of its category of 1-morphisms. -/
theorem sums_zero_object (a z : NFoam k n) (hz : eraseObject (label (underObj z)) = none) :
    (Nonempty (a ⟶ z) ∧ ∀ F : a ⟶ z, Limits.IsZero F) ∧
      (Nonempty (z ⟶ a) ∧ ∀ F : z ⟶ a, Limits.IsZero F) := by
  have key (x y : NFoam k n) (F : x ⟶ y) (h : eraseObject (label (underObj x)) = none ∨
      eraseObject (label (underObj y)) = none) : Limits.IsZero F := by
    refine (Limits.IsZero.iff_id_eq_zero F).2 (funext fun p => funext fun q => Subtype.ext ?_)
    change ((𝟙 F : F ⟶ F) p q).1 = 0
    rw [← Category.id_comp ((𝟙 F : F ⟶ F) p q).1, none_zero _ _ _ (F.X p).1 h, Limits.zero_comp]
  exact ⟨⟨⟨⟨PEmpty, fun p => p.elim⟩⟩, fun F => key a z F (.inr hz)⟩,
    ⟨⟨PEmpty, fun p => p.elim⟩⟩, fun F => key z a F (.inl hz)⟩

/-- In `nFoam` any two objects are joined by a zero 1-morphism, and every composite through the
zero object is isomorphic to it. -/
theorem sums_zero_between (a b z : NFoam k n) (hz : eraseObject (label (underObj z)) = none) :
    ∃ F : a ⟶ b, Limits.IsZero F ∧
      ∀ (G : a ⟶ z) (H : z ⟶ b), Nonempty (G ≫ H ≅ F) := by
  let F : a ⟶ b := ⟨PEmpty, fun p => p.elim⟩
  have hF : Limits.IsZero F :=
    (Limits.IsZero.iff_id_eq_zero F).2 (funext fun p => p.elim)
  refine ⟨F, hF, fun G H => ⟨Limits.IsZero.iso ?_ hF⟩⟩
  rw [Limits.IsZero.iff_id_eq_zero, ← id_whiskerRight,
    (Limits.IsZero.iff_id_eq_zero G).1 ((sums_zero_object a z hz).1.2 G), zero_whiskerRight]

/-! ### Foams -/

/-- The empty foam is the identity. -/
theorem foam_identity (a b : NFoamDiagrams k n) (f : a ⟶ b) : foam f f 1 = 𝟙 f :=
  foam_one f

/-- Vertical composition glues one foam on top of another. -/
theorem foam_stack {v : Bool} {a b : FoamTwoCategory k n v} {f g h : a ⟶ b} {ρ σ : FoamCell k}
    (hρ : ρ ∈ cellsBetween f g) (hσ : σ ∈ cellsBetween g h) :
    foam f g ρ ≫ foam g h σ = foam f h (ρ * σ) :=
  foam_comp hρ hσ

/-- Horizontal composition glues the webs `e`, met first, and `e'`, met last, times an interval to
the sides of a foam. -/
theorem foam_beside {v : Bool} {a b c d : FoamTwoCategory k n v} (e : a ⟶ b) {f g : b ⟶ c}
    (e' : c ⟶ d) {ρ : FoamCell k} (hρ : ρ ∈ cellsBetween f g) :
    e ◁ (foam f g ρ ▷ e') =
      foam (e ≫ f ≫ e') (e ≫ g ≫ e') (whisk k (word e') (word e) ρ) := by
  have h : whisk k (word e') [] ρ ∈ cellsBetween (f ≫ e') (g ≫ e') :=
    Hom₂.whisk_mem_cells_of_eq (word e') [] rfl (List.append_nil _) (List.append_nil _) hρ
  rw [foam_whiskerRight _ hρ, whiskerLeft_foam _ h, whisk_whisk]
  simp

/-- At the relations `foamRel` the source's 2-category is recovered: the webs between two objects
are exactly the words between their erased sequences and those that leave the labels, which are zero
(`isZero_iff`), and the 2-morphisms between two webs exactly the combinations of foams between them
modulo the isotopies and local relations. -/
theorem diagrams_eq_source (a b : NFoamDiagrams k n) :
    Function.Bijective (fun f : a ⟶ b =>
      (⟨word f, wordAct_word f⟩ :
        {w // wordAct (webAct n) w (eraseObject (label a)) = eraseObject (label b) ∨
          wordAct (webAct n) w (eraseObject (label a)) = none})) ∧
      ∀ f g : a ⟶ b, (∀ η : f ⟶ g, ∃ ρ ∈ cellsBetween f g, η = foam f g ρ) ∧
        ∀ ρ ∈ cellsBetween f g, ∀ σ ∈ cellsBetween f g,
          (foam f g ρ = foam f g σ ↔ ρ - σ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom
            FoamGen.cod (foamRel k n) (eraseObject (label a)) (word f) (word g)) :=
  ⟨⟨fun _ _ h => word_injective (congrArg Subtype.val h), fun w =>
      (exists_word_eq w.1 w.2).imp fun _ h => Subtype.ext h⟩,
    fun _ _ => ⟨exists_foam, fun _ hρ _ hσ => foam_eq_foam_iff hρ hσ⟩⟩

/-- Out of the empty sequence the only foams are multiples of the empty foam. -/
theorem cells_empty {y : List WebStep} {ρ : FoamCell k}
    (h : ρ ∈ foamCells k n (some []) [] y) :
    ρ ∈ Submodule.span k ({1} : Set (FoamCell k)) ∧ (y ≠ [] → ρ = 0) :=
  FurtherTheory.EmptyWeb.cells_empty h

/-- The value that sends every generator to `0`. -/
noncomputable def constPart : FoamCell k →ₐ[k] k := FreeAlgebra.lift k fun _ => (0 : k)

/-- The empty sequence is not a zero object, in `nFoam` or in `nFoam•`. -/
theorem empty_not_zero [Nontrivial k] :
    𝟙 (𝟙 (seq false [] : NFoamDiagrams k n)) ≠ 0 ∧
      𝟙 (𝟙 (seq true [] : NFoamBulletDiagrams k n)) ≠ 0 := by
  have key : ∀ v : Bool, (∀ o x y, variantRel k n v o x y ⊆ bulletFoamRel k n o x y) →
      𝟙 (𝟙 (seq v [] : FoamTwoCategory k n v)) ≠ 0 := by
    intro v hR h
    rw [← foam_one, ← foam_zero, foam_eq_foam_iff (one_mem_cells _ _) (zero_mem _), sub_zero] at h
    simpa using congrArg constPart (FurtherTheory.EmptyWeb.eq_zero_of_mem_ideal hR h)
  exact ⟨key _ fun o x y => Set.subset_union_left, key _ fun o x y => le_rfl⟩

/-- On a sequence of zeros the identity web has the scalars alone as endomorphisms. -/
theorem end_empty (a : NFoamDiagrams k n) (ha : eraseObject (label a) = some []) (η : 𝟙 a ⟶ 𝟙 a) :
    ∃ c : k, η = c • 𝟙 (𝟙 a) := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_foam η
  rw [cellsBetween, word_id, ha] at hρ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (cells_empty hρ).1
  exact ⟨c, (foam_smul c (one_mem_cells _ _)).trans (congrArg (c • ·) (foam_one _))⟩

/-- A cup alone is no foam between empty webs, and gives zero. -/
theorem foam_outside [Nontrivial k] :
    let f : (seq false [] : NFoamDiagrams k 2) ⟶ seq false [] := 𝟙 _
    foam f f (FreeAlgebra.ι k ([], ⟨[], .cup 1 1, []⟩, [])) = 0 ∧ foam f f 1 ≠ 0 := by
  intro f
  refine ⟨foam_eq_zero_of_notMem fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (cells_empty (n := 2) h).1
    have h0 := congrArg constPart hc
    simp [constPart] at h0
    subst h0
    have h1 := congrArg (FreeAlgebra.lift k fun _ => (1 : k)) hc
    simp at h1
  · exact empty_not_zero.1 ((foam_one _).symm.trans h)

/-- In `nFoam` a `1`-facet with any number of dots is not zero. -/
theorem dots_ne_zero {K : Type u} [Field K] [CharZero K] (d : ℕ) (a : NFoamDiagrams K n) :
    eraseObject (label a) = some [1] →
      foam (𝟙 a) (𝟙 a) (pieceCell K [] (.dot 1 0) [] ^ d) ≠ 0 := fun ha => by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have e : facetDecor K [] 1 [] (MvPolynomial.monomial (Finsupp.single 0 d) 1) =
      pieceCell K [] (.dot 1 0) [] ^ d := by
    rw [facetDecor, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl, one_smul]
    simp [List.finRange_succ]
  rw [← e]
  refine NFoamDiagrams.foam_facetDecor_ne_zero (by simp [MvPolynomial.monomial_eq_zero]) ?_ ha
  intro i hi
  exact NFoamDiagrams.le_of_mem_eraseObject ha (by simpa using hi)

/-- In `nFoam` the decoration of a `2`-facet by `e₁` is not zero. -/
theorem top_facet_ne_zero {K : Type u} [Field K] [CharZero K] (a : NFoamDiagrams K 2) :
    eraseObject (label a) = some [2] →
      foam (𝟙 a) (𝟙 a) (facetDecor K [] 2 [] (MvPolynomial.X 0)) ≠ 0 := fun ha => by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  exact NFoamDiagrams.foam_facetDecor_ne_zero (MvPolynomial.X_ne_zero _) (by simp) ha

/-- A digon of two `1`-facets without dots is zero. -/
theorem digon_zero :
    let a : NFoamDiagrams ℤ 2 := obj (some [2])
    foam (𝟙 a) (𝟙 a) (pieceCell ℤ [] (.cup 1 1) [] * pieceCell ℤ [] (.cap 1 1) []) = 0 := by
  intro a
  have hm : pieceCell ℤ [] (.cup 1 1) [] * pieceCell ℤ [] (.cap 1 1) [] ∈
      cellsBetween (𝟙 a) (𝟙 a) :=
    mul_mem_cells (pieceCell_cup_mem (k := ℤ) (n := 2) [] 1 1 [] le_rfl)
      (pieceCell_cap_mem (k := ℤ) (n := 2) [] 1 1 [] le_rfl)
  exact ((foam_eq_foam_iff hm (zero_mem _)).2
    (blister_eq_zero (k := ℤ) (n := 2) [] [] le_rfl)).trans (foam_zero _ _)

/-- On a `2`-facet the blister is `0` without dots, the identity with a dot in front and minus the
identity with a dot at the back, and the identity of the digon is the difference of the two dotted
composites of cap and cup. -/
theorem blister_values :
    let x : NFoamDiagrams k 2 := seq false [2]
    let g : x ⟶ x := web [.merge 0, .split 0 1] rfl
    let cup := foam (𝟙 x) g (pieceCell k [] (.cup 1 1) [])
    let cap := foam g (𝟙 x) (pieceCell k [] (.cap 1 1) [])
    let front := foam g g (whisk k [.merge 0] [.split 0 1] (pieceCell k [1] (.dot 1 0) []))
    let back := foam g g (whisk k [.merge 0] [.split 0 1] (pieceCell k [] (.dot 1 0) [1]))
    cup ≫ cap = 0 ∧ cup ≫ front ≫ cap = 𝟙 (𝟙 x) ∧ cup ≫ back ≫ cap = -𝟙 (𝟙 x) ∧
      𝟙 g = front ≫ cap ≫ cup - cap ≫ cup ≫ back := by
  intro x g cup cap front back
  have hC : pieceCell k [] (.cup 1 1) [] ∈ cellsBetween (𝟙 x) g :=
    pieceCell_cup_mem (k := k) (n := 2) [] 1 1 [] le_rfl
  have hK : pieceCell k [] (.cap 1 1) [] ∈ cellsBetween g (𝟙 x) :=
    pieceCell_cap_mem (k := k) (n := 2) [] 1 1 [] le_rfl
  have hF : digonDot [] [] k ∈ cellsBetween g g := digonDot_mem (k := k) (n := 2) [] []
  have hB : digonDotBack [] [] k ∈ cellsBetween g g := digonDotBack_mem (k := k) (n := 2) [] []
  have key : ∀ {p q : x ⟶ x} {ρ σ : FoamCell k}, ρ ∈ cellsBetween p q → σ ∈ cellsBetween p q →
      FoamEq k 2 (some [2]) (word p) (word q) ρ σ → foam p q ρ = foam p q σ :=
    fun hρ hσ h => (foam_eq_foam_iff hρ hσ).2 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [foam_comp hC hK, ← foam_zero (𝟙 x) (𝟙 x)]
    exact key (mul_mem_cells hC hK) (zero_mem _) (blister_eq_zero (k := k) [] [] le_rfl)
  · show cup ≫ foam g g (digonDot [] [] k) ≫ cap = _
    rw [foam_comp hF hK, foam_comp hC (mul_mem_cells hF hK), ← foam_one, ← mul_assoc]
    exact key (mul_mem_cells (mul_mem_cells hC hF) hK) (one_mem_cells _ _)
      (blister_dot (k := k) [] [] le_rfl)
  · show cup ≫ foam g g (digonDotBack [] [] k) ≫ cap = _
    have e : -𝟙 (𝟙 x) = foam (𝟙 x) (𝟙 x) (-1 : FoamCell k) := by
      rw [← neg_one_smul k (1 : FoamCell k), foam_smul _ (one_mem_cells _ _), foam_one,
        neg_one_smul]
    rw [e, foam_comp hB hK, foam_comp hC (mul_mem_cells hB hK), ← mul_assoc]
    exact key (mul_mem_cells (mul_mem_cells hC hB) hK) (neg_mem (one_mem_cells _ _))
      (blister_dotBack (k := k) [] [] le_rfl)
  · show _ = foam g g (digonDot [] [] k) ≫ cap ≫ cup - cap ≫ cup ≫ foam g g (digonDotBack [] [] k)
    rw [foam_comp hK hC, foam_comp hF (mul_mem_cells hK hC), foam_comp hC hB,
      foam_comp hK (mul_mem_cells hC hB), sub_eq_add_neg, ← neg_one_smul k
        (foam g g (pieceCell k [] (.cap 1 1) [] *
          (pieceCell k [] (.cup 1 1) [] * digonDotBack [] [] k))),
      ← foam_smul (-1) (mul_mem_cells hK (mul_mem_cells hC hB)), ← foam_add (f := g) (g := g)
        (mul_mem_cells hF (mul_mem_cells hK hC))
        (Submodule.smul_mem _ _ (mul_mem_cells hK (mul_mem_cells hC hB))), ← foam_one]
    refine key (one_mem_cells _ _) (add_mem (mul_mem_cells hF (mul_mem_cells hK hC))
      (Submodule.smul_mem _ _ (mul_mem_cells hK (mul_mem_cells hC hB)))) ?_
    have e : FoamEq k 2 (some [2]) (word g) (word g) 1
        (digonDot [] [] k * pieceCell k [] (.cap 1 1) [] * pieceCell k [] (.cup 1 1) [] -
          pieceCell k [] (.cap 1 1) [] * pieceCell k [] (.cup 1 1) [] * digonDotBack [] [] k) :=
      digon_eq (k := k) (n := 2) [] [] le_rfl
    simpa [mul_assoc, sub_eq_add_neg] using e

/-- The seam crossing and its reverse are inverse 2-morphisms of degree zero. -/
theorem seam_relations :
    let o := (seq false [3] : NFoamDiagrams k 3)
    let p := (seq false [1, 1, 1] : NFoamDiagrams k 3)
    let f : o ⟶ p := web [.split 0 1, .split 0 2] rfl
    let g : o ⟶ p := web [.split 1 1, .split 0 1] rfl
    foam f g (pieceCell k [] (.assoc 1 1 1) []) ≫ foam g f (pieceCell k [] (.coassoc 1 1 1) []) =
        𝟙 f ∧
      foam g f (pieceCell k [] (.coassoc 1 1 1) []) ≫ foam f g (pieceCell k [] (.assoc 1 1 1) []) =
        𝟙 g ∧
      foam f g (pieceCell k [] (.assoc 1 1 1) []) ∈ Grading.deg f g 0 := by
  intro o p f g
  have h₁ : pieceCell k [] (.assoc 1 1 1) [] ∈ cellsBetween f g :=
    pieceCell_assoc_mem (k := k) (n := 3) [] 1 1 1 []
  have h₂ : pieceCell k [] (.coassoc 1 1 1) [] ∈ cellsBetween g f :=
    pieceCell_coassoc_mem (k := k) (n := 3) [] 1 1 1 []
  exact ⟨comp_eq_id h₁ h₂ (assoc_mul_coassoc (k := k) (n := 3) [] 1 1 1 [] le_rfl),
    comp_eq_id h₂ h₁ (coassoc_mul_assoc (k := k) (n := 3) [] 1 1 1 [] le_rfl),
    NFoamDiagrams.foam_mem_deg (isDeg_pieceCell [] (.assoc 1 1 1) []).mem⟩

/-- Where an edge `a + 1` splits into `a` and `1`, the dot of the thin edge is a root of the
polynomial whose coefficients are the elementary symmetric functions of the thick edge. For
`a + 1 = n` and a thick edge on which these vanish, `n` dots are zero, the relation of `nFoam•`. -/
theorem dots_beside_facet (a : ℕ) (x y : NFoamDiagrams k n)
    (hx : eraseObject (label x) = some [a + 1]) (f : x ⟶ y) (hf : word f = splitWord [] a 1) :
    ∑ d ∈ Finset.range (a + 2), (-1 : k) ^ d • foam f f
      (whisk k (word f) [] (facetDecor k [] (a + 1) [] (elemSymm k (a + 1) (a + 1 - d))) *
        whisk k [] (word f) (pieceCell k [a] (.dot 1 0) [] ^ d)) = 0 := by
  have ho : eraseObject (label x) = some (eraseZeros ([] ++ [a + 1] ++ [])) := by
    simp [hx, eraseZeros]
  have hm (d : ℕ) :
      whisk k (word f) [] (facetDecor k [] (a + 1) [] (elemSymm k (a + 1) (a + 1 - d))) *
        whisk k [] (word f) (pieceCell k [a] (.dot 1 0) [] ^ d) ∈ cellsBetween f f := by
    rw [cellsBetween, ho, hf]
    exact mul_mem_cells (y := splitWord [] a 1)
      (whisk_mem _ _ (facetDecor_mem [] (a + 1) [] _) rfl (by simp) (by simp))
      (whisk_mem _ _ (pow_mem_cells (pieceCell_dot_mem (k := k) (n := n) [a] 1 0 []) d)
        (wordAct_splitWord [] a 1 []) (by simp) (by simp))
  rw [← FurtherTheory.foam_sum_smul _ _ hm, ← foam_zero, foam_eq_foam_iff
    (sum_mem fun d _ => Submodule.smul_mem _ _ (hm d)) (zero_mem _), ho, hf]
  exact FurtherTheory.sum_dots_split a [] []

/-! ### The relations one by one

Each relation is tested on foams that are not zero. -/

/-- The foam of a difference is the difference of the foams. -/
theorem foam_sub {k : Type u} [CommRing k] {n : ℕ} {v : Bool} {a b : FoamTwoCategory k n v}
    {f g : a ⟶ b} {ρ σ : FoamCell k} (hρ : ρ ∈ cellsBetween f g) (hσ : σ ∈ cellsBetween f g) :
    foam f g (ρ - σ) = foam f g ρ - foam f g σ := by
  rw [eq_sub_iff_add_eq, ← foam_add (sub_mem hρ hσ) hσ, sub_add_cancel]

/-- Isotopy: cup and unzip, zip and cap make a merge and a split adjoint on both sides. -/
theorem merge_split_zigzags {K : Type u} [Field K] [CharZero K] :
    let x : NFoamDiagrams K 2 := seq false [1, 1]
    let y : NFoamDiagrams K 2 := seq false [2]
    let m : x ⟶ y := web [.merge 0] rfl
    let s : y ⟶ x := web [.split 0 1] rfl
    let cup : 𝟙 y ⟶ s ≫ m := foam _ _ (pieceCell K [] (.cup 1 1) [])
    let cap : s ≫ m ⟶ 𝟙 y := foam _ _ (pieceCell K [] (.cap 1 1) [])
    let zip : 𝟙 x ⟶ m ≫ s := foam _ _ (pieceCell K [] (.zip 1 1) [])
    let unzip : m ≫ s ⟶ 𝟙 x := foam _ _ (pieceCell K [] (.unzip 1 1) [])
    ((m ◁ cup :) ≫ (unzip ▷ m :) : m ⟶ m) = 𝟙 m ∧ ((cup ▷ s :) ≫ (s ◁ unzip :) : s ⟶ s) = 𝟙 s ∧
      ((zip ▷ m :) ≫ (m ◁ cap :) : m ⟶ m) = 𝟙 m ∧ ((s ◁ zip :) ≫ (cap ▷ s :) : s ⟶ s) = 𝟙 s ∧
      𝟙 m ≠ 0 := by
  intro x y m s cup cap zip unzip
  have hs := isWebAdjoint_split (k := K) (n := 2) [] 1 1 [] le_rfl
  have hm := isWebAdjoint_merge (k := K) (n := 2) [] 1 1 [] le_rfl
  have hC : pieceCell K [] (.cup 1 1) [] ∈ cellsBetween (𝟙 y) (s ≫ m) := hs.unit_mem
  have hU : pieceCell K [] (.unzip 1 1) [] ∈ cellsBetween (m ≫ s) (𝟙 x) := hs.counit_mem
  have hZ : pieceCell K [] (.zip 1 1) [] ∈ cellsBetween (𝟙 x) (m ≫ s) := hm.unit_mem
  have hK : pieceCell K [] (.cap 1 1) [] ∈ cellsBetween (s ≫ m) (𝟙 y) := hm.counit_mem
  refine ⟨?_, ?_, ?_, ?_, NFoamDiagrams.id_ne_zero m (Option.some_ne_none _)⟩
  · rw [whiskerLeft_foam m hC, foam_whiskerRight m hU]
    exact comp_eq_id (f := m) (g := m ≫ s ≫ m) (whisk_mem [] [.merge 0] hs.unit_mem rfl rfl rfl)
      (whisk_mem [.merge 0] [] hs.counit_mem rfl rfl rfl) hs.zigzag_right
  · rw [whiskerLeft_foam s hU, foam_whiskerRight s hC]
    exact comp_eq_id (f := s) (g := s ≫ m ≫ s) (whisk_mem [.split 0 1] [] hs.unit_mem rfl rfl rfl)
      (whisk_mem [] [.split 0 1] hs.counit_mem rfl rfl rfl) hs.zigzag_left
  · rw [whiskerLeft_foam m hK, foam_whiskerRight m hZ]
    exact comp_eq_id (f := m) (g := m ≫ s ≫ m) (whisk_mem [.merge 0] [] hm.unit_mem rfl rfl rfl)
      (whisk_mem [] [.merge 0] hm.counit_mem rfl rfl rfl) hm.zigzag_left
  · rw [whiskerLeft_foam s hZ, foam_whiskerRight s hK]
    exact comp_eq_id (f := s) (g := s ≫ m ≫ s) (whisk_mem [] [.split 0 1] hm.unit_mem rfl rfl rfl)
      (whisk_mem [.split 0 1] [] hm.counit_mem rfl rfl rfl) hm.zigzag_right

/-- Isotopy: a cup over a distant strand passes a merge that changes heights with its digon. -/
theorem cup_slides_past_merge {K : Type u} [Field K] [CharZero K] :
    let x : NFoamDiagrams K 2 := seq false [1, 1, 2]
    let y : NFoamDiagrams K 2 := seq false [2, 2]
    let m : x ⟶ y := web [.merge 0] rfl
    let f : x ⟶ x := web [.merge 2, .split 2 1] rfl
    let g : y ⟶ y := web [.merge 1, .split 1 1] rfl
    let below : 𝟙 x ⟶ f := foam _ _ (pieceCell K [1, 1] (.cup 1 1) [])
    let above : 𝟙 y ⟶ g := foam _ _ (pieceCell K [2] (.cup 1 1) [])
    let exchange : f ≫ m ⟶ m ≫ g :=
      foam _ _ (slideLeftVertex K 2 [] (.merge 1 1) [] [] [.merge 0, .split 0 1] [2])
    (below ▷ m ≫ exchange : m ⟶ m ≫ g) = m ◁ above ∧ m ◁ above ≠ 0 := by
  intro x y m f g below above exchange
  have hw : (Vertex.merge 1 1).Fits 2 := ⟨one_pos, one_pos, le_rfl⟩
  have hx : eraseObject (label x) = some [1, 1, 2] := rfl
  have hy : eraseObject (label y) = some [2, 2] := rfl
  have h1 : pieceCell K [1, 1] (.cup 1 1) [] ∈ cellsBetween (𝟙 x) f := by
    rw [cellsBetween, hx]
    exact pieceCell_cup_mem (k := K) (n := 2) [1, 1] 1 1 [] le_rfl
  have h2 : pieceCell K [2] (.cup 1 1) [] ∈ cellsBetween (𝟙 y) g := by
    rw [cellsBetween, hy]
    exact pieceCell_cup_mem (k := K) (n := 2) [2] 1 1 [] le_rfl
  have h3 : slideLeftVertex K 2 [] (.merge 1 1) [] [] [.merge 0, .split 0 1] [2] ∈
      cellsBetween (f ≫ m) (m ≫ g) := by
    have h := slideLeftVertex_mem (k := K) (n := 2) [] (.merge 1 1) [] []
      (z := [.merge 0, .split 0 1]) (s := [2]) (t := [2]) hw rfl
    rw [cellsBetween, hx]
    exact h
  refine ⟨?_, fun h => ?_⟩
  · rw [foam_whiskerRight m h1, whiskerLeft_foam m h2]
    refine (foam_comp (f := m) (g := f ≫ m) (h := m ≫ g)
      (whisk_mem [.merge 0] [] h1 rfl rfl rfl) h3).trans ?_
    refine (foam_eq_foam_iff (mul_mem_cells (whisk_mem [.merge 0] [] h1 rfl rfl rfl) h3)
      (whisk_mem [] [.merge 0] h2 rfl rfl rfl)).2 ?_
    have h := slideLeftVertex_piece (k := K) (n := 2) [] (.merge 1 1) [] [] (π := .cup 1 1)
      (p := [2]) hw rfl rfl
    have e (L : List ℕ) (hL : L = [1, 1] ∨ L = [2]) (u v : List WebStep) :
        whisk K u v (pieceCell K L (.cup 1 1) []) = FreeAlgebra.ι K (u, ⟨L, .cup 1 1, []⟩, v) := by
      rcases hL with rfl | rfl <;> simp [pieceCell, FoamPiece.labels, whisk_ι, eraseZeros]
    rw [hx, e _ (.inl rfl), e _ (.inr rfl),
      ← one_mul (FreeAlgebra.ι K (_, (⟨[2], _, _⟩ : FoamGen), _))]
    exact h
  · have hF : digonDot [2] [] K ∈ cellsBetween g g := by
      rw [cellsBetween, hy]
      exact digonDot_mem (k := K) (n := 2) [2] []
    have hK : pieceCell K [2] (.cap 1 1) [] ∈ cellsBetween g (𝟙 y) := by
      rw [cellsBetween, hy]
      exact pieceCell_cap_mem (k := K) (n := 2) [2] 1 1 [] le_rfl
    have h5 : above ≫ foam g g (digonDot [2] [] K) ≫ foam g (𝟙 y) (pieceCell K [2] (.cap 1 1) []) =
        𝟙 (𝟙 y) := by
      rw [foam_comp hF hK, foam_comp h2 (mul_mem_cells hF hK), ← foam_one, ← mul_assoc]
      refine (foam_eq_foam_iff (mul_mem_cells (mul_mem_cells h2 hF) hK) (one_mem_cells _ _)).2 ?_
      rw [hy]
      exact blister_dot (k := K) (n := 2) [2] [] le_rfl
    refine NFoamDiagrams.id_ne_zero m (Option.some_ne_none _)
      ((whiskerLeft_id m (𝟙 y)).symm.trans ?_)
    rw [← h5, whiskerLeft_comp, h, Limits.zero_comp]
    rfl

/-- Seams: by the Matveev–Piergallini relations and isotopy the crossings of merges are inverse. -/
theorem merge_crossings {K : Type u} [Field K] [CharZero K] :
    let x : NFoamDiagrams K 3 := seq false [1, 1, 1]
    let y : NFoamDiagrams K 3 := seq false [3]
    let f : x ⟶ y := web [.merge 0, .merge 0] rfl
    let g : x ⟶ y := web [.merge 0, .merge 1] rfl
    foam f g (mergeCoassoc K [] 1 1 1 []) ≫ foam g f (mergeAssoc K [] 1 1 1 []) = 𝟙 f ∧
      foam g f (mergeAssoc K [] 1 1 1 []) ≫ foam f g (mergeCoassoc K [] 1 1 1 []) = 𝟙 g ∧
      𝟙 f ≠ 0 := by
  intro x y f g
  have h₁ : mergeCoassoc K [] 1 1 1 [] ∈ cellsBetween f g :=
    mergeCoassoc_mem (k := K) (n := 3) [] 1 1 1 [] le_rfl
  have h₂ : mergeAssoc K [] 1 1 1 [] ∈ cellsBetween g f :=
    mergeAssoc_mem (k := K) (n := 3) [] 1 1 1 [] le_rfl
  exact ⟨comp_eq_id h₁ h₂ (mergeCoassoc_mul_mergeAssoc (k := K) (n := 3) [] 1 1 1 [] le_rfl),
    comp_eq_id h₂ h₁ (mergeAssoc_mul_mergeCoassoc (k := K) (n := 3) [] 1 1 1 [] le_rfl),
    NFoamDiagrams.id_ne_zero f (Option.some_ne_none _)⟩

/-- Seams: `e₁` and `e₂` of a `2`-facet pass a split as the sum and the product of the dots of the
two `1`-facets. -/
theorem split_dots {K : Type u} [Field K] [CharZero K] :
    let x : NFoamDiagrams K 2 := seq false [2]
    let y : NFoamDiagrams K 2 := seq false [1, 1]
    let s : x ⟶ y := web [.split 0 1] rfl
    let e₁ := foam (𝟙 x) (𝟙 x) (facetDecor K [] 2 [] (MvPolynomial.X 0))
    let e₂ := foam (𝟙 x) (𝟙 x) (facetDecor K [] 2 [] (MvPolynomial.X 1))
    let back := foam (𝟙 y) (𝟙 y) (pieceCell K [] (.dot 1 0) [1])
    let front := foam (𝟙 y) (𝟙 y) (pieceCell K [1] (.dot 1 0) [])
    e₁ ▷ s = s ◁ (back + front) ∧ e₂ ▷ s = s ◁ (back ≫ front) ∧ s ◁ back ≠ 0 := by
  intro x y s e₁ e₂ back front
  have he (j : Fin 2) : facetDecor K [] 2 [] (MvPolynomial.X j) ∈ cellsBetween (𝟙 x) (𝟙 x) :=
    facetDecor_mem (k := K) (n := 2) [] 2 [] _
  have hB : pieceCell K [] (.dot 1 0) [1] ∈ cellsBetween (𝟙 y) (𝟙 y) :=
    pieceCell_dot_mem (k := K) (n := 2) [] 1 0 [1]
  have hF : pieceCell K [1] (.dot 1 0) [] ∈ cellsBetween (𝟙 y) (𝟙 y) :=
    pieceCell_dot_mem (k := K) (n := 2) [1] 1 0 []
  have key (j : Fin 2) {ρ : FoamCell K} (hρ : ρ ∈ cellsBetween (𝟙 y) (𝟙 y))
      (h : ∑ i ∈ Finset.range ((j : ℕ) + 2), whisk K [] [.split 0 1]
        (facetDecor K [] 1 [1] (elemSymm K 1 i) *
          facetDecor K [1] 1 [] (elemSymm K 1 ((j : ℕ) + 1 - (i : ℤ)))) =
            whisk K [] [.split 0 1] ρ) :
      foam (𝟙 x) (𝟙 x) (facetDecor K [] 2 [] (MvPolynomial.X j)) ▷ s = s ◁ foam (𝟙 y) (𝟙 y) ρ := by
    rw [foam_whiskerRight s (he j), whiskerLeft_foam s hρ]
    refine (foam_eq_foam_iff (f := s) (g := s) (whisk_mem [.split 0 1] [] (he j) rfl rfl rfl)
      (whisk_mem [] [.split 0 1] hρ rfl rfl rfl)).2 ?_
    have := dot_migration (k := K) (n := 2) [] [] 1 1 j
    rw [← h]
    exact this
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [← foam_add hB hF]
    refine key 0 (add_mem hB hF) ?_
    simp [Finset.sum_range_succ, elemSymm, facetDecor_X_zero, add_comm]
  · rw [foam_comp hB hF]
    refine key 1 (mul_mem_cells hB hF) ?_
    have h0 (L : List ℕ) (a : ℕ) (R : List ℕ) : facetDecor K L a R 0 = 0 := by simp [facetDecor]
    simp [Finset.sum_range_succ, elemSymm, facetDecor_X_zero, h0]
  · have hC := pieceCell_cup_mem (k := K) (n := 2) [] 1 1 [] le_rfl
    have hK := pieceCell_cap_mem (k := K) (n := 2) [] 1 1 [] le_rfl
    rw [whiskerLeft_foam s hB, ← foam_zero (s ≫ 𝟙 y)] at h
    have h1 : FoamEq K 2 (some [2]) [.split 0 1] [.split 0 1]
        (whisk K [] [.split 0 1] (pieceCell K [] (.dot 1 0) [1])) 0 :=
      (foam_eq_foam_iff (f := s) (g := s) (whisk_mem [] [.split 0 1] hB rfl rfl rfl)
        (zero_mem _)).1 h
    have h2 := h1.whisk (o := some [2]) [.merge 0] [] rfl rfl rfl
    rw [whisk_whisk, map_zero] at h2
    have h3 := (blister_dotBack (k := K) (n := 2) [] [] le_rfl).symm.trans
      ((FoamEq.mul_left hC h2).mul_right hK)
    have h4 : FoamEq K 2 (some [2]) [] [] 1 0 := by
      have := h3.smul (-1)
      simp only [smul_neg, neg_smul, one_smul, neg_neg, mul_zero, zero_mul, smul_zero] at this
      exact this
    refine NFoamDiagrams.id_ne_zero (𝟙 x) (Option.some_ne_none _) ?_
    rw [← foam_one, ← foam_zero, foam_eq_foam_iff (one_mem_cells _ _) (zero_mem _)]
    exact h4

/-- A blister with the dot in front is the identity and with the dot at the back minus the identity,
which is not zero. -/
theorem blister_signs {K : Type u} [Field K] [CharZero K] :
    let x : NFoamDiagrams K 2 := seq false [2]
    let g : x ⟶ x := web [.merge 0, .split 0 1] rfl
    let cup := foam (𝟙 x) g (pieceCell K [] (.cup 1 1) [])
    let cap := foam g (𝟙 x) (pieceCell K [] (.cap 1 1) [])
    let front := foam g g (whisk K [.merge 0] [.split 0 1] (pieceCell K [1] (.dot 1 0) []))
    let back := foam g g (whisk K [.merge 0] [.split 0 1] (pieceCell K [] (.dot 1 0) [1]))
    cup ≫ front ≫ cap = 𝟙 (𝟙 x) ∧ cup ≫ back ≫ cap = -𝟙 (𝟙 x) ∧ 𝟙 (𝟙 x) ≠ 0 :=
  ⟨blister_values.2.1, blister_values.2.2.1,
    NFoamDiagrams.id_ne_zero (𝟙 (seq false [2])) (Option.some_ne_none _)⟩

/-- The identity of a digon is cut in two ways, with the dot on the front and on the back facet. -/
theorem digon_identities {K : Type u} [Field K] [CharZero K] :
    let x : NFoamDiagrams K 2 := seq false [2]
    let g : x ⟶ x := web [.merge 0, .split 0 1] rfl
    let cup := foam (𝟙 x) g (pieceCell K [] (.cup 1 1) [])
    let cap := foam g (𝟙 x) (pieceCell K [] (.cap 1 1) [])
    let front := foam g g (whisk K [.merge 0] [.split 0 1] (pieceCell K [1] (.dot 1 0) []))
    let back := foam g g (whisk K [.merge 0] [.split 0 1] (pieceCell K [] (.dot 1 0) [1]))
    𝟙 g = front ≫ cap ≫ cup - cap ≫ cup ≫ back ∧
      𝟙 g = cap ≫ cup ≫ front - back ≫ cap ≫ cup ∧ 𝟙 g ≠ 0 := by
  intro x g cup cap front back
  have hC : pieceCell K [] (.cup 1 1) [] ∈ cellsBetween (𝟙 x) g :=
    pieceCell_cup_mem (k := K) (n := 2) [] 1 1 [] le_rfl
  have hK : pieceCell K [] (.cap 1 1) [] ∈ cellsBetween g (𝟙 x) :=
    pieceCell_cap_mem (k := K) (n := 2) [] 1 1 [] le_rfl
  have hF : digonDot [] [] K ∈ cellsBetween g g := digonDot_mem (k := K) (n := 2) [] []
  have hB : digonDotBack [] [] K ∈ cellsBetween g g := digonDotBack_mem (k := K) (n := 2) [] []
  have hKC := mul_mem_cells hK hC
  refine ⟨?_, ?_, NFoamDiagrams.id_ne_zero g (Option.some_ne_none _)⟩
  · change _ = foam g g (digonDot [] [] K) ≫ cap ≫ cup - cap ≫ cup ≫ foam g g (digonDotBack [] [] K)
    rw [foam_comp hK hC, foam_comp hF hKC, foam_comp hC hB, foam_comp hK (mul_mem_cells hC hB),
      ← foam_sub (mul_mem_cells hF hKC) (mul_mem_cells hK (mul_mem_cells hC hB)), ← foam_one,
      ← mul_assoc, ← mul_assoc]
    exact (foam_eq_foam_iff (one_mem_cells _ _) (sub_mem (mul_mem_cells (mul_mem_cells hF hK) hC)
      (mul_mem_cells hKC hB))).2 (digon_eq (k := K) (n := 2) [] [] le_rfl)
  · change _ = cap ≫ cup ≫ foam g g (digonDot [] [] K) - foam g g (digonDotBack [] [] K) ≫ cap ≫ cup
    rw [foam_comp hK hC, foam_comp hB hKC, foam_comp hC hF, foam_comp hK (mul_mem_cells hC hF),
      ← foam_sub (mul_mem_cells hK (mul_mem_cells hC hF)) (mul_mem_cells hB hKC), ← foam_one,
      ← mul_assoc]
    exact (foam_eq_foam_iff (one_mem_cells _ _) (sub_mem (mul_mem_cells hKC hF)
      (mul_mem_cells hB hKC))).2 (digon_eq' (k := K) (n := 2) [] [] le_rfl)

/-- A zip followed by its unzip is the difference of the dots in front and at the back. -/
theorem zip_unzip {K : Type u} [Field K] [CharZero K] :
    let x : NFoamDiagrams K 2 := seq false [1, 1]
    let w : x ⟶ x := web [.split 0 1, .merge 0] rfl
    let zip := foam (𝟙 x) w (pieceCell K [] (.zip 1 1) [])
    let unzip := foam w (𝟙 x) (pieceCell K [] (.unzip 1 1) [])
    let back := foam (𝟙 x) (𝟙 x) (pieceCell K [] (.dot 1 0) [1])
    let front := foam (𝟙 x) (𝟙 x) (pieceCell K [1] (.dot 1 0) [])
    zip ≫ unzip = front - back ∧ front - back ≠ 0 := by
  intro x w zip unzip back front
  have hZ : pieceCell K [] (.zip 1 1) [] ∈ cellsBetween (𝟙 x) w :=
    pieceCell_zip_mem (k := K) (n := 2) [] 1 1 [] le_rfl
  have hU : pieceCell K [] (.unzip 1 1) [] ∈ cellsBetween w (𝟙 x) :=
    pieceCell_unzip_mem (k := K) (n := 2) [] 1 1 [] le_rfl
  have hB : pieceCell K [] (.dot 1 0) [1] ∈ cellsBetween (𝟙 x) (𝟙 x) :=
    pieceCell_dot_mem (k := K) (n := 2) [] 1 0 [1]
  have hF : pieceCell K [1] (.dot 1 0) [] ∈ cellsBetween (𝟙 x) (𝟙 x) :=
    pieceCell_dot_mem (k := K) (n := 2) [1] 1 0 []
  have key := zip_mul_unzip (k := K) (n := 2) [] 1 1 [] one_pos one_pos le_rfl
  rw [boxSum_one] at key
  simp only [facetDecor_X_zero, facetDecor_one, mul_one, one_mul] at key
  rw [← foam_sub hF hB]
  refine ⟨?_, fun h => ?_⟩
  · rw [foam_comp hZ hU]
    exact (foam_eq_foam_iff (mul_mem_cells hZ hU) (sub_mem hF hB)).2 key
  · rw [← foam_zero, foam_eq_foam_iff (sub_mem hF hB) (zero_mem _)] at h
    have hC := pieceCell_cup_mem (k := K) (n := 2) [] 1 1 [] le_rfl
    have hK := pieceCell_cap_mem (k := K) (n := 2) [] 1 1 [] le_rfl
    have h1 : FoamEq K 2 (some [1, 1]) [] [] (pieceCell K [1] (.dot 1 0) [] -
      pieceCell K [] (.dot 1 0) [1]) 0 := h
    have h2 := h1.whisk (o := some [2]) [.merge 0] [.split 0 1] rfl rfl rfl
    rw [map_sub, map_zero] at h2
    have h3 := (FoamEq.mul_left hC h2).mul_right hK
    have h4 := (blister_dot (k := K) (n := 2) [] [] le_rfl).sub
      (blister_dotBack (k := K) (n := 2) [] [] le_rfl)
    rw [← sub_mul, ← mul_sub] at h4
    simp only [mul_zero, zero_mul] at h3
    have h5 := (h4.symm.trans h3).smul (2⁻¹ : K)
    have h6 : (2⁻¹ : K) • (1 - -1 : FoamCell K) = 1 := by
      rw [sub_neg_eq_add, ← two_smul K, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [h6, smul_zero] at h5
    let y : NFoamDiagrams K 2 := seq false [2]
    refine NFoamDiagrams.id_ne_zero (𝟙 y) (Option.some_ne_none _) ?_
    rw [← foam_one, ← foam_zero, foam_eq_foam_iff (one_mem_cells _ _) (zero_mem _)]
    exact h5

/-! ### Degrees -/

/-- A dot on a `1`-facet has degree two. -/
theorem dot_degree (a : NFoamDiagrams k n) : eraseObject (label a) = some [1] →
    foam (𝟙 a) (𝟙 a) (pieceCell k [] (.dot 1 0) []) ∈ Grading.deg (𝟙 a) (𝟙 a) 2 := fun _ =>
  NFoamDiagrams.foam_mem_deg (FoamHomogeneous.isDeg_pieceCell [] (.dot 1 0) []).mem

/-- A decoration by `e_{j+1}` has the degree `2 (j + 1)` and no other. -/
theorem dot_degree_iff {K : Type u} [Field K] [CharZero K] {a : ℕ} (j : Fin a)
    (x : NFoamDiagrams K n) (hx : eraseObject (label x) = some [a]) (e : ℤ) :
    foam (𝟙 x) (𝟙 x) (pieceCell K [] (.dot a j) []) ∈ Grading.deg (𝟙 x) (𝟙 x) e ↔
      e = 2 * ((j : ℤ) + 1) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  refine FurtherTheory.mem_deg_iff
    (NFoamDiagrams.foam_mem_deg (isDeg_pieceCell [] (.dot a j) []).mem) ?_ e
  rw [← facetDecor_X]
  refine NFoamDiagrams.foam_facetDecor_ne_zero (MvPolynomial.X_ne_zero _) (fun i hi => ?_) ?_
  · exact NFoamDiagrams.le_of_mem_eraseObject hx (by simpa using hi)
  · have ha : a ≠ 0 := by have := j.isLt; omega
    simp [hx, eraseZeros, ha]

/-- A zip and an unzip of facets `a`, `b` have the degree `ab` and no other. -/
theorem zip_unzip_degree {K : Type u} [Field K] [CharZero K] {a b : ℕ} (hab : a + b ≤ n)
    (x : NFoamDiagrams K n) (hx : eraseObject (label x) = some [a, b]) (f g : x ⟶ x)
    (hf : word f = []) (hg : word g = [.split 0 a, .merge 0]) (e : ℤ) :
    (foam f g (pieceCell K [] (.zip a b) []) ∈ Grading.deg f g e ↔ e = (a : ℤ) * b) ∧
      (foam g f (pieceCell K [] (.unzip a b) []) ∈ Grading.deg g f e ↔ e = (a : ℤ) * b) :=
  ⟨FurtherTheory.mem_deg_iff (NFoamDiagrams.foam_mem_deg (isDeg_pieceCell [] (.zip a b) []).mem)
      (NFoamDiagrams.foam_zip_ne_zero hab hx f g hf hg) e,
    FurtherTheory.mem_deg_iff (NFoamDiagrams.foam_mem_deg (isDeg_pieceCell [] (.unzip a b) []).mem)
      (NFoamDiagrams.foam_unzip_ne_zero hab hx f g hf hg) e⟩

/-- A cup and a cap of facets `a`, `b` have the degree `-ab` and no other. -/
theorem cup_cap_degree {K : Type u} [Field K] [CharZero K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x : NFoamDiagrams K n) (hx : eraseObject (label x) = some [a + b]) (f g : x ⟶ x)
    (hf : word f = []) (hg : word g = [.merge 0, .split 0 a]) (e : ℤ) :
    (foam f g (pieceCell K [] (.cup a b) []) ∈ Grading.deg f g e ↔ e = -((a : ℤ) * b)) ∧
      (foam g f (pieceCell K [] (.cap a b) []) ∈ Grading.deg g f e ↔ e = -((a : ℤ) * b)) :=
  ⟨FurtherTheory.mem_deg_iff (NFoamDiagrams.foam_mem_deg (isDeg_pieceCell [] (.cup a b) []).mem)
      (FurtherTheory.foam_cup_ne_zero ha hb hx f g hf hg) e,
    FurtherTheory.mem_deg_iff (NFoamDiagrams.foam_mem_deg (isDeg_pieceCell [] (.cap a b) []).mem)
      (FurtherTheory.foam_cap_ne_zero ha hb hx f g hf hg) e⟩

/-- The seam crossing of splits on labels `a`, `b`, `c` and its reverse have degree `0` only. -/
theorem seam_degree {K : Type u} [Field K] [CharZero K] {a b c : ℕ} (ha : 0 < a)
    (habc : a + b + c ≤ n) (x y : NFoamDiagrams K n)
    (hx : eraseObject (label x) = some [a + b + c]) (f g : x ⟶ y) (hf : word f = splitLeft [] a b c)
    (hg : word g = splitRight [] a b c) (e : ℤ) :
    (foam f g (pieceCell K [] (.assoc a b c) []) ∈ Grading.deg f g e ↔ e = 0) ∧
      (foam g f (pieceCell K [] (.coassoc a b c) []) ∈ Grading.deg g f e ↔ e = 0) := by
  have e3 : eraseZeros ([] ++ [a + b + c] ++ []) = [a + b + c] := by simp [eraseZeros, ha.ne']
  have hA : pieceCell K [] (.assoc a b c) [] ∈ cellsBetween f g := by
    have h := pieceCell_assoc_mem (k := K) (n := n) [] a b c []
    rw [e3] at h
    simpa only [cellsBetween, hf, hg, hx] using h
  have hB : pieceCell K [] (.coassoc a b c) [] ∈ cellsBetween g f := by
    have h := pieceCell_coassoc_mem (k := K) (n := n) [] a b c []
    rw [e3] at h
    simpa only [cellsBetween, hf, hg, hx] using h
  have inv : foam f g (pieceCell K [] (.assoc a b c) []) ≫
      foam g f (pieceCell K [] (.coassoc a b c) []) = 𝟙 f := by
    rw [foam_comp hA hB, ← foam_one f, foam_eq_foam_iff (mul_mem_cells hA hB) (one_mem_cells _ _),
      hf, hx]
    have h := assoc_mul_coassoc (k := K) (n := n) [] a b c [] habc
    rwa [e3] at h
  have hne := NFoamDiagrams.id_ne_zero f (by
    rw [hf, hx, ← e3, wordAct_splitLeft]
    exact Option.some_ne_none _)
  exact ⟨FurtherTheory.mem_deg_iff
      (NFoamDiagrams.foam_mem_deg (isDeg_pieceCell [] (.assoc a b c) []).mem)
      (fun h => hne (by rw [← inv, h, Limits.zero_comp])) e,
    FurtherTheory.mem_deg_iff
      (NFoamDiagrams.foam_mem_deg (isDeg_pieceCell [] (.coassoc a b c) []).mem)
      (fun h => hne (by rw [← inv, h, Limits.comp_zero])) e⟩

/-- The labels of an erased sequence lie in `{1, …, n}`. -/
theorem pos_and_le {v : Bool} {x : FoamTwoCategory k n v} {l : List ℕ}
    (hx : eraseObject (label x) = some l) : ∀ i ∈ l, 0 < i ∧ i ≤ n := fun i hi => by
  refine ⟨?_, NFoamDiagrams.le_of_mem_eraseObject hx hi⟩
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 hx
  simpa [Nat.pos_iff_ne_zero] using (List.mem_filter.1 hi).2

/-- Proposition `id_end` on any sequence: the identity web has nothing in negative degree, and
exactly the scalars in degree `0`. -/
theorem id_end {K : Type u} [Field K] [CharZero K] (a : NFoamDiagrams K n) {l : List ℕ}
    (ha : eraseObject (label a) = some l) {η : 𝟙 a ⟶ 𝟙 a} {e : ℤ}
    (hη : η ∈ Grading.deg (𝟙 a) (𝟙 a) e) :
    (e < 0 → η = 0) ∧ (e = 0 → ∃! c : K, η = c • 𝟙 (𝟙 a)) := by
  obtain ⟨m, hm, hd, h⟩ := (Hom₂.mem_degree_iff (gdeg := FoamGen.degree) (f := η)).1 hη
  have hη' : η = foam (𝟙 a) (𝟙 a) m :=
    h.symm.trans (foam_eq_mk (f := 𝟙 a) (g := 𝟙 a) hm).symm
  have hm₀ : m ∈ cellsBetween (𝟙 a) (𝟙 a) := hm
  have hm' : m ∈ foamCells K n (some l) [] [] := by
    simpa only [cellsBetween, word_id, ha] using hm₀
  have hl := pos_and_le ha
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨-, -, hz⟩ := FurtherTheory.exists_closed_scalar_of_degree_le_zero hl he.le hm' hd
    rw [hη', ← foam_zero (𝟙 a) (𝟙 a), foam_eq_foam_iff hm₀ (zero_mem _), word_id, ha]
    exact hz he
  · obtain ⟨c, hc, -⟩ := FurtherTheory.exists_closed_scalar_of_degree_le_zero hl he.le hm' hd
    have heq : η = c • 𝟙 (𝟙 a) := by
      rw [hη', ← foam_one, ← foam_smul c (one_mem_cells _ _),
        foam_eq_foam_iff hm₀ (Submodule.smul_mem _ c (one_mem_cells _ _)), word_id, ha]
      exact hc
    exact ⟨c, heq, fun c' hc' => (smul_left_injective K
      (NFoamDiagrams.id_ne_zero (𝟙 a) (by simp [ha])) (heq.symm.trans hc')).symm⟩

/-- On any sequence every foam from the identity web to itself is a combination of products of
decorations of single sheets, in `nFoam` and in `nFoam•`. -/
theorem identity_sheets {K : Type u} [Field K] {v : Bool} (x : FoamTwoCategory K n v) {l : List ℕ}
    (hx : eraseObject (label x) = some l) (η : 𝟙 x ⟶ 𝟙 x) :
    ∃ ρ ∈ Algebra.adjoin K {σ | ∃ L a R, ∃ P : MvPolynomial (Fin a) K,
      l = L ++ [a] ++ R ∧ σ = facetDecor K L a R P}, η = foam (𝟙 x) (𝟙 x) ρ := by
  obtain ⟨m, hm, rfl⟩ := exists_foam η
  have hl := pos_and_le hx
  have h0 : eraseZeros l = l := eraseZeros_eq_self fun h => (hl 0 h).1.ne rfl
  have hm' : m ∈ foamCells K n (some l) [] [] := by simpa only [cellsBetween, word_id, hx] using hm
  obtain ⟨ρ, hρ, e⟩ := FurtherTheory.exists_decoratedSheets hl hm'
  refine ⟨ρ, hρ, (foam_eq_foam_iff hm ?_).2 ?_⟩
  · simpa only [cellsBetween, word_id, hx, h0] using
      FurtherTheory.mem_cells_of_mem_decoratedSheets (n := n) hρ
  · rw [word_id, hx]
    cases v
    exacts [e, e.sub_mem_bulletIdeal]

/-- In `nFoam` the foams from the strand `a` to itself are the symmetric functions in `a` variables,
as decorations of its sheet. -/
theorem strand_decorations {K : Type u} [Field K] [CharZero K] {a : ℕ} (ha : 0 < a)
    (x : NFoamDiagrams K n) (hx : eraseObject (label x) = some [a]) :
    Function.Bijective fun P : MvPolynomial (Fin a) K =>
      foam (𝟙 x) (𝟙 x) (facetDecor K [] a [] P) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have han : a ≤ n := NFoamDiagrams.le_of_mem_eraseObject hx (by simp)
  have hm (P : MvPolynomial (Fin a) K) : facetDecor K [] a [] P ∈ cellsBetween (𝟙 x) (𝟙 x) := by
    rw [cellsBetween, word_id, hx]
    simpa [eraseZeros, ha.ne'] using facetDecor_mem (k := K) (n := n) [] a [] P
  refine ⟨fun P Q h => ?_, fun η => ?_⟩
  · by_contra hne
    refine NFoamDiagrams.foam_facetDecor_ne_zero (L := []) (R := []) (a := x) (sub_ne_zero.2 hne)
      (by simpa using han) (by simp [hx, eraseZeros, ha.ne']) ?_
    have e : foam (𝟙 x) (𝟙 x) (facetDecor K [] a [] (P - Q)) +
        foam (𝟙 x) (𝟙 x) (facetDecor K [] a [] Q) = foam (𝟙 x) (𝟙 x) (facetDecor K [] a [] Q) := by
      rw [← foam_add (hm _) (hm _), ← facetDecor_add, sub_add_cancel]
      exact h
    exact add_eq_right.1 e
  · obtain ⟨m, hm', rfl⟩ := exists_foam η
    have hm₀ : m ∈ foamCells K n (some [a]) [] [] := by
      simpa only [cellsBetween, word_id, hx] using hm'
    obtain ⟨P, hP⟩ := FurtherTheory.exists_decoration ha han hm₀
    refine ⟨P, (foam_eq_foam_iff (hm P) hm').2 ?_⟩
    rw [word_id, hx]
    exact hP.symm

/-- A facet, an edge and an end point with the label `p` count `p (N - p)`. -/
def facetWeight (N p : ℤ) : ℤ := p * (N - p)

/-- A seam and a vertex of a web, where `p` and `q` make `p + q`. -/
def seamWeight (N p q : ℤ) : ℤ := (p + q) * (N - p - q) + p * q

/-- The point where seams cross, with the sheets `p`, `q`, `r`. -/
def crossWeight (N p q r : ℤ) : ℤ := (p + q + r) * (N - p - q - r) + p * q + p * r + q * r

/-- The weighted Euler characteristic of the cells of dimension `0`, `1`, `2`. -/
def chi (c₀ c₁ c₂ : List ℤ) : ℤ := c₀.sum - c₁.sum + c₂.sum

/-- The degree of a cup is the weighted Euler characteristic `-χ(F) + (χ(top) + χ(bottom))/2`, on
the end points and edges of the two webs, the vertical edges, the seam and the facets. -/
theorem cup_euler {K : Type u} [Field K] [CharZero K] (N : ℤ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x : NFoamDiagrams K n) (hx : eraseObject (label x) = some [a + b]) (f g : x ⟶ x)
    (hf : word f = []) (hg : word g = [.merge 0, .split 0 a]) (e : ℤ) :
    let w := facetWeight N; let s := seamWeight N a b; let T : ℤ := a + b
    foam f g (pieceCell K [] (.cup a b) []) ∈ Grading.deg f g e ↔
      2 * e = chi [w T, w T] [w T] [] + chi [w T, w T, s, s] [w T, w T, w a, w b] [] -
        2 * chi [w T, w T, w T, w T, s, s] [w T, w T, w T, w a, w b, w T, w T, s]
          [w T, w a, w b] := by
  intro w s T
  rw [(cup_cap_degree ha hb x hx f g hf hg e).1]
  simp only [chi, w, s, T, facetWeight, seamWeight, List.sum_cons, List.sum_nil]
  constructor <;> intro h <;> linarith

/-- The degree of a zip is its weighted Euler characteristic. -/
theorem zip_euler {K : Type u} [Field K] [CharZero K] (N : ℤ) {a b : ℕ} (hab : a + b ≤ n)
    (x : NFoamDiagrams K n) (hx : eraseObject (label x) = some [a, b]) (f g : x ⟶ x)
    (hf : word f = []) (hg : word g = [.split 0 a, .merge 0]) (e : ℤ) :
    let w := facetWeight N; let s := seamWeight N a b; let T : ℤ := a + b
    foam f g (pieceCell K [] (.zip a b) []) ∈ Grading.deg f g e ↔
      2 * e = chi [w a, w a, w b, w b] [w a, w b] [] +
        chi [w a, w a, w b, w b, s, s] [w a, w a, w b, w b, w T] [] -
        2 * chi [w a, w a, w b, w b, w a, w a, w b, w b, s, s]
          [w a, w b, w a, w a, w b, w b, w T, w a, w a, w b, w b, s] [w a, w b, w T] := by
  intro w s T
  rw [(zip_unzip_degree hab x hx f g hf hg e).1]
  simp only [chi, w, s, T, facetWeight, seamWeight, List.sum_cons, List.sum_nil]
  constructor <;> intro h <;> linarith

/-- The degree of a seam crossing is its weighted Euler characteristic. -/
theorem seam_euler {K : Type u} [Field K] [CharZero K] (N : ℤ) {a b c : ℕ} (ha : 0 < a)
    (habc : a + b + c ≤ n) (x y : NFoamDiagrams K n)
    (hx : eraseObject (label x) = some [a + b + c]) (hy : eraseObject (label y) = some [a, b, c])
    (f g : x ⟶ y) (hf : word f = splitLeft [] a b c) (hg : word g = splitRight [] a b c) (e : ℤ) :
    let w := facetWeight N; let s := seamWeight N; let t : ℤ := a + b + c; let T : ℤ := a + b
    let U : ℤ := b + c
    foam f g (pieceCell K [] (.assoc a b c) []) ∈ Grading.deg f g e ↔
      2 * e = chi [w t, w a, w b, w c, s T c, s a b] [w t, w T, w a, w b, w c] [] +
        chi [w t, w a, w b, w c, s a U, s b c] [w t, w U, w a, w b, w c] [] -
        2 * chi [w t, w a, w b, w c, s T c, s a b, w t, w a, w b, w c, s a U, s b c,
            crossWeight N a b c]
          [w t, w T, w a, w b, w c, w t, w U, w a, w b, w c, w t, w a, w b, w c, s T c, s a b,
            s a U, s b c]
          [w t, w T, w a, w b, w c, w U] := by
  intro w s t T U
  rw [(seam_degree ha habc x y hx f g hf hg e).1]
  simp only [chi, w, s, t, T, U, facetWeight, seamWeight, crossWeight, List.sum_cons, List.sum_nil]
  constructor <;> intro h <;> linarith

/-! ### Formal sums of shifted webs -/

/-- Horizontal composition of matrices of foams commutes with scalars, for the structure that
the 2-category carries. -/
theorem sums_smul_whisker {a b c : NFoam k n} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η : g ⟶ g') :
    letI := (NFoam k n).str.linear
    f ◁ (r • η) = r • f ◁ η :=
  letI := (NFoam k n).str.linear
  (NFoam k n).str.bicategoryLinear.whiskerLeft_smul f r η

/-- Every category of 1-morphisms of `nFoam` has finite direct sums. -/
theorem sums_hasFiniteBiproducts (a b : NFoam k n) : Limits.HasFiniteBiproducts (a ⟶ b) :=
  inferInstance

/-- In `nFoam` the dot is a 2-morphism from `1{t + 2}` to `1{t}`. -/
theorem dot_sums (x : NFoam k n) (hx : eraseObject (label (underObj x)) = some [1]) (t : ℤ) :
    ∃ φ : (Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) (t + 2)) : x ⟶ x) ⟶
        Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) t),
      (φ ⟨⟩ ⟨⟩).1 = foam (𝟙 (underObj x)) (𝟙 (underObj x)) (pieceCell k [] (.dot 1 0) []) :=
  ⟨fun _ _ => ⟨_, Grading.mem_of_eq (show 2 = t + 2 - t by ring) (dot_degree _ hx)⟩, rfl⟩

/-- In `nFoam` with `n = 1` a dot is a non-zero 2-morphism of formal sums. -/
theorem sums_dot_ne_zero (x : NFoam ℚ 1) : eraseObject (label (underObj x)) = some [1] →
    ∃ φ : (Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) 2) : x ⟶ x) ⟶
        Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) 0),
      (φ ⟨⟩ ⟨⟩).1 =
          foam (𝟙 (underObj x)) (𝟙 (underObj x)) (pieceCell ℚ [] (.dot 1 0) []) ∧
        (φ ⟨⟩ ⟨⟩).1 ≠ 0 := fun hx =>
  ⟨fun _ _ => ⟨_, Grading.mem_of_eq (show (2 : ℤ) = 2 - 0 by norm_num) (dot_degree _ hx)⟩, rfl,
    fun h => dots_ne_zero 1 (underObj x) hx (by rw [pow_one]; exact h)⟩

/-- In the bicategory that `nFoam` carries there is a non-zero 2-morphism from `1{2}` to `1{0}`,
the dot. -/
theorem str_dot_ne_zero (a : NFoam ℚ 1) : eraseObject (label (underObj a)) = some [1] →
    letI := (NFoam ℚ 1).str.bicategory
    let F : a ⟶ a := ⟨PUnit, fun _ => Shifted.Hom.mk (𝟙 (underObj a)) 2⟩
    let G : a ⟶ a := ⟨PUnit, fun _ => Shifted.Hom.mk (𝟙 (underObj a)) 0⟩
    Nontrivial (F ⟶ G) := fun ha => by
  obtain ⟨φ, -, hne⟩ := sums_dot_ne_zero a ha
  exact ⟨φ, fun _ _ => ⟨0, zero_mem _⟩, fun h =>
    hne (congrArg Subtype.val (congrFun (congrFun h ⟨⟩) ⟨⟩))⟩

/-- In `nFoam` there is nothing from the strand `1` to itself in negative degree. -/
theorem strand_negative (a : NFoamDiagrams k n) (ha : eraseObject (label a) = some [1]) {e : ℤ}
    (he : e < 0) {η : 𝟙 a ⟶ 𝟙 a} (hη : η ∈ Grading.deg (𝟙 a) (𝟙 a) e) : η = 0 := by
  obtain ⟨m, hm, hd, h⟩ := (Hom₂.mem_degree_iff (gdeg := FoamGen.degree) (f := η)).1 hη
  have hm' : m ∈ cellsBetween (𝟙 a) (𝟙 a) := hm
  simp only [cellsBetween, word_id, ha] at hm'
  obtain rfl := eq_zero_of_one_strand_deg_neg he hm' hd
  exact h.symm.trans
    ((foam_eq_mk (f := 𝟙 a) (g := 𝟙 a) (zero_mem _)).symm.trans (foam_zero _ _))

/-- In `nFoam` at `n = 1` a dot leads from one sum of shifted strands `1` to another, and nothing
leads back. -/
theorem str_dot_one_way (a : NFoam ℚ 1) (ha : a = FormalSums.of ⟨some [1]⟩) :
    letI := (NFoam ℚ 1).str.bicategory
    ∃ F G : a ⟶ a, Nontrivial (F ⟶ G) ∧ Subsingleton (G ⟶ F) := by
  subst ha
  let x : NFoamDiagrams ℚ 1 := obj (some [1])
  refine ⟨Shifted.oneSum (Shifted.shift (𝟙 x) 2), Shifted.oneSum (Shifted.shift (𝟙 x) 0),
    str_dot_ne_zero (sumsOf x) rfl, ⟨fun η θ => funext fun p => funext fun q => Subtype.ext ?_⟩⟩
  exact (strand_negative x rfl (e := 0 - 2) (by norm_num) (η p q).2).trans
    (strand_negative x rfl (e := 0 - 2) (by norm_num) (θ p q).2).symm

/-- In `nFoam` the digon on a sequence that erases to `(2)` is the sum of the identity web shifted
up and down by one. -/
theorem digon_decomposition (x : NFoamDiagrams k 2) (h : eraseObject (label x) = some [2]) :
    let g : x ⟶ x := web [.merge 0, .split 0 1] (by rw [h]; rfl)
    let a : NFoam k 2 := FormalSums.of ⟨x⟩
    Nonempty ((Shifted.oneSum (Shifted.shift g 0) : a ⟶ a) ≅
      (⟨Bool, fun b => Shifted.shift (𝟙 x) (if b then -1 else 1)⟩ : a ⟶ a)) :=
  FurtherTheory.nonempty_digon_two_iso x h

/-- In `nFoam` a digon of facets `a`, `b` is the sum of the identity webs shifted by `ab - 2|α|`,
one for each partition `α` in the box of `b` rows and `a` columns. -/
theorem digon_partitions {a b : ℕ} (x : NFoamDiagrams k n)
    (hx : eraseObject (label x) = some [a + b]) (ha : 0 < a) (hb : 0 < b) (g : x ⟶ x)
    (hg : word g = [.merge 0, .split 0 a]) :
    let o : NFoam k n := FormalSums.of ⟨x⟩
    Nonempty ((Shifted.oneSum (Shifted.shift g 0) : o ⟶ o) ≅
      (⟨boxPartitions b a, fun α => Shifted.shift (𝟙 x) (a * b - 2 * ∑ i, (α.1 i : ℤ))⟩ :
        o ⟶ o)) :=
  FurtherTheory.nonempty_digon_iso (L := []) (R := [])
    (NFoamDiagrams.le_of_mem_eraseObject hx (by simp)) x (by simp [hx, eraseZeros, ha.ne']) g
    (by simp [hg, mergeWord, splitWord, ha.ne', hb.ne', eraseZeros])

/-! ### The relation of link homology -/

/-- In `nFoam•` a `1`-facet with `n` dots is zero. -/
theorem bullet_dots_zero (a : NFoamBulletDiagrams k n) :
    eraseObject (label a) = some [1] →
      foam (𝟙 a) (𝟙 a) (pieceCell k [] (.dot 1 0) [] ^ n) = 0 := fun ha => by
  have hm : pieceCell k [] (.dot 1 0) [] ^ n ∈ cellsBetween (𝟙 a) (𝟙 a) := by
    rw [cellsBetween, word_id, ha]
    exact pow_mem_cells (pieceCell_dot_mem (k := k) (n := n) [] 1 0 []) n
  refine ((foam_eq_foam_iff hm (zero_mem _)).2 ?_).trans (foam_zero _ _)
  rw [sub_zero, word_id, ha]
  exact dot_pow_mem_bulletIdeal [] [] le_rfl

/-- In `nFoam•` the identity web of a sequence is not zero. -/
theorem bullet_id_ne_zero {K : Type u} [Field K] [CharZero K] (a : NFoamBulletDiagrams K n) :
    eraseObject (label a) ≠ none → 𝟙 (𝟙 a) ≠ 0 := fun ha h => by
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 ha
  rw [← foam_one, ← foam_zero, foam_eq_foam_iff (one_mem_cells _ _) (zero_mem _), sub_zero,
    ← one_smul K (1 : FoamCell K), hl] at h
  exact one_ne_zero (FurtherTheory.eq_zero_of_smul_one_mem_bulletIdeal (pos_and_le hl) h)

/-- In `nFoam•` a digon decomposes as in `nFoam` (`digon_partitions`). -/
theorem bullet_digon_partitions {a b : ℕ} (x : NFoamBulletDiagrams k n)
    (hx : eraseObject (label x) = some [a + b]) (ha : 0 < a) (hb : 0 < b) (g : x ⟶ x)
    (hg : word g = [.merge 0, .split 0 a]) :
    let o : NFoamBullet k n := FormalSums.of ⟨x⟩
    Nonempty ((Shifted.oneSum (Shifted.shift g 0) : o ⟶ o) ≅
      (⟨boxPartitions b a, fun α => Shifted.shift (𝟙 x) (a * b - 2 * ∑ i, (α.1 i : ℤ))⟩ :
        o ⟶ o)) :=
  FurtherTheory.nonempty_bullet_digon_iso (L := []) (R := [])
    (NFoamDiagrams.le_of_mem_eraseObject hx (by simp)) x (by simp [hx, eraseZeros, ha.ne']) g
    (by simp [hg, mergeWord, splitWord, ha.ne', hb.ne', eraseZeros])

/-- In `nFoam•` a `1`-facet with fewer than `n` dots is not zero. -/
theorem bullet_dots_ne_zero (d : ℕ) (hd : d < n) (a : NFoamBulletDiagrams ℚ n) :
    eraseObject (label a) = some [1] →
      foam (𝟙 a) (𝟙 a) (pieceCell ℚ [] (.dot 1 0) [] ^ d) ≠ 0 := fun ha h => by
  have hm : pieceCell ℚ [] (.dot 1 0) [] ^ d ∈ cellsBetween (𝟙 a) (𝟙 a) := by
    rw [cellsBetween, word_id, ha]
    exact pow_mem_cells (pieceCell_dot_mem (k := ℚ) (n := n) [] 1 0 []) d
  have h' := (foam_eq_foam_iff hm (zero_mem _)).1 (h.trans (foam_zero _ _).symm)
  rw [sub_zero, word_id, ha] at h'
  exact RelationsTest.bullet_dot_notMem_ideal n d hd h'

/-- In `nFoam•` an `a`-facet, `a = b + 1`, decorated by the Schur function of a partition with a
part above `n - a` is zero. -/
theorem bullet_schur {b : ℕ} (a : NFoamBulletDiagrams k n)
    (ha : eraseObject (label a) = some [b + 1]) (α : Fin (b + 1) → ℕ) (hα : Antitone α)
    (h : n - (b + 1) < α 0) :
    foam (𝟙 a) (𝟙 a)
      (facetDecor k [] (b + 1) [] (columnSchur k (b + 1) (colLengths α (α 0)))) = 0 := by
  have hm : facetDecor k [] (b + 1) [] (columnSchur k (b + 1) (colLengths α (α 0))) ∈
      cellsBetween (𝟙 a) (𝟙 a) := by
    rw [cellsBetween, word_id, ha]; exact facetDecor_mem (k := k) [] (b + 1) [] _
  refine ((foam_eq_foam_iff hm (zero_mem _)).2 ?_).trans (foam_zero _ _)
  rw [sub_zero, word_id, ha]
  exact FurtherTheory.schurSheet_mem_bulletIdeal
    (NFoamDiagrams.le_of_mem_eraseObject ha (by simp)) [] [] α hα h

/-- In `nFoam•` at `n = 2` the decoration of a `2`-facet by `e₁` is zero. -/
theorem bullet_top_facet (a : NFoamBulletDiagrams k 2) (ha : eraseObject (label a) = some [2]) :
    foam (𝟙 a) (𝟙 a) (facetDecor k [] 2 [] (MvPolynomial.X 0)) = 0 := by
  have e : columnSchur k 2 (colLengths ![1, 0] 1) = MvPolynomial.X 0 := by
    rw [columnSchur, Matrix.det_fin_one]
    rfl
  exact e ▸ bullet_schur (b := 1) a ha ![1, 0] (by decide) (by decide)

/-- A homogeneous combination of foams gives a 2-morphism of `nFoam•` of that degree. -/
theorem foamBullet_mem_deg {a b : NFoamBulletDiagrams k n} {f g : a ⟶ b} {ρ : FoamCell k} {d : ℤ}
    (hd : IsDeg ρ d) : foam f g ρ ∈ Grading.deg f g d := by
  by_cases hρ : ρ ∈ cellsBetween f g
  · rw [foam_eq_mk hρ]
    exact Hom₂.mk_mem_degree hρ hd.mem
  · rw [foam_eq_zero_of_notMem hρ]
    exact zero_mem _

/-- In `nFoam•` a dot has degree two, a cup degree `-1` and a zip degree `1`. -/
theorem bullet_degrees :
    let x : NFoamBulletDiagrams k 2 := seq true [2]
    let g : x ⟶ x := web [.merge 0, .split 0 1] rfl
    let y : NFoamBulletDiagrams k 2 := seq true [1, 1]
    let h : y ⟶ y := web [.split 0 1, .merge 0] rfl
    (∀ a : NFoamBulletDiagrams k 2, eraseObject (label a) = some [1] →
      foam (𝟙 a) (𝟙 a) (pieceCell k [] (.dot 1 0) []) ∈ Grading.deg (𝟙 a) (𝟙 a) 2) ∧
      foam (𝟙 x) g (pieceCell k [] (.cup 1 1) []) ∈ Grading.deg (𝟙 x) g (-1) ∧
      foam (𝟙 y) h (pieceCell k [] (.zip 1 1) []) ∈ Grading.deg (𝟙 y) h 1 := by
  intro x g y h
  exact ⟨fun a _ => foamBullet_mem_deg (isDeg_pieceCell [] (.dot 1 0) []),
    foamBullet_mem_deg (isDeg_pieceCell [] (.cup 1 1) []),
    foamBullet_mem_deg (isDeg_pieceCell [] (.zip 1 1) [])⟩

/-- The degrees in `nFoam•` at all labels: a decoration by `e_{j+1}` has degree `2 (j + 1)`, cups
and caps `-ab`, zips and unzips `ab`, seam crossings `0`. -/
theorem bullet_piece_degrees (L R : List ℕ) (a b c : ℕ) {x y : NFoamBulletDiagrams k n}
    (f g : x ⟶ y) :
    (∀ j : Fin a, foam f g (pieceCell k L (.dot a j) R) ∈ Grading.deg f g (2 * ((j : ℤ) + 1))) ∧
      foam f g (pieceCell k L (.cup a b) R) ∈ Grading.deg f g (-((a : ℤ) * b)) ∧
      foam f g (pieceCell k L (.cap a b) R) ∈ Grading.deg f g (-((a : ℤ) * b)) ∧
      foam f g (pieceCell k L (.zip a b) R) ∈ Grading.deg f g ((a : ℤ) * b) ∧
      foam f g (pieceCell k L (.unzip a b) R) ∈ Grading.deg f g ((a : ℤ) * b) ∧
      foam f g (pieceCell k L (.assoc a b c) R) ∈ Grading.deg f g 0 ∧
      foam f g (pieceCell k L (.coassoc a b c) R) ∈ Grading.deg f g 0 :=
  ⟨fun j => foamBullet_mem_deg (isDeg_pieceCell L (.dot a j) R),
    foamBullet_mem_deg (isDeg_pieceCell L (.cup a b) R),
    foamBullet_mem_deg (isDeg_pieceCell L (.cap a b) R),
    foamBullet_mem_deg (isDeg_pieceCell L (.zip a b) R),
    foamBullet_mem_deg (isDeg_pieceCell L (.unzip a b) R),
    foamBullet_mem_deg (isDeg_pieceCell L (.assoc a b c) R),
    foamBullet_mem_deg (isDeg_pieceCell L (.coassoc a b c) R)⟩

/-- In `nFoam•` the identity web of a sequence has nothing in negative degree, and exactly the
scalars in degree `0`. -/
theorem bullet_id_end {K : Type u} [Field K] [CharZero K] (a : NFoamBulletDiagrams K n)
    (ha : eraseObject (label a) ≠ none) {η : 𝟙 a ⟶ 𝟙 a} {e : ℤ}
    (hη : η ∈ Grading.deg (𝟙 a) (𝟙 a) e) :
    (e < 0 → η = 0) ∧ (e = 0 → ∃! c : K, η = c • 𝟙 (𝟙 a)) := by
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 ha
  obtain ⟨m, hm, hd, h⟩ := (Hom₂.mem_degree_iff (gdeg := FoamGen.degree) (f := η)).1 hη
  have hη' : η = foam (𝟙 a) (𝟙 a) m :=
    h.symm.trans (foam_eq_mk (f := 𝟙 a) (g := 𝟙 a) hm).symm
  have hm₀ : m ∈ cellsBetween (𝟙 a) (𝟙 a) := hm
  have hm' : m ∈ foamCells K n (some l) [] [] := by
    simpa only [cellsBetween, word_id, hl] using hm₀
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨-, -, hz⟩ :=
      FurtherTheory.exists_closed_scalar_of_degree_le_zero (pos_and_le hl) he.le hm' hd
    rw [hη', ← foam_zero (𝟙 a) (𝟙 a), foam_eq_foam_iff hm₀ (zero_mem _), word_id, hl]
    exact (hz he).sub_mem_bulletIdeal
  · obtain ⟨c, hc, -⟩ :=
      FurtherTheory.exists_closed_scalar_of_degree_le_zero (pos_and_le hl) he.le hm' hd
    have heq : η = c • 𝟙 (𝟙 a) := by
      rw [hη', ← foam_one, ← foam_smul c (one_mem_cells _ _),
        foam_eq_foam_iff hm₀ (Submodule.smul_mem _ c (one_mem_cells _ _)), word_id, hl]
      exact hc.sub_mem_bulletIdeal
    exact ⟨c, heq, fun c' hc' =>
      (smul_left_injective K (bullet_id_ne_zero a ha) (heq.symm.trans hc')).symm⟩

/-- In `nFoam•` every foam from the identity web of `(n, …, n)` to itself is a unique multiple of
the identity. -/
theorem bullet_top_sheets {K : Type u} [Field K] [CharZero K] (hn : 0 < n)
    (a : NFoamBulletDiagrams K n) (m : ℕ) (ha : eraseObject (label a) = some (List.replicate m n))
    (η : 𝟙 a ⟶ 𝟙 a) : ∃! c : K, η = c • 𝟙 (𝟙 a) := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_foam η
  have hρ' : ρ ∈ foamCells K n (some (List.replicate m n)) [] [] := by
    simpa only [cellsBetween, word_id, ha] using hρ
  obtain ⟨c, hc⟩ := exists_sub_smul_one_mem_bulletIdeal hn hρ'
  have heq : foam (𝟙 a) (𝟙 a) ρ = c • 𝟙 (𝟙 a) := by
    rw [← foam_one, ← foam_smul c (one_mem_cells _ _),
      foam_eq_foam_iff hρ (Submodule.smul_mem _ c (one_mem_cells _ _)), word_id, ha]
    exact hc
  exact ⟨c, heq, fun c' hc' =>
    (smul_left_injective K (bullet_id_ne_zero a (by simp [ha])) (heq.symm.trans hc')).symm⟩

/-- In `nFoam•` the endomorphisms of the strand `1` are those of `H^*(ℙⁿ⁻¹)`: the powers below
`n` of the dot span them, one in each even degree from `0` to `2(n - 1)`, and are not zero
(`bullet_dots_ne_zero`). -/
theorem bullet_strand (a : NFoamBulletDiagrams ℚ n) (ha : eraseObject (label a) = some [1])
    {e : ℤ} {η : 𝟙 a ⟶ 𝟙 a} (hη : η ∈ Grading.deg (𝟙 a) (𝟙 a) e) :
    ((∀ d < n, 2 * (d : ℤ) ≠ e) → η = 0) ∧
      ∀ d < n, 2 * (d : ℤ) = e → ∃! c : ℚ,
        η = c • foam (𝟙 a) (𝟙 a) (pieceCell ℚ [] (.dot 1 0) [] ^ d) := by
  obtain ⟨m, hm, hd, h⟩ := (Hom₂.mem_degree_iff (gdeg := FoamGen.degree) (f := η)).1 hη
  have hη' : η = foam (𝟙 a) (𝟙 a) m :=
    h.symm.trans (foam_eq_mk (f := 𝟙 a) (g := 𝟙 a) hm).symm
  have hm' : m ∈ cellsBetween (𝟙 a) (𝟙 a) := hm
  simp only [cellsBetween, word_id, ha] at hm'
  refine ⟨fun he => ?_, fun d hdn he => ?_⟩
  · subst hη'
    refine ((foam_eq_foam_iff hm (zero_mem _)).2 ?_).trans (foam_zero _ _)
    rw [sub_zero, word_id, ha]
    exact mem_bulletIdeal_of_deg (fun d hd h => he d hd h.symm) hm' hd
  · subst he
    obtain ⟨c, rfl⟩ := eq_smul_dots_of_deg hm' hd
    have hdot : pieceCell ℚ [] (.dot 1 0) [] ^ d ∈ cellsBetween (𝟙 a) (𝟙 a) := by
      rw [cellsBetween, word_id, ha]
      exact pow_mem_cells (pieceCell_dot_mem (k := ℚ) (n := n) [] 1 0 []) d
    rw [hη', foam_smul c hdot]
    exact ⟨c, rfl, fun c' hc' =>
      smul_left_injective ℚ (bullet_dots_ne_zero d hdn a ha) hc'.symm⟩

/-- In `nFoam•` the 2-morphisms from `1{s}` to `1{t}` on the strand `1` have dimension one for
`s - t = 0, 2, …, 2 (n - 1)` and dimension zero otherwise: together they are `H^*(ℙⁿ⁻¹)`. -/
theorem bullet_strand_rank (x : NFoamBullet ℚ n)
    (hx : eraseObject (label (underObj x)) = some [1]) (s t : ℤ) :
    letI := (NFoamBullet ℚ n).str.linear x x
    Module.rank ℚ ((Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) s) : x ⟶ x) ⟶
        Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) t)) =
      ((Finset.range n).filter fun d : ℕ => s - t = 2 * (d : ℤ)).card := by
  let := (NFoamBullet ℚ n).str.linear x x
  by_cases h : ∃ d < n, s - t = 2 * (d : ℤ)
  · obtain ⟨d, hd, e⟩ := h
    have hc : (Finset.range n).filter (fun j : ℕ => s - t = 2 * (j : ℤ)) = {d} := by
      ext j; simp; omega
    rw [hc, Finset.card_singleton, Nat.cast_one, rank_eq_one_iff]
    let v : (Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) s) : x ⟶ x) ⟶
        Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) t) := fun _ _ =>
      ⟨foam (𝟙 (underObj x)) (𝟙 (underObj x)) (pieceCell ℚ [] (.dot 1 0) [] ^ d),
        foamBullet_mem_deg (of_eq (isDeg_pow (isDeg_pieceCell [] (.dot 1 0) []) d) (by
          simp [FoamGen.degree]; omega))⟩
    refine ⟨v, fun h0 => bullet_dots_ne_zero d hd (underObj x) hx
      (congrArg Subtype.val (congrFun (congrFun h0 ⟨⟩) ⟨⟩)), fun w => ?_⟩
    obtain ⟨c, hc, -⟩ := (bullet_strand (underObj x) hx (w ⟨⟩ ⟨⟩).2).2 d hd e.symm
    exact ⟨c, funext fun _ => funext fun _ => Subtype.ext hc.symm⟩
  · have hc : (Finset.range n).filter (fun j : ℕ => s - t = 2 * (j : ℤ)) = ∅ := by
      ext j; simp; exact fun hj hs => h ⟨j, hj, hs⟩
    have h0 (v : (Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) s) : x ⟶ x) ⟶
        Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) t)) : v = fun _ _ => 0 :=
      funext fun _ => funext fun _ => Subtype.ext
        ((bullet_strand (underObj x) hx (v ⟨⟩ ⟨⟩).2).1 fun d hd he => h ⟨d, hd, he.symm⟩)
    rw [hc, Finset.card_empty, Nat.cast_zero, rank_zero_iff]
    exact ⟨fun v w => (h0 v).trans (h0 w).symm⟩

open FurtherTheory in
/-- In `nFoam•` the Schur functions of the partitions with at most `a` parts, each at most `n - a`,
are a basis of the foams from the strand `a` to itself: these are `H^*(Gr_a(ℂⁿ))`. -/
theorem bullet_grassmannian {K : Type u} [Field K] [CharZero K] {a : ℕ}
    (x : NFoamBulletDiagrams K n) (hx : eraseObject (label x) = some [a]) (η : 𝟙 x ⟶ 𝟙 x) :
    ∃! c : boxPartitions a (n - a) → K, η = ∑ α, c α • foam (𝟙 x) (𝟙 x)
      (facetDecor K [] a [] (columnSchur K a (colLengths (fun i => (α.1 i : ℕ)) (n - a)))) := by
  obtain ⟨m, hm, rfl⟩ := exists_foam η
  obtain ⟨ha, hn⟩ := pos_and_le_of_eraseObject hx
  have key (c : boxPartitions a (n - a) → K) := foam_eq_sum_smul_iff Finset.univ c
    (fun α => boxSheet_mem_cellsBetween hx rfl rfl α.1) hm
  rw [cellsBetween, hx] at hm
  rw [hx] at key
  exact (existsUnique_congr key).2 (existsUnique_sum_boxSheet ha hn hm)

/-- In `nFoam•` the 2-morphisms from `1{s}` to `1{t}` on the strand `a` have as dimension the number
of partitions of `(s - t) / 2` with at most `a` parts, each at most `n - a`: together they have the
graded dimension of `H^*(Gr_a(ℂⁿ))`. -/
theorem bullet_grassmannian_rank {K : Type u} [Field K] [CharZero K] {a : ℕ}
    (x : NFoamBullet K n) (hx : eraseObject (label (underObj x)) = some [a]) (s t : ℤ) :
    letI := (NFoamBullet K n).str.linear x x
    Module.rank K ((Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) s) : x ⟶ x) ⟶
        Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) t)) =
      ((boxPartitions a (n - a)).filter fun α => s - t = 2 * ∑ i, ((α i : ℕ) : ℤ)).card := by
  let := (NFoamBullet K n).str.linear x x
  let F : (x : FormalSums _) ⟶ x := Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) s)
  let G : x ⟶ x := Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) t)
  let ev : (F ⟶ G) →ₗ[K] (𝟙 (underObj x) ⟶ 𝟙 (underObj x)) :=
    { toFun := fun v => (v ⟨⟩ ⟨⟩).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev := fun v w h => funext fun _ => funext fun _ => Subtype.ext h
  obtain ⟨e⟩ := FurtherTheory.nonempty_linearEquiv_boxPartitions (d := s - t) hx rfl rfl ev hev
    fun η => ⟨fun h => ⟨fun _ _ => ⟨η, h⟩, rfl⟩, by rintro ⟨v, rfl⟩; exact (v ⟨⟩ ⟨⟩).2⟩
  rw [e.rank_eq, rank_fun', Fintype.card_subtype, Finset.univ_eq_attach, Finset.filter_attach
    (fun α : Fin a → Fin (n - a + 1) => 2 * ∑ i, ((α i : ℕ) : ℤ) = s - t), Finset.card_map,
    Finset.card_attach]
  simp only [eq_comm]

/-- In `nFoam•` with `n = 1` every 2-morphism of formal sums given by a dot is zero. -/
theorem bullet_sums (x : NFoamBullet k 1) : eraseObject (label (underObj x)) = some [1] →
    ∀ φ : (Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) 2) : x ⟶ x) ⟶
        Shifted.oneSum (Shifted.shift (𝟙 (underObj x)) 0),
      (φ ⟨⟩ ⟨⟩).1 =
          foam (𝟙 (underObj x)) (𝟙 (underObj x)) (pieceCell k [] (.dot 1 0) []) →
        (φ ⟨⟩ ⟨⟩).1 = 0 := fun hx φ hφ => by
  rw [hφ]
  simpa using bullet_dots_zero (underObj x) hx

/-- In the bicategory that `nFoam•` carries for `n = 2` there is a non-zero 2-morphism from `1{2}`
to `1{0}`, the dot. -/
theorem str_bullet_dot_ne_zero (a : NFoamBullet ℚ 2) : eraseObject (label (underObj a)) = some [1] →
    letI := (NFoamBullet ℚ 2).str.bicategory
    let F : a ⟶ a := ⟨PUnit, fun _ => Shifted.Hom.mk (𝟙 (underObj a)) 2⟩
    let G : a ⟶ a := ⟨PUnit, fun _ => Shifted.Hom.mk (𝟙 (underObj a)) 0⟩
    Nontrivial (F ⟶ G) := fun ha => by
  let x := underObj a
  refine ⟨fun _ _ => ⟨foam (𝟙 x) (𝟙 x) (pieceCell ℚ [] (.dot 1 0) []),
      Grading.mem_of_eq (show (2 : ℤ) = 2 - 0 by norm_num)
        (foamBullet_mem_deg (isDeg_pieceCell [] (.dot 1 0) []))⟩,
    fun _ _ => ⟨0, zero_mem _⟩, fun h => bullet_dots_ne_zero 1 one_lt_two x ha ?_⟩
  rw [pow_one]
  exact congrArg Subtype.val (congrFun (congrFun h ⟨⟩) ⟨⟩)

/-- In `nFoam•` at `n = 2` a dot leads from one sum of shifted strands `1` to another, and nothing
leads back. -/
theorem str_bullet_one_way (a : NFoamBullet ℚ 2) (ha : a = FormalSums.of ⟨some [1]⟩) :
    letI := (NFoamBullet ℚ 2).str.bicategory
    ∃ F G : a ⟶ a, Nontrivial (F ⟶ G) ∧ Subsingleton (G ⟶ F) := by
  subst ha
  let x : NFoamBulletDiagrams ℚ 2 := obj (some [1])
  have h0 {ζ : 𝟙 x ⟶ 𝟙 x} (h : ζ ∈ Grading.deg (𝟙 x) (𝟙 x) (0 - 2)) : ζ = 0 :=
    (bullet_strand x rfl h).1 fun d _ => by omega
  exact ⟨_, _, str_bullet_dot_ne_zero (sumsOf x) rfl, ⟨fun η θ => funext fun p => funext fun q =>
    Subtype.ext ((h0 (η p q).2).trans (h0 (θ p q).2).symm)⟩⟩

/-- In `nFoam•` at `n = 1` 2-morphisms between sums of shifted strands `1` go in both directions or
in neither: nothing outside degree zero is left. -/
theorem str_bullet_two_way (a : NFoamBullet ℚ 1) (ha : a = FormalSums.of ⟨some [1]⟩) :
    letI := (NFoamBullet ℚ 1).str.bicategory
    ∀ F G : a ⟶ a, Nontrivial (F ⟶ G) → Nontrivial (G ⟶ F) := by
  classical
  subst ha
  intro F G hFG
  obtain ⟨η, θ, hne⟩ := hFG
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hp
  have hw : ∀ f : (obj (some [1]) : NFoamBulletDiagrams ℚ 1) ⟶ obj (some [1]),
      ¬Limits.IsZero f → f = 𝟙 _ := fun f hf => word_injective (eq_nil_of_wordAct_one
    ((wordAct_word f).resolve_right fun h => hf (isZero_of_wordAct h)))
  have hF : (F.X p).1 = 𝟙 _ := hw _ fun h => hq (Subtype.ext (h.eq_of_src _ _))
  have hG : (G.X q).1 = 𝟙 _ := hw _ fun h => hq (Subtype.ext (h.eq_of_tgt _ _))
  have ht : (F.X p).2 - (G.X q).2 = 0 := by
    by_contra hd
    have z : ∀ {f g : (obj (some [1]) : NFoamBulletDiagrams ℚ 1) ⟶ obj (some [1])}, f = 𝟙 _ →
        g = 𝟙 _ → ∀ ζ : f ⟶ g, ζ ∈ Grading.deg f g ((F.X p).2 - (G.X q).2) → ζ = 0 := by
      rintro f g rfl rfl ζ h
      refine (bullet_strand (n := 1) _ rfl h).1 fun d hd' => ?_
      obtain rfl := Nat.lt_one_iff.1 hd'
      exact fun he => hd (by simpa using he.symm)
    exact hq (Subtype.ext ((z hF hG _ (η p q).2).trans (z hF hG _ (θ p q).2).symm))
  have hx : F.X p = G.X q := Shifted.Hom.ext (hF.trans hG.symm) (sub_eq_zero.1 ht)
  refine ⟨fun q' p' => if h : q' = q ∧ p' = p then eqToHom (by rw [h.1, h.2, hx]) else 0,
    fun _ _ => 0, fun h0 => ?_⟩
  have h1 := congrFun (congrFun h0 q) p
  rw [dif_pos ⟨rfl, rfl⟩] at h1
  refine hq ?_
  have key : ∀ {C : Type} [Category.{0} C] [Preadditive C] {X Y : C} (e : Y = X),
      eqToHom e = (0 : Y ⟶ X) → 𝟙 Y = 0 := by
    intro C _ _ X Y e h
    subst e
    simpa using h
  have h2 : 𝟙 (G.X q) = 0 := key _ h1
  rw [← Category.comp_id (η p q), ← Category.comp_id (θ p q), h2, Limits.comp_zero,
    Limits.comp_zero]

end FoamCat.NFoamTest
