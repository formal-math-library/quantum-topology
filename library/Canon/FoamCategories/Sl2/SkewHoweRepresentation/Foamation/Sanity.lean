/-
Tests for the foamation 2-functors.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation.Foamation
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.DotPowers
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FreeWebs
import Canon.Lemmas.FoamCategories.Sl2.MoveIsos
import Canon.Lemmas.FoamCategories.Sl2.NormalLadders
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweInverses
import Canon.Lemmas.Supplements.FoamCategories.SkewHoweEquivalence
import Canon.Lemmas.FurtherNotions.Foamation.FoamationValues
import Mathlib.Tactic

/-!
# Tests for the foamation 2-functors

On `U_Q(sl_m)`:

* A weight goes to the sequence of labels that the source gives it, or to the zero object; on three
  uprights the values are computed.
* A word in `E_i` and `F_i` goes to its ladder with the same shift, or to zero where a label would
  leave `0`, `1`, `2`.
* The constraints are identity foams, and a generating diagram goes to its foam. A combination of
  diagrams goes to zero exactly if its foams follow from the relations; no power of a dot does.
* The foams of the dots, crossings, cups and caps are those of the source, with the signs that its
  labels `a_i` give. Two dots go to the sphere with three dots, and over `a_i = 2`, `a_{i+1} = 0`
  the crossing of `E_i` with itself does not go to zero.
* The images of `E_i F_i`, `F_i E_i` and `E_i F_j` satisfy the relations of quantum `sl_m`.

With the images of idempotents:

* It is a 2-representation of skew Howe type, and every 2-functor with its values is equivalent to
  it, so no choice in its construction matters.
* It extends the 2-functor on `U_Q(sl_m)`, and every extension is isomorphic to it.
* Divided powers `E_i^(r)` and `F_i^(r)` go to the ladder with one rung labelled `r`, or to zero
  where there is none, as for `r ≥ 3`.
* With values in the Karoubi envelope of foams it is induced by the 2-functor on `U_Q(sl_m)`.
-/

namespace FoamCat.Sl2.FoamationSanity

open CategoryTheory Bicategory Limits PresentedBicategory FurtherTheory FurtherNotions.Foamation
open NodeReversal (uCells uDegree)

noncomputable section

variable {m : ℕ} {N : ℕ}

/-- The weight `λ` as an object of `U_Q(sl_m)`. -/
abbrev weight (lam : Fin (m - 1) → ℤ) : CategorifiedSl ℤ m := SlDiagrams.weightObj m lam

/-- The word `w` over the weight `λ`, shifted by `t`, in `U_Q(sl_m)`. -/
abbrev word (w : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ)
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ) : weight lam ⟶ weight mu :=
  Shifted.oneSum (B := SlDiagrams ℤ m) (Shifted.Hom.mk (homMk w hw) t)

section Objects

/-- A sequence `a_1, …, a_m` with the sum `N` and `a_{i+1} - a_i = λ_i`. -/
def IsLabels (N : ℕ) (lam : Fin (m - 1) → ℤ) (a : Labels m) : Prop :=
  ∑ j, (a j : ℕ) = N ∧ ∀ i : Fin (m - 1),
    ((a ⟨i + 1, by have := i.isLt; omega⟩ : ℕ) : ℤ) - (a ⟨i, by have := i.isLt; omega⟩ : ℕ) = lam i

/-- Read from the other end these are the sequences of labels with the weight `λ`. -/
theorem hasWeight_iff (lam : Fin (m - 1) → ℤ) (a : Labels m) :
    HasWeight N (lam ∘ Fin.rev) (a ∘ Fin.rev) ↔ IsLabels N lam a := by
  unfold HasWeight IsLabels
  refine and_congr (by rw [← Equiv.sum_comp Fin.revPerm]; simp) ⟨fun h i => ?_, fun h i => ?_⟩
  · have := h i.rev
    simp only [Step.gap, Step.left, Step.right, Function.comp_apply, Fin.rev_rev] at this
    convert this using 3 <;>
      · congr 1
        refine congrArg a (Fin.ext ?_)
        have := i.isLt
        simp [Fin.val_rev]
        omega
  · have := h i.rev
    simp only [Step.gap, Step.left, Step.right, Function.comp_apply]
    convert this using 3 <;>
      · congr 1
        refine congrArg a (Fin.ext ?_)
        have := i.isLt
        simp [Fin.val_rev]
        omega

/-- Numbered from the front, a weight goes to its sequence `a_1, …, a_m`. -/
theorem obj_front {lam : Fin (m - 1) → ℤ} {a : Labels m} (h : IsLabels N lam a) :
    (CategorifiedSl.foamation N).1.obj (weight lam) = Foam.obj m (some (a ∘ Fin.rev)) :=
  congrArg (Foam.obj m) (ofWeight_eq_some_iff.2 ((hasWeight_iff lam a).2 h))

/-- A weight without such a sequence goes to the zero object. -/
theorem obj_front_none {lam : Fin (m - 1) → ℤ} (h : ∀ a : Labels m, ¬IsLabels N lam a) :
    (CategorifiedSl.foamation N).1.obj (weight lam) = Foam.obj m none := by
  refine congrArg (Foam.obj m) (Option.eq_none_iff_forall_ne_some.2 fun ℓ e => h (ℓ ∘ Fin.rev) ?_)
  refine (hasWeight_iff lam _).1 ?_
  have e' : HasWeight N (lam ∘ Fin.rev) ℓ := ofWeight_eq_some_iff.1 e
  have : (ℓ ∘ Fin.rev) ∘ Fin.rev = ℓ := funext fun j => congrArg ℓ (Fin.rev_rev j)
  rwa [this]

/-- For the sum `3` the weight `(2, -1)` of `sl_3` goes to `a_1, a_2, a_3 = 0, 2, 1`, listed from
`a_3` to `a_1`. -/
theorem obj_three :
    (CategorifiedSl.foamation 3).1.obj (weight (m := 3) ![2, -1]) =
      Foam.obj 3 (some ![1, 2, 0]) :=
  congrArg (Foam.obj 3) (ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩)

/-- For the sum `2` the weight `(2, -1)` goes to the zero object. -/
theorem obj_three_none :
    (CategorifiedSl.foamation 2).1.obj (weight (m := 3) ![2, -1]) = Foam.obj 3 none :=
  obj_front_none (by unfold IsLabels; decide)

end Objects

section Words

variable {w v : List (KacMoody.Letter (Fin (m - 1)))} {lam mu nu : Fin (m - 1) → ℤ}
  (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu)
  (hv : wordAct (KacMoody.act (slRoot m)) v mu = nu) (s t : ℤ)

/-- A word goes to its ladder of rungs labelled `1` with the same shift, or to the empty sum. -/
theorem map_word : Nonempty ((CategorifiedSl.foamation N).1.map (word w lam mu hw t) ≅
    Foam.ladderSum _ _ (ladderOf true w) t) :=
  ⟨wordLadderIso (translation_avoidsZero true N) w lam mu hw t⟩

/-- The only summand of the image of a word is its ladder, with the same shift. -/
theorem map_word_apply (p : ((CategorifiedSl.foamation N).1.map (word w lam mu hw t)).ι) :
    (((CategorifiedSl.foamation N).1.map (word w lam mu hw t)).X p).1.1 = ladderOf true w ∧
      (((CategorifiedSl.foamation N).1.map (word w lam mu hw t)).X p).2 = t :=
  ⟨rfl, rfl⟩

/-- A word whose ladder would have a label outside `0`, `1`, `2` goes to zero. -/
theorem map_word_isZero
    (h : wordAct Rung.act (ladderOf true w) (ofWeight N (weightFrom true lam)) = none) :
    IsZero ((CategorifiedSl.foamation N).1.map (word w lam mu hw t)) :=
  PartialTranslation.isZero_sumMap (translation true N)
    (M := word w lam mu hw t) fun _ hg => hg h

/-- Where a word has a ladder it goes to this ladder with the same shift. -/
theorem map_web (h : wordAct Rung.act (ladderOf true w) (ofWeight N (weightFrom true lam)) =
    ofWeight N (weightFrom true mu)) (h' : ofWeight N (weightFrom true mu) ≠ none) :
    Nonempty ((CategorifiedSl.foamation N).1.map (word w lam mu hw t) ≅
      Foam.web (ladderOf true w) t h) :=
  ⟨(translation true N).sumMapOfGood (a := FormalSums.of (SlDiagrams.weightObj m lam))
    (b := FormalSums.of (SlDiagrams.weightObj m mu)) (Shifted.Hom.mk (homMk w hw) t)
    (h.trans_ne h')⟩

/-- The constraints at identities are identity foams. -/
theorem mapId_hom (a : CategorifiedSl ℤ m) :
    ((CategorifiedSl.foamation N).1.mapId a).hom = Foam.matrix 1 _ _ :=
  rfl

/-- The constraints at composites of words are identity foams. -/
theorem mapComp_hom :
    ((CategorifiedSl.foamation N).1.mapComp (word w lam mu hw s) (word v mu nu hv t)).hom =
      Foam.matrix 1 _ _ := by
  let T := translation (m := m) true N
  have : Subsingleton (T.sumMap (word w lam mu hw s) ≫ T.sumMap (word v mu nu hv t)).ι :=
    ⟨fun x y => Prod.ext (Subtype.ext (Subsingleton.elim (α := PUnit) x.1.1 y.1.1))
      (Subtype.ext (Subsingleton.elim (α := PUnit) x.2.1 y.2.1))⟩
  refine (congrArg Iso.hom (laddersComp_eq N _ _)).trans ?_
  exact (rep_const_of_subsingleton
    (T.rep_sumMapComp_hom (word w lam mu hw s) (word v mu nu hv t))).ext
      (rep_matrix_one fun _ _ => ⟨List.map_append .., rfl⟩) fun _ _ => rfl

end Words

section Foams

variable {lam mu : Fin (m - 1) → ℤ} (s t : ℤ)

/-- A 2-morphism of `Foam m` vanishes exactly if its representatives are relations. -/
theorem eq_zero_iff_of_rep {a b : Foam m} {F G : a ⟶ b} {φ : F ⟶ G} {ρ : F.ι → G.ι → Cell m}
    (h : Rep φ ρ) : φ = 0 ↔ ∀ p q, ρ p q ∈ foamIdeal (Foam.labelsOf a) (F.X p).1.1 (G.X q).1.1 := by
  have key : ∀ p q, (φ p q).1 = 0 ↔
      ρ p q ∈ foamIdeal (Foam.labelsOf a) (F.X p).1.1 (G.X q).1.1 := fun p q => by
    obtain ⟨hc, e⟩ := h p q
    rw [e]
    exact cell_eq_zero_iff
  refine ⟨fun h0 p q => (key p q).1 (by rw [h0]; rfl), fun h0 => ?_⟩
  exact funext fun p => funext fun q => Subtype.ext ((key p q).2 (h0 p q))

/-- A combination of diagrams between two words goes to zero exactly if its foams follow from the
relations, where both words have ladders. -/
theorem map₂_eq_zero_iff {x y : List (KacMoody.Letter (Fin (m - 1)))}
    (hx : wordAct (KacMoody.act (slRoot m)) x lam = mu)
    (hy : wordAct (KacMoody.act (slRoot m)) y lam = mu) {γ : SlCell m} (hγ : γ ∈ uCells lam x y)
    (hdeg : γ ∈ PreCell.homogeneousPart ℤ uDegree (s - t))
    (h : wordAct Rung.act (ladderOf true x) (ofWeight N (weightFrom true lam)) ≠ none)
    (h' : wordAct Rung.act (ladderOf true y) (ofWeight N (weightFrom true lam)) ≠ none) :
    (CategorifiedSl.foamation N).1.map₂
        (SlDiagrams.matrix γ (word x lam mu hx s) (word y lam mu hy t)) = 0 ↔
      diagramFoam true (ofWeight N (weightFrom true lam)) γ ∈
        foamIdeal (ofWeight N (weightFrom true lam)) (ladderOf true x) (ladderOf true y) := by
  have hA : Rep _ fun _ _ => γ := rep_slMatrix_word (hd := hx) (hc := hy) hγ hdeg
  have e := eq_zero_iff_of_rep ((translation (m := m) true N).rep_sumMap₂ hA)
  refine (Eq.congr_left (foams_eq N _)).trans (e.trans ⟨fun h0 => ?_, fun h0 p q => h0⟩)
  exact h0 ⟨PUnit.unit, h⟩ ⟨PUnit.unit, h'⟩

/-- **A generating diagram goes to its foam**, after the sign between it and the diagram of the
source. -/
theorem map₂_generator (g : SlGen m) (mu : Fin (m - 1) → ℤ)
    (hd : wordAct (KacMoody.act (slRoot m)) (g.dom KacMoody.leftDom) (g.reg KacMoody.leftReg) = mu)
    (hc : wordAct (KacMoody.act (slRoot m)) (g.cod KacMoody.leftCod) (g.reg KacMoody.leftReg) = mu)
    (hst : s - t = g.deg (QuantumGroup.glCartan m) (slCoroot m)
      (KacMoody.leftDeg (QuantumGroup.glCartan m) (slCoroot m))) :
    (CategorifiedSl.foamation N).1.map₂
        (SlDiagrams.matrix ((sourceSign true g : ℤ) • FreeAlgebra.ι ℤ ([], g, []))
          (word _ _ mu hd s) (word _ _ mu hc t)) =
      generatorFoam true N g _ _ := by
  have hA := rep_slMatrix_word (hd := hd) (hc := hc)
    (γ := (sourceSign true g : ℤ) • FreeAlgebra.ι ℤ ([], g, []))
    (Submodule.smul_mem _ _ (gen_mem_cells g (hd.trans hc.symm)))
    (Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) hst.symm))
  refine (map₂_eq N hA).trans ?_
  refine congrArg (Foam.matrix · _ _) ?_
  rw [map_smul, diagramFoam_gen, sourceFoam, smul_smul, Int.units_coe_mul_self, one_smul]
  rfl

/-- **No power of a dot on `E_i` goes to zero** where `E_i` has a ladder. -/
theorem map₂_dot_pow_ne_zero {i : Fin (m - 1)}
    (hw : wordAct (KacMoody.act (slRoot m)) [(1, i)] lam = mu)
    (h : wordAct Rung.act (ladderOf true [(1, i)]) (ofWeight N (weightFrom true lam)) ≠ none)
    (n : ℕ) :
    (CategorifiedSl.foamation N).1.map₂
      (SlDiagrams.matrix (FreeAlgebra.ι ℤ ([], Sum.inl (i, lam), []) ^ n)
        (word [(1, i)] lam mu hw (t + 2 * n)) (word [(1, i)] lam mu hw t)) ≠ 0 := by
  let g : SlGen m := Sum.inl (i, lam)
  have hdeg : (FreeAlgebra.ι ℤ ([], g, []) : SlCell m) ^ n ∈
      PreCell.homogeneousPart ℤ uDegree (t + 2 * n - t) :=
    mem_homogeneousPart_of_eq (pow_mem_homogeneousPart (ι_mem_homogeneousPart _) n)
      (by change (n : ℤ) * (2 * ((1 : ℕ) : ℤ)) = _; push_cast; ring)
  intro h0
  have hm := (map₂_eq_zero_iff (t + 2 * n) t hw hw (pow_mem_cells (gen_mem_cells g rfl) n) hdeg
    h h).1 h0
  obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1
    fun hy : ofWeight N (weightFrom true lam) = none => h ((congrArg _ hy).trans (wordAct_none _))
  obtain ⟨ℓ', hℓ'⟩ := Option.ne_none_iff_exists'.1 h
  rw [hℓ] at hℓ' hm
  obtain ⟨b1, b2⟩ := act_bounds (l := .single (1, nodeFrom true i)) hℓ'
  have hg : sourceFoam true g (some ℓ) =
      (sourceSign true g : ℤ) • foamCell (some ℓ) [] (.rungDot (1, nodeFrom true i)) [] := by
    simp [g, sourceFoam, drawnFoam, nodeFrom]
  have hm' := Submodule.smul_mem _ ((sourceSign true g ^ n : ℤˣ) : ℤ) hm
  rw [map_pow, diagramFoam_gen, hg, smul_pow, smul_smul, Units.val_pow_eq_pow_val, ← mul_pow,
    Int.units_coe_mul_self, one_pow, one_smul,
    ← Polynomial.aeval_X (R := ℤ) (foamCell (some ℓ) [] (.rungDot (1, nodeFrom true i)) []),
    ← map_pow] at hm'
  refine pow_ne_zero n Polynomial.X_ne_zero ((DotPowers.aeval_rungDot_mem_foamIdeal_iff
    (fun e => ?_) fun e => ?_).1 hm')
  · simp [Rung.step, Rung.label, e] at b1
  · simp [Rung.step, Rung.label, e] at b2

/-- The 2-functor is additive on 2-morphisms. -/
theorem map₂_add {a b : CategorifiedSl ℤ m} {F G : a ⟶ b} (η θ : F ⟶ G) :
    (CategorifiedSl.foamation N).1.map₂ (η + θ) =
      (CategorifiedSl.foamation N).1.map₂ η + (CategorifiedSl.foamation N).1.map₂ θ :=
  categorifiedSl_map₂_add N η θ

end Foams

/-- Rungs that do not end where the other one starts act in either order. -/
theorem act_swap {a b : Step m} (h₁ : a.source ≠ b.target) (h₂ : a.target ≠ b.source)
    {ℓ ν ℓ' : Labels m} (hb : (Rung.single b).act (some ℓ) = some ν)
    (ha : (Rung.single a).act (some ν) = some ℓ') :
    wordAct Rung.act [.single b, .single a] (some ℓ) = some ℓ' := by
  obtain ⟨b1, b2⟩ := act_bounds ha
  obtain ⟨c1, c2⟩ := act_bounds hb
  have e1 := act_apply hb a.source
  have e2 := act_apply hb a.target
  have h0 : ∃ μ, (Rung.single a).act (some ℓ) = some μ := by
    refine Option.isSome_iff_exists.1 ?_
    rw [Rung.act, dif_pos]
    · rfl
    simp only [Rung.step, Rung.label] at b1 b2 c1 c2 e1 e2 ⊢
    split_ifs at e1 e2 <;> constructor <;> omega
  obtain ⟨μ, hμ⟩ := h0
  have f1 := act_apply hμ b.source
  have f2 := act_apply hμ b.target
  rw [wordAct_cons, wordAct_cons, wordAct_nil, hμ]
  refine act_eq_some ?_ ?_ fun j => by rw [act_apply ha j, act_apply hb j, act_apply hμ j]; ring
  · simp only [Rung.step, Rung.label] at b1 c1 e1 f1 ⊢
    rcases eq_or_ne b.source a.source with h | h
    · rw [← h] at b1 e1
      simp only [h₂.symm, if_false] at f1
      split_ifs at e1 f1 <;> omega
    · simp only [h, h₂.symm, if_false] at f1
      omega
  · simp only [Rung.step, Rung.label] at b2 c2 e2 f2 ⊢
    rcases eq_or_ne b.target a.target with h | h
    · rw [← h] at b2 e2
      simp only [h₁.symm, if_false] at f2
      split_ifs at e2 f2 <;> omega
    · simp only [h, h₁.symm, if_false] at f2
      omega

/-- Rungs that do not end where the other one starts lead to the same labels in either order. -/
theorem wordAct_swap {a b : Step m} (h₁ : a.source ≠ b.target) (h₂ : a.target ≠ b.source)
    (y : Option (Labels m)) :
    wordAct Rung.act [.single a, .single b] y = wordAct Rung.act [.single b, .single a] y := by
  have key : ∀ {a b : Step m}, a.source ≠ b.target → a.target ≠ b.source → ∀ {ℓ' : Labels m},
      wordAct Rung.act [.single a, .single b] y = some ℓ' →
        wordAct Rung.act [.single b, .single a] y = some ℓ' := fun {a b} h₁ h₂ ℓ' h => by
    rcases y with _ | ℓ
    · exact h
    rcases hν : (Rung.single b).act (some ℓ) with _ | ν
    · simp [hν, Rung.act_none] at h
    · exact act_swap h₁ h₂ hν (by simpa [hν] using h)
  exact Option.ext fun ℓ' => ⟨key h₁ h₂, key h₂.symm h₁.symm⟩

/-!
The isomorphisms between the images of `E_i F_j` and `F_j E_i`.
-/

section Digons

variable {lam mu : Fin (m - 1) → ℤ} (t : ℤ) {e : ℤˣ} {i : Fin (m - 1)} {ℓ : Labels m}
  (hℓ : ofWeight N (weightFrom true lam) = some ℓ)
  (hw : wordAct (KacMoody.act (slRoot m)) [(e, i), (-e, i)] lam = lam)

include hℓ

/-- A digon between the labels `0` and `2` is the sum of two identities, shifted by `±1`. -/
theorem map_circle (hs : ℓ (Step.source (e, nodeFrom true i)) = 0)
    (ht : ℓ (Step.target (e, nodeFrom true i)) = 2) :
    haveI := hasBinaryBiproducts_of_finite_biproducts
      ((CategorifiedSl.foamation N).1.obj (weight lam) ⟶
        (CategorifiedSl.foamation N).1.obj (weight lam))
    Nonempty ((CategorifiedSl.foamation N).1.map (word _ lam lam hw t) ≅
      (CategorifiedSl.foamation N).1.map (word [] lam lam rfl (t - 1)) ⊞
        (CategorifiedSl.foamation N).1.map (word [] lam lam rfl (t + 1))) := by
  let C := Foam.obj m (ofWeight N (weightFrom true lam)) ⟶
    Foam.obj m (ofWeight N (weightFrom true lam))
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have key : ∀ {X Y X' Y' : C}, (X ≅ X') → (Y ≅ Y') → (X' ⊞ Y' ≅ X ⊞ Y) :=
    fun e e' => (biprod.mapIso e e').symm
  have hd := wordAct_digon (a := (e, nodeFrom true i)) (ℓ := ℓ) (by rw [ht]; decide)
    (by rw [hs]; decide)
  rw [← hℓ] at hd
  have hn : ofWeight N (weightFrom true lam) ≠ none := by simp [hℓ]
  have hc := splitsTwo_circle (a := (e, nodeFrom true i)) (ℓ := ℓ) hs ht
  rw [← hℓ] at hc
  obtain ⟨α⟩ := map_web hw t hd hn
  obtain ⟨β⟩ := map_web (w := []) (mu := lam) rfl (t - 1) rfl hn
  obtain ⟨γ⟩ := map_web (w := []) (mu := lam) rfl (t + 1) rfl hn
  obtain ⟨δ⟩ := FreeFoam.nonempty_iso_biprod hc (hu := hd) (hv := rfl) t
  exact ⟨α ≪≫ δ ≪≫ key β γ⟩

/-- A digon between labels that differ by `1` is the identity. -/
theorem map_tube (h : (ℓ (Step.target (e, nodeFrom true i)) : ℕ) =
    ℓ (Step.source (e, nodeFrom true i)) + 1) :
    Nonempty ((CategorifiedSl.foamation N).1.map (word _ lam lam hw t) ≅
      (CategorifiedSl.foamation N).1.map (word [] lam lam rfl t)) := by
  have hn : ofWeight N (weightFrom true lam) ≠ none := by simp [hℓ]
  have hd := wordAct_digon (a := (e, nodeFrom true i)) (ℓ := ℓ) (by omega) (by omega)
  have hc := ladderIso_tube (a := (e, nodeFrom true i)) (ℓ := ℓ) h
  rw [← hℓ] at hd hc
  obtain ⟨α⟩ := map_web hw t hd hn
  obtain ⟨β⟩ := map_web (w := []) (mu := lam) rfl t rfl hn
  obtain ⟨δ⟩ := FreeFoam.nonempty_iso hc (hu := hd) (hv := rfl) t
  exact ⟨α ≪≫ δ ≪≫ β.symm⟩

/-- Over two labels `1` the two digons are isomorphic. -/
theorem map_square (hs : ℓ (Step.source (e, nodeFrom true i)) = 1)
    (ht : ℓ (Step.target (e, nodeFrom true i)) = 1)
    (hw' : wordAct (KacMoody.act (slRoot m)) [(-e, i), (e, i)] lam = lam) :
    Nonempty ((CategorifiedSl.foamation N).1.map (word _ lam lam hw t) ≅
      (CategorifiedSl.foamation N).1.map (word _ lam lam hw' t)) := by
  have hn : ofWeight N (weightFrom true lam) ≠ none := by simp [hℓ]
  let a : Step m := (e, nodeFrom true i)
  have hd := wordAct_digon (a := a) (ℓ := ℓ) (by simp [a, ht]) (by simp [a, hs])
  have hd' := wordAct_digon (a := a.reverse) (ℓ := ℓ) (by rw [Step.target_reverse]; simp [a, hs])
    (by rw [Step.source_reverse]; simp [a, ht])
  rw [Step.reverse_reverse] at hd'
  have hc := ladderIso_square a (ℓ := ℓ) hs ht
  rw [← hℓ] at hd hd' hc
  obtain ⟨α⟩ := map_web hw t hd hn
  obtain ⟨β⟩ := map_web hw' t hd' hn
  obtain ⟨δ⟩ := FreeFoam.nonempty_iso hc (hu := hd) (hv := hd') t
  exact ⟨α ≪≫ δ ≪≫ β.symm⟩

/-- Where a label would leave `0`, `1`, `2` the digon is zero. -/
theorem map_digon_isZero (h : (ℓ (Step.target (e, nodeFrom true i)) : ℕ) = 0 ∨
    (ℓ (Step.source (e, nodeFrom true i)) : ℕ) = 2) :
    IsZero ((CategorifiedSl.foamation N).1.map (word _ lam lam hw t)) :=
  PartialTranslation.isZero_sumMap (translation true N)
    (M := word _ lam lam hw t) fun _ hg => hg
      ((congrArg _ hℓ).trans (wordAct_digon_eq_none (a := (e, nodeFrom true i)) h))

omit hℓ in
/-- `E` and `F` at different nodes commute. -/
theorem map_commute {j : Fin (m - 1)} (hij : i ≠ j)
    (hw : wordAct (KacMoody.act (slRoot m)) [(1, i), (-1, j)] lam = mu)
    (hv : wordAct (KacMoody.act (slRoot m)) [(-1, j), (1, i)] lam = mu) :
    Nonempty ((CategorifiedSl.foamation N).1.map (word _ lam mu hw t) ≅
      (CategorifiedSl.foamation N).1.map (word _ lam mu hv t)) := by
  have hk : nodeFrom true i ≠ nodeFrom true j := by
    simp [nodeFrom, hij]
  have hc := ladderIso_up_down hk (ofWeight N (weightFrom true lam))
  have hact := wordAct_swap (a := (1, nodeFrom true i)) (b := (-1, nodeFrom true j))
    (by simpa [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff] using hk)
    (by simpa [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff] using hk)
    (ofWeight N (weightFrom true lam))
  by_cases h : wordAct Rung.act (ladderOf true [(1, i), (-1, j)])
      (ofWeight N (weightFrom true lam)) = none
  · have h₁ := PartialTranslation.isZero_sumMap (translation true N)
      (M := word _ lam mu hw t) fun _ hg => hg h
    have h₂ := PartialTranslation.isZero_sumMap (translation true N)
      (M := word _ lam mu hv t) fun _ hg => hg (hact.symm.trans h)
    exact ⟨h₁.iso h₂⟩
  · have e := (wordAct_region true N h).trans
      (congrArg (fun lam => ofWeight N (weightFrom true lam)) hw)
    obtain ⟨α⟩ := map_web hw t e fun h' => h (e.trans h')
    obtain ⟨β⟩ := map_web hv t (hact.symm.trans e) fun h' => h (e.trans h')
    obtain ⟨δ⟩ := FreeFoam.nonempty_iso hc (hu := e) (hv := hact.symm.trans e) t
    exact ⟨α ≪≫ δ ≪≫ β.symm⟩

end Digons

section Idempotents

variable (N) in
/-- **It is a 2-representation of skew Howe type.** -/
theorem isSkewHowe : IsSkewHowe true N (foamation (m := m) N).1 :=
  isSkewHowe_foamation N

/-- **It is determined by its values**: a 2-functor with the values that the source lists has
isomorphic functors on 1-morphisms. -/
theorem unique {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)} (h : HasFoamationValues true N Φ)
    (lam mu : Fin (m - 1) → ℤ) :
    Nonempty (homImage Φ h.obj_eq lam mu ≅
      homImage (foamation N).1 (isSkewHowe N).obj_eq lam mu) :=
  SkewHowe.nonempty_homImage_iso_of_values h (isSkewHowe N).toHasFoamationValues lam mu

/-- For the sum `3` the weight `(2, -1)` of `sl_3` goes to `a_1, a_2, a_3 = 0, 2, 1`, listed from
`a_3` to `a_1`. -/
theorem foamation_obj_three :
    (foamation 3).1.obj (UdotSl.obj 3 ![2, -1]) = Foam.obj 3 (some ![1, 2, 0]) :=
  obj_three

/-- A word with a ladder goes to this ladder with the same shift. -/
theorem foamation_map_word {w : List (KacMoody.Letter (Fin (m - 1)))} {lam mu : Fin (m - 1) → ℤ}
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ)
    (h : wordAct Rung.act (ladderOf true w) (ofWeight N (weightFrom true lam)) =
      ofWeight N (weightFrom true mu)) (h' : ofWeight N (weightFrom true mu) ≠ none) :
    Nonempty ((foamation N).1.map (UdotSl.word w lam mu hw t) ≅
      Foam.web (ladderOf true w) t h) := by
  obtain ⟨α⟩ := map_web hw t h h'
  exact ⟨imageIso N (P := UdotSl.word w lam mu hw t) rfl ≪≫ α⟩

/-- **It extends the 2-functor on `U_Q(sl_m)`.** -/
theorem extend (lam mu : Fin (m - 1) → ℤ) :
    Nonempty (Idempotents.toKaroubi (weight lam ⟶ weight mu) ⋙
      (foamation N).1.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu) ≅
        (CategorifiedSl.foamation N).1.mapFunctor (weight lam) (weight mu)) :=
  ⟨NatIso.ofComponents
    (fun F => imageIso N (a := UdotSl.obj m lam) (b := UdotSl.obj m mu)
      (P := (Idempotents.toKaroubi (weight lam ⟶ weight mu)).obj F) rfl)
    fun φ => imageIso_naturality N rfl rfl
      ((Idempotents.toKaroubi (weight lam ⟶ weight mu)).map φ)⟩

/-- The extension is the only one, up to isomorphism. -/
theorem extend_unique (lam mu : Fin (m - 1) → ℤ)
    (G : (UdotSl.obj m lam ⟶ UdotSl.obj m mu) ⥤ _)
    (h : Nonempty (Idempotents.toKaroubi (weight lam ⟶ weight mu) ⋙ G ≅
      (CategorifiedSl.foamation N).1.mapFunctor (weight lam) (weight mu))) :
    Nonempty (G ≅ (foamation N).1.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu)) := by
  obtain ⟨α⟩ := h
  obtain ⟨β⟩ := extend (N := N) lam mu
  exact ⟨SkewHowe.karoubiExtIso (α ≪≫ β.symm)⟩

/-- With values in the Karoubi envelope of foams it is the 2-functor that the one on `U_Q(sl_m)`
induces on Karoubi envelopes. -/
theorem comp_toKaroubi (lam mu : Fin (m - 1) → ℤ) :
    Nonempty ((foamation N).1.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu) ⋙
        Idempotents.toKaroubi _ ≅
      (Idempotents.functorExtension₂ _ _).obj
        ((CategorifiedSl.foamation N).1.mapFunctor (weight lam) (weight mu))) := by
  refine ⟨NatIso.ofComponents (fun P =>
    { hom := ⟨(splitting N P).incl, (Category.id_comp _).trans (splitting N P).incl_map₂⟩
      inv := ⟨(splitting N P).proj,
        (congrArg _ (Category.comp_id _)).trans (splitting N P).map₂_proj⟩
      hom_inv_id := Idempotents.Karoubi.hom_ext _ _ (splitting N P).incl_proj
      inv_hom_id := Idempotents.Karoubi.hom_ext _ _ (splitting N P).proj_incl })
    fun {P Q} φ => Idempotents.Karoubi.hom_ext _ _ ?_⟩
  change ((splitting N P).incl ≫ (CategorifiedSl.foamation N).1.map₂ φ.f ≫ (splitting N Q).proj) ≫
    (splitting N Q).incl = (splitting N P).incl ≫ (CategorifiedSl.foamation N).1.map₂ φ.f
  rw [Category.assoc, Category.assoc, (splitting N Q).proj_incl]
  exact congrArg (_ ≫ ·) (((CategorifiedSl.foamation N).1.map₂_comp _ _).symm.trans
    (congrArg _ (Idempotents.Karoubi.comp_p φ)))

/-- The image of a 1-morphism is any image of its idempotent. -/
theorem map_iso_of_splitting {a b : UdotSl ℤ m} (P : a ⟶ b)
    {X : (CategorifiedSl.foamation N).1.obj a ⟶ (CategorifiedSl.foamation N).1.obj b}
    (i : X ⟶ (CategorifiedSl.foamation N).1.map P.X)
    (e : (CategorifiedSl.foamation N).1.map P.X ⟶ X) (h : i ≫ e = 𝟙 X)
    (h' : e ≫ i = (CategorifiedSl.foamation N).1.map₂ P.p) :
    Nonempty ((foamation N).1.map P ≅ X) :=
  ⟨(splitting N P).iso ⟨X, i, e, h, h'⟩⟩

end Idempotents

end

end FoamCat.Sl2.FoamationSanity

namespace Supplements.FoamationSanity

open CategoryTheory Bicategory Limits PresentedBicategory FoamCat FoamCat.Sl2
  FoamCat.Sl2.FoamationSanity KacMoody FurtherNotions.Foamation

noncomputable section

variable {m N : ℕ} {lam mu : Fin (m - 1) → ℤ} {a : Labels m}

/-- The generating diagram `g` over the weight `λ`. -/
abbrev diagram (lam : Fin (m - 1) → ℤ) (g : (Fin (m - 1) → ℤ) → SlGen m) : SlCell m :=
  gen ℤ (slRoot m) lam [] g []

/-- The label `a_i` of the upright from which `E_i` takes. -/
abbrev leftLabel (a : Labels m) (i : Fin (m - 1)) : ℕ := a ⟨i, i.isLt.trans_le (m.sub_le 1)⟩

/-- The labels of a region, listed from `a_m` to `a_1`. -/
theorem ofWeight_eq (ha : IsLabels N lam a) :
    ofWeight N (weightFrom true lam) = some (a ∘ Fin.rev) :=
  ofWeight_eq_some_iff.2 ((hasWeight_iff lam a).2 ha)

/-- In the list from `a_m` to `a_1` the label `a_i` is to the right of the rung of `E_i`. -/
theorem label_right (a : Labels m) (i : Fin (m - 1)) (e : ℤˣ) :
    (a (Fin.rev (Step.right ((e, i.rev) : Step m))) : ℕ) = leftLabel a i := by
  refine congrArg (fun j => (a j : ℕ)) (Fin.ext ?_)
  have := i.isLt
  simp [Step.right, Fin.val_rev]
  omega

section Table

variable (ha : IsLabels N lam a) {i j : Fin (m - 1)} {s t : ℤ}

include ha

/-- The dot on `E_i` goes to the dot on its rung. -/
theorem map₂_dot (hst : s - t = 2) (hw : wordAct (act (slRoot m)) [(1, i)] lam = mu) :
    (CategorifiedSl.foamation N).1.map₂ (SlDiagrams.matrix (diagram lam (Gen.dot i))
        (word [(1, i)] lam mu hw s) (word [(1, i)] lam mu hw t)) =
      Foam.matrix (foamCell (some (a ∘ Fin.rev)) [] (.rungDot (1, i.rev)) []) _ _ := by
  have h := map₂_generator (N := N) s t (Gen.dot i lam) mu hw hw hst
  rw [show (sourceSign true (Gen.dot i lam : SlGen m) : ℤ) = 1 from rfl, one_smul] at h
  refine h.trans ?_
  rw [← ofWeight_eq ha]
  rfl

/-- The crossing of `E_i` with itself goes to the foam that joins the two rungs to one rung labelled
`2` and parts them again; the joining foam of the library is minus that of the source. -/
theorem map₂_crossing_self (hst : s - t = -2)
    (hw : wordAct (act (slRoot m)) [(1, i), (1, i)] lam = mu) :
    (CategorifiedSl.foamation N).1.map₂ (SlDiagrams.matrix (diagram lam (Gen.cross i i))
        (word [(1, i), (1, i)] lam mu hw s) (word [(1, i), (1, i)] lam mu hw t)) =
      Foam.matrix (-foamCell (some (a ∘ Fin.rev)) [] (.merge (1, i.rev)) [] *
        foamCell (some (a ∘ Fin.rev)) [] (.split (1, i.rev)) []) _ _ := by
  have h := map₂_generator (N := N) s t (Gen.cross i i lam) mu hw hw (hst.trans (by
    change _ = -(((QuantumGroup.glCartan m).d i : ℤ) * (QuantumGroup.glCartan m).cartan i i)
    rw [(QuantumGroup.glCartan m).cartan_diag]
    rfl))
  have hs : (sourceSign true (Gen.cross i i lam : SlGen m) : ℤ) = 1 := by
    simp [sourceSign, Gen.cross]
  rw [hs, one_smul] at h
  refine h.trans ?_
  rw [← ofWeight_eq ha]
  refine congrArg (Foam.matrix · _ _) ?_
  simp [drawnFoam, Gen.cross, pass, mergeSplit, nodeFrom, KacMoody.Gen.reg]

/-- The crossing of `E_i` with `E_j` goes to the exchange of the two rungs. -/
theorem map₂_crossing (hij : i ≠ j) (hst : s - t = -(QuantumGroup.glCartan m).cartan i j)
    (hw : wordAct (act (slRoot m)) [(1, i), (1, j)] lam = mu)
    (hv : wordAct (act (slRoot m)) [(1, j), (1, i)] lam = mu) :
    (CategorifiedSl.foamation N).1.map₂ (SlDiagrams.matrix (diagram lam (Gen.cross i j))
        (word [(1, i), (1, j)] lam mu hw s) (word [(1, j), (1, i)] lam mu hv t)) =
      Foam.matrix (foamCell (some (a ∘ Fin.rev)) [] (.exchange (1, i.rev) (1, j.rev)) []) _ _ := by
  have h := map₂_generator (N := N) s t (Gen.cross i j lam) mu hw hv (hst.trans
    (congrArg _ (one_mul _).symm))
  have hs : (sourceSign true (Gen.cross i j lam : SlGen m) : ℤ) = 1 := by
    simp [sourceSign, Gen.cross, hij]
  rw [hs, one_smul] at h
  refine h.trans ?_
  rw [← ofWeight_eq ha]
  refine congrArg (Foam.matrix · _ _) ?_
  simp [drawnFoam, Gen.cross, pass, nodeFrom, KacMoody.Gen.reg, hij]

/-- The cup `1 ⇒ F_i E_i` goes to `(-1)^(a_i + 1)` times the creation of the two rungs. -/
theorem map₂_cup_FE (hst : s - t = 1 + lam i)
    (hw : wordAct (act (slRoot m)) [(-1, i), (1, i)] lam = lam) :
    (CategorifiedSl.foamation N).1.map₂ (SlDiagrams.matrix (diagram lam (Gen.unit i))
        (word [] lam lam rfl s) (word [(-1, i), (1, i)] lam lam hw t)) =
      Foam.matrix ((-1 : ℤ) ^ (leftLabel a i + 1) •
        foamCell (some (a ∘ Fin.rev)) [] (.create (-1, i.rev)) []) _ _ := by
  have h := map₂_generator (N := N) s t (Gen.unit i lam) lam rfl hw (hst.trans (one_mul _).symm)
  rw [show (sourceSign true (Gen.unit i lam : SlGen m) : ℤ) = 1 from rfl, one_smul] at h
  refine h.trans (congrArg (Foam.matrix · _ _) ?_)
  rw [show Gen.reg leftReg (Gen.unit i lam) = lam from rfl, ofWeight_eq ha]
  simp only [drawnFoam, Gen.unit, nodeFrom, Option.elim, cond_true, Function.comp_apply,
    label_right]

/-- The cap `E_i F_i ⇒ 1` goes to `(-1)^(a_i)` times the annihilation of the two rungs. -/
theorem map₂_cap_EF (hst : s - t = 1 - lam i)
    (hw : wordAct (act (slRoot m)) [(1, i), (-1, i)] lam = lam) :
    (CategorifiedSl.foamation N).1.map₂ (SlDiagrams.matrix (diagram lam (Gen.counit i))
        (word [(1, i), (-1, i)] lam lam hw s) (word [] lam lam rfl t)) =
      Foam.matrix ((-1 : ℤ) ^ leftLabel a i •
        foamCell (some (a ∘ Fin.rev)) [] (.annihilate (1, i.rev)) []) _ _ := by
  have h := map₂_generator (N := N) s t (Gen.counit i lam) lam hw rfl (hst.trans (one_mul _).symm)
  rw [show (sourceSign true (Gen.counit i lam : SlGen m) : ℤ) = 1 from rfl, one_smul] at h
  refine h.trans (congrArg (Foam.matrix · _ _) ?_)
  rw [show Gen.reg leftReg (Gen.counit i lam) = lam from rfl, ofWeight_eq ha]
  simp only [drawnFoam, Gen.counit, nodeFrom, Option.elim, cond_true, Function.comp_apply,
    label_right]

/-- The cup `1 ⇒ E_i F_i`, scaled so that bubbles of degree zero are `1`, goes to the creation of
the two rungs. -/
theorem map₂_cup_EF (hst : s - t = 1 - lam i)
    (hw : wordAct (act (slRoot m)) [(1, i), (-1, i)] lam = lam) :
    (CategorifiedSl.foamation N).1.map₂ (SlDiagrams.matrix
        ((slBubble ℤ m lam i : ℤ) • diagram lam (Gen.lunit i))
        (word [] lam lam rfl s) (word [(1, i), (-1, i)] lam lam hw t)) =
      Foam.matrix (foamCell (some (a ∘ Fin.rev)) [] (.create (1, i.rev)) []) _ _ := by
  have h := map₂_generator (N := N) s t (Gen.lunit i lam) lam rfl hw (hst.trans (one_mul _).symm)
  have hs : sourceSign true (Gen.lunit i lam : SlGen m) = slBubble ℤ m lam i := by
    simp [sourceSign, Gen.lunit, Gen.extra]
  rw [hs] at h
  refine h.trans (congrArg (Foam.matrix · _ _) ?_)
  rw [show Gen.reg leftReg (Gen.lunit i lam) = lam from rfl, ofWeight_eq ha]
  rfl

/-- The cap `F_i E_i ⇒ 1`, scaled so that bubbles of degree zero are `1`, goes to the annihilation
of the two rungs. -/
theorem map₂_cap_FE (hst : s - t = 1 + lam i)
    (hw : wordAct (act (slRoot m)) [(-1, i), (1, i)] lam = lam) :
    (CategorifiedSl.foamation N).1.map₂ (SlDiagrams.matrix
        ((slBubble ℤ m lam i : ℤ) • diagram lam (Gen.lcounit i))
        (word [(-1, i), (1, i)] lam lam hw s) (word [] lam lam rfl t)) =
      Foam.matrix (foamCell (some (a ∘ Fin.rev)) [] (.annihilate (-1, i.rev)) []) _ _ := by
  have h := map₂_generator (N := N) s t (Gen.lcounit i lam) lam hw rfl (hst.trans (one_mul _).symm)
  have hs : sourceSign true (Gen.lcounit i lam : SlGen m) = slBubble ℤ m lam i := by
    simp [sourceSign, Gen.lcounit, Gen.extra]
  rw [hs] at h
  refine h.trans (congrArg (Foam.matrix · _ _) ?_)
  rw [show Gen.reg leftReg (Gen.lcounit i lam) = lam from rfl, ofWeight_eq ha]
  rfl

/-- Two dots on `E_i` go to the sphere with three dots beside the rung. -/
theorem map₂_two_dots (hst : s - t = 4) (hw : wordAct (act (slRoot m)) [(1, i)] lam = mu) :
    (CategorifiedSl.foamation N).1.map₂ (SlDiagrams.matrix (diagram lam (Gen.dot i) ^ 2)
        (word [(1, i)] lam mu hw s) (word [(1, i)] lam mu hw t)) =
      Foam.matrix (foamCell (some (a ∘ Fin.rev)) [] .param [.single (1, i.rev)]) _ _ := by
  have hd : diagram lam (Gen.dot i) ∈ FurtherTheory.NodeReversal.uCells lam [(1, i)] [(1, i)] :=
    gen_mem_cells (Gen.dot i lam) rfl
  have hdeg : diagram lam (Gen.dot i) ^ 2 ∈
      PreCell.homogeneousPart ℤ FurtherTheory.NodeReversal.uDegree (s - t) :=
    mem_homogeneousPart_of_eq (pow_mem_homogeneousPart (ι_mem_homogeneousPart _) 2) (hst ▸ rfl)
  have hA := (translation true N).rep_sumMap₂
    (rep_slMatrix_word (hd := hw) (hc := hw) (pow_mem_cells hd 2) hdeg)
  have hf : diagramFoam true (ofWeight N (weightFrom true lam)) (diagram lam (Gen.dot i) ^ 2) =
      foamCell (ofWeight N (weightFrom true lam)) [] (.rungDot (1, i.rev)) [] *
        foamCell (ofWeight N (weightFrom true lam)) [] (.rungDot (1, i.rev)) [] := by
    have e := diagramFoam_gen true (Gen.dot i lam) (ofWeight N (weightFrom true lam))
    rw [FurtherTheory.sourceFoam, show (sourceSign true (Gen.dot i lam : SlGen m) : ℤ) = 1 from rfl,
      one_smul] at e
    rw [map_pow, sq]
    exact congrArg₂ (· * ·) e e
  rw [← ofWeight_eq ha]
  refine (foams_eq N _).trans ((hA.of_sub_mem (fun p q => ?_) fun p q => ?_).ext
    (rep_matrix fun p q => ⟨?_, ?_⟩) fun _ _ => rfl)
  · exact (congrArg (· - foamCell _ [] .param _ ∈ foamIdeal _ _ _) hf).mpr (rungDot_sq _)
  · exact foamCell_mem_of_eq rfl rfl
  · exact foamCell_mem_of_eq rfl rfl
  · exact Hom₂.mk_mem_degree _ (mem_homogeneousPart_of_eq param_mem hst.symm)

omit ha in
/-- Two pigments can move along two rungs from a label `2` to a label `0`. -/
theorem exists_isPath {ℓ : Labels m} {b : Step m} (hs : ℓ b.source = 2) (ht : ℓ b.target = 0) :
    ∃ c, IsPath Colouring.fits Colouring.rungMove (some ℓ) [.single b, .single b] c := by
  let R : Colouring m := fun c s => decide (ℓ s = 2) || (c && decide (ℓ s = 1))
  have hR : Colouring.fits (some ℓ) R := by
    refine congrArg some (funext fun s => Fin.ext ?_)
    simp only [Colouring.labels_val, Colouring.number, R]
    generalize ℓ s = n
    fin_cases n <;> simp
  exact ⟨_, FurtherTheory.DotPowers.isPath_pair (p := true) (q := false)
    (by simp [Colouring.CanMove, Colouring.move, R, hs, ht])
    (by simp [Colouring.CanMove, R, hs, ht]) hR⟩

/-- Over `a_i = 2` and `a_{i+1} = 0` the crossing of `E_i` with itself does not go to zero. -/
theorem map₂_crossing_self_ne_zero (hi : a ⟨i, i.isLt.trans_le (m.sub_le 1)⟩ = 2)
    (hi' : a ⟨i + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = 0) (hst : s - t = -2)
    (hw : wordAct (act (slRoot m)) [(1, i), (1, i)] lam = mu) :
    (CategorifiedSl.foamation N).1.map₂ (SlDiagrams.matrix (diagram lam (Gen.cross i i))
        (word [(1, i), (1, i)] lam mu hw s) (word [(1, i), (1, i)] lam mu hw t)) ≠ 0 := by
  have hs : (a ∘ Fin.rev) (Step.source ((1, i.rev) : Step m)) = 2 :=
    (congrArg a (Fin.ext (by simp [Step.source, Step.right, Fin.val_rev]; omega))).trans hi
  have ht : (a ∘ Fin.rev) (Step.target ((1, i.rev) : Step m)) = 0 :=
    (congrArg a (Fin.ext (by simp [Step.target, Step.left, Fin.val_rev]; omega))).trans hi'
  obtain ⟨c, hc⟩ := exists_isPath hs ht
  have hy := ofWeight_eq ha
  have h1 : (1 : Cell m) ∉ foamIdeal (ofWeight N (weightFrom true lam))
      (ladderOf true [(1, i), (1, i)]) (ladderOf true [(1, i), (1, i)]) := by
    rw [hy, ← one_smul ℤ (1 : Cell m)]
    exact Colouring.smul_one_notMem_relations hc one_ne_zero
  have hn : wordAct Rung.act (ladderOf true [(1, i), (1, i)]) (ofWeight N (weightFrom true lam)) ≠
      none := not_not.1 fun h => h1 (one_mem_foamIdeal h)
  have hσ := gen_mem_cells (Gen.cross i i lam) rfl
  have hdeg : diagram lam (Gen.cross i i) ∈
      PreCell.homogeneousPart ℤ FurtherTheory.NodeReversal.uDegree (s - t) := by
    refine mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) (Eq.trans ?_ hst.symm)
    change -(((QuantumGroup.glCartan m).d i : ℤ) * (QuantumGroup.glCartan m).cartan i i) = _
    rw [(QuantumGroup.glCartan m).cartan_diag]
    rfl
  have hd := gen_dot_mem_cells (k := ℤ) (α := slRoot m) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) lam [] i [(1, i)]
  have hd' := gen_dot_mem_cells (k := ℤ) (α := slRoot m) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) lam [(1, i)] i []
  have hrel : gen ℤ (slRoot m) lam [] (Gen.dot i) [(1, i)] * diagram lam (Gen.cross i i) -
      diagram lam (Gen.cross i i) * gen ℤ (slRoot m) lam [(1, i)] (Gen.dot i) [] - 1 ∈
      FurtherTheory.NodeReversal.uRel lam [(1, i), (1, i)] [(1, i), (1, i)] :=
    mem_ideal_of_mem (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))
      (sub_mem (sub_mem (mul_mem_cells hd hσ) (mul_mem_cells hσ hd')) (one_mem_cells _ _))
  intro h0
  have h2 := diagramFoam_mem_foamIdeal (front := true) (N := N) (.inr rfl) hrel
  have h3 := (map₂_eq_zero_iff s t hw hw hσ hdeg hn hn).1 h0
  rw [map_sub, map_sub, map_mul, map_mul, map_one] at h2
  have key {x y z : Cell m} {I : Submodule ℤ (Cell m)} (h : x - y ∈ I) (h' : x - y - z ∈ I) :
      z ∈ I := by
    have := sub_mem h h'
    rwa [sub_sub_cancel] at this
  exact h1 (key (sub_mem (mul_mem_ideal_of_mem_cells' (diagramFoam_mem_cells hd) h3)
    (mul_mem_ideal_of_mem_cells h3 (diagramFoam_mem_cells hd'))) h2)

end Table

section DividedPowers

variable {e : ℤˣ} {i : Fin (m - 1)} {r : ℕ}
  (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, r)] = mu) (t : ℤ)

/-- The ladder of a list of rungs where it exists. -/
theorem nonempty_ladderSum_iso_web {x y : Option (Labels m)} {w : List (Rung m)}
    (h : wordAct Rung.act w x = y) (hy : y ≠ none) :
    Nonempty (Foam.ladderSum (Foam.obj m x) (Foam.obj m y) w t ≅ Foam.web w t h) :=
  ⟨eqToIso (dif_pos ⟨h, hy⟩)⟩

/-- **Divided powers go to rungs**: `E_i^(r)` and `F_i^(r)`, for `r` at most `2`, go to the ladder
with one rung labelled `r` and the same shift, where there is one. -/
theorem foamation_dividedPower (l : Rung m) (hl : l.step = (e, i.rev)) (hr : l.label = r)
    (h : wordAct Rung.act [l] (ofWeight N (weightFrom true lam)) = ofWeight N (weightFrom true mu))
    (h' : ofWeight N (weightFrom true mu) ≠ none) :
    Nonempty ((foamation N).1.map
        ((UdotSl.shift lam mu t).obj (UdotSl.dividedPower [(e, i, r)] lam mu hw)) ≅
      Foam.web [l] t h) := by
  subst hr
  obtain ⟨-, κ, -⟩ := (isSkewHowe N).dividedPower e i l hl lam mu hw t
  obtain ⟨α⟩ := nonempty_ladderSum_iso_web t h h'
  exact ⟨κ ≪≫ α⟩

/-- Without such a ladder they go to zero. -/
theorem foamation_dividedPower_isZero (l : Rung m) (hl : l.step = (e, i.rev)) (hr : l.label = r)
    (h : wordAct Rung.act [l] (ofWeight N (weightFrom true lam)) = none) :
    IsZero ((foamation N).1.map
        ((UdotSl.shift lam mu t).obj (UdotSl.dividedPower [(e, i, r)] lam mu hw))) := by
  subst hr
  obtain ⟨-, κ, -⟩ := (isSkewHowe N).dividedPower e i l hl lam mu hw t
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (funext fun p => ?_)) κ
  obtain ⟨-, -, e, hn⟩ := (ladderSum_spec [l] t).2.1 p
  exact absurd (e.symm.trans h) hn

/-- Higher divided powers, which have no rung, go to zero. -/
theorem foamation_dividedPower_zero (h : 3 ≤ r) :
    IsZero ((foamation N).1.map (UdotSl.dividedPower [(e, i, r)] lam mu hw)) :=
  (isSkewHowe N).dividedPower_zero e i r lam mu hw h

/-- For the sum `2` the weight `-2` of `sl_2` has the labels `a_1, a_2 = 2, 0`, and the rung
labelled `2` leads from them to those of the weight `2`. -/
theorem wordAct_double :
    wordAct Rung.act [.double (1, 0)] (ofWeight 2 (weightFrom (m := 2) true ![-2])) =
      ofWeight 2 (weightFrom (m := 2) true ![2]) ∧
        ofWeight 2 (weightFrom (m := 2) true ![2]) ≠ none := by
  have h : ofWeight 2 (weightFrom (m := 2) true ![-2]) = some ![0, 2] :=
    ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩
  have h' : ofWeight 2 (weightFrom (m := 2) true ![2]) = some ![2, 0] :=
    ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩
  rw [h, h']
  exact ⟨by decide, by simp⟩

/-- `E^(2)` adds `4` to a weight of `sl_2`. -/
theorem add_wtDiv_two :
    (![-2] : Fin (2 - 1) → ℤ) + QuantumGroup.Udot.wtDiv (slRoot 2) [(1, 0, 2)] = ![2] := by
  decide

/-- For the sum `2` the divided power `E^(2)` over the weight `-2` of `sl_2` goes to this rung. -/
theorem foamation_two :
    Nonempty ((foamation 2).1.map ((UdotSl.shift (m := 2) ![-2] ![2] t).obj
      (UdotSl.dividedPower (m := 2) [(1, 0, 2)] ![-2] ![2] add_wtDiv_two)) ≅
        Foam.web [.double (1, 0)] t wordAct_double.1) :=
  foamation_dividedPower (m := 2) (N := 2) (e := 1) (i := 0) (r := 2) add_wtDiv_two t
    (.double (1, 0)) (by decide) rfl wordAct_double.1 wordAct_double.2

end DividedPowers

section Uniqueness

open scoped Pseudofunctor.StrongTrans

/-- **No choice in its construction matters**: every 2-functor with the values that the source
lists is equivalent to it. -/
theorem nonempty_equivalence {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (h : HasFoamationValues true N Φ) : Nonempty (Φ ≌ (foamation N).1) :=
  SkewHowe.nonempty_equivalence_of_values h (isSkewHowe N).toHasFoamationValues

end Uniqueness

end

end Supplements.FoamationSanity
