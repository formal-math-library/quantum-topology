/-
The runs of a layer from the slabs between levels named by heights and words.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.CouponBlocks
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RunBands

/-!
# Slabs between named levels

A slab of a front picture is named by its two heights and the words of the rows there, since one
height has one row.  Slabs named so compose where they meet, a slab with no event is the identity,
and a birth with the steps of a staircase over it is a run.

## Main definitions

* `FieldTheoryResults.Orbifold.HasSlabMorphism`: the value between two heights, on named words.

## Main results

* `FieldTheoryResults.Orbifold.HasSlabMorphism.trans`: composition.
* `FieldTheoryResults.Orbifold.hasSlabMorphism_still`: a slab without events.
* `FieldTheoryResults.Orbifold.HasSlabMorphism.pad`: an event between slabs without events.
* `FieldTheoryResults.Orbifold.hasSlabMorphism_runOpen`, `hasSlabMorphism_runShut`: the two runs.
* `FieldTheoryResults.Orbifold.HasSlabMorphism.planarValue_eq`: the value of a whole front picture.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB RibbonGraphB.Diagram
open TangleB.RibbonCat (signedObj)

universe z v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V}
  {A B : Boundary V}

/-- **The value between two heights**, on the words `u` and `v` of the rows there. -/
def HasSlabMorphism (hθ : TensorCat.IsRibbon θ) (D : Diagram A B) (W : Finset (ℝ × ℝ)) (L : Set ℝ)
    (a b : ℝ) (u v : List (V × Bool)) (f : listObj signedObj u ⟶ listObj signedObj v) : Prop :=
  ∃ P Q : D.Row, P.height = a ∧ Q.height = b ∧ ∃ (e : P.word = u) (e' : v = Q.word),
    HasSlabValue hθ D W L P Q ((castIso signedObj e).hom ≫ f ≫ (castIso signedObj e').hom)

variable {hθ : TensorCat.IsRibbon θ} {D : Diagram A B} {W : Finset (ℝ × ℝ)} {L : Set ℝ}
  {a b c : ℝ} {u v w : List (V × Bool)}

/-- **Named slabs compose.** -/
theorem HasSlabMorphism.trans {f : listObj signedObj u ⟶ listObj signedObj v}
    {g : listObj signedObj v ⟶ listObj signedObj w} (hf : HasSlabMorphism hθ D W L a b u v f)
    (hg : HasSlabMorphism hθ D W L b c v w g) (hb : b ∈ L) (ha : a ∈ insert 0 L)
    (hc : c ∈ insert 1 L) (hL : L ⊆ Ioo 0 1) (hab : a < b) (hbc : b < c) :
    HasSlabMorphism hθ D W L a c u w (f ≫ g) := by
  obtain ⟨P, Q, hP, hQ, e, e', hf⟩ := hf
  obtain ⟨Q', R, hQ', hR, g₁, g₂, hg⟩ := hg
  obtain rfl : Q = Q' := Row.eq_of_height (hQ.trans hQ'.symm)
  refine ⟨P, R, hP, hR, e, g₂, ?_⟩
  have h := hf.trans hg (hQ ▸ hb) (hP ▸ ha) (hR ▸ hc) hL (hP ▸ hQ ▸ hab) (hQ ▸ hR ▸ hbc)
  simpa only [Category.assoc, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp] using h

/-- A named slab read with other names of the same words. -/
theorem HasSlabMorphism.congr {f : listObj signedObj u ⟶ listObj signedObj v}
    (hf : HasSlabMorphism hθ D W L a b u v f) {u' v' : List (V × Bool)} (hu : u' = u)
    (hv : v = v') :
    HasSlabMorphism hθ D W L a b u' v'
      ((castIso signedObj hu).hom ≫ f ≫ (castIso signedObj hv).hom) := by
  subst hu hv
  simpa using hf

/-- **A slab without events** is the identity. -/
theorem hasSlabMorphism_still {ι : Type*} {p q : ℝ} {G : Germ D p q ι} {es : List ι}
    (hP : G.IsRow a es) (hQ : G.IsRow b es) (hab : a < b)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc a b)
    (hends : ∀ k, ∀ s, s = (G.branch k).start ∨ s = (G.branch k).stop →
      (G.branch k).height s ∈ Icc a b → (deriv (D.strand (G.branch k).ribbon) s).2.2 ≠ 0)
    (hord : es.Pairwise fun i j => (G.branch i).LeftOn (Icc a b) (G.branch j))
    (hu : u = (G.rowList es).map Branch.letter) :
    HasSlabMorphism hθ D W L a b u u (𝟙 (listObj signedObj u)) := by
  have h := G.hasSlabValue_id (hθ := hθ) (W := W) (L := L) hP hQ hab hc hends hord
  have e₁ : hP.isRowOf.row.word = u := hP.row_word.trans (by subst hu; simp [Germ.rowList,
    Germ.leftWord, Germ.rightWord, Function.comp_def, Germ.letter])
  have e₂ : u = hQ.isRowOf.row.word := e₁.symm.trans (hP.row_word.trans hQ.row_word.symm)
  refine ⟨_, _, rfl, rfl, e₁, e₂, ?_⟩
  simpa only [Category.id_comp, castIso_hom_trans] using h

/-- **An event between slabs without events.** -/
theorem HasSlabMorphism.pad {f : listObj signedObj u ⟶ listObj signedObj v} {a' b' : ℝ}
    (h₀ : HasSlabMorphism hθ D W L a a' u u (𝟙 _)) (hf : HasSlabMorphism hθ D W L a' b' u v f)
    (h₁ : HasSlabMorphism hθ D W L b' b v v (𝟙 _)) (ha' : a' ∈ L) (hb' : b' ∈ L)
    (ha : a ∈ insert 0 L) (hb : b ∈ insert 1 L) (hL : L ⊆ Ioo 0 1) (h : a < a') (h' : a' < b')
    (h'' : b' < b) : HasSlabMorphism hθ D W L a b u v f := by
  have hg := (h₀.trans hf ha' ha (mem_insert_of_mem _ hb') hL h h').trans h₁ hb' ha hb hL
    (h.trans h') h''
  simpa using hg

/-- **The value of a front picture** named between its bottom and its top. -/
theorem HasSlabMorphism.planarValue_eq {f : listObj signedObj u ⟶ listObj signedObj v}
    (hf : HasSlabMorphism hθ D W L 0 1 u v f) (hD : D.IsFrontPicture) (hA : A.IsCentred)
    (hB : B.IsCentred) (hfront : D.IsFramedToViewer)
    (hdouble : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        ∃ w ∈ W, (D.strand r s).2.2 ∈ Ioo w.1 w.2)
    (hL : L.Finite) (hL01 : L ⊆ Ioo 0 1) (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ L)
    (hu : A.colWord = u) (hv : v = B.colWord) :
    DefectTQFT.FrobeniusNetwork.planarValue hθ D hA hB =
      (castIso signedObj hu).hom ≫ f ≫ (castIso signedObj hv).hom := by
  obtain ⟨P, Q, hP, hQ, e, e', hf⟩ := hf
  rw [planarValue_eq_of_hasSlabValue hD hA hB hfront hdouble hL hL01 hLW hreg hcoupon hP hQ hf
    (hu.trans e.symm) (e'.symm.trans hv)]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

variable {ι : Type z} {x : ι → V × Bool} {T : V}

/-- **A run below**: a birth and the steps of a staircase over it, at levels `s`. -/
theorem hasSlabMorphism_runOpen (cr : ∀ i, signedObj (x i) ⊗ T ⟶ T ⊗ signedObj (x i))
    (hL : L ⊆ Ioo 0 1) {l : List ι} (hl : l ≠ []) (pre post : List (V × Bool)) {s : ℕ → ℝ}
    (ha : a ∈ insert 0 L) (hs₀ : s 0 ∈ insert 1 L) (hs : ∀ k, 0 < k → k ≤ l.length → s k ∈ L)
    (has : a < s l.length) (hlt : ∀ k < l.length, s (k + 1) < s k)
    (hcup : HasSlabMorphism hθ D W L a (s l.length) ((pre ++ l.map x) ++ ([] ++ post))
      ((pre ++ l.map x) ++ ([(T, true), (T, false)] ++ post))
      (blockOp signedObj (pre ++ l.map x) (cupOp signedObj (t := (T, true)) (t' := (T, false))
        (η_ T (Tᘁ : V))) post))
    (hv : ∀ k (hk : k < l.length), HasSlabMorphism hθ D W L (s (k + 1)) (s k)
      ((pre ++ (l.take k).map x) ++
        ([x l[k], (T, true)] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
      ((pre ++ (l.take k).map x) ++
        ([(T, true), x l[k]] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
      (blockOp signedObj (pre ++ (l.take k).map x) (pairOp signedObj (cr l[k]))
        ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post)))) :
    HasSlabMorphism hθ D W L a (s 0) (pre ++ (l.map x ++ post))
      (pre ++ (([(T, true)] ++ (l.map x ++ [(T, false)])) ++ post))
      (blockOp signedObj pre (runOpen cr l) post) := by
  obtain ⟨P, Q, hP, hQ, e, e', hcup⟩ := hcup
  have hrow : ∀ k ≤ l.length, ∃ R : D.Row, R.height = s k := fun k hk => by
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact ⟨Q, hQ⟩
    · obtain ⟨-, R, -, hR, -⟩ := hv k hk
      exact ⟨R, hR⟩
  choose R' hR' using hrow
  let R : ℕ → D.Row := fun k => if hk : k ≤ l.length then R' k hk else Q
  have hR : ∀ k ≤ l.length, (R k).height = s k := fun k hk => by simp [R, hk, hR']
  have hcupR : ∃ (e : P.word = (pre ++ l.map x) ++ ([] ++ post))
      (e' : (pre ++ l.map x) ++ ([(T, true), (T, false)] ++ post) = (R l.length).word),
      HasSlabValue hθ D W L P (R l.length) ((castIso signedObj e).hom ≫
        blockOp signedObj (pre ++ l.map x) (cupOp signedObj (t := (T, true)) (t' := (T, false))
          (η_ T (Tᘁ : V))) post ≫ (castIso signedObj e').hom) := by
    generalize hS : R l.length = S
    obtain rfl : Q = S := Row.eq_of_height (hQ.trans (hS ▸ hR _ le_rfl).symm)
    exact ⟨e, e', hcup⟩
  have hstep : ∀ k (hk : k < l.length),
      ∃ (e : (R (k + 1)).word = (pre ++ (l.take k).map x) ++
          ([x l[k], (T, true)] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
        (e' : (pre ++ (l.take k).map x) ++ ([(T, true), x l[k]] ++
          ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))) = (R k).word),
        HasSlabValue hθ D W L (R (k + 1)) (R k) ((castIso signedObj e).hom ≫
          blockOp signedObj (pre ++ (l.take k).map x) (pairOp signedObj (cr l[k]))
            ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post)) ≫ (castIso signedObj e').hom) :=
    fun k hk => by
      obtain ⟨P', Q', hP', hQ', g, g', h⟩ := hv k hk
      obtain rfl : R (k + 1) = P' := Row.eq_of_height ((hR _ hk).trans hP'.symm)
      obtain rfl : R k = Q' := Row.eq_of_height ((hR _ hk.le).trans hQ'.symm)
      exact ⟨g, g', h⟩
  have hl0 : 0 < l.length := List.length_pos_iff.2 hl
  obtain ⟨g, g', -⟩ := hstep 0 hl0
  have e₀ : pre ++ (([(T, true)] ++ (l.map x ++ [(T, false)])) ++ post) = (R 0).word := by
    refine Eq.trans ?_ g'
    conv_lhs => rw [← List.take_append_drop 1 l]
    cases l with
    | nil => exact absurd rfl hl
    | cons i l => simp
  have e₁ : P.word = pre ++ (l.map x ++ post) := e.trans (by simp)
  refine ⟨P, R 0, hP, hR 0 hl0.le, e₁, e₀, hasSlabValue_runOpen cr hL hl pre post (hP ▸ ha)
    (hR _ le_rfl ▸ hs _ hl0 le_rfl) (hR 0 hl0.le ▸ hs₀)
    (fun k h h' => hR k h'.le ▸ hs k h h'.le) (hP ▸ hR _ le_rfl ▸ has)
    (fun k hk => hR _ hk ▸ hR k hk.le ▸ hlt k hk) hcupR hstep e₁ e₀⟩

/-- **A run above**: the steps of a staircase and a death over them, at levels `s`. -/
theorem hasSlabMorphism_runShut (cr : ∀ i, T ⊗ signedObj (x i) ⟶ signedObj (x i) ⊗ T)
    (hL : L ⊆ Ioo 0 1) {l : List ι} (hl : l ≠ []) (pre post : List (V × Bool)) {s : ℕ → ℝ}
    (hs₀ : s 0 ∈ insert 0 L) (hb : b ∈ insert 1 L) (hs : ∀ k, 0 < k → k ≤ l.length → s k ∈ L)
    (hsb : s l.length < b) (hlt : ∀ k < l.length, s k < s (k + 1))
    (hv : ∀ k (hk : k < l.length), HasSlabMorphism hθ D W L (s k) (s (k + 1))
      ((pre ++ (l.take k).map x) ++
        ([(T, true), x l[k]] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
      ((pre ++ (l.take k).map x) ++
        ([x l[k], (T, true)] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
      (blockOp signedObj (pre ++ (l.take k).map x) (pairOp signedObj (x := (T, true))
        (y := x l[k]) (x' := x l[k]) (y' := (T, true)) (cr l[k]))
        ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
    (hcap : HasSlabMorphism hθ D W L (s l.length) b
      ((pre ++ l.map x) ++ ([(T, true), (T, false)] ++ post)) ((pre ++ l.map x) ++ ([] ++ post))
      (blockOp signedObj (pre ++ l.map x) (capOp signedObj (t := (T, true)) (t' := (T, false))
        (DefectTQFT.evaluationTwisted θ T)) post)) :
    HasSlabMorphism hθ D W L (s 0) b
      (pre ++ (([(T, true)] ++ (l.map x ++ [(T, false)])) ++ post)) (pre ++ (l.map x ++ post))
      (blockOp signedObj pre (runShut θ cr l) post) := by
  obtain ⟨P, Q, hP, hQ, e, e', hcap⟩ := hcap
  have hrow : ∀ k ≤ l.length, ∃ R : D.Row, R.height = s k := fun k hk => by
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact ⟨P, hP⟩
    · obtain ⟨R, -, hR, -⟩ := hv k hk
      exact ⟨R, hR⟩
  choose R' hR' using hrow
  let R : ℕ → D.Row := fun k => if hk : k ≤ l.length then R' k hk else P
  have hR : ∀ k ≤ l.length, (R k).height = s k := fun k hk => by simp [R, hk, hR']
  have hcapR : ∃ (e : (R l.length).word = (pre ++ l.map x) ++ ([(T, true), (T, false)] ++ post))
      (e' : (pre ++ l.map x) ++ ([] ++ post) = Q.word),
      HasSlabValue hθ D W L (R l.length) Q ((castIso signedObj e).hom ≫
        blockOp signedObj (pre ++ l.map x) (capOp signedObj (t := (T, true)) (t' := (T, false))
          (DefectTQFT.evaluationTwisted θ T)) post ≫ (castIso signedObj e').hom) := by
    generalize hS : R l.length = S
    obtain rfl : P = S := Row.eq_of_height (hP.trans (hS ▸ hR _ le_rfl).symm)
    exact ⟨e, e', hcap⟩
  have hstep : ∀ k (hk : k < l.length),
      ∃ (e : (R k).word = (pre ++ (l.take k).map x) ++
          ([(T, true), x l[k]] ++ ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))))
        (e' : (pre ++ (l.take k).map x) ++ ([x l[k], (T, true)] ++
          ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post))) = (R (k + 1)).word),
        HasSlabValue hθ D W L (R k) (R (k + 1)) ((castIso signedObj e).hom ≫
          blockOp signedObj (pre ++ (l.take k).map x) (pairOp signedObj (x := (T, true))
            (y := x l[k]) (x' := x l[k]) (y' := (T, true)) (cr l[k]))
            ((l.drop (k + 1)).map x ++ ([(T, false)] ++ post)) ≫ (castIso signedObj e').hom) :=
    fun k hk => by
      obtain ⟨P', Q', hP', hQ', g, g', h⟩ := hv k hk
      obtain rfl : R k = P' := Row.eq_of_height ((hR _ hk.le).trans hP'.symm)
      obtain rfl : R (k + 1) = Q' := Row.eq_of_height ((hR _ hk).trans hQ'.symm)
      exact ⟨g, g', h⟩
  have hl0 : 0 < l.length := List.length_pos_iff.2 hl
  obtain ⟨g, g', -⟩ := hstep 0 hl0
  have e₀ : (R 0).word = pre ++ (([(T, true)] ++ (l.map x ++ [(T, false)])) ++ post) := by
    refine g.trans ?_
    cases l with
    | nil => exact absurd rfl hl
    | cons i l => simp
  have e₁ : pre ++ (l.map x ++ post) = Q.word := Eq.trans (by simp) e'
  refine ⟨R 0, Q, hR 0 hl0.le, hQ, e₀, e₁, hasSlabValue_runShut cr hL hl pre post
    (hR 0 hl0.le ▸ hs₀) (hR _ le_rfl ▸ hs _ hl0 le_rfl) (hQ ▸ hb)
    (fun k h h' => hR k h'.le ▸ hs k h h'.le) (hR _ le_rfl ▸ hQ ▸ hsb)
    (fun k hk => hR _ hk ▸ hR k hk.le ▸ hlt k hk) hstep hcapR e₀ e₁⟩

end FieldTheoryResults.Orbifold

end
