/-
Pastings of loops of words without periods in the free fully dual pair.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.FreePastings
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.SeparateSaddles

/-!
# Rigid pastings

A pasting of cusps between loops of words lifts to colours. If a word is a rotation of itself
only by multiples of its length, the colours fix the rotation, so where coloured pastings are
determined by their ends, the value of the pasting is the rotation of the circle by the degree of
the part moved. A pasting from two loops of such words of different lengths to themselves is the
identity.

## Main definitions

* `CobordismLow.FreeFramed.IsAperiodic`: words without periods.
* `CobordismLow.FreeFramed.loopCircle`: the loop of a word as a circle.

## Main results

* `CobordismLow.FreeFramed.rotate_of_pasting`, `eq_id_of_pasting_pair`.
* `CobordismLow.FreeFramed.rotate_pair_of_pasting`, `rotate_swap_of_pasting`: two loops.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad
  Canon.SymmetricMonoidalPresentation Canon.SymmetricMonoidalPresentation.Free

/-- A word which is rotated into itself only by multiples of its length. -/
def IsAperiodic (w : List Bool) : Prop :=
  ∀ n, w.rotate n = w → n % w.length = 0

/-- A word without periods is not empty. -/
theorem IsAperiodic.ne_nil {w : List Bool} (h : IsAperiodic w) : w ≠ [] := by
  rintro rfl
  simpa using h 1 rfl

/-- Equal rotations of a word without periods are equal rotations of its colourings. -/
theorem IsAperiodic.eq_rotate {ι : Type} {f : ι → Bool} {l : List ι}
    (h : IsAperiodic (l.map f)) {i j : ℕ}
    (e : (l.map f).rotate i = (l.map f).rotate j) : l.rotate i = l.rotate j := by
  have key : ∀ {i j : ℕ}, i ≤ j → (l.map f).rotate i = (l.map f).rotate j →
      l.rotate i = l.rotate j := by
    intro i j hij e
    have e' : (l.map f).rotate (j - i) = l.map f := by
      rw [← List.rotate_eq_rotate (n := i), List.rotate_rotate, Nat.sub_add_cancel hij, e]
    have hm := h (j - i) e'
    rw [List.length_map] at hm
    rw [← List.rotate_mod l i, ← List.rotate_mod l j,
      (Nat.modEq_iff_dvd' hij).2 (Nat.dvd_of_mod_eq_zero hm)]
  rcases le_total i j with hij | hij
  exacts [key hij e, (key hij e.symm).symm]

/-- The loop of a word as a circle, through the powers of the twists. -/
abbrev loopCircle (w : List Bool) {n : ℤ} (h : IntPowers.degree w = n) :
    wordLoop w ≅ universalData.circlePowers.circle universalData.adjLeft (n + 1) :=
  circleChart universalData.stateTwistLeft
    (twistPowers.chart twistChartRight twistChartLeft w ≪≫
      eqToIso (congrArg twistPowers.pow h))

universe w v u in
/-- A power closed before the evaluation, read through the change to the left adjoint. -/
theorem closed_power {B : Type u} [Bicategory.{w, v} B] {o P : B} {c L : o ⟶ P} {T H y z : P ⟶ P}
    (ℓ : L ≅ c ≫ T) (f : y ≅ z) (a : T ≫ H ≅ z) (e : P ⟶ o) :
    (whiskerRightIso (whiskerLeftIso c f) e ≪≫
        (whiskerRightIso (whiskerRightIso ℓ H ≪≫ α_ c T H ≪≫ whiskerLeftIso c a) e).symm).hom =
      (α_ c y e).hom ≫ (whiskerLeftIso c (whiskerRightIso f e) ≪≫ (α_ c z e).symm ≪≫
        whiskerRightIso (whiskerLeftIso c a.symm ≪≫ (α_ c T H).symm ≪≫
          whiskerRightIso ℓ.symm H) e).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  bicategory

/-- The circle of a loop of coloured twists is that of the loop of the word of their kinds. -/
theorem wordCircle_eq_loopCircle {ι : Type} (kind : ι → Bool) (w : List ι) {n : ℤ}
    (h : IntPowers.degree (w.map kind) = n)
    (h' : -1 + (n + 1) = IntPowers.degree (w.map kind)) :
    (wordCircle kind universalData twistPowers universalData.partnerPowers
        (kindTwistChart kind universalData) universalData.partnerSlide_add
        universalData.evLeftPower w h').hom =
      (α_ coevHom _ evHom).hom ≫ eqToHom (evalHom_kindLoop kind w) ≫
        (loopCircle (w.map kind) h).hom := by
  subst h
  have key : ∀ {v : posPt ⟶ posPt} (hv : v = IntPowers.word rightTwist leftTwist (w.map kind))
      (hl : coevHom ≫ tensorHom v (𝟙 negPt) ≫ evHom = wordLoop (w.map kind))
      (c : v ≅ twistPowers.pow (IntPowers.degree (w.map kind))),
      c = eqToIso hv ≪≫ twistPowers.chart twistChartRight twistChartLeft (w.map kind) →
      (whiskerRightIso (whiskerLeftIso universalData.coev
          (gridLetter twistPowers universalData.partnerPowers (c ≪≫ eqToIso rfl)))
            universalData.ev ≪≫
        (universalData.circlePowers.toTrace universalData.adjLeft universalData.evLeftPower
          h').symm).hom =
        (α_ coevHom _ evHom).hom ≫ eqToHom hl ≫ (loopCircle (w.map kind) rfl).hom := by
    intro v hv hl c hc
    subst hv
    obtain rfl : c = twistPowers.chart twistChartRight twistChartLeft (w.map kind) :=
      hc.trans (Iso.refl_trans _)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _).symm)
    exact (closed_power universalData.evLeftPower _ _ _).trans (congrArg (_ ≫ ·)
      (loopChartOf_gridLetter universalData.stateTwistLeft
        (twistPowers.chart twistChartRight twistChartLeft (w.map kind) ≪≫ eqToIso rfl) h'))
  exact key (evalHom_colourWord kind universalData w) _ _
    (wordChart_kindTwist kind universalData w)

variable (hC : ∀ (ι : Type) [Fintype ι] (kind : ι → Bool)
  (g : Sentence (ColouredElbow ι) .unit .unit), IsCoevFree g → (sentenceColours g).Nodup →
    ∀ (k : ℕ) (θ : (colouredCusps ι).Paragraph
      (.comp g (powSentence plainCircle k)) (.comp g (powSentence plainCircle k))),
      ∃ σ : endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k ≅
          endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k,
        IsShuffle _ σ ∧ HEq ((colourModel kind universalData).eval₂ θ)
          ((colourModel kind universalData).evalHom g ◁ σ.hom))

universe w v u in
/-- Cells which agree beside an identity agree. -/
theorem eq_of_whiskerRight_id_heq {B : Type u} [Bicategory.{w, v} B] {a b : B}
    {X Y X' Y' : a ⟶ b} (h : X = X') (h' : Y = Y') {ζ : X ⟶ Y} {η : X' ⟶ Y'}
    (e : HEq (ζ ▷ 𝟙 b) (η ▷ 𝟙 b)) : ζ ≫ eqToHom h' = eqToHom h ≫ η := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp,
    ← cancel_epi (ρ_ X).hom, ← rightUnitor_naturality, eq_of_heq e, rightUnitor_naturality]

universe w v u in
/-- Two pairs of cells on two loops in succession. -/
theorem pair_comp {B : Type u} [Bicategory.{w, v} B] {o : B} {u u' u'' v v' v'' : o ⟶ o}
    (f : u ⟶ u') (g : u' ⟶ u'') (h : v ⟶ v') (k : v' ⟶ v'') :
    (f ▷ v ≫ u' ◁ h) ≫ g ▷ v' ≫ u'' ◁ k = (f ≫ g) ▷ v ≫ u'' ◁ (h ≫ k) := by
  rw [Category.assoc, whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp,
    ← comp_whiskerRight_assoc]

universe v' u' in
/-- An equation between comparisons read behind an isomorphism. -/
theorem conj_rotation {C : Type u'} [Category.{v'} C] {X A X' A' Y Y' Z : C} (α : X ≅ A)
    {E : X ⟶ X'} {a' : X' ⟶ A'} {e' : A' ⟶ Y'} {L' : Y' ⟶ Z} {e : A ⟶ Y} {L : Y ⟶ Z} {R : Z ⟶ Z}
    (h : E ≫ a' ≫ e' ≫ L' = (α.hom ≫ e ≫ L) ≫ R) :
    (α.inv ≫ E ≫ a') ≫ e' ≫ L' = e ≫ L ≫ R := by
  simp [h]

/-- A product of loops of coloured twists. -/
abbrev kindProduct {ι : Type} (kind : ι → Bool) (ls : List (List ι)) :
    (unit : ColouredFree ι) ⟶ unit :=
  coloursProduct (fun l ↦ kindLoop kind l) ls

/-- The value of a product of loops of coloured twists is the chain of their kinds. -/
theorem evalHom_kindProduct {ι : Type} (kind : ι → Bool) : ∀ ls : List (List ι),
    (colourModel kind universalData).evalHom (kindProduct kind ls) =
      chainHom (ls.map (List.map kind))
  | [] => rfl
  | l :: ls => congrArg₂ (· ≫ ·) (evalHom_kindLoop kind l) (evalHom_kindProduct kind ls)

include hC in
/-- A coloured cell from a product of loops of distinct colours to itself has the identity as its
value. -/
theorem evalCell_auto {ι : Type} [Fintype ι] (kind : ι → Bool) {ls : List (List ι)}
    (hn : ls.flatten.Nodup) (hne : ∀ l ∈ ls, l ≠ [])
    (η : kindProduct kind ls ⟶ kindProduct kind ls) :
    evalCell (colourModel kind universalData) η = 𝟙 _ := by
  let J := colourModel kind universalData
  let m := coloursIso (kindLoopIso kind) ls
  obtain ⟨π, hπ⟩ := Quotient.exists_rep (m.hom ≫ η ≫ m.inv)
  obtain ⟨σ, hσ, hθ⟩ := hC ι kind (chainCircles ls) (isCoevFree_chainCircles hne)
    (by
      have h := sentenceColours_chainsProduct ls 0
      simp only [sentenceColours, List.append_nil] at h
      exact h ▸ hn) 0 (.whiskerRight π _)
  have h₁ : J.eval₂ π ▷ 𝟙 (unit : presentation.Free) = 𝟙 _ :=
    (eq_of_heq hθ).trans ((congrArg (_ ◁ ·) (isShuffle_zero hσ rfl)).trans
      (Bicategory.whiskerLeft_id _ _))
  have h₂ : J.eval₂ π = 𝟙 _ :=
    (Category.comp_id _).symm.trans ((eq_of_whiskerRight_id_heq rfl rfl
      (heq_of_eq (h₁.trans (Bicategory.id_whiskerRight _ _).symm))).trans (Category.id_comp _))
  have h : evalCell J (m.hom ≫ η ≫ m.inv) = 𝟙 _ := hπ ▸ h₂
  rw [evalCell_comp, evalCell_comp] at h
  let μ := (evalPseudofunctor J).map₂Iso m
  change μ.hom ≫ evalCell J η ≫ μ.inv = 𝟙 _ at h
  calc evalCell J η = μ.inv ≫ (μ.hom ≫ evalCell J η ≫ μ.inv) ≫ μ.hom := by simp
    _ = _ := by rw [h]; simp; rfl

/-- A pasting of cusps between chains is the value of a coloured cell between products of loops
whose lists are, up to order, rotations of each other. -/
theorem exists_rotations_of_pasting {ι : Type} [Fintype ι] (kind : ι → Bool)
    {ls : List (List ι)} (hn : ls.flatten.Nodup) (hne : ∀ l ∈ ls, l ≠ [])
    {ws' : List (List Bool)} (hne' : ∀ w ∈ ws', w ≠ [])
    {η : chainHom (ls.map (List.map kind)) ⟶ chainHom ws'} (hη : IsPastingOf cusps η) :
    ∃ (ls' ls'' : List (List ι)) (π : kindProduct kind ls ⟶ kindProduct kind ls'),
      ls'.map (List.map kind) = ws' ∧ ls''.Perm ls' ∧ List.Forall₂ List.IsRotated ls ls'' ∧
        HEq (evalCell (colourModel kind universalData) π) η := by
  obtain ⟨ls', π₀, hk, -, hv⟩ := exists_coloured_pasting (forgetColours_kindLoop kind)
    (sentenceColours_kindLoop kind) ls hη
  let π : kindProduct kind ls ⟶ kindProduct kind ls' :=
    Free.cellMk (P := colouredPresentation ι) π₀
  let e := fun L : List (List ι) ↦
    (ρ_ (circlesHom L)) ≪≫ coloursIso (loops := fun l ↦ kindLoop kind l) (kindLoopIso kind) L
  obtain ⟨θ, -⟩ := Quotient.exists_rep ((e ls).hom ≫ π ≫ (e ls').inv)
  obtain ⟨-, ls'', hp, hr⟩ := eq_and_rotations_of_paragraph (k := 0) (k' := 0) hn hne (fun l hl h ↦
    hne' (l.map kind) (hk ▸ List.mem_map_of_mem hl) (by rw [h]; rfl)) θ
  exact ⟨ls', ls'', π, hk, hp, hr, hv⟩

include hC in
/-- A pasting between the loops of the two concatenations of two words, the first without periods,
is the rotation of the circle by the degree of the second word. -/
theorem rotate_of_pasting (a b : List Bool) (hab : IsAperiodic (a ++ b))
    {η : wordLoop (a ++ b) ⟶ wordLoop (b ++ a)} (hη : IsPastingOf cusps η) {n : ℤ}
    (h : IntPowers.degree (a ++ b) = n) (h' : IntPowers.degree (b ++ a) = n) :
    η ≫ (loopCircle (b ++ a) h').hom = (loopCircle (a ++ b) h).hom ≫
      universalData.circlePowers.rotate universalData.adjLeft (IntPowers.degree b) (n + 1) := by
  obtain ⟨N, k, ls, hls, hn⟩ := exists_colouring [a, b]
  let kind : Fin N ⊕ Bool → Bool := Sum.elim k fun _ => false
  obtain ⟨la, lb, rfl⟩ : ∃ la lb, ls = [la, lb] := by
    rcases ls with _ | ⟨la, _ | ⟨lb, _ | ⟨c, cs⟩⟩⟩ <;> simp at hls
    exact ⟨la, lb, rfl⟩
  obtain ⟨rfl, rfl⟩ : la.map kind = a ∧ lb.map kind = b := by
    simpa [kind] using hls
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hn
  have hl : (la ++ lb).map kind = la.map kind ++ lb.map kind := List.map_append
  have hl' : (lb ++ la).map kind = lb.map kind ++ la.map kind := List.map_append
  have hne : la ++ lb ≠ [] := fun e ↦ hab.ne_nil (by rw [← hl, e]; rfl)
  generalize ha : la.map kind ++ lb.map kind = u, hb : lb.map kind ++ la.map kind = v at η hη h h'
  have hu : (la ++ lb).map kind = u := hl.trans ha
  have hv : (lb ++ la).map kind = v := hl'.trans hb
  subst hu hv
  obtain ⟨ls', ls'', π, hk, hp, hr, hval⟩ := exists_rotations_of_pasting kind
    (ls := [la ++ lb]) (by simpa using hn) (by simpa using hne)
    (ws' := [(lb ++ la).map kind])
    (List.forall_mem_singleton.2 fun e ↦ hne (by simpa [and_comm] using e))
    (hη.whiskerRight (𝟙 (unit : presentation.Free)))
  obtain ⟨l', rfl⟩ : ∃ l', ls' = [l'] := by
    rcases ls' with _ | ⟨l', _ | ⟨c, cs⟩⟩ <;> simp at hk
    exact ⟨l', rfl⟩
  obtain rfl := List.perm_singleton.1 hp
  obtain ⟨⟨j, hj⟩, -⟩ := List.forall₂_cons.1 hr
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hk
  obtain rfl : l' = lb ++ la := by
    rw [← hj, ← List.rotate_append_length_eq la lb]
    refine IsAperiodic.eq_rotate (f := kind) (hl.symm ▸ hab) ?_
    rw [← List.map_rotate, ← List.map_rotate, hj, hk, List.rotate_append_length_eq]
  have h₁ : -1 + (n + 1) = IntPowers.degree ((la ++ lb).map kind) := by omega
  have h₂ : -1 + (n + 1) = IntPowers.degree ((lb ++ la).map kind) := by omega
  obtain ⟨r, hr⟩ := exists_rotation kind universalData (cls_kindTwist kind)
    (eval₂_chainCircle kind universalData fun g hg hnd θ => hC _ kind g hg hnd 0 θ)
    twistPowers universalData.partnerPowers (kindTwistChart kind universalData)
    universalData.partnerSlide_add
    (fun _ _ => ⟨.inr false, .inr true, by simp, rfl, rfl⟩) universalData.evLeftPower lb la h₁ h₂
  let J := colourModel kind universalData
  let i : kindLoop kind (la ++ lb) ≅ kindLoop kind (lb ++ la) := (α_ _ _ _).symm ≪≫ r ≪≫ α_ _ _ _
  let i' : kindProduct kind [la ++ lb] ≅ kindProduct kind [lb ++ la] :=
    whiskerRightIso i (𝟙 (unit : ColouredFree (Fin N ⊕ Bool)))
  have hπ : evalCell J π = evalCell J i'.hom := by
    calc evalCell J π = evalCell J ((π ≫ i'.inv) ≫ i'.hom) := by simp
      _ = evalCell J (π ≫ i'.inv) ≫ evalCell J i'.hom := evalCell_comp J _ _
      _ = _ := by
        rw [evalCell_auto hC kind (by simpa using hn) (by simpa using hne)]
        exact Category.id_comp _
  have he := eq_of_whiskerRight_id_heq (evalHom_kindLoop kind (la ++ lb))
    (evalHom_kindLoop kind (lb ++ la)) (η := η) (ζ := evalCell J i.hom)
    ((heq_of_eq ((evalCell_whiskerRight J i.hom _).symm.trans hπ.symm)).trans hval)
  have hi : evalCell J i.hom =
      (α_ coevHom _ evHom).inv ≫ evalCell J r.hom ≫ (α_ coevHom _ evHom).hom :=
    (evalCell_comp J _ _).trans (congrArg (_ ≫ ·) (evalCell_comp J _ _))
  rw [wordCircle_eq_loopCircle kind _ h h₁, wordCircle_eq_loopCircle kind _ h' h₂] at hr
  rw [← cancel_epi (eqToHom (evalHom_kindLoop kind (la ++ lb))), ← reassoc_of% he, hi]
  exact conj_rotation (α_ coevHom _ evHom) hr

include hC in
/-- A pasting from two loops of words without periods, of different lengths, to themselves is the
identity. -/
theorem eq_id_of_pasting_pair {u v : List Bool} (hu : IsAperiodic u) (hv : IsAperiodic v)
    (huv : u.length ≠ v.length) {η : wordLoop u ≫ wordLoop v ⟶ wordLoop u ≫ wordLoop v}
    (hη : IsPastingOf cusps η) : η = 𝟙 _ := by
  obtain ⟨N, k, ls, hls, hn⟩ := exists_colouring [u, v]
  let kind : Fin N ⊕ Bool → Bool := Sum.elim k fun _ => false
  obtain ⟨lu, lv, rfl⟩ : ∃ lu lv, ls = [lu, lv] := by
    rcases ls with _ | ⟨lu, _ | ⟨lv, _ | ⟨c, cs⟩⟩⟩ <;> simp at hls
    exact ⟨lu, lv, rfl⟩
  obtain ⟨rfl, rfl⟩ : lu.map kind = u ∧ lv.map kind = v := by
    simpa [kind] using hls
  have hne : ∀ l ∈ [lu, lv], l ≠ [] := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun e ↦ hu.ne_nil (by rw [e]; rfl), fun e ↦ hv.ne_nil (by rw [e]; rfl)⟩
  let W := fun l : List (Fin N ⊕ Bool) ↦ wordLoop (l.map kind)
  let c : chainHom ([lu, lv].map (List.map kind)) ≅ W lu ≫ W lv :=
    whiskerLeftIso (W lu) (ρ_ (W lv))
  have hc : IsPastingIso cusps c := (isPastingIso_cohIso (.compId (W lv))).whiskerLeft _
  obtain ⟨ls', ls'', π, hk, hp, hr, hval⟩ := exists_rotations_of_pasting kind hn hne
    (ws' := [lu, lv].map (List.map kind))
    (by simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]; exact ⟨hu.ne_nil, hv.ne_nil⟩)
    ((hc.hom.comp hη).comp hc.inv)
  obtain ⟨l₁, l₂, rfl⟩ : ∃ l₁ l₂, ls' = [l₁, l₂] := by
    rcases ls' with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨c, cs⟩⟩⟩ <;> simp at hk
    exact ⟨l₁, l₂, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hk
  obtain ⟨rfl, rfl⟩ : l₁ = lu ∧ l₂ = lv := by
    have hlen : ∀ {l l' : List (Fin N ⊕ Bool)}, l ~r l' → l.length = l'.length :=
      fun h ↦ h.perm.length_eq
    have h₁ : l₁.length = lu.length := by simpa using congrArg List.length hk.1
    have h₂ : l₂.length = lv.length := by simpa using congrArg List.length hk.2
    simp only [List.length_map] at huv
    obtain ⟨x, r, hx, hr', rfl⟩ := List.forall₂_cons_left_iff.1 hr
    obtain ⟨y, r', hy, hr'', rfl⟩ := List.forall₂_cons_left_iff.1 hr'
    obtain rfl := List.forall₂_nil_left_iff.1 hr''
    have hx' : x = l₁ := by
      have hm : x ∈ [l₁, l₂] := hp.subset (List.mem_cons_self ..)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hm.resolve_right fun e ↦ huv (by rw [hlen hx, e, h₂])
    subst hx'
    obtain rfl : y = l₂ := List.singleton_inj.1 (List.perm_singleton.1 hp.cons_inv)
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    constructor
    · rw [← hi, IsAperiodic.eq_rotate hu (i := i) (j := 0)
        (by rw [← List.map_rotate, hi, hk.1, List.rotate_zero]), List.rotate_zero]
    · rw [← hj, IsAperiodic.eq_rotate hv (i := j) (j := 0)
        (by rw [← List.map_rotate, hj, hk.2, List.rotate_zero]), List.rotate_zero]
  rw [evalCell_auto hC kind hn hne π] at hval
  have key : ∀ {X Y : (unit : presentation.Free) ⟶ unit} (_ : X = Y) {ζ : Y ⟶ Y},
      HEq (𝟙 X) ζ → ζ = 𝟙 Y := by
    intro X Y e ζ h'
    subst e
    exact (eq_of_heq h').symm
  have h' := key (evalHom_kindProduct kind [l₁, l₂]) hval
  calc η = c.inv ≫ ((c.hom ≫ η) ≫ c.inv) ≫ c.hom := by simp
    _ = _ := by rw [h']; simp; rfl

open MonoidalCategory in
/-- The loops of the two concatenations of two words differ by a pasting. -/
theorem exists_rotation_pasting (a b : List Bool) :
    ∃ i : wordLoop (a ++ b) ≅ wordLoop (b ++ a), IsPastingIso cusps i := by
  refine exists_isPastingIso_of_cls ?_
  let A := cuspLetter .plus
  let B := cuspLetter .minus
  let w : List Bool → (A ⟶ A) := fun x ↦ classOf cusps (IntPowers.word rightTwist leftTwist x)
  have hw : ∀ x y, w (x ++ y) = w x ≫ w y := by
    intro x y
    induction x with
    | nil => exact (Category.id_comp _).symm
    | cons c x ih =>
      exact (congrArg (classOf cusps (IntPowers.letter rightTwist leftTwist c) ≫ ·) ih).trans
        (Category.assoc _ _ _).symm
  change coevClass ≫ (w (a ++ b) ⊗ₘ 𝟙 B) ≫ evClass = coevClass ≫ (w (b ++ a) ⊗ₘ 𝟙 B) ≫ evClass
  rw [hw, hw, tensorHom_id, tensorHom_id]
  exact loop_comp_comm (obj := cuspLetter) (a := .plus) (b := .minus) isZigzag_cusps (w a) (w b)

/-- The exchange of the loops of two words is a pasting of cusps. -/
theorem isPastingOf_braiding (u v : List Bool) :
    IsPastingOf cusps (endUnitBraiding (wordLoop u) (wordLoop v)).hom := by
  obtain ⟨N, k, ls, hls, -⟩ := exists_colouring [u, v]
  let kind : Fin N ⊕ Bool → Bool := Sum.elim k fun _ => false
  obtain ⟨lu, lv, rfl⟩ : ∃ lu lv, ls = [lu, lv] := by
    rcases ls with _ | ⟨lu, _ | ⟨lv, _ | ⟨c, cs⟩⟩⟩ <;> simp at hls
    exact ⟨lu, lv, rfl⟩
  obtain ⟨rfl, rfl⟩ : lu.map kind = u ∧ lv.map kind = v := by
    simpa [kind] using hls
  let L := kindLoop kind
  obtain ⟨θ, hθ⟩ := Quotient.exists_rep (endUnitBraiding (L lu) (L lv)).hom
  have hn : ∀ x y, normalise (P := presentation) (forgetColours kind (L x ≫ L y)) =
      forgetColours kind (L x ≫ L y) := by
    intro x y
    have h : ∀ z, normalise (P := presentation) (forgetColours (a := .unit) (b := .unit) kind
        (L z)) = forgetColours (a := .unit) (b := .unit) kind (L z) := fun z ↦
      (congrArg (normalise (P := presentation)) (forgetColours_kindLoop kind z)).trans
        ((normalise_wordLoop _).trans (forgetColours_kindLoop kind z).symm)
    exact congrArg₂ Sentence.comp (h x) (h y)
  have hv := eval₂_colourData_heq (kind := kind) (hn lu lv) (hn lv lu) θ
  have hb : HEq ((colourData kind universalData).eval₂ θ)
      (endUnitBraiding (wordLoop (lu.map kind)) (wordLoop (lv.map kind))).hom := by
    have h₁ : (colourData kind universalData).eval₂ θ =
        (endUnitBraiding ((colourModel kind universalData).evalHom (L lu))
          ((colourModel kind universalData).evalHom (L lv))).hom :=
      (congrArg (evalCell (colourModel kind universalData)) hθ).trans
        (evalCell_endUnitBraiding _ _ _)
    have hk : ∀ {A A' B B' : (unit : presentation.Free) ⟶ unit}, A = A' → B = B' →
        HEq (endUnitBraiding A B).hom (endUnitBraiding A' B').hom := by
      intro A A' B B' e e'
      subst e e'
      rfl
    exact (heq_of_eq h₁).trans (hk (evalHom_kindLoop kind lu) (evalHom_kindLoop kind lv))
  have key : ∀ {A A' B B' : (unit : presentation.Free) ⟶ unit} (_ : A = A') (_ : B = B')
      {x : A ⟶ B} {y : A' ⟶ B'}, HEq x y → IsPastingOf cusps x → IsPastingOf cusps y := by
    intro A A' B B' e e' x y h hx
    subst e e'
    exact eq_of_heq h ▸ hx
  exact key (congrArg₂ Sentence.comp (forgetColours_kindLoop kind lu)
      (forgetColours_kindLoop kind lv))
    (congrArg₂ Sentence.comp (forgetColours_kindLoop kind lv) (forgetColours_kindLoop kind lu))
    (hv.symm.trans hb) (isPastingOf_includeParagraph (forgetParagraph kind θ))

include hC in
/-- A pasting of two loops of words without periods, of different lengths, to their rotations
rotates each circle by the degree moved. -/
theorem rotate_pair_of_pasting (a b c d : List Bool) (hab : IsAperiodic (a ++ b))
    (hcd : IsAperiodic (c ++ d)) (hne : (a ++ b).length ≠ (c ++ d).length)
    {η : wordLoop (a ++ b) ≫ wordLoop (c ++ d) ⟶ wordLoop (b ++ a) ≫ wordLoop (d ++ c)}
    (hη : IsPastingOf cusps η) {n m : ℤ} (h : IntPowers.degree (a ++ b) = n)
    (h' : IntPowers.degree (b ++ a) = n) (k : IntPowers.degree (c ++ d) = m)
    (k' : IntPowers.degree (d ++ c) = m) :
    η ≫ (loopCircle (b ++ a) h').hom ▷ _ ≫ _ ◁ (loopCircle (d ++ c) k').hom =
      ((loopCircle (a ++ b) h).hom ▷ _ ≫ _ ◁ (loopCircle (c ++ d) k).hom) ≫
        universalData.circlePowers.rotate universalData.adjLeft (IntPowers.degree b) (n + 1) ▷ _ ≫
          _ ◁ universalData.circlePowers.rotate universalData.adjLeft (IntPowers.degree d)
            (m + 1) := by
  obtain ⟨i, hi⟩ := exists_rotation_pasting a b
  obtain ⟨j, hj⟩ := exists_rotation_pasting c d
  let t := whiskerRightIso i (wordLoop (c ++ d)) ≪≫ whiskerLeftIso (wordLoop (b ++ a)) j
  have ht : IsPastingIso cusps t := (hi.whiskerRight _).trans (hj.whiskerLeft _)
  have e := eq_id_of_pasting_pair hC hab hcd hne (hη.comp ht.inv)
  rw [Iso.comp_inv_eq, Category.id_comp] at e
  subst e
  have e₁ := rotate_of_pasting hC a b hab hi.hom h h'
  have e₂ := rotate_of_pasting hC c d hcd hj.hom k k'
  simp only [t, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [pair_comp, e₁, e₂, ← pair_comp]

include hC in
/-- The same, the two loops exchanged after the rotations. -/
theorem rotate_swap_of_pasting (a b c d : List Bool) (hab : IsAperiodic (a ++ b))
    (hcd : IsAperiodic (c ++ d)) (hne : (a ++ b).length ≠ (c ++ d).length)
    {η : wordLoop (a ++ b) ≫ wordLoop (c ++ d) ⟶ wordLoop (d ++ c) ≫ wordLoop (b ++ a)}
    (hη : IsPastingOf cusps η) {n m : ℤ} (h : IntPowers.degree (a ++ b) = n)
    (h' : IntPowers.degree (b ++ a) = n) (k : IntPowers.degree (c ++ d) = m)
    (k' : IntPowers.degree (d ++ c) = m) :
    η ≫ (loopCircle (d ++ c) k').hom ▷ _ ≫ _ ◁ (loopCircle (b ++ a) h').hom =
      ((loopCircle (a ++ b) h).hom ▷ _ ≫ _ ◁ (loopCircle (c ++ d) k).hom) ≫
        universalData.circlePowers.rotate universalData.adjLeft (IntPowers.degree b) (n + 1) ▷ _ ≫
          _ ◁ universalData.circlePowers.rotate universalData.adjLeft (IntPowers.degree d)
            (m + 1) ≫
            (endUnitBraiding (universalData.circlePowers.circle universalData.adjLeft (n + 1))
              (universalData.circlePowers.circle universalData.adjLeft (m + 1))).hom := by
  obtain ⟨β, hβ, pβ⟩ := exists_isPastingIso_eq (isPastingOf_braiding (b ++ a) (d ++ c))
  have e := rotate_pair_of_pasting hC a b c d hab hcd hne (hη.comp pβ.inv) h h' k k'
  let X := fun q ↦ universalData.circlePowers.circle universalData.adjLeft q
  have hn : β.hom ≫ (loopCircle (d ++ c) k').hom ▷ _ ≫ _ ◁ (loopCircle (b ++ a) h').hom =
      ((loopCircle (b ++ a) h').hom ▷ _ ≫ _ ◁ (loopCircle (d ++ c) k').hom) ≫
        (endUnitBraiding (X (n + 1)) (X (m + 1))).hom := by
    rw [hβ, Category.assoc, endUnitBraiding_naturality_right, ← Category.assoc ((loopCircle
      (b ++ a) h').hom ▷ _), endUnitBraiding_naturality_left, Category.assoc, whisker_exchange]
  rw [← Iso.eq_inv_comp] at hn
  rw [hn]
  simp only [Category.assoc] at e ⊢
  rw [reassoc_of% e]

end CobordismLow.FreeFramed
