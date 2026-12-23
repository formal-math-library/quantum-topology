import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Lists
import Canon.Lemmas.Checks.ShadedTangle.Gluing
import Canon.Lemmas.FurtherNotions.ShadedTangle.Picture

/-!
# Labelled tangles and labelled tangles of the planar operad

A labelled tangle, an element of `PlanarAlgebraB.TangleB`, is a list of slices up to three moves. A
labelled tangle of the planar operad, `PlanarAlgebra.LabelledPlanarTangle`, is a picture in the unit
disc: internal discs with labels, smooth strings and a shading of the regions. Every list of slices
is drawn as such a picture, every picture arises in this way, and two lists give the same labelled
tangle exactly when a diffeomorphism of the disc carries one picture onto the other.

## Main definitions

* `Checks.LabelledTangle.IsTangleOf`: a labelled tangle of the planar operad is drawn as a list of
  slices says.

## Main results

* `Checks.LabelledTangle.exists_isTangleOf_list`: every labelled tangle of the planar operad is the
  drawing of a list of slices.
* `Checks.LabelledTangle.ofWord_eq_iff_isRenumbering`: lists of slices give the same labelled tangle
  exactly when their drawings are diffeomorphic.
* `Checks.LabelledTangle.exists_equiv_tangleClasses`: labelled tangles are the classes of labelled
  tangles of the planar operad.
-/

open Set Metric PlanarAlgebra FurtherNotions FurtherNotions.PlanarIsotopy Filter Topology

universe u

namespace Checks.LabelledTangle

/-! ### Pictures with renamed discs -/

section Relabel

open ShadedPlanar

variable {ι κ : Type} {X : κ → ShadedPlanar.Colour} {Y : ShadedPlanar.Colour} {T : Picture X Y}
  {v : κ → ℂ} {ρ : κ → ℝ} {S : Set ℂ} {n : ℕ} {e : κ ≃ Fin n} {R : ShadedTangle}

/-- A drawing of a list of slices is a drawing of the list with renamed discs. -/
theorem isDrawing_map {a b r : ℝ} {A B : Set ℝ} {u : List (Slice κ)}
    (h : PlanarIsotopy.IsDrawing X v a b r A u B S) (τ : ι ≃ κ) :
    PlanarIsotopy.IsDrawing (X ∘ τ) (v ∘ τ) a b r A (u.map (Slice.map τ.symm)) B S := by
  obtain ⟨E, hE, hw, hr⟩ := h.events
  refine ⟨h.isClosed, h.abs_re_lt, h.below, h.above, E, hE, ?_, hr⟩
  rw [← shift_zero_comp_map]
  refine List.forall₂_map_left_iff.2 (hw.imp fun g a hg => ?_)
  exact Checks.ShadedTangle.isEvent_map hg (.of_forall fun _ => Iff.rfl)
    (hg.2.1.trans (Nat.zero_add _).symm) (fun i => congrArg X (τ.apply_symm_apply i))
    fun i => congrArg v (τ.apply_symm_apply i)

/-- A drawing of a picture is a drawing of the picture with renamed discs. -/
theorem isRoundDrawing_relabel (h : IsRoundDrawing T v ρ S) (τ : ι ≃ κ) :
    IsRoundDrawing (T.relabel τ) (v ∘ τ) (ρ ∘ τ) S where
  pos i := h.pos (τ i)
  mem_iff i := h.mem_iff (τ i)
  subset_ball i := h.subset_ball (τ i)
  disjoint i j hij := h.disjoint (τ.injective.ne hij)
  isDrawing := by
    have h1 := isDrawing_map h.isDrawing τ
    rwa [← shift_zero_comp_map] at h1

/-- A tangle of a picture is a tangle of the picture with renamed discs. -/
theorem isTangleOf_relabel (h : R.IsTangleOf T e) (τ : ι ≃ κ) :
    R.IsTangleOf (T.relabel τ) (τ.trans e) := by
  obtain ⟨v, ρ, S, Q, hQ, hR⟩ := h
  have h1 : holed (v ∘ τ) (ρ ∘ τ) = holed v ρ :=
    congrArg (closedBall 0 1 \ ·) (τ.surjective.iUnion_comp fun i => ball (v i) (ρ i))
  exact ⟨v ∘ τ, ρ ∘ τ, S, Q, ⟨⟨isRoundDrawing_relabel hQ.toIsRoundDrawing τ, hQ.card_eq,
    hQ.support_eq.trans (congrArg (S ∩ ·) h1.symm), hQ.mem_black, fun i => hQ.disc_eq (τ i)⟩,
    hQ.outer_interval, fun i => hQ.interval (τ i)⟩, hR⟩

end Relabel

/-! ### Tangles with renumbered discs -/

section Renumber

variable {R R' R'' : ShadedTangle} {r r' r'' : ℕ → ℕ → Prop}

/-- A diffeomorphism carries the tangle `R` onto `R'`, the disc `i` onto the disc `j` if `r i j`. -/
def AreMatched (R R' : ShadedTangle) (r : ℕ → ℕ → Prop) : Prop :=
  ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧
    (∀ (i : Fin (R.diagram.n + 1)) (j : Fin (R'.diagram.n + 1)), r i j →
      φ '' R.diagram.disc i = R'.diagram.disc j ∧
        φ '' ↑(R.diagram.marks i) = ↑(R'.diagram.marks j) ∧ φ '' R.interval i = R'.interval j) ∧
    φ '' R.diagram.curves.support = R'.diagram.curves.support ∧ φ '' R.shaded = R'.shaded

/-- Tangles are matched in both directions. -/
theorem AreMatched.symm (h : AreMatched R R' r) : AreMatched R' R fun i j => r j i := by
  obtain ⟨φ, hφ, h, hc, hs⟩ := h
  have e : ∀ {A B : Set ℂ}, φ '' A = B → φ.symm '' B = A := fun h =>
    h ▸ φ.toEquiv.symm_image_image _
  refine ⟨φ.symm, isOrientedDiffeo_iff.2 (isOrientedDiffeo_iff.1 hφ).symm, fun i j hij => ?_, e hc,
    e hs⟩
  obtain ⟨h1, h2, h3⟩ := h j i hij
  exact ⟨e h1, e h2, e h3⟩

/-- A tangle that is matched with a second one is matched with all tangles that this one is matched
with. -/
theorem AreMatched.trans (h : AreMatched R R' r) (h' : AreMatched R' R'' r')
    (hr : ∀ (i : Fin (R.diagram.n + 1)) (k : Fin (R''.diagram.n + 1)), r'' i k →
      ∃ j : Fin (R'.diagram.n + 1), r i j ∧ r' j k) : AreMatched R R'' r'' := by
  obtain ⟨φ, hφ, h, hc, hs⟩ := h
  obtain ⟨ψ, hψ, h', hc', hs'⟩ := h'
  have e : ∀ {A B C : Set ℂ}, φ '' A = B → ψ '' B = C → φ.trans ψ '' A = C := fun h h' => by
    rw [← h', ← h, ← image_comp]
    rfl
  refine ⟨φ.trans ψ, isOrientedDiffeo_iff.2 ((isOrientedDiffeo_iff.1 hφ).trans
    (isOrientedDiffeo_iff.1 hψ)), fun i k hik => ?_, e hc hc', e hs hs'⟩
  obtain ⟨j, hij, hjk⟩ := hr i k hik
  obtain ⟨h1, h2, h3⟩ := h i j hij
  obtain ⟨h1', h2', h3'⟩ := h' j k hjk
  exact ⟨e h1 h1', e h2 h2', e h3 h3'⟩

/-- Diffeomorphic tangles are matched disc by disc in their order. -/
theorem diffeomorphic_iff_areMatched :
    R.Diffeomorphic R' ↔ R.diagram.n = R'.diagram.n ∧ AreMatched R R' (· = ·) :=
  ⟨fun ⟨φ, hφ, hn, h⟩ => ⟨hn, φ, hφ, h⟩, fun ⟨hn, φ, hφ, h⟩ => ⟨φ, hφ, hn, h⟩⟩

variable {P P' : PlanarTangle}

/-- Tangles of the planar operad that differ by a renumbering `σ` of their discs. -/
theorem isRenumbering_iff (σ : Fin P.diagram.n ≃ Fin P'.diagram.n) : P.IsRenumbering P' σ ↔
    AreMatched (.ofPlanarTangle P) (.ofPlanarTangle P') fun a b =>
      a = 0 ∧ b = 0 ∨ ∃ i : Fin P.diagram.n, a = i + 1 ∧ b = σ i + 1 := by
  have hr : ∀ (i : Fin (P.diagram.n + 1)) (j : Fin (P'.diagram.n + 1)),
      ((i : ℕ) = 0 ∧ (j : ℕ) = 0 ∨ ∃ a : Fin P.diagram.n, (i : ℕ) = a + 1 ∧ (j : ℕ) = σ a + 1) ↔
        i = 0 ∧ j = 0 ∨ ∃ a, i = Fin.succ a ∧ j = (σ a).succ := fun i j => by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_succ]
  refine exists_congr fun φ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨-, h, hs⟩
    refine ⟨fun i j hij => ?_, hs⟩
    obtain ⟨h1, h2, h3, h4⟩ := h i j ((hr i j).1 hij)
    refine ⟨h1, h3, ?_⟩
    show φ '' (if P.diagram.colour i = 0 then _ else _) = if P'.diagram.colour j = 0 then _ else _
    rw [← h2]
    split_ifs
    · exact (image_circle hs.1 h1).1
    · exact h4
  · rintro ⟨h, hs⟩
    refine ⟨?_, fun i j hij => ?_, hs⟩
    · have h0 : φ '' P.diagram.disc 0 = P'.diagram.disc 0 := (h 0 0 (Or.inl ⟨rfl, rfl⟩)).1
      rwa [disc_zero, disc_zero] at h0
    · obtain ⟨h1, h2, h3⟩ := h i j ((hr i j).2 hij)
      have hk : P.diagram.colour i = P'.diagram.colour j := by
        have h4 : (P'.diagram.marks j).card = (P.diagram.marks i).card := by
          rw [← ncard_coe_finset, ← ncard_coe_finset (P.diagram.marks i),
            ← ncard_image_of_injective (P.diagram.marks i : Set ℂ) φ.injective]
          exact congrArg ncard h2.symm
        rw [P.diagram.card_marks, P'.diagram.card_marks] at h4
        omega
      refine ⟨h1, hk, h2, ?_⟩
      by_cases h0 : P.diagram.colour i = 0
      · rw [P.star_zero i h0, P'.star_zero j (hk ▸ h0), image_empty]
      · have e1 : (ShadedTangle.ofPlanarTangle P).interval i = P.star i := if_neg h0
        have e2 : (ShadedTangle.ofPlanarTangle P').interval j = P'.star j := if_neg (hk ▸ h0)
        rwa [e1, e2] at h3

variable {ι : Type} {X : ι → ShadedPlanar.Colour} {Y : ShadedPlanar.Colour}
  {T : ShadedPlanar.Picture X Y} {e : ι ≃ Fin P.diagram.n}

/-- Whether two tangles are equal up to a renumbering of their discs can be seen from a picture of
the first one. -/
theorem isTangleOf_trans_iff (h : (ShadedTangle.ofPlanarTangle P).IsTangleOf T e)
    (σ : Fin P.diagram.n ≃ Fin P'.diagram.n) :
    (ShadedTangle.ofPlanarTangle P').IsTangleOf T (e.trans σ) ↔ P.IsRenumbering P' σ := by
  obtain ⟨v, ρ, S, Q, hQ, hP⟩ := h
  obtain ⟨Q', hQ'⟩ := ShadedTangle.exists_isCutOut hQ.toIsRoundDrawing (e.trans σ)
  obtain ⟨hn, hP⟩ := diffeomorphic_iff_areMatched.1 hP
  have hn' : Q'.diagram.n = P'.diagram.n := hQ'.card_eq
  set r : ℕ → ℕ → Prop := fun a b =>
    a = 0 ∧ b = 0 ∨ ∃ i : Fin P.diagram.n, a = i + 1 ∧ b = σ i + 1 with hr
  have hσ : AreMatched Q Q' r := by
    have hs : Q.diagram.curves.support = Q'.diagram.curves.support :=
      hQ.support_eq.trans hQ'.support_eq.symm
    have hc : Q.diagram.complement = Q'.diagram.complement :=
      hQ.complement_eq.trans hQ'.complement_eq.symm
    refine ⟨.refl ℂ, isOrientedDiffeo_iff.2 .refl, fun j j' hj => ?_, (image_id _).trans hs,
      (image_id _).trans ?_⟩
    · obtain ⟨h0, h0'⟩ | ⟨i, hi, hi'⟩ := hj
      · obtain rfl : j = 0 := Fin.ext h0
        obtain rfl : j' = 0 := Fin.ext h0'
        exact ShadedTangle.image_disc_data ((image_id _).trans hs)
          ((image_id _).trans ((disc_zero _).trans (disc_zero _).symm)) hQ.outer_interval
          hQ'.outer_interval
      · obtain ⟨i, rfl⟩ := e.surjective i
        exact ShadedTangle.image_disc_data ((image_id _).trans hs)
          ((image_id _).trans ((hQ.disc_eq i j hi).trans (hQ'.disc_eq i j' hi').symm))
          (hQ.interval i j hi) (hQ'.interval i j' hi')
    · ext z
      by_cases hz : z ∈ Q.diagram.complement
      · rw [hQ.mem_black z hz, hQ'.mem_black z (hc ▸ hz)]
      · exact iff_of_false (fun h => hz (Q.shaded_sub h)) fun h => hz (hc ▸ Q'.shaded_sub h)
  constructor
  · intro h
    obtain ⟨-, h⟩ := diffeomorphic_iff_areMatched.1
      ((ShadedTangle.IsTangleOf.isotopic_iff ⟨v, ρ, S, Q', hQ', .refl Q'⟩ h).1 (.refl T))
    refine (isRenumbering_iff σ).2 ((hP.symm.trans hσ (r'' := r) fun i j hij =>
      ⟨i.cast (congrArg (· + 1) hn.symm), rfl, hij⟩).trans h fun i k hik =>
        ⟨k.cast (congrArg (· + 1) hn'.symm), hik, rfl⟩)
  · intro h
    refine ⟨v, ρ, S, Q', hQ', diffeomorphic_iff_areMatched.2 ⟨hn', ?_⟩⟩
    refine (hσ.symm.trans hP (r'' := fun b a => r a b) fun i j hij =>
      ⟨j.cast (congrArg (· + 1) hn.symm), hij, rfl⟩).trans
        ((isRenumbering_iff σ).1 h) fun i k hik => ?_
    cases k using Fin.cases with
    | zero => exact ⟨0, Or.inl ⟨rfl, hik⟩, Or.inl ⟨rfl, rfl⟩⟩
    | succ k =>
      obtain ⟨k, rfl⟩ := σ.surjective k
      exact ⟨k.succ, Or.inr ⟨k, rfl, hik⟩, Or.inr ⟨k, rfl, rfl⟩⟩

end Renumber

/-! ### Labelled tangles of the planar operad -/

section Labelled

variable {L : ℕ → Type u} {s : Bool} {a b m : ℕ} {w w' : List (PlanarAlgebraB.Slice L)}
  {R R' : LabelledPlanarTangle L}

/-- The labels of the internal discs of a labelled tangle, as elements of the set of all labels. -/
def labels (R : LabelledPlanarTangle L) (i : Fin R.diagram.n) : Sigma L :=
  ⟨_, R.label i⟩

/-- The labelled tangle `R` is the tangle of the list of slices `w`, which has `b` end points on its
lower edge: `R` is the tangle of a picture that draws `w` with the same labels. -/
def IsTangleOf (s : Bool) (m b : ℕ) (w : List (PlanarAlgebraB.Slice L))
    (R : LabelledPlanarTangle L) : Prop :=
  ∃ T : ShadedPlanar.Picture (colour (labels R)) (s, m), IsDrawing (labels R) b w T ∧
    (ShadedTangle.ofPlanarTangle R.toPlanarTangle).IsTangleOf T (.refl _)

/-- A tangle of a picture is a tangle of all isotopic pictures. -/
theorem isTangleOf_of_isotopic {ι : Type} {X : ι → ShadedPlanar.Colour} {Y : ShadedPlanar.Colour}
    {T T' : ShadedPlanar.Picture X Y} {n : ℕ} {e : ι ≃ Fin n} {R : ShadedTangle}
    (h : R.IsTangleOf T e) (hT : ShadedPlanar.Isotopic T T') : R.IsTangleOf T' e := by
  obtain ⟨R', hR'⟩ := ShadedTangle.exists_isTangleOf T' e
  have h1 := (h.isotopic_iff hR').1 hT
  obtain ⟨v, ρ, S, Q, hQ, hR⟩ := hR'
  exact ⟨v, ρ, S, Q, hQ, hR.trans h1.symm⟩

/-- **Every labelled tangle is the tangle of a list of slices.** -/
theorem exists_isTangleOf_list (hm : 2 * m = a + b)
    (h0 : (ShadedTangle.ofPlanarTangle R.toPlanarTangle).colour 0 = (s, m))
    (h : ∀ i : Fin R.diagram.n,
      ((ShadedTangle.ofPlanarTangle R.toPlanarTangle).colour i.succ).1 = false) :
    ∃ w, PlanarAlgebraB.Valid s a w b ∧ IsTangleOf s m b w R := by
  have h1 := ShadedTangle.exists_picture (.ofPlanarTangle R.toPlanarTangle) (.refl _)
  have h2 : (fun i : Fin R.diagram.n =>
      (ShadedTangle.ofPlanarTangle R.toPlanarTangle).colour i.succ) = colour (labels R) :=
    funext fun i => Prod.ext (h i) rfl
  rw [h0] at h1
  obtain ⟨T, hT⟩ : ∃ T : ShadedPlanar.Picture (colour (labels R)) (s, m), _ := h2 ▸ h1
  obtain ⟨w, T', hw, hd, ht⟩ := exists_isDrawing_of_picture hm T (.refl _)
  exact ⟨w, hw, T', hd, isTangleOf_of_isotopic hT ((isotopic_iff_tangleClass_eq _).2 ht)⟩

/-- **Every list of slices has a labelled tangle.** -/
theorem exists_isTangleOf_labelled (hm : 2 * m = a + b) (hs : m ≠ 0 → s = false)
    (hw : PlanarAlgebraB.Valid s a w b) : ∃ R : LabelledPlanarTangle L, IsTangleOf s m b w R := by
  obtain ⟨n, f, T, hT⟩ := exists_isDrawing hm hw
  obtain ⟨R, hR⟩ := ShadedTangle.exists_isTangleOf T (.refl _)
  obtain ⟨P, rfl⟩ := (ShadedTangle.exists_ofPlanarTangle_eq_iff (T := R)).2 fun i hi => by
    cases i using Fin.cases with
    | zero =>
      have h0 := hR.colour_zero
      have h1 : R.diagram.colour 0 = m := congrArg Prod.snd h0
      rw [h0]
      exact hs (h1 ▸ hi)
    | succ i => exact congrArg Prod.fst (hR.colour_eq (i := i.cast hR.card_eq) rfl)
  obtain rfl : P.diagram.n = n := hR.card_eq
  have hf : ∀ i, ∃ x : L (P.diagram.colour (Fin.succ i)), (⟨_, x⟩ : Sigma L) = f i := fun i => by
    have h1 : P.diagram.colour i.succ = (f i).1 := congrArg Prod.snd (hR.colour_eq (i := i) rfl)
    rw [h1]
    exact ⟨(f i).2, rfl⟩
  choose g hg using hf
  obtain rfl : labels ⟨P, g⟩ = f := funext hg
  exact ⟨⟨P, g⟩, T, hT, hR⟩

/-- A picture of a list of slices is one with renamed boxes. -/
theorem isDrawing_relabel {ι κ : Type} {f : κ → Sigma L} {Y : ShadedPlanar.Colour}
    {T : ShadedPlanar.Picture (colour f) Y} (h : IsDrawing f b w T) (τ : ι ≃ κ) :
    IsDrawing (f ∘ τ) b w (T.relabel τ) := by
  obtain ⟨x, hx, hT⟩ := h
  exact ⟨x.map (ShadedPlanar.Slice.map τ.symm), (label_map τ x).trans hx,
    (congrArg (List.map _) hT).trans (draw_map (X := colour f) (X' := colour (f ∘ τ))
      (fun i => congrArg (colour f) (τ.apply_symm_apply i)) b x)⟩

/-- Two lists of slices give one labelled tangle exactly when any two of their pictures are isotopic
after the boxes of one of them have been renamed. -/
theorem ofWord_eq_iff_exists_isoIn {n n' : ℕ} {f : Fin n → Sigma L} {f' : Fin n' → Sigma L}
    (hm : 2 * m = a + b) (hw : PlanarAlgebraB.Valid s a w b) (hw' : PlanarAlgebraB.Valid s a w' b)
    {T : ShadedPlanar.Picture (colour f) (s, m)} {T' : ShadedPlanar.Picture (colour f') (s, m)}
    (hT : IsDrawing f b w T) (hT' : IsDrawing f' b w' T') :
    PlanarAlgebraB.TangleB.ofWord w hw = PlanarAlgebraB.TangleB.ofWord w' hw' ↔
      ∃ σ : Fin n ≃ Fin n', f = f' ∘ σ ∧
        IsoIn (colour f) 0 (2 * m) T.word (T'.relabel σ).word := by
  constructor
  · intro h
    obtain ⟨x, rfl, hTx⟩ := hT
    obtain ⟨y, rfl, hTy⟩ := hT'
    have hd : ∀ {κ : Type} {X : κ → ShadedPlanar.Colour} (x : List (ShadedPlanar.Slice κ)),
        ShadedPlanar.discs (draw X b x) = (ShadedPlanar.discs x).reverse := fun x => by
      rw [draw, ShadedPlanar.discs_append, discs_mins, discs_up, List.nil_append]
    have hx1 := T.nodup
    have hx2 := T.mem
    have hy1 := T'.nodup
    have hy2 := T'.mem
    simp only [hTx, hTy, hd, List.mem_reverse, List.nodup_reverse] at hx1 hx2 hy1 hy2
    obtain ⟨σ, rfl, h1⟩ := exists_equiv_isoIn_up h hx1 hx2 hy1 hy2
    refine ⟨σ, rfl, ?_⟩
    have h3 : (T'.relabel σ).word =
        draw (colour (f' ∘ σ)) b (y.map (ShadedPlanar.Slice.map σ.symm)) :=
      (congrArg (List.map _) hTy).trans (draw_map (X := colour f') (X' := colour (f' ∘ σ))
        (fun i => congrArg (colour f') (σ.apply_symm_apply i)) b y)
    rw [hTx, h3, hm]
    exact isoIn_draw h1
  · rintro ⟨σ, rfl, h⟩
    exact (ofWord_eq_iff hm hw hw').2 ⟨n, _, T, T'.relabel σ, hT, isDrawing_relabel hT' σ,
      (isotopic_iff_tangleClass_eq _).1 (isotopic_iff.2 h)⟩

/-- **Isotopy of labelled tangles is diffeomorphism of tangles of the planar operad**: two lists of
slices give one labelled tangle exactly when their tangles differ by a diffeomorphism and a
renumbering of the discs. -/
theorem ofWord_eq_iff_isRenumbering (hm : 2 * m = a + b) (hw : PlanarAlgebraB.Valid s a w b)
    (hw' : PlanarAlgebraB.Valid s a w' b) (hR : IsTangleOf s m b w R)
    (hR' : IsTangleOf s m b w' R') :
    PlanarAlgebraB.TangleB.ofWord w hw = PlanarAlgebraB.TangleB.ofWord w' hw' ↔
      ∃ σ : Fin R.diagram.n ≃ Fin R'.diagram.n,
        R.IsRenumbering R'.toPlanarTangle σ ∧ ∀ i, labels R i = labels R' (σ i) := by
  obtain ⟨T, hd, hT⟩ := hR
  obtain ⟨T', hd', hT'⟩ := hR'
  have key : ∀ {f : Fin R.diagram.n → Sigma L} {σ : Fin R.diagram.n ≃ Fin R'.diagram.n},
      f = labels R' ∘ σ → ∃ T'' : ShadedPlanar.Picture (colour f) (s, m),
        T''.word = (T'.relabel σ).word ∧
          (ShadedTangle.ofPlanarTangle R'.toPlanarTangle).IsTangleOf T'' σ := by
    rintro _ σ rfl
    exact ⟨T'.relabel σ, rfl, isTangleOf_relabel hT' σ⟩
  rw [ofWord_eq_iff_exists_isoIn hm hw hw' hd hd']
  refine exists_congr fun σ => (and_congr_right fun hσ => ?_).trans
    (and_comm.trans (and_congr_right fun _ => funext_iff))
  obtain ⟨T'', h1, h2⟩ := key hσ
  rw [← h1, ← isTangleOf_trans_iff hT σ]
  constructor
  · intro h
    exact isTangleOf_of_isotopic h2 (isotopic_iff.2 h).symm
  · intro h
    exact isotopic_iff.1 ((h.isotopic_iff h2).2 (.refl _))

/-! ### The classes of labelled tangles -/

/-- For a tangle without end points, the shading next to the boundary is the sign of its outer
disc. -/
theorem isOuterBlack_iff {P : PlanarTangle} (h0 : P.diagram.colour 0 = 0) :
    P.IsOuterBlack ↔ ((ShadedTangle.ofPlanarTangle P).colour 0).1 = true := by
  have hI : (ShadedTangle.ofPlanarTangle P).interval 0 = sphere 0 1 :=
    (if_pos h0).trans (IsSameDisc.image_sphere one_pos
      (disc_zero P.diagram))
  rw [ShadedTangle.colour_fst_eq_true_iff, hI]
  constructor
  · rintro ⟨r, hr, h⟩ z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 : Tendsto (fun t : ℝ => t • z) (𝓝[<] 1) (𝓝 z) := by
      have h2 : Tendsto (fun t : ℝ => t • z) (𝓝 1) (𝓝 ((1 : ℝ) • z)) :=
        Continuous.tendsto (by fun_prop) _
      rw [one_smul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT (max_lt hr one_pos)] with t ht
    refine h ?_
    rw [mem_Ioo, max_lt_iff] at ht
    simp [hz, abs_of_pos ht.1.2, ht.1.1, ht.2]
  · intro h
    obtain ⟨x, hx, -, hev⟩ := P.diagram.exists_region (i := 0)
      ((ShadedTangle.ofPlanarTangle P).isConnected_interval 0).2
      ((ShadedTangle.ofPlanarTangle P).isConnected_interval 0).1
    rw [hI] at hev
    have hm : (P.diagram.marks 0 : Set ℂ) = ∅ := by
      rw [Finset.coe_eq_empty, ← Finset.card_eq_zero, P.diagram.card_marks, h0]
    have h1 : ∀ p ∈ sphere (0 : ℂ) 1, ∀ᶠ w in 𝓝 p, w ∈ ball (0 : ℂ) 1 → w ∈ P.black := by
      intro p hp
      have hs : ∀ᶠ w in 𝓝 p, w ∉ P.diagram.curves.support := by
        refine (isCompact_support _).isClosed.isOpen_compl.mem_nhds fun hps => ?_
        have h2 := (coe_marks P.diagram 0).symm.subset ⟨hps,
          (IsSameDisc.image_sphere one_pos (disc_zero _)).symm ▸ hp⟩
        rwa [hm] at h2
      have hd : ∀ᶠ w in 𝓝 p, ∀ k : Fin P.diagram.n, w ∉ P.diagram.disc k.succ := by
        refine eventually_all.2 fun k => ((P.diagram.chart k.succ).isClosedMap _
          isClosed_closedBall).isOpen_compl.mem_nhds fun h => ?_
        exact sphere_disjoint_ball.le_bot ⟨hp, P.diagram.inside k h⟩
      obtain ⟨w₀, hw₀, hx₀⟩ := mem_closure_iff_nhds.1 (h hp) _ (hev p hp)
      have h3 := hw₀ (P.black_sub hx₀)
      filter_upwards [hs, hd, hev p hp] with w h4 h5 h6 h7
      refine P.black_union w₀ hx₀ ?_
      rw [← connectedComponentIn_eq h3]
      exact h6 ⟨h7, fun h8 => h8.elim h4 fun h9 => (mem_iUnion.1 h9).elim h5⟩
    obtain ⟨δ, hδ, h2⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open isOpen_interior
      (fun p hp => mem_interior_iff_mem_nhds.2 (h1 p hp))
    refine ⟨max (1 - δ) 0, max_lt (by linarith) one_pos, fun w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := hw
    rw [max_lt_iff] at hw1
    refine interior_subset (h2 (mem_thickening_iff.2 ⟨(‖w‖⁻¹ : ℝ) • w, ?_, ?_⟩))
      (mem_ball_zero_iff.2 hw2)
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw1.2.ne']
    · have h3 : w - (‖w‖⁻¹ : ℝ) • w = (1 - ‖w‖⁻¹ : ℝ) • w := by module
      rw [dist_eq_norm, h3, norm_smul, ← norm_norm w, ← norm_mul, sub_mul, norm_norm,
        inv_mul_cancel₀ hw1.2.ne', one_mul, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith

/-- The tangles with the classes `TangleClasses L k` are those whose outer disc has the sign `+` and
`2 k` marked points. -/
theorem colour_zero_eq_iff {k : ℕ} : R.diagram.colour 0 = k ∧ (k = 0 → ¬R.IsOuterBlack) ↔
    (ShadedTangle.ofPlanarTangle R.toPlanarTangle).colour 0 = (false, k) := by
  have h2 : ((ShadedTangle.ofPlanarTangle R.toPlanarTangle).colour 0).2 = R.diagram.colour 0 := rfl
  rw [Prod.ext_iff, h2, and_comm]
  refine and_congr_left fun hR => ?_
  by_cases hk : k = 0
  · rw [← Bool.not_eq_true, ← isOuterBlack_iff (hR.trans hk)]
    exact imp_iff_right hk
  · exact iff_of_true (fun h => absurd h hk)
      (ShadedTangle.exists_ofPlanarTangle_eq_iff.1 ⟨_, rfl⟩ 0 (hR.trans_ne hk))

/-- If a labelled tangle is the tangle of one list of slices, it is the tangle of all lists that
give the same element of `TangleB`, and of no others. -/
theorem isTangleOf_iff (hm : 2 * m = a + b) (hw : PlanarAlgebraB.Valid s a w b)
    (hw' : PlanarAlgebraB.Valid s a w' b) (hR : IsTangleOf s m b w R) :
    IsTangleOf s m b w' R ↔
      PlanarAlgebraB.TangleB.ofWord w hw = PlanarAlgebraB.TangleB.ofWord w' hw' := by
  constructor
  · intro hR'
    obtain ⟨T, -, hT⟩ := id hR
    exact (ofWord_eq_iff_isRenumbering hm hw hw' hR hR').2
      ⟨.refl _, (isTangleOf_trans_iff hT (.refl _)).1 hT, fun _ => rfl⟩
  · intro h
    obtain ⟨T, ⟨x, hx, hTx⟩, hT⟩ := hR
    obtain ⟨y, hy, h0⟩ := exists_isoIn_up (f := labels R) h hx
    have h1 := isoIn_draw h0
    rw [← hTx, ← hm] at h1
    have hp := h1.perm_discs
    subst hy
    exact ⟨⟨draw _ b y, hm ▸ valid_draw hw', hp.nodup_iff.1 T.nodup,
      fun i => hp.mem_iff.1 (T.mem i)⟩, ⟨y, rfl, rfl⟩,
        isTangleOf_of_isotopic hT (isotopic_iff.2 h1)⟩

/-- **Labelled tangles are the classes of labelled tangles of the planar operad**: the list of
slices `w` belongs to the class of `R` exactly when `R` is the drawing of `w`. There are no boxes of
size `0`, as in the source, whose sets of labels are `L 1`, `L 2`, ... -/
theorem exists_equiv_tangleClasses [IsEmpty (L 0)] (k : ℕ) :
    ∃ e : PlanarAlgebraB.TangleB L false k k ≃ TangleClasses L k,
      ∀ w hw R, e (.ofWord w hw) = Quot.mk _ R ↔ IsTangleOf false k k w R.1 := by
  have h1 : ∀ R : {R : LabelledPlanarTangle L //
      R.diagram.colour 0 = k ∧ (k = 0 → ¬R.IsOuterBlack)}, ∃ w,
      PlanarAlgebraB.Valid false k w k ∧ IsTangleOf false k k w R.1 := fun R =>
    exists_isTangleOf_list (two_mul k) (colour_zero_eq_iff.1 R.2) fun i =>
      ShadedTangle.exists_ofPlanarTangle_eq_iff.1 ⟨_, rfl⟩ i.succ fun h =>
        isEmptyElim (show L 0 from h ▸ R.1.label i)
  choose w hw hwR using h1
  let f : TangleClasses L k → PlanarAlgebraB.TangleB L false k k :=
    Quot.lift (fun R => .ofWord (w R) (hw R)) fun R R' h =>
      (ofWord_eq_iff_isRenumbering (two_mul k) (hw R) (hw R') (hwR R) (hwR R')).2 h
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨R⟩ ⟨R'⟩ h
      exact Quot.sound
        ((ofWord_eq_iff_isRenumbering (two_mul k) (hw R) (hw R') (hwR R) (hwR R')).1 h)
    · rintro ⟨w', hw'⟩
      obtain ⟨R, hR⟩ := exists_isTangleOf_labelled (two_mul k) (fun _ => rfl) hw'
      obtain ⟨T, -, hT⟩ := id hR
      exact ⟨Quot.mk _ ⟨R, colour_zero_eq_iff.2 hT.colour_zero⟩,
        (isTangleOf_iff (two_mul k) (hw _) hw' (hwR _)).1 hR⟩
  exact ⟨(Equiv.ofBijective f hf).symm, fun w' hw' R => (Equiv.symm_apply_eq _).trans
    (eq_comm.trans (isTangleOf_iff (two_mul k) (hw R) hw' (hwR R)).symm)⟩

end Labelled

end Checks.LabelledTangle
