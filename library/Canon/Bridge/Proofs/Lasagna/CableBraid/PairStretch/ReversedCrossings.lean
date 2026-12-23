/-
Crossings whose heights a second link with the same shadow reverses.
-/
import Canon.Bridge.Proofs.Knot.Movie.MeetingPath
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SwitchedDrawing
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Matched
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece

/-!
# Crossings reversed by a link with the same shadow

A link with the shadow of a drawn link reverses the heights at some of the crossings and is drawn
by the diagram switched there.  Along two moving links with one shadow, in general position at
all times, a crossing that moves continuously stays reversed or stays not reversed.

## Main definitions

* `LinkDiagram.Drawing.reversedCrossings`, `LinkDiagram.Drawing.reversedSwitching`;
* `CurveFamily.IsShadowTwin`: two moving links with one shadow.

## Main results

* `CurveFamily.IsShadowTwin.reversedCrossings_eq`: the reversed crossings stay.
-/

noncomputable section

open Set

namespace Canon

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L) (L' : Link)
  (e : Fin L.numComponents ≃ Fin L'.numComponents)

/-- The crossings at which the upper strand of the drawing is the lower one in `L'`. -/
def reversedCrossings : Finset (Fin D.numCrossings) :=
  Finset.univ.filter fun c => L'.curve (e (V.strand (c, true)).1) (V.strand (c, true)).2 2 <
    L'.curve (e (V.strand (c, false)).1) (V.strand (c, false)).2 2

variable {L'} {e}

theorem mem_reversedCrossings {c : Fin D.numCrossings} :
    c ∈ V.reversedCrossings L' e ↔
      L'.curve (e (V.strand (c, true)).1) (V.strand (c, true)).2 2 <
        L'.curve (e (V.strand (c, false)).1) (V.strand (c, false)).2 2 := by
  simp [reversedCrossings]

/-- A link with the same shadow has different heights at the two strands of a crossing. -/
theorem height_ne_of_shadow_eq (he : ∀ i, L'.shadow (e i) = L.shadow i) (c : Fin D.numCrossings) :
    L'.curve (e (V.strand (c, true)).1) (V.strand (c, true)).2 2 ≠
      L'.curve (e (V.strand (c, false)).1) (V.strand (c, false)).2 2 := by
  refine L'.height_ne (p := (_, _)) (q := (_, _)) (by simpa only [he] using V.meets c) fun h => ?_
  exact (V.higher c).ne' (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
    (L.curve_eq_of_sameParam (p := V.strand (c, true)) (q := V.strand (c, false))
      ⟨e.injective h.1, h.2⟩)).symm

/-- A link with the same shadow, as the switching at the crossings that it reverses. -/
def reversedSwitching (he : ∀ i, L'.shadow (e i) = L.shadow i) {U : Finset (Fin D.numCrossings)}
    (hU : V.reversedCrossings L' e = U) : V.Switching U L' where
  component := e
  shadow_eq := he
  lt c := by
    subst hU
    by_cases hc : c ∈ V.reversedCrossings L' e
    · simpa [switchVisits, hc] using (V.mem_reversedCrossings).1 hc
    · simpa [switchVisits, hc] using ((not_lt.1 (mt (V.mem_reversedCrossings).2 hc)).lt_of_ne
        (V.height_ne_of_shadow_eq he c).symm)

/-- The switched crossings of a switching are those that it reverses. -/
theorem Switching.reversedCrossings_eq {V : D.Drawing L} {U : Finset (Fin D.numCrossings)}
    (S : V.Switching U L') : V.reversedCrossings L' S.component = U := by
  ext c
  have h := S.lt c
  rw [mem_reversedCrossings]
  by_cases hc : c ∈ U
  · simp only [switchVisits, hc, if_true, Bool.not_false, Bool.not_true] at h
    exact iff_of_true h hc
  · simp only [switchVisits, hc, if_false] at h
    exact iff_of_false h.not_gt hc

/-- Drawings with their crossings at the same points have corresponding reversed crossings. -/
theorem reversedCrossings_map {D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L}
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (h : ∀ c, V'.crossingPoint (σ c) = V.crossingPoint c) :
    V'.reversedCrossings L' e = (V.reversedCrossings L' e).map σ.toEmbedding := by
  have key : ∀ c b, V'.strand (σ c, b) = V.strand (c, b) := fun c => by
    obtain ⟨c', hc'⟩ := V.exists_sameStrand V' c
    obtain rfl : c' = σ c := V'.crossingPoint_injective ((h c).trans (by
      rw [crossingPoint, crossingPoint, hc'])).symm
    exact hc'
  ext c
  obtain ⟨c, rfl⟩ := σ.surjective c
  rw [mem_reversedCrossings, key, key, Finset.mem_map_equiv, σ.symm_apply_apply,
    mem_reversedCrossings]

/-- Drawings of one diagram with their crossings at the same points reverse the same crossings. -/
theorem reversedCrossings_congr {V V' : D.Drawing L}
    (h : ∀ c, V'.crossingPoint c = V.crossingPoint c) :
    V'.reversedCrossings L' e = V.reversedCrossings L' e :=
  (reversedCrossings_map (Equiv.refl _) h).trans Finset.map_refl

end LinkDiagram.Drawing

namespace CurveFamily

variable {F F' : CurveFamily} {e : Fin F.numComponents ≃ Fin F'.numComponents}

/-- Two moving links with the same shadow at all times. -/
def IsShadowTwin (F F' : CurveFamily) (e : Fin F.numComponents ≃ Fin F'.numComponents) : Prop :=
  ∀ i p, F'.plane (e i) p = F.plane i p

theorem IsShadowTwin.shadow_eq (h : F.IsShadowTwin F' e) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (i : Fin F.numComponents) : (F'.link hτ).shadow (e i) = (F.link hτ).shadow i :=
  funext fun t => by
    rw [link_shadow, link_shadow]
    exact h i (τ, t)

/-- **Crossings that move continuously stay reversed or stay not reversed.** -/
theorem IsShadowTwin.reversedCrossings_eq (h : F.IsShadowTwin F' e)
    (hgen : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric) {D : LinkDiagram}
    (W : ∀ τ : Icc (0 : ℝ) 1, D.Drawing (F.link τ.2))
    (hW : ∀ c, Continuous fun τ => (W τ).crossingPoint c) (τ : Icc (0 : ℝ) 1) :
    (W τ).reversedCrossings (F'.link τ.2) e =
      (W 0).reversedCrossings (F'.link (0 : Icc (0 : ℝ) 1).2) e := by
  ext c
  let p : ℝ → ℝ × ℝ := fun u => (W (projIcc 0 1 zero_le_one u)).crossingPoint c
  have hp : ∀ x : Icc (0 : ℝ) 1, p x = (W x).crossingPoint c := fun x =>
congrArg (fun y => (W y).crossingPoint c) (projIcc_val zero_le_one x)
  have hstr : ∀ (x : Icc (0 : ℝ) 1) b, F.plane ((W x).strand (c, b)).1
      (x.1, ((W x).strand (c, b)).2) = p x := fun x b => by
    refine ((congrFun (link_shadow x.2 _) _).symm.trans ?_).trans (hp x).symm
    cases b
    exacts [((W x).meets c).symm, rfl]
  have hlt : ∀ x : Icc (0 : ℝ) 1,
      F.height ((W x).strand (c, false)).1 (x.1, ((W x).strand (c, false)).2) <
        F.height ((W x).strand (c, true)).1 (x.1, ((W x).strand (c, true)).2) := fun x =>
    (link_height_lt_iff x.2 _ _).1 ((W x).higher c)
  obtain ⟨S, T, hS, hT, hS₀, hT₀, hST⟩ := exists_meetingPath hgen (p := p)
    ((hW c).comp continuous_projIcc).continuousOn
    (fun u hu => ⟨(W ⟨u, hu⟩).strand (c, true), (W ⟨u, hu⟩).strand (c, false),
      ⟨(hstr ⟨u, hu⟩ true).trans (hstr ⟨u, hu⟩ false).symm,
        fun hs => (hlt ⟨u, hu⟩).ne (height_eq_of_sameParam hs u)⟩, hstr ⟨u, hu⟩ true⟩)
    (hstr 0 true) (hstr 0 false) (hlt 0)
  set i := ((W 0).strand (c, true)).1
  set j := ((W 0).strand (c, false)).1
  -- the strands at any time are the followed parameters
  have hsame : ∀ x : Icc (0 : ℝ) 1, SameParam (i, S x) ((W x).strand (c, true)) ∧
      SameParam (j, T x) ((W x).strand (c, false)) := fun x => by
    obtain ⟨hi, hj, hij⟩ := hST x x.2
    have e₀ : ∀ {a b : Fin F.numComponents × ℝ}, F.plane a.1 (x.1, a.2) = p x →
        F.plane b.1 (x.1, b.2) = p x →
          (F.link x.2).shadow a.1 a.2 = (F.link x.2).shadow b.1 b.2 := fun ha hb =>
      (link_shadow_eq_iff x.2 _ _).2 (ha.trans hb.symm)
    have ne : ∀ {a b : Fin F.numComponents × ℝ},
        F.height b.1 (x.1, b.2) < F.height a.1 (x.1, a.2) → ¬ SameParam a b := fun hab hs =>
      hab.ne (height_eq_of_sameParam hs _)
    have cases₂ : ∀ a : Fin F.numComponents × ℝ, F.plane a.1 (x.1, a.2) = p x →
        SameParam (i, S x) a ∨ SameParam (j, T x) a := fun a ha => by
      rcases (hgen x x.2).sameParam_or (p := (i, S x)) (q := (j, T x)) (e₀ hi hj) (e₀ hi ha)
        with hs | hs | hs
      exacts [absurd hs (ne hij), .inl hs, .inr hs]
    rcases cases₂ _ (hstr x true) with h₁ | h₁ <;> rcases cases₂ _ (hstr x false) with h₂ | h₂
    · exact absurd (h₁.symm.trans h₂) (ne (hlt x))
    · exact ⟨h₁, h₂⟩
    · refine absurd hij (not_lt.2 ?_)
      rw [← height_eq_of_sameParam h₁ x.1, ← height_eq_of_sameParam h₂ x.1]
      exact (hlt x).le
    · exact absurd (h₁.symm.trans h₂) (ne (hlt x))
  let d : ℝ → ℝ := fun u => F'.height (e i) (u, S u) - F'.height (e j) (u, T u)
  have hd : Continuous d :=
    ((F'.contDiff_height _).continuous.comp (continuous_id.prodMk hS)).sub
      ((F'.contDiff_height _).continuous.comp (continuous_id.prodMk hT))
  have hd₀ : ∀ x : Icc (0 : ℝ) 1, d x ≠ 0 := fun x hx => by
    obtain ⟨hi, hj, hij⟩ := hST x x.2
    obtain ⟨he, k, hk⟩ := F'.injective x x.2 _ _ _ _
      ((h i _).trans (hi.trans (hj.symm.trans (h j _).symm))) (sub_eq_zero.1 hx)
    exact hij.ne (height_eq_of_sameParam (p := (i, S x.1)) (q := (j, T x.1))
      ⟨e.injective he, k, hk⟩ x.1)
  have hmem : ∀ x : Icc (0 : ℝ) 1, c ∈ (W x).reversedCrossings (F'.link x.2) e ↔ d x < 0 :=
    fun x => by
    obtain ⟨h₁, h₂⟩ := hsame x
    have e₁ := height_eq_of_sameParam (F := F') (p := (e i, S x.1))
      (q := (e ((W x).strand (c, true)).1, ((W x).strand (c, true)).2))
      ⟨congrArg e h₁.1, h₁.2⟩ x.1
    have e₂ := height_eq_of_sameParam (F := F') (p := (e j, T x.1))
      (q := (e ((W x).strand (c, false)).1, ((W x).strand (c, false)).2))
      ⟨congrArg e h₂.1, h₂.2⟩ x.1
    refine (LinkDiagram.Drawing.mem_reversedCrossings (W x)).trans
      ((link_height_lt_iff x.2 (_, _) (_, _)).trans (Iff.trans (Iff.of_eq ?_) sub_neg.symm))
    exact congrArg₂ (· < ·) e₁ e₂
  rw [hmem, hmem]
  have hsign : ∀ x y : Icc (0 : ℝ) 1, d x < 0 → d y < 0 := fun x y hx => by
    by_contra hy
    obtain ⟨z, hz⟩ := intermediate_value_univ x y (hd.comp continuous_subtype_val)
      ⟨hx.le, not_lt.1 hy⟩
    exact hd₀ z hz
  exact ⟨hsign τ 0, hsign 0 τ⟩

end CurveFamily

end Canon

end
