import Canon.CobordismLow.DimensionOne.Proofs.Open.Constancy
import Mathlib.SetTheory.Cardinal.Order

/-!
# Halving a framed open family by a mirror

A mirror of a framed family without compact pieces is a linear involution without fixed points,
keeping the times and reversing the framing.  No path of the framing leads from a point to its
mirror image, so over one parameter one arc of each mirror pair can be chosen.  The choice is
carried along the sections of crossings, and the chosen half is open.

## Main definitions

* `CobordismLow.DimensionOne.SameArc`: two points lie on one path of the framing.
* `CobordismLow.DimensionOne.IsMirror`: a mirror of a framed family.

## Main results

* `CobordismLow.DimensionOne.exists_isOpen_half`: an open half.
-/

open CategoryTheory Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}

/-- The points are equal or a path of the framing leads from one to the other. -/
def SameArc (φ : Framing σ.total) (s : Canon.TopologicalSimplex a.len)
    (e e' : Canon.Bordism.Ambient 1) : Prop :=
  e = e' ∨ Flows φ s e e' ∨ Flows φ s e' e

/-- A continuous linear map is a mirror of a framed family: an involution of it without fixed
points, keeping the times, which reverses the framing. -/
structure IsMirror (φ : Framing σ.total)
    (A : Canon.Bordism.Ambient 1 →L[ℝ] Canon.Bordism.Ambient 1) : Prop where
  mem : ∀ {p : Point 1 a.len}, p ∈ σ.total → (A p.1, p.2) ∈ σ.total
  invol : ∀ {p : Point 1 a.len}, p ∈ σ.total → A (A p.1) = p.1
  ne : ∀ {p : Point 1 a.len}, p ∈ σ.total → A p.1 ≠ p.1
  time : ∀ {p : Point 1 a.len}, p ∈ σ.total → (A p.1).2 = p.1.2
  vec : ∀ (p : σ.total) (h : (A p.1.1, p.1.2) ∈ σ.total), φ.vec ⟨_, h⟩ 0 = -A (φ.vec p 0)

variable {φ : Framing σ.total} {s : Canon.TopologicalSimplex a.len}
  {e e' e'' : Canon.Bordism.Ambient 1} {A : Canon.Bordism.Ambient 1 →L[ℝ] Canon.Bordism.Ambient 1}

/-- The relation is symmetric. -/
theorem SameArc.symm (h : SameArc φ s e e') : SameArc φ s e' e :=
  h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr h.symm

/-- Points of one curve lie on one path. -/
theorem IsMemberCurve.sameArc {C : ℝ → Canon.Bordism.Ambient 1}
    (hC : IsMemberCurve σ φ s C) (x y : ℝ) : SameArc φ s (C x) (C y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact Or.inr (Or.inl (hC.flows h))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (hC.flows h))

/-- What shares a path with a point of a curve lies on the curve. -/
theorem IsMemberCurve.exists_of_sameArc {C : ℝ → Canon.Bordism.Ambient 1}
    (hC : IsMemberCurve σ φ s C) {x : ℝ} (h : SameArc φ s (C x) e) : ∃ y, C y = e := by
  rcases h with h | h | h
  · exact ⟨x, h⟩
  · exact (hC.exists_of_flows_left h).imp fun _ hy ↦ hy.2
  · exact (hC.exists_of_flows_right h).imp fun _ hy ↦ hy.2

/-- Without compact pieces the relation is transitive. -/
theorem SameArc.trans (hσ : HasNoCompactPiece σ) (h : SameArc φ s e e')
    (h' : SameArc φ s e' e'') : SameArc φ s e e'' := by
  by_cases he : (e', s) ∈ σ.total
  · obtain ⟨C, x, hC, rfl⟩ := exists_isMemberCurve (φ := φ) hσ he
    obtain ⟨y, rfl⟩ := hC.exists_of_sameArc h.symm
    obtain ⟨z, rfl⟩ := hC.exists_of_sameArc h'
    exact hC.sameArc y z
  · rcases h with rfl | ⟨γ, c, d, hcd, hγ, -, rfl⟩ | ⟨γ, c, d, hcd, hγ, rfl, -⟩
    · exact h'
    · exact absurd (hγ.mem (right_mem_Icc.2 hcd.le)) he
    · exact absurd (hγ.mem (left_mem_Icc.2 hcd.le)) he

/-- The mirror image of a path, backwards, is a path. -/
theorem IsMirror.isFramingPath (hA : IsMirror φ A) {γ : ℝ → Canon.Bordism.Ambient 1} {c d : ℝ}
    (hγ : IsFramingPath φ s γ (Icc c d)) :
    IsFramingPath φ s (fun x ↦ A (γ (c + d - x))) (Icc c d) := by
  intro x hx
  have hx' : c + d - x ∈ Icc c d := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨hm, hd⟩ := hγ _ hx'
  refine ⟨hA.mem hm, fun L ↦ ?_⟩
  have h := (hd (L.comp A)).scomp x ((hasDerivWithinAt_id x (Icc c d)).const_sub (c + d))
    (fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  rw [framingVec_of_mem φ (hA.mem hm), hA.vec ⟨_, hm⟩, map_neg]
  simpa [Function.comp_def, framingVec_of_mem φ hm] using h

/-- The mirror image of a path joins the mirror images, backwards. -/
theorem IsMirror.flows (hA : IsMirror φ A) (h : Flows φ s e e') : Flows φ s (A e') (A e) := by
  obtain ⟨γ, c, d, hcd, hγ, rfl, rfl⟩ := h
  exact ⟨_, c, d, hcd, hA.isFramingPath hγ, by simp, by simp⟩

/-- The mirror keeps the relation. -/
theorem IsMirror.sameArc (hA : IsMirror φ A) (h : SameArc φ s e e') :
    SameArc φ s (A e) (A e') := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (hA.flows h))
  · exact Or.inr (Or.inl (hA.flows h))

/-- No path leads from a point to its mirror image: its middle would be fixed. -/
theorem IsMirror.not_sameArc (hA : IsMirror φ A) (he : (e, s) ∈ σ.total) :
    ¬ SameArc φ s e (A e) := by
  have key : ∀ {e : Canon.Bordism.Ambient 1}, (e, s) ∈ σ.total → ¬ Flows φ s e (A e) := by
    rintro e he ⟨γ, c, d, hcd, hγ, hc, hd⟩
    have hmid : (c + d) / 2 ∈ Icc c d := ⟨by linarith, by linarith⟩
    have h : γ ((c + d) / 2) = A (γ (c + d - (c + d) / 2)) :=
      hγ.eqOn (hA.isFramingPath hγ) isPreconnected_Icc (left_mem_Icc.2 hcd.le)
      (by
        rw [show c + d - c = d by ring, hd, hc]
        exact (hA.invol he).symm) hmid
    rw [show c + d - (c + d) / 2 = (c + d) / 2 by ring] at h
    exact hA.ne (hγ.mem hmid) h.symm
  rintro (h | h | h)
  · exact hA.ne he h.symm
  · exact key he h
  · exact key (hA.mem he) ((hA.invol he).symm ▸ h)

/-- The relation holds at all nearby pairs of points over one parameter. -/
theorem SameArc.exists_nhds (hσ : HasNoCompactPiece σ) (he : (e, s) ∈ σ.total)
    (he' : (e', s) ∈ σ.total) (h : SameArc φ s e e') :
    ∃ U ∈ 𝓝 ((e, s) : Point 1 a.len), ∃ U' ∈ 𝓝 ((e', s) : Point 1 a.len),
      ∀ p ∈ U, p ∈ σ.total → ∀ q ∈ U', q ∈ σ.total → q.2 = p.2 → SameArc φ p.2 p.1 q.1 := by
  have hshort : ∀ {e : Canon.Bordism.Ambient 1}, (e, s) ∈ σ.total →
      ∃ W ∈ 𝓝 ((e, s) : Point 1 a.len), ∀ p ∈ W, p ∈ σ.total → ∀ q ∈ W, q ∈ σ.total →
        q.2 = p.2 → SameArc φ p.2 p.1 q.1 := fun {e} he ↦ by
    obtain ⟨W, hW, h⟩ := exists_shortPath (φ := φ) he (univ_mem (f := 𝓝 ((e, s) : Point 1 a.len)))
    refine ⟨W, hW, fun p hp hpT q hq hqT hpq ↦ ?_⟩
    by_cases heq : p.1 = q.1
    · exact Or.inl heq
    obtain ⟨γ, c, d, hcd, hγ, hends, -⟩ := h p hp hpT q hq hqT hpq heq
    rcases hends with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact Or.inr (Or.inl ⟨γ, c, d, hcd, hγ, hc, hd⟩)
    · exact Or.inr (Or.inr ⟨γ, c, d, hcd, hγ, hc, hd⟩)
  have hfollow : ∀ {e e' : Canon.Bordism.Ambient 1}, (e, s) ∈ σ.total → (e', s) ∈ σ.total →
      Flows φ s e e' → ∃ U ∈ 𝓝 ((e, s) : Point 1 a.len), ∃ U' ∈ 𝓝 ((e', s) : Point 1 a.len),
        ∀ p ∈ U, p ∈ σ.total → ∀ q ∈ U', q ∈ σ.total → q.2 = p.2 → SameArc φ p.2 p.1 q.1 := by
    rintro _ _ he he' ⟨γ, c, d, hcd, hγ, rfl, rfl⟩
    obtain ⟨V, Γ, hV, hcV, hΓ, hpath, hend⟩ := exists_followPath hcd.le hγ
    obtain ⟨W, hW, hWrel⟩ := hshort he'
    have hc : ContinuousWithinAt (fun p : Point 1 a.len ↦ ((Γ (d, p), p.2) : Point 1 a.len))
        (V ∩ σ.total) (γ c, s) :=
      ((hΓ (d, (γ c, s)) ⟨right_mem_Icc.2 hcd.le, hcV, he⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
        fun p hp ↦ ⟨right_mem_Icc.2 hcd.le, hp⟩).prodMk continuousWithinAt_snd
    have hW' : W ∈ 𝓝 ((Γ (d, (γ c, s)), s) : Point 1 a.len) := by
      rw [hend d (right_mem_Icc.2 hcd.le)]
      exact hW
    obtain ⟨U, hU, hUW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hc.preimage_mem_nhdsWithin hW')
    refine ⟨U ∩ V, inter_mem hU (hV.mem_nhds hcV), W, hW, fun p hp hpT q hq hqT hpq ↦ ?_⟩
    obtain ⟨h₀, hγ'⟩ := hpath p ⟨hp.2, hpT⟩
    exact SameArc.trans hσ (Or.inr (Or.inl ⟨_, c, d, hcd, hγ', h₀, rfl⟩))
      (hWrel (Γ (d, p), p.2) (hUW ⟨hp.1, hp.2, hpT⟩) (hγ'.mem (right_mem_Icc.2 hcd.le)) q hq hqT
        hpq)
  rcases h with rfl | h | h
  · obtain ⟨W, hW, hW'⟩ := hshort he
    exact ⟨W, hW, W, hW, hW'⟩
  · exact hfollow he he' h
  · obtain ⟨U, hU, U', hU', h'⟩ := hfollow he' he h
    exact ⟨U', hU', U, hU, fun p hp hpT q hq hqT hpq ↦
      hpq ▸ (h' q hq hqT p hp hpT hpq.symm).symm⟩

/-- In a family without compact pieces every point shares a path with a crossing. -/
theorem exists_crossing_sameArc (hσ : HasNoCompactPiece σ) (he : (e, s) ∈ σ.total) :
    ∃ (j : Fin (k 0 + 1)) (r : crossings σ j), r.1.2 = s ∧ SameArc φ s e r.1.1 := by
  obtain ⟨I, γ, hI, hI', h0, hγ0, hγ, -, -, -, hprop⟩ :=
    exists_arc φ hσ (show e ∈ memberAt σ s from he)
  set J := σ.intervals 0
  have hlo := fun j ↦ (J.midTime_mem_Ioo j s).1
  have hhi := fun j ↦ (J.midTime_mem_Ioo j s).2
  obtain ⟨x, hx, hxI⟩ := exists_time_mem_Icc φ hI hI' ⟨0, h0⟩ hγ hprop (α := J.midTime 0 s)
    (β := J.midTime (Fin.last _) s) (hlo 0) (hhi 0).le (J.monotone_midTime s (Fin.zero_le _))
    (hlo _).le (hhi _)
  have hee : SameArc φ s e (γ x) := by
    rcases lt_trichotomy 0 x with h | rfl | h
    · exact Or.inr (Or.inl ⟨γ, 0, x, h, hγ.mono (hI'.ordConnected.out h0 hx), hγ0, rfl⟩)
    · exact Or.inl hγ0.symm
    · exact Or.inr (Or.inr ⟨γ, x, 0, h, hγ.mono (hI'.ordConnected.out hx h0), rfl, hγ0⟩)
  obtain ⟨C, y, hC, hCy⟩ := exists_isMemberCurve (φ := φ) hσ (hγ.mem hx)
  obtain ⟨z, hyz, hz⟩ := hC.isTimeCurve.exists_gt_notMem (hlo 0) (hhi _) y
  have hcont := hC.isTimeCurve.continuous.continuousOn (s := Icc y z)
  have hy : (C y).2 0 ∈ Icc (J.midTime 0 s) (J.midTime (Fin.last _) s) := hCy.symm ▸ hxI
  obtain ⟨w, j, hw⟩ : ∃ w j, (C w).2 0 = J.midTime j s := by
    rcases hz with h | h
    · obtain ⟨w, -, hw⟩ := intermediate_value_Icc' hyz.le hcont ⟨h.le, hy.1⟩
      exact ⟨w, 0, hw⟩
    · obtain ⟨w, -, hw⟩ := intermediate_value_Icc hyz.le hcont ⟨hy.2, h.le⟩
      exact ⟨w, Fin.last _, hw⟩
  exact ⟨j, ⟨(C w, s), hC.mem w, hw⟩, rfl, hee.trans hσ (hCy ▸ hC.sameArc y w)⟩

/-- Named crossings on one path stay so along their sections. -/
theorem sameArc_crossingSection (hσ : HasNoCompactPiece σ) {i j : Fin (k 0 + 1)}
    {F : C(Canon.TopologicalSimplex a.len, crossings σ i)}
    {G : C(Canon.TopologicalSimplex a.len, crossings σ j)} (hF : ∀ t, (F t).1.2 = t)
    (hG : ∀ t, (G t).1.2 = t) {s t : Canon.TopologicalSimplex a.len}
    (h : SameArc φ s (F s).1.1 (G s).1.1) : SameArc φ t (F t).1.1 (G t).1.1 := by
  have key : ∀ {i : Fin (k 0 + 1)} (F : C(Canon.TopologicalSimplex a.len, crossings σ i)),
      (∀ t, (F t).1.2 = t) → ∃ p, IsCrossing σ φ s p ∧ p.1.1 = i ∧
        crossingPos σ s p = (F s).1 ∧ crossingPos σ t (transportPt σ φ s t p) = (F t).1 := by
    intro i F hF
    have hp : IsCrossing σ φ s (crossingPt σ φ (F s)) := by
      have := isCrossing_crossingPt (φ := φ) (F s)
      rwa [hF s] at this
    have he : crossingPos σ s (crossingPt σ φ (F s)) = (F s).1 := by
      have := crossingPos_crossingPt σ φ (F s)
      rwa [hF s] at this
    refine ⟨_, hp, rfl, he, ?_⟩
    rw [crossingPos_transportPt hp]
    refine congrArg Subtype.val ((congrArg (fun x : crossings σ i ↦ crossingSection σ i x t)
      (Subtype.ext he)).trans ?_)
    rw [crossingSection_eq σ i F hF]
  obtain ⟨p, hp, rfl, hps, hpt⟩ := key F hF
  obtain ⟨q, hq, rfl, hqs, hqt⟩ := key G hG
  have hrel : p = q ∨ Before σ φ s p q ∨ Before σ φ s q p := by
    rcases h with h | h | h
    · by_cases hpq : p = q
      · exact Or.inl hpq
      have he : crossingPos σ s p = crossingPos σ s q := by
        rw [hps, hqs]
        exact Prod.ext h ((hF s).trans (hG s).symm)
      have hne : p.1.1 ≠ q.1.1 := fun hj ↦ hpq (hp.eq_of_site hq (by
        have hpos : p.2 = q.2 := congrArg (fun x : Point 1 a.len ↦ x.1.1) he
        exact Prod.ext hj hpos))
      have hb : q.1.2 = p.1.2 := by
        obtain ⟨h₁, h₂⟩ := hp
        obtain ⟨h₃, h₄⟩ := hq
        rw [h₂, h₄]
        exact congrArg (isPositive φ) (Subtype.ext he.symm)
      cases hs : p.1.2 <;> rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inr (Or.inr ⟨hq, hp, Or.inr ⟨he.symm, by simp [TieLess, hb, hs, hlt]⟩⟩)
      · exact Or.inr (Or.inl ⟨hp, hq, Or.inr ⟨he, by simp [TieLess, hs, hlt]⟩⟩)
      · exact Or.inr (Or.inl ⟨hp, hq, Or.inr ⟨he, by simp [TieLess, hs, hlt]⟩⟩)
      · exact Or.inr (Or.inr ⟨hq, hp, Or.inr ⟨he.symm, by simp [TieLess, hb, hs, hlt]⟩⟩)
    · exact Or.inr (Or.inl ⟨hp, hq, Or.inl (by rw [hps, hqs]; exact h)⟩)
    · exact Or.inr (Or.inr ⟨hq, hp, Or.inl (by rw [hps, hqs]; exact h)⟩)
  have hback : ∀ {p q : Lists.Pt (k 0)}, IsCrossing σ φ s p → IsCrossing σ φ s q →
      Before σ φ s p q → SameArc φ t (crossingPos σ t (transportPt σ φ s t p)).1
        (crossingPos σ t (transportPt σ φ s t q)).1 := fun hp hq h ↦ by
    obtain ⟨-, -, h | ⟨h, -⟩⟩ := (before_transportPt_iff hσ t hp hq).2 h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (congrArg Prod.fst h)
  rcases hrel with rfl | h | h
  · exact Or.inl (congrArg Prod.fst (hpt.symm.trans hqt))
  · rw [← hpt, ← hqt]
    exact hback hp hq h
  · rw [← hpt, ← hqt]
    exact (hback hq hp h).symm

/-- A framed family without compact pieces with a mirror has an open half: of each point and its
mirror image exactly one belongs to it. -/
theorem exists_isOpen_half (hσ : HasNoCompactPiece σ) (hA : IsMirror φ A) :
    ∃ G : Set (Point 1 a.len), IsOpen {p : σ.total | (p : Point 1 a.len) ∈ G} ∧
      ∀ p ∈ σ.total, ((A p.1, p.2) ∈ G ↔ p ∉ G) := by
  rcases isEmpty_or_nonempty (Canon.TopologicalSimplex a.len) with h | ⟨⟨s₀⟩⟩
  · exact ⟨∅, by simp, fun p _ ↦ (h.false p.2).elim⟩
  let cls : Canon.Bordism.Ambient 1 → Set (Canon.Bordism.Ambient 1) := fun e ↦
    {e' | SameArc φ s₀ e e'}
  have hcls : ∀ {e e'}, SameArc φ s₀ e e' → cls e = cls e' := fun h ↦
    Set.ext fun _ ↦ ⟨fun h' ↦ h.symm.trans hσ h', fun h' ↦ h.trans hσ h'⟩
  let G : Set (Point 1 a.len) := {p | ∃ (j : Fin (k 0 + 1)) (r : crossings σ j), r.1.2 = s₀ ∧
    WellOrderingRel (cls r.1.1) (cls (A r.1.1)) ∧
      SameArc φ p.2 p.1 (crossingSection σ j r p.2).1.1}
  have hmem : ∀ {j} (r : crossings σ j) (t : Canon.TopologicalSimplex a.len),
      ((crossingSection σ j r t).1.1, t) ∈ σ.total := fun r t ↦ by
    have := (crossingSection σ _ r t).2.1
    rwa [show (crossingSection σ _ r t).1 = ((crossingSection σ _ r t).1.1, t) from
      Prod.ext rfl (crossingSection_param σ _ r t)] at this
  -- the mirror image of a section is the section of the mirror image
  have hmir : ∀ {j} (r : crossings σ j),
      ∃ r' : crossings σ j, r'.1 = (A r.1.1, r.1.2) ∧
        ∀ t, (crossingSection σ j r' t).1.1 = A (crossingSection σ j r t).1.1 := by
    intro j r
    let F : C(Canon.TopologicalSimplex a.len, crossings σ j) :=
      ⟨fun t ↦ ⟨(A (crossingSection σ j r t).1.1, t), hA.mem (hmem r t), by
        have h := (crossingSection σ j r t).2.2
        rw [mem_ofPred_eq] at h ⊢
        rw [hA.time (hmem r t), h, crossingSection_param]⟩,
        ((A.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp
          (crossingSection σ j r).continuous))).prodMk continuous_id).subtype_mk _⟩
    refine ⟨F r.1.2, Prod.ext ?_ rfl, fun t ↦ ?_⟩
    · change A (crossingSection σ j r r.1.2).1.1 = A r.1.1
      rw [crossingSection_self]
    · rw [crossingSection_eq σ j F (fun _ ↦ rfl)]
      rfl
  refine ⟨G, isOpen_iff_mem_nhds.2 ?_, fun p hp ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp⟩ ⟨j, r, hr, hlt, hsame⟩
    obtain ⟨U, hU, U', hU', hUU⟩ := hsame.exists_nhds hσ hp (hmem r p.2)
    have hsec : Continuous fun q : Point 1 a.len ↦
        (((crossingSection σ j r q.2).1.1, q.2) : Point 1 a.len) :=
      ((continuous_fst.comp (continuous_subtype_val.comp (crossingSection σ j r).continuous)).comp
        continuous_snd).prodMk continuous_snd
    have h₁ : ∀ᶠ q : σ.total in 𝓝 ⟨p, hp⟩, q.1 ∈ U :=
      (continuous_subtype_val.continuousAt (x := (⟨p, hp⟩ : σ.total))).eventually
        (show U ∈ 𝓝 p from hU)
    have h₂ : ∀ᶠ q : σ.total in 𝓝 ⟨p, hp⟩,
        ((crossingSection σ j r q.1.2).1.1, q.1.2) ∈ U' :=
      ((hsec.comp continuous_subtype_val).continuousAt (x := (⟨p, hp⟩ : σ.total))).eventually
        (show U' ∈ 𝓝 ((crossingSection σ j r p.2).1.1, p.2) from hU')
    filter_upwards [h₁, h₂] with q hq hq'
    exact ⟨j, r, hr, hlt, hUU q.1 hq q.2 ((crossingSection σ j r q.1.2).1.1, q.1.2) hq'
      (hmem r q.1.2) rfl⟩
  · rintro ⟨j, r, hr, hlt, hsame⟩ ⟨j', r', hr', hlt', hsame'⟩
    obtain ⟨r₁, hr₁, hr₁A⟩ := hmir r'
    have h : SameArc φ p.2 (crossingSection σ j r p.2).1.1 (crossingSection σ j' r₁ p.2).1.1 := by
      rw [hr₁A]
      exact hsame.symm.trans hσ (hA.sameArc hsame')
    have h₀ := sameArc_crossingSection hσ (crossingSection_param σ j r)
      (crossingSection_param σ j' r₁) (t := s₀) h
    have e₁ : (crossingSection σ j r s₀).1.1 = r.1.1 := by
      rw [← hr, crossingSection_self]
    have e₂ : (crossingSection σ j' r₁ s₀).1.1 = A r'.1.1 := by
      rw [hr₁A, ← hr', crossingSection_self]
    rw [e₁, e₂] at h₀
    have hr'T : (r'.1.1, s₀) ∈ σ.total := hr' ▸ r'.2.1
    have h₂ : cls (A r.1.1) = cls r'.1.1 := by
      rw [hcls (hA.sameArc h₀), hA.invol hr'T]
    rw [hcls h₀, h₂] at hlt
    exact asymm (r := WellOrderingRel) hlt hlt'
  · intro hnot
    obtain ⟨j, r₀, hr₀, hsame⟩ := exists_crossing_sameArc (φ := φ) hσ (e := p.1) (s := p.2) hp
    set r := crossingSection σ j r₀ s₀
    have hrs : crossingSection σ j r = crossingSection σ j r₀ :=
      crossingSection_eq σ j _ (crossingSection_param σ j r₀) s₀
    have hr : r.1.2 = s₀ := crossingSection_param σ j r₀ s₀
    have hsame' : SameArc φ p.2 p.1 (crossingSection σ j r p.2).1.1 := by
      rw [hrs, ← hr₀, crossingSection_self]
      exact hr₀.symm ▸ hsame
    obtain ⟨r₁, hr₁, hr₁A⟩ := hmir r
    refine ⟨j, r₁, (congrArg Prod.snd hr₁).trans hr, ?_, ?_⟩
    · have hrT : (r.1.1, s₀) ∈ σ.total := hr ▸ r.2.1
      have hne : cls r.1.1 ≠ cls (A r.1.1) := fun h ↦ hA.not_sameArc hrT
        (h.symm.subset (show A r.1.1 ∈ cls (A r.1.1) from Or.inl rfl))
      rw [show r₁.1.1 = A r.1.1 from congrArg Prod.fst hr₁, hA.invol hrT]
      exact ((trichotomous_of WellOrderingRel (cls r.1.1) (cls (A r.1.1))).resolve_left
        fun h ↦ hnot ⟨j, r, hr, h, hsame'⟩).resolve_left hne
    · rw [hr₁A]
      exact hA.sameArc hsame'

end CobordismLow.DimensionOne
