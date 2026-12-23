/-
Colours of the components at a birth, a death or a saddle.
-/
import Canon.Bridge.Proofs.Knot.Movie.IsotopyPlane
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepShape
import Canon.Bridge.Proofs.Knot.Movie.StillDirection
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.Cobordism.SurfaceColour
import Canon.Lemmas.Diagram.OfLink

/-!
# Colours at births, deaths and saddles

A second cobordism with the points of the cobordism of a birth, a death or a saddle runs some
components of the two links backwards.  Outside the region of the change the surface is vertical,
so it reverses alike the components that the step relates.  Over the square of a saddle every
point of either end joins one of the four ports along its level, and the ports stand still, so
all components through the square are reversed alike.

## Main results

* `Knot.IsBirthStep.colours_eq`, `Knot.IsDeathStep.colours_eq`, `Knot.IsSaddleStep.colours_eq`:
  related darts and closed curves are reversed alike;
* `Knot.IsSaddleStep.exists_colour`: the closed curves that a saddle relates to nothing are
  reversed alike.
-/

open scoped Manifold ContDiff Topology
open Set Filter Diagram

noncomputable section

namespace Canon.LinkCobordism.IsSaddleShape

variable {L₀ L₁ : Canon.Link} {S : Canon.LinkCobordism L₀ L₁} {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ}
  {h τ σ : ℝ} {γ : ℝ → ℝ → ℝ}

/-- A locally constant colour of the surface of a saddle is one colour at the points of both ends
over the square. -/
theorem exists_colour (hS : S.IsSaddleShape e h τ σ γ) (χ : SpaceTime → Bool)
    (hχ : ContinuousOn χ S.carrier) :
    ∃ k, ∀ p ∈ S.carrier, squareCoords e p ∈ profileSquare → (p.2 = 0 ∨ p.2 = 1) → χ p = k := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let P : ℝ → ℝ → Bool := fun ε δ => χ (squarePoint e h (ε * Real.sqrt (γ δ 0), δ) 0)
  have hsq : ∀ {ε q t : ℝ}, ε = 1 ∨ ε = -1 → q ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      0 ≤ γ q t → squarePoint e h (ε * Real.sqrt (γ q t), q) t ∈ S.carrier := by
    intro ε q t hε hq ht hg
    have h2 : Real.sqrt (γ q t) ≤ 1 := Real.sqrt_le_one.2 (hS.lt_one t ht q hq).le
    have h3 := Real.sqrt_nonneg (γ q t)
    refine (hS.squarePoint_mem_iff ⟨?_, hq⟩ ht).2 ?_
    · rcases hε with rfl | rfl <;> constructor <;> nlinarith [h2, h3]
    · rcases hε with rfl | rfl <;> simp [Real.sq_sqrt hg]
  have hport : ∀ {ε δ t : ℝ}, ε = 1 ∨ ε = -1 → δ = 1 ∨ δ = -1 → t ∈ Icc (0 : ℝ) 1 →
      χ (squarePoint e h (ε * Real.sqrt (γ δ t), δ) t) = P ε δ := by
    intro ε δ t hε hδ ht
    have hq : δ ∈ Icc (-1 : ℝ) 1 := by rcases hδ with rfl | rfl <;> norm_num
    rw [hS.profile_edge hδ ht]
    refine (isPreconnected_Icc.image _ ((continuous_squarePoint e h).comp
      (continuous_const.prodMk continuous_id)).continuousOn).constant (hχ.mono ?_)
      ⟨t, ht, rfl⟩ ⟨0, h0, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    have he := hS.profile_edge hδ hu
    change squarePoint e h (ε * Real.sqrt (γ δ 0), δ) u ∈ S.carrier
    rw [← he]
    exact hsq hε hq hu (he ▸ (hS.profile_edge_zero_pos hδ).le)
  have harc : ∀ {ε t l r q q' : ℝ}, ε = 1 ∨ ε = -1 → t ∈ Icc (0 : ℝ) 1 → -1 ≤ l → r ≤ 1 →
      (∀ u ∈ Icc l r, 0 ≤ γ u t) → q ∈ Icc l r → q' ∈ Icc l r →
      χ (squarePoint e h (ε * Real.sqrt (γ q t), q) t) =
        χ (squarePoint e h (ε * Real.sqrt (γ q' t), q') t) := by
    intro ε t l r q q' hε ht hl hr hg hq hq'
    have hI : ∀ u ∈ Icc l r, u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
      ⟨hl.trans hu.1, hu.2.trans hr⟩
    have hc : ContinuousOn (fun u => γ u t) (Icc l r) :=
      hS.continuousOn_profile.2.comp (f := fun u => (u, t))
        (continuous_id.prodMk continuous_const).continuousOn
        fun u hu => ⟨hI u hu, ht, hg u hu⟩
    have hf : ContinuousOn (fun u => squarePoint e h (ε * Real.sqrt (γ u t), u) t) (Icc l r) :=
      (continuous_squarePoint e h).comp_continuousOn
        (((continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hc)).prodMk
          continuousOn_id).prodMk continuousOn_const)
    refine (isPreconnected_Icc.image _ hf).constant (hχ.mono ?_) ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hsq hε (hI u hu) ht (hg u hu)
  -- a point at an end, written with a sign
  have hsign : ∀ p ∈ S.carrier, squareCoords e p ∈ profileSquare → ∃ ε : ℝ,
      (ε = 1 ∨ ε = -1) ∧ 0 ≤ γ (squareCoords e p).2 p.2 ∧ p = squarePoint e h
        (ε * Real.sqrt (γ (squareCoords e p).2 p.2), (squareCoords e p).2) p.2 := by
    intro p hp hc
    obtain ⟨hh, hq⟩ := hS.height_and_sq hp hc
    have hnn : 0 ≤ γ (squareCoords e p).2 p.2 := hq ▸ sq_nonneg _
    have e0 := eq_squarePoint (e := e) hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hq.trans (Real.sq_sqrt hnn).symm) with hp' | hp'
    · exact ⟨1, .inl rfl, hnn, e0.trans (congrArg (fun z => squarePoint e h z p.2)
        (Prod.ext (by rw [hp', one_mul]) rfl))⟩
    · exact ⟨-1, .inr rfl, hnn, e0.trans (congrArg (fun z => squarePoint e h z p.2)
        (Prod.ext (by rw [hp', neg_one_mul]) rfl))⟩
  have hcut : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ * (t - τ) →
      P 1 1 = P (-1) 1 ∧ P 1 (-1) = P (-1) (-1) ∧
        ∀ p ∈ S.carrier, squareCoords e p ∈ profileSquare → p.2 = t →
          ∃ ε δ : ℝ, (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧ χ p = P ε δ := by
    intro t ht hs
    obtain ⟨q₁, q₂, hq₁, h12, hq₂, hiff⟩ := hS.cut t ht hs
    have hU : ∀ u ∈ Icc q₂ 1, 0 ≤ γ u t := fun u hu => le_of_not_gt fun hneg => by
      linarith [((hiff u ⟨by linarith [hu.1], hu.2⟩).1.1 hneg).2, hu.1]
    have hD : ∀ u ∈ Icc (-1) q₁, 0 ≤ γ u t := fun u hu => le_of_not_gt fun hneg => by
      linarith [((hiff u ⟨hu.1, by linarith [hu.2]⟩).1.1 hneg).1, hu.2]
    have hup : ∀ {ε u : ℝ}, ε = 1 ∨ ε = -1 → u ∈ Icc q₂ 1 →
        χ (squarePoint e h (ε * Real.sqrt (γ u t), u) t) = P ε 1 := fun hε hu =>
      (harc hε ht (by linarith) le_rfl hU hu ⟨hq₂.le, le_rfl⟩).trans (hport hε (.inl rfl) ht)
    have hdown : ∀ {ε u : ℝ}, ε = 1 ∨ ε = -1 → u ∈ Icc (-1) q₁ →
        χ (squarePoint e h (ε * Real.sqrt (γ u t), u) t) = P ε (-1) := fun hε hu =>
      (harc hε ht le_rfl (by linarith) hD hu ⟨le_rfl, hq₁.le⟩).trans (hport hε (.inr rfl) ht)
    refine ⟨?_, ?_, fun p hp hc hpt => ?_⟩
    · rw [← hup (.inl rfl) ⟨le_rfl, hq₂.le⟩, ← hup (.inr rfl) ⟨le_rfl, hq₂.le⟩,
        (hiff q₂ ⟨by linarith, hq₂.le⟩).2.2 (.inr rfl)]
      simp
    · rw [← hdown (.inl rfl) ⟨hq₁.le, le_rfl⟩, ← hdown (.inr rfl) ⟨hq₁.le, le_rfl⟩,
        (hiff q₁ ⟨hq₁.le, by linarith⟩).2.2 (.inl rfl)]
      simp
    · obtain ⟨ε, hε, hnn, heq⟩ := hsign p hp hc
      subst hpt
      rw [heq]
      by_cases hu : q₂ ≤ (squareCoords e p).2
      · exact ⟨ε, 1, hε, .inl rfl, hup hε ⟨hu, hc.2.2⟩⟩
      · refine ⟨ε, -1, hε, .inr rfl, hdown hε ⟨hc.2.1, le_of_not_gt fun hl => ?_⟩⟩
        exact absurd ((hiff _ hc.2).1.2 ⟨hl, not_le.1 hu⟩) (not_lt.2 hnn)
  have hthr : ∀ t ∈ Icc (0 : ℝ) 1, σ * (t - τ) < 0 →
      (∀ ε : ℝ, ε = 1 ∨ ε = -1 → P ε 1 = P ε (-1)) ∧
        ∀ p ∈ S.carrier, squareCoords e p ∈ profileSquare → p.2 = t →
          ∃ ε δ : ℝ, (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧ χ p = P ε δ := by
    intro t ht hs
    have hA : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ γ u t := fun u hu => (hS.through t ht hs u hu).le
    refine ⟨fun ε hε => ?_, fun p hp hc hpt => ?_⟩
    · rw [← hport hε (.inl rfl) ht, ← hport hε (.inr rfl) ht]
      exact harc hε ht le_rfl le_rfl hA ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
    · obtain ⟨ε, hε, -, heq⟩ := hsign p hp hc
      subst hpt
      rw [heq]
      exact ⟨ε, 1, hε, .inl rfl, (harc hε ht le_rfl le_rfl hA hc.2 ⟨by norm_num, le_rfl⟩).trans
        (hport hε (.inl rfl) ht)⟩
  have finish : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, σ * (t - τ) < 0 →
      0 < σ * (t' - τ) → ∀ p ∈ S.carrier, squareCoords e p ∈ profileSquare →
        (p.2 = t ∨ p.2 = t') → χ p = P 1 1 := by
    intro t ht t' ht' hs hs' p hp hc hpt
    obtain ⟨hA, hB⟩ := hthr t ht hs
    obtain ⟨c₁, c₂, hC⟩ := hcut t' ht' hs'
    obtain ⟨ε, δ, hε, hδ, hv⟩ := hpt.elim (hB p hp hc) (hC p hp hc)
    rw [hv]
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
    · rfl
    · exact (hA 1 (.inl rfl)).symm
    · exact c₁.symm
    · exact (hA (-1) (.inr rfl)).symm.trans c₁.symm
  obtain ⟨hτ0, hτ1⟩ := hS.time_mem
  refine ⟨P 1 1, fun p hp hc hpt => ?_⟩
  rcases hS.sign with hσ | hσ
  · exact finish 0 h0 1 h1 (by rw [hσ]; linarith) (by rw [hσ]; linarith) p hp hc hpt
  · exact finish 1 h1 0 h0 (by rw [hσ]; linarith) (by rw [hσ]; linarith) p hp hc hpt.symm

end Canon.LinkCobordism.IsSaddleShape

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y} {a : Fin F.n → Bool} {b : Fin G.n → Bool}
  {K : Set (EuclideanSpace ℝ (Fin 2))} {k : Bool}

/-- Two frames that agree off a set of the plane and are flat over it, with colours of their
components that agree off it and are `k` over it. -/
structure IsStillColouring (F : Frame X) (G : Frame Y) (a : Fin F.n → Bool) (b : Fin G.n → Bool)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (k : Bool) : Prop where
  /-- Off the set the links have the same points. -/
  same : ∀ x, vertProj x ∉ K → (x ∈ F.link.carrier ↔ x ∈ G.link.carrier)
  /-- Off the set the colours agree. -/
  agree : ∀ i t j u, F.link i t = G.link j u → vertProj (F.link i t) ∉ K → a i = b j
  /-- The first frame has no crossing over the set. -/
  flat_left : ∀ i j t u, F.diagram i t = F.diagram j u → F.diagram i t ∈ K → SameParam i j t u
  /-- The last frame has no crossing over the set. -/
  flat_right : ∀ i j t u, G.diagram i t = G.diagram j u → G.diagram i t ∈ K → SameParam i j t u
  /-- Over the set the first colour is `k`. -/
  over_left : ∀ i t, F.diagram i t ∈ K → a i = k
  /-- Over the set the last colour is `k`. -/
  over_right : ∀ j u, G.diagram j u ∈ K → b j = k

/-- Two parameters over a point that is no crossing are the same. -/
theorem Frame.sameParam_of_notMem_crossings (F : Frame X) {i j : Fin F.n} {t u : ℝ}
    (h : F.diagram i t = F.diagram j u) (hc : F.diagram i t ∉ F.diagram.crossings) :
    SameParam i j t u :=
  by_contra fun hne => hc ⟨i, j, t, u, rfl, h.symm, hne⟩

/-- A connected set of points of a link that meets a component lies on it. -/
theorem Frame.subset_range_of_isPreconnected (F : Frame X)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsPreconnected C) (hs : C ⊆ F.link.carrier)
    {i : Fin F.n} {t : ℝ} (ht : F.link i t ∈ C) : C ⊆ range (F.link i) := by
  intro x hx
  by_contra hx'
  have hcl : IsClosed (⋃ j ∈ {j : Fin F.n | j ≠ i}, range (F.link j)) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => (F.link.isCompact_range j).isClosed
  obtain ⟨y, -, ⟨v, hv⟩, hy⟩ := isPreconnected_closed_iff.1 hC _ _
    (F.link.isCompact_range i).isClosed hcl (fun y hy => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hs hy)
      by_cases hji : j = i
      · exact .inl (hji ▸ hj)
      · exact .inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
    ⟨_, ht, t, rfl⟩
    ⟨x, hx, by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hs hx)
      exact mem_iUnion₂.2 ⟨j, fun e => hx' (e ▸ hj), hj⟩⟩
  obtain ⟨j, hji, w, hw⟩ := mem_iUnion₂.1 hy
  exact hji (F.link.injective (hw.trans hv.symm)).1

namespace IsStillColouring

variable (h : IsStillColouring F G a b K k)
include h

/-- The same with the two frames exchanged. -/
theorem symm : IsStillColouring G F b a K k :=
  ⟨fun x hx => (h.same x hx).symm, fun i t j u e hK => (h.agree j u i t e.symm (e ▸ hK)).symm,
    h.flat_right, h.flat_left, h.over_right, h.over_left⟩

/-- Components that meet at a point which is no crossing of the first have one colour. -/
theorem eq_of_meet {i : Fin F.n} {t : ℝ} {j : Fin G.n} {u : ℝ}
    (hx : F.diagram i t = G.diagram j u) (hc : F.diagram i t ∉ F.diagram.crossings) :
    a i = b j := by
  by_cases hK : F.diagram i t ∈ K
  · exact (h.over_left i t hK).trans (h.over_right j u (hx ▸ hK)).symm
  · have hq : vertProj (G.link j u) ∉ K := by
      rw [← G.isProjectionOf.1, ← hx]
      exact hK
    obtain ⟨i₁, v, hv⟩ := mem_iUnion.1 ((h.same _ hq).2 (mem_iUnion.2 ⟨j, u, rfl⟩))
    have hd : F.diagram i₁ v = F.diagram i t := by
      rw [hx, F.isProjectionOf.1, G.isProjectionOf.1, hv]
    rw [(F.sameParam_of_notMem_crossings hd.symm hc).1]
    exact h.agree i₁ v j u hv (hv ▸ hq)

/-- A closed curve of another colour than `k` is a closed curve of the last frame. -/
theorem exists_loop (l : Fin X.1.loops) (hne : a (F.loop l) ≠ k) :
    ∃ l', range (F.diagram (F.loop l)) = range (G.diagram (G.loop l')) := by
  set i : Fin F.n := (F.loop l).1
  have hoff : ∀ v, vertProj (F.link i v) ∉ K := fun v hv =>
    hne (h.over_left i v (by rwa [F.isProjectionOf.1]))
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 ((h.same _ (hoff 0)).1 (mem_iUnion.2 ⟨i, 0, rfl⟩))
  have hab : a i = b j := h.agree i 0 j u hu.symm (hoff 0)
  have hoff' : ∀ w, vertProj (G.link j w) ∉ K := fun w hw =>
    hne (hab.trans (h.over_right j w (by rwa [G.isProjectionOf.1])))
  have hFG : range (F.link i) ⊆ range (G.link j) :=
    G.subset_range_of_isPreconnected (F.link.isConnected_range i).isPreconnected
      (by rintro _ ⟨v, rfl⟩; exact (h.same _ (hoff v)).1 (mem_iUnion.2 ⟨i, v, rfl⟩))
      ⟨0, hu.symm⟩
  have hGF : range (G.link j) ⊆ range (F.link i) :=
    F.subset_range_of_isPreconnected (G.link.isConnected_range j).isPreconnected
      (by rintro _ ⟨v, rfl⟩; exact (h.same _ (hoff' v)).2 (mem_iUnion.2 ⟨j, v, rfl⟩))
      (t := 0) ⟨u, hu⟩
  have hfree : ∀ w, G.diagram j w ∉ G.diagram.crossings := by
    intro w hw
    obtain ⟨v, hv⟩ := hGF ⟨w, rfl⟩
    have hvw : F.diagram i v = G.diagram j w := by
      rw [F.isProjectionOf.1, G.isProjectionOf.1, hv]
    obtain ⟨j₁, j₂, w₁, w₂, e₁, e₂, hd⟩ := hw
    have lift : ∀ j' w', G.diagram j' w' = G.diagram j w → G.link j' w' = G.link j w := by
      intro j' w' e
      have hq : vertProj (G.link j' w') ∉ K := by
        rw [← G.isProjectionOf.1, e, G.isProjectionOf.1]
        exact hoff' w
      obtain ⟨i', v', hv'⟩ := mem_iUnion.1 ((h.same _ hq).2 (mem_iUnion.2 ⟨j', w', rfl⟩))
      obtain ⟨rfl, hk⟩ := F.sameParam_of_notMem_crossings (j := i') (u := v')
        (by rw [hvw, ← e, F.isProjectionOf.1, G.isProjectionOf.1, hv']) ((F.loop l).2 v)
      rw [← hv', ← hv]
      obtain ⟨n, hn⟩ := hk
      rw [show v = v' + n * (2 * Real.pi) by linarith, (F.link.periodic i).int_mul n v']
    exact hd (G.link.injective ((lift _ _ e₁).trans (lift _ _ e₂).symm))
  refine ⟨G.loop.symm ⟨j, hfree⟩, ?_⟩
  rw [Equiv.apply_symm_apply]
  simp only [funext (F.isProjectionOf.1 _), funext (G.isProjectionOf.1 _)]
  rw [range_comp' vertProj, range_comp' vertProj, hFG.antisymm hGF]

end IsStillColouring

/-- The three relations of a still step between closed curves and strands keep the colour. -/
theorem IsStillColouring.colours_loop_eq (h : IsStillColouring F G a b K k)
    (hs : TracksStatic F G s) :
    (∀ j j', s.loop j j' → a (F.loop j) = b (G.loop j')) ∧
      (∀ j d', s.loopDart j d' → a (F.loop j) = b (G.comp d')) ∧
      ∀ d j', s.dartLoop d j' → a (F.comp d) = b (G.loop j') := by
  obtain ⟨-, hl, hld, hdl⟩ := hs
  refine ⟨fun j j' hj => ?_, fun j d' hj => ?_, fun d j' hj => ?_⟩
  · obtain ⟨u, hu⟩ := ((hl j j').1 hj).subset ⟨0, rfl⟩
    exact h.eq_of_meet hu.symm ((F.loop j).2 0)
  · obtain ⟨_, ⟨t, rfl⟩, θ, -, hθ, -⟩ := (hld j d').1 hj
    exact h.eq_of_meet hθ ((F.loop j).2 t)
  · obtain ⟨_, ⟨θ, -, rfl, -⟩, u, hu⟩ := (hdl d j').1 hj
    exact (h.symm.eq_of_meet hu ((G.loop j').2 u)).symm

/-- Darts at one place with one direction lie on components of one colour. -/
theorem IsStillColouring.colours_dart_eq (h : IsStillColouring F G a b K k) (hK : IsClosed K)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder K →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier))
    {d : X.1.Dart} {d' : Y.1.Dart} (hp : F.dartPoint d = G.dartPoint d')
    (hr : SameRay ℝ (F.dartDir d) (G.dartDir d')) : a (F.comp d) = b (G.comp d') := by
  set i := F.comp d
  set t := F.par d
  set j := G.comp d'
  set u := G.par d'
  have hx : F.diagram i t = G.diagram j u := hp
  have hoff : F.diagram i t ∉ K := fun hm => F.not_sameParam_par_rot d (h.flat_left _ _ _ _
    (coordPairL_injective ((F.crossingPoint_toDrawing d).symm.trans
      (F.crossingPoint_toDrawing (X.1.rot d)))) hm)
  have hq : vertProj (G.link j u) ∉ K := by
    rw [← G.isProjectionOf.1, ← hx]
    exact hoff
  obtain ⟨i', v, hv⟩ := mem_iUnion.1 ((h.same _ hq).2 (mem_iUnion.2 ⟨j, u, rfl⟩))
  have hd : F.diagram i t = F.diagram i' v := by
    rw [hx, G.isProjectionOf.1, F.isProjectionOf.1, hv]
  by_cases hsame : SameParam i i' t v
  · rw [hsame.1]
    exact h.agree i' v j u hv (hv ▸ hq)
  -- otherwise the dart of the last frame runs along the other branch
  exfalso
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hcur : G.link.toPeriodOne.curve j (u / (2 * Real.pi)) =
      F.link.toPeriodOne.curve i' (v / (2 * Real.pi)) := by
    simp only [Link.toPeriodOne_curve, mul_div_cancel₀ _ hπ.ne', hv]
  have hray := E.toSlab.sameRay_deriv_of_still hcur (by
    refine ((hK.preimage vertProjL.continuous).isOpen_compl.eventually_mem ?_).mono fun y hy r hr =>
      (mem_toSlab_iff E hr y).trans ((hout r hr y hy).trans (by rw [F.link.image_toPeriodOne]))
    show vertProj (F.link.toPeriodOne.curve i' (v / (2 * Real.pi))) ∉ K
    simp only [Link.toPeriodOne_curve, mul_div_cancel₀ _ hπ.ne', hv]
    exact hq)
  have hd' : ∀ {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (m : Fin n) (r : ℝ),
      deriv (L.toPeriodOne.curve m) (r / (2 * Real.pi)) = (2 * Real.pi) • deriv (L m) r := by
    intro n L m r
    show deriv (fun w => L m (2 * Real.pi * w)) (r / (2 * Real.pi)) = _
    rw [deriv_comp_mul_left, mul_div_cancel₀ _ hπ.ne']
  have hproj : ∀ {Z : Σ P : PD, P.Orientation} (H : Frame Z) (m : Fin H.n) (r : ℝ),
      deriv (H.diagram m) r = vertProjL (deriv (H.link m) r) := fun H m r => by
    rw [show H.diagram m = fun w => vertProjL (H.link m w) from funext (H.isProjectionOf.1 m)]
    exact (vertProjL.hasFDerivAt.comp_hasDerivAt r
      ((H.link.contDiff m).differentiable (by simp) r).hasDerivAt).deriv
  rw [hd', hd'] at hray
  have hray' := hray.map (vertProjL : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
  simp only [ContinuousLinearMap.coe_coe, map_smul, ← hproj] at hray'
  have hne : ∀ {Z : Σ P : PD, P.Orientation} (H : Frame Z) (m : Fin H.n) (r : ℝ),
      (2 * Real.pi) • deriv (H.diagram m) r ≠ 0 := fun H m r =>
    smul_ne_zero hπ.ne' (H.diagram.deriv_ne_zero m r)
  obtain ⟨r, hr0, er⟩ := hray'.exists_pos_left (hne F i' v) (hne G j u)
  have hdir : ∀ {Z : Σ P : PD, P.Orientation} (H : Frame Z) (z : Z.1.Dart), ∃ c : ℝ, c ≠ 0 ∧
      H.dartDir z = c • deriv (H.diagram (H.comp z)) (H.par z) := by
    intro Z H z
    unfold Frame.dartDir
    split_ifs
    · exact ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩
    · exact ⟨-1, neg_ne_zero.2 one_ne_zero, (neg_one_smul ℝ _).symm⟩
  obtain ⟨c, hc, ec⟩ := hdir F d
  obtain ⟨c', hc', ec'⟩ := hdir G d'
  obtain ⟨ρ, hρ, eρ⟩ := hr.exists_pos_left
    (ec ▸ smul_ne_zero hc (F.diagram.deriv_ne_zero i t))
    (ec' ▸ smul_ne_zero hc' (G.diagram.deriv_ne_zero j u))
  rw [ec, ec', smul_smul] at eρ
  have eG : deriv (G.diagram j) u = r • deriv (F.diagram i') v := by
    refine smul_right_injective _ hπ.ne' (show (2 * Real.pi) • _ = (2 * Real.pi) • _ from ?_)
    rw [← er, smul_comm]
  rw [eG, smul_smul] at eρ
  refine mul_ne_zero hρ.ne' hc ((LinearIndependent.pair_iff.1
    (F.diagram.transversal hd hsame) (ρ * c) (-(c' * r)) ?_).1)
  rw [eρ, neg_smul, add_neg_cancel]

/-- Vertical segments off the set join components of one colour. -/
theorem agree_of_vertical
    {E' : LinkCobordism (F.link.reorient a) (G.link.reorient b)} (h : E'.carrier = E.carrier)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder K →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier))
    (i : Fin F.n) (t : ℝ) (j : Fin G.n) (u : ℝ) (e : F.link i t = G.link j u)
    (hK : vertProj (F.link i t) ∉ K) : a i = b j := by
  refine E.eq_of_isPreconnected_bottom_top h
    (isPreconnected_Icc.image (fun r => (F.link i t, r))
      (continuous_const.prodMk continuous_id).continuousOn) ?_
    ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨1, right_mem_Icc.2 zero_le_one, by rw [e]⟩
  rintro _ ⟨r, hr, rfl⟩
  exact (hout r hr _ hK).2 (mem_iUnion.2 ⟨i, t, rfl⟩)

/-- The points of the first link at the first level. -/
theorem Frame.mem_bottom (E : LinkCobordism F.link G.link) (i : Fin F.n) (t : ℝ) :
    (F.link i t, (0 : ℝ)) ∈ E.carrier := by
  rw [← mem_image_zero_iff, F.link.image_toPeriodOne]
  exact mem_iUnion.2 ⟨i, t, rfl⟩

/-- The points of the last link at the last level. -/
theorem Frame.mem_top (E : LinkCobordism F.link G.link) (j : Fin G.n) (u : ℝ) :
    (G.link j u, (1 : ℝ)) ∈ E.carrier := by
  rw [← mem_image_one_iff, G.link.image_toPeriodOne]
  exact mem_iUnion.2 ⟨j, u, rfl⟩

/-- A cobordism at rest off a set, flat over it at both ends, gives a still colouring. -/
theorem isStillColouring_of_rests
    {E' : LinkCobordism (F.link.reorient a) (G.link.reorient b)} (h : E'.carrier = E.carrier)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder K →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) {z : ℝ}
    (hflat : ∀ t, t = 0 ∨ t = 1 → ∀ x, x ∈ vertCylinder K → (x, t) ∈ E.carrier → x 2 = z)
    (hl : ∀ i t, F.diagram i t ∈ K → a i = k) (hr : ∀ j u, G.diagram j u ∈ K → b j = k) :
    IsStillColouring F G a b K k := by
  have flat : ∀ {Z : Σ P : PD, P.Orientation} (H : Frame Z),
      (∀ m r, H.diagram m r ∈ K → H.link m r 2 = z) → ∀ i j t u,
        H.diagram i t = H.diagram j u → H.diagram i t ∈ K → SameParam i j t u := by
    intro Z H hz i j t u e hm
    refine H.link.injective (PiLp.ext fun m => ?_)
    have e' : vertProj (H.link i t) = vertProj (H.link j u) := by
      rw [← H.isProjectionOf.1, ← H.isProjectionOf.1, e]
    fin_cases m
    · simpa [vertProj] using congrArg (· 0) e'
    · simpa [vertProj] using congrArg (· 1) e'
    · exact (hz i t hm).trans (hz j u (e ▸ hm)).symm
  refine ⟨fun x hx => ?_, agree_of_vertical h hout, flat F fun m r hm => ?_,
    flat G fun m r hm => ?_, hl, hr⟩
  · rw [← hout 1 (right_mem_Icc.2 zero_le_one) x hx, ← G.link.image_toPeriodOne,
      mem_image_one_iff E]
  · exact hflat 0 (.inl rfl) _ (show vertProj _ ∈ K by rwa [← F.isProjectionOf.1])
      (Frame.mem_bottom E m r)
  · exact hflat 1 (.inr rfl) _ (show vertProj _ ∈ K by rwa [← G.isProjectionOf.1])
      (Frame.mem_top E m r)

/-- A round circle at a constant height is preconnected. -/
theorem isPreconnected_flatCircle (c : EuclideanSpace ℝ (Fin 2)) (z ρ : ℝ) :
    IsPreconnected {x : EuclideanSpace ℝ (Fin 3) | x 2 = z ∧ ‖vertProj x - c‖ ^ 2 = ρ} := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · convert isPreconnected_empty
    refine eq_empty_of_forall_notMem fun x hx => ?_
    linarith [hx.2, sq_nonneg ‖vertProj x - c‖]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    apply Module.lt_rank_of_lt_finrank
    rw [finrank_euclideanSpace_fin]
    norm_num
  convert (isPreconnected_sphere hrank c (Real.sqrt ρ)).image
    (fun y => (!₂[y 0, y 1, z] : EuclideanSpace ℝ (Fin 3)))
    (by fun_prop : Continuous _).continuousOn using 1
  ext x
  have hv : ∀ y : EuclideanSpace ℝ (Fin 2),
      vertProj (!₂[y 0, y 1, z] : EuclideanSpace ℝ (Fin 3)) = y := fun y =>
    PiLp.ext fun m => by fin_cases m <;> simp [vertProj]
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨vertProj x, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm, ← hn, Real.sqrt_sq (norm_nonneg _)]
    · exact PiLp.ext fun m => by fin_cases m <;> simp [vertProj, hz]
  · rintro ⟨y, hy, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    exact ⟨rfl, by rw [hv, hy, Real.sq_sqrt hρ]⟩

/-- A birth gives a still colouring over its disc. -/
theorem IsBirthStep.exists_still (hs : IsBirthStep F G E s)
    {E' : LinkCobordism (F.link.reorient a) (G.link.reorient b)} (h : E'.carrier = E.carrier) :
    ∃ K k, IsClosed K ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder K →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧ IsStillColouring F G a b K k ∧
      TracksStatic F G s := by
  obtain ⟨c, r, z, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, hT⟩ := hs
  classical
  set K := Metric.closedBall c r
  let k : Bool := if hex : ∃ j u, G.diagram j u ∈ K then b hex.choose else false
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨K, k, Metric.isClosed_closedBall, hout, isStillColouring_of_rests h hout
    (fun t ht x hx hm => ((hin t (by rcases ht with rfl | rfl <;> simp) x hx).1 hm).1)
    (fun i t hm => ?_) (fun j u hm => ?_), hT⟩
  · have h0 := ((hin 0 (left_mem_Icc.2 zero_le_one) _
      (show vertProj (F.link i t) ∈ K by rwa [← F.isProjectionOf.1])).1
      (Frame.mem_bottom E i t)).2
    linarith [sq_nonneg ‖vertProj (F.link i t) - c‖,
      (hρ 0 (left_mem_Icc.2 zero_le_one)).1 hτ0]
  · have hex : ∃ j u, G.diagram j u ∈ K := ⟨j, u, hm⟩
    simp only [k, dif_pos hex]
    obtain ⟨u₀, hu₀⟩ := hex.choose_spec
    refine E.eq_of_isPreconnected_top h ((isPreconnected_flatCircle c z (ρ 1)).image
      (fun x => (x, (1 : ℝ))) (continuous_id.prodMk continuous_const).continuousOn) ?_
      ⟨_, (hin 1 h1 _ (show vertProj _ ∈ K by rwa [← G.isProjectionOf.1])).1
        (Frame.mem_top E j u), rfl⟩
      ⟨_, (hin 1 h1 _ (show vertProj _ ∈ K by rwa [← G.isProjectionOf.1])).1
        (Frame.mem_top E hex.choose u₀), rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    refine (hin 1 h1 x ?_).2 hx
    change vertProj x ∈ K
    rw [Metric.mem_closedBall, dist_eq_norm, ← abs_norm, ← abs_of_pos hr, ← sq_le_sq, hx.2]
    exact ((hρ 1 h1).2 hτ1).2.le

/-- A death gives a still colouring over its disc. -/
theorem IsDeathStep.exists_still (hs : IsDeathStep F G E s)
    {E' : LinkCobordism (F.link.reorient a) (G.link.reorient b)} (h : E'.carrier = E.carrier) :
    ∃ K k, IsClosed K ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder K →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧ IsStillColouring F G a b K k ∧
      TracksStatic F G s := by
  obtain ⟨c, r, z, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, hT⟩ := hs
  classical
  set K := Metric.closedBall c r
  let k : Bool := if hex : ∃ i t, F.diagram i t ∈ K then a hex.choose else false
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ⟨K, k, Metric.isClosed_closedBall, hout, isStillColouring_of_rests h hout
    (fun t ht x hx hm => ((hin t (by rcases ht with rfl | rfl <;> simp) x hx).1 hm).1)
    (fun i t hm => ?_) (fun j u hm => ?_), hT⟩
  · have hex : ∃ i t, F.diagram i t ∈ K := ⟨i, t, hm⟩
    simp only [k, dif_pos hex]
    obtain ⟨t₀, ht₀⟩ := hex.choose_spec
    refine E.eq_of_isPreconnected_bottom h ((isPreconnected_flatCircle c z (ρ 0)).image
      (fun x => (x, (0 : ℝ))) (continuous_id.prodMk continuous_const).continuousOn) ?_
      ⟨_, (hin 0 h0 _ (show vertProj _ ∈ K by rwa [← F.isProjectionOf.1])).1
        (Frame.mem_bottom E i t), rfl⟩
      ⟨_, (hin 0 h0 _ (show vertProj _ ∈ K by rwa [← F.isProjectionOf.1])).1
        (Frame.mem_bottom E hex.choose t₀), rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    refine (hin 0 h0 x ?_).2 hx
    change vertProj x ∈ K
    rw [Metric.mem_closedBall, dist_eq_norm, ← abs_norm, ← abs_of_pos hr, ← sq_le_sq, hx.2]
    exact ((hρ 0 h0).1 hτ0).2.le
  · have h1 := ((hin 1 (right_mem_Icc.2 zero_le_one) _
      (show vertProj (G.link j u) ∈ K by rwa [← G.isProjectionOf.1])).1
      (Frame.mem_top E j u)).2
    linarith [sq_nonneg ‖vertProj (G.link j u) - c‖,
      (hρ 1 (right_mem_Icc.2 zero_le_one)).2 hτ1]

/-- A saddle gives a still colouring over its square. -/
theorem IsSaddleStep.exists_still (hs : IsSaddleStep F G E s)
    {E' : LinkCobordism (F.link.reorient a) (G.link.reorient b)} (h : E'.carrier = E.carrier) :
    ∃ K k, IsClosed K ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder K →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧ IsStillColouring F G a b K k ∧
      TracksStatic F G s := by
  obtain ⟨e, z, τ, σ, γ, hS⟩ := hs.exists_isSaddleShape
  obtain ⟨_, _, _, _, -, -, -, -, -, -, hT⟩ := hs
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | e.symm (coordPairL x) ∈ Canon.profileSquare}
  have hcyl : ∀ x, x ∈ vertCylinder K ↔ e.symm (x 0, x 1) ∈ Canon.profileSquare := fun x => by
    rw [← vertProj_coords]
    rfl
  obtain ⟨k, hk⟩ := hS.exists_colour (orientationTurn E.carrier E.coframe E'.coframe)
    ((E.continuousOn_turn h).mono fun p hp => hp.1)
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder K →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier) := fun t ht x hx => by
    rw [← mem_toSlab_iff E ht, hS.outside t ht x fun hm => hx ((hcyl x).2 hm),
      F.link.image_toPeriodOne]
  refine ⟨K, k, Canon.isCompact_profileSquare.isClosed.preimage
    (e.symm.continuous.comp coordPairL.continuous), hout, isStillColouring_of_rests (z := z) h hout
    (fun t ht x hx hm => ?_) (fun i t hm => ?_) (fun j u hm => ?_), hT⟩
  · have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    exact ((hS.inside t ht' x ((hcyl x).1 hx)).1 ((mem_toSlab_iff E ht' x).2 hm)).1
  · rw [← hk (F.link i t, 0) ⟨Frame.mem_bottom E i t, left_mem_Icc.2 zero_le_one⟩
      ((hcyl _).1 (show vertProj _ ∈ K by rwa [← F.isProjectionOf.1])) (.inl rfl)]
    exact (E.orientationTurn_bottom E' i t).symm
  · rw [← hk (G.link j u, 1) ⟨Frame.mem_top E j u, right_mem_Icc.2 zero_le_one⟩
      ((hcyl _).1 (show vertProj _ ∈ K by rwa [← G.isProjectionOf.1])) (.inr rfl)]
    exact (E.orientationTurn_top E' j u).symm

/-- A still step keeps the colours along its relations. -/
theorem colours_eq_of_still
    (hex : ∃ K k, IsClosed K ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder K →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧ IsStillColouring F G a b K k ∧
      TracksStatic F G s) :
    (∀ d d', s.dart d d' → a (F.comp d) = b (G.comp d')) ∧
      (∀ j j', s.loop j j' → a (F.loop j) = b (G.loop j')) ∧
      (∀ j d', s.loopDart j d' → a (F.loop j) = b (G.comp d')) ∧
      ∀ d j', s.dartLoop d j' → a (F.comp d) = b (G.loop j') := by
  obtain ⟨K, k, hK, hout, h, hT⟩ := hex
  exact ⟨fun d d' hd => h.colours_dart_eq hK hout ((hT.1 d d').1 hd).1 ((hT.1 d d').1 hd).2,
    h.colours_loop_eq hT⟩

section Steps

variable {E' : LinkCobordism (F.link.reorient a) (G.link.reorient b)}

/-- **Colours at a birth.** -/
theorem IsBirthStep.colours_eq (hs : IsBirthStep F G E s) (h : E'.carrier = E.carrier) :
    (∀ d d', s.dart d d' → a (F.comp d) = b (G.comp d')) ∧
      (∀ j j', s.loop j j' → a (F.loop j) = b (G.loop j')) ∧
      (∀ j d', s.loopDart j d' → a (F.loop j) = b (G.comp d')) ∧
      ∀ d j', s.dartLoop d j' → a (F.comp d) = b (G.loop j') :=
  colours_eq_of_still (hs.exists_still h)

/-- **Colours at a death.** -/
theorem IsDeathStep.colours_eq (hs : IsDeathStep F G E s) (h : E'.carrier = E.carrier) :
    (∀ d d', s.dart d d' → a (F.comp d) = b (G.comp d')) ∧
      (∀ j j', s.loop j j' → a (F.loop j) = b (G.loop j')) ∧
      (∀ j d', s.loopDart j d' → a (F.loop j) = b (G.comp d')) ∧
      ∀ d j', s.dartLoop d j' → a (F.comp d) = b (G.loop j') :=
  colours_eq_of_still (hs.exists_still h)

/-- **Colours at a saddle.** -/
theorem IsSaddleStep.colours_eq (hs : IsSaddleStep F G E s) (h : E'.carrier = E.carrier) :
    (∀ d d', s.dart d d' → a (F.comp d) = b (G.comp d')) ∧
      (∀ j j', s.loop j j' → a (F.loop j) = b (G.loop j')) ∧
      (∀ j d', s.loopDart j d' → a (F.loop j) = b (G.comp d')) ∧
      ∀ d j', s.dartLoop d j' → a (F.comp d) = b (G.loop j') :=
  colours_eq_of_still (hs.exists_still h)

/-- **The colour of a saddle.**  The closed curves that a saddle relates to nothing on the other
side are reversed alike. -/
theorem IsSaddleStep.exists_colour (hs : IsSaddleStep F G E s) (h : E'.carrier = E.carrier) :
    ∃ k : Bool,
      (∀ j, (∀ j', ¬ s.loop j j') → (∀ d', ¬ s.loopDart j d') → a (F.loop j) = k) ∧
      ∀ j', (∀ j, ¬ s.loop j j') → (∀ d, ¬ s.dartLoop d j') → b (G.loop j') = k := by
  obtain ⟨K, k, -, -, hc, hT⟩ := hs.exists_still h
  refine ⟨k, fun j hj _ => by_contra fun hne => ?_, fun j' hj' _ => by_contra fun hne => ?_⟩
  · obtain ⟨j', hj'⟩ := hc.exists_loop j hne
    exact hj j' ((hT.2.1 j j').2 hj')
  · obtain ⟨j, hj⟩ := hc.symm.exists_loop j' hne
    exact hj' j ((hT.2.1 j j').2 hj.symm)

end Steps

end Knot

end
