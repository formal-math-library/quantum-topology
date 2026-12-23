/-
One formal value of twin families of links with a carried pair.
-/
import Canon.Bridge.Proofs.Knot.Movie.Family
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.LinksFamily
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.Values
import Canon.Lemmas.Diagram.EventLocalised
import Canon.Lemmas.Knot.Cobordism.SmoothFamily.Links

/-!
# Twin families with a pair from birth to death

Let two families of links have one shadow and the same ends, let the shadow be in general position
except at a birth, a death and evenly many triple points between, and let the pair be in opposite
orders at the contacts and one pair of neighbours at each triple point.  Both families are
localised at the events by one homotopy, so the cobordisms that they sweep out have one formal
value.

## Main results

* `Knot.LinkCobordism.exists_isFormalValue_of_twinEvents`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter CategoryTheory
open Diagram (vertProj coordPairL)

namespace Canon

namespace CurveFamily

section Ofs

variable {n : ℕ} {Φ Ψ : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2}
  {hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Ψ q.1 i q.2}

/-- A disc of the plane of vectors is the disc of their pairs of coordinates. -/
theorem coordPairL_mem_openRoundDisc {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    coordPairL y ∈ openRoundDisc (coordPairL x) r ↔ y ∈ Metric.ball x r := by
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hr, Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  simp [openRoundDisc]

/-- A family that rests outside a disc gives a moving link that rests off it. -/
theorem restsOff_ofLinks {e : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hrest : ∀ᶠ u in 𝓝 e, ∀ i τ, Ψ u i τ = Ψ e i τ ∨
      vertProj (Ψ u i τ) ∈ Metric.ball x r ∧ vertProj (Ψ e i τ) ∈ Metric.ball x r) :
    (ofLinks hΨ).RestsOff e (openRoundDisc (coordPairL x) r) :=
  hrest.mono fun _ hu i q => (hu i (2 * π * q)).imp
    (fun h => ⟨congrArg (fun p => coordPairL (vertProj p)) h,
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h⟩)
    fun h => ⟨(coordPairL_mem_openRoundDisc hr).2 h.1, (coordPairL_mem_openRoundDisc hr).2 h.2⟩

/-- Windows depend on the link at their time only. -/
theorem isWindowed_ofLinks_congr {e : ℝ} (h : Ψ e = Φ e) {ι : Type*} {b : ι → Fin n × ℝ}
    {x₀ : ℝ × ℝ} {ρ r : ℝ} (hw : (ofLinks hΦ).IsWindowed e b x₀ ρ r) :
    (ofLinks hΨ).IsWindowed e b x₀ ρ r := by
  have hp : ∀ i t, (ofLinks hΨ).plane i (e, t) = (ofLinks hΦ).plane i (e, t) := fun i t => by
    show coordPairL (vertProj (Ψ e i _)) = coordPairL (vertProj (Φ e i _))
    rw [h]
  refine
    { pos := hw.pos
      le_quarter := hw.le_quarter
      radius_pos := hw.radius_pos
      point := fun i => (hp _ _).trans (hw.point i)
      sep := hw.sep
      ends := fun i => ⟨by rw [hp]; exact (hw.ends i).1, by rw [hp]; exact (hw.ends i).2⟩
      far := fun p q hpq hx => ?_
      out := fun i => (hw.out i).imp fun u hu => by rwa [hp]
      branch := fun p hq => hw.branch p ((hp _ _).symm.trans hq) }
  rw [hp] at hx ⊢
  exact hw.far p q ⟨(hp _ _).symm.trans (hpq.1.trans (hp _ _)), hpq.2⟩ hx

/-- A time of general position of a family is one of the moving link. -/
theorem isGeneric_link_ofLinks {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : Reidemeister.IsGenericOn (2 * π) (fun i τ => vertProj (Ψ u i τ)) fun _ => univ) :
    ((ofLinks hΨ).link hu).IsGeneric := by
  obtain ⟨L, D, hL, hD⟩ := Diagram.exists_isProjectionOf_of_isGenericOn
    (c := fun i => Ψ u i) (Ψ u).contDiff (Ψ u).periodic (Ψ u).deriv_ne_zero
    (fun i j σ τ h => (Ψ u).injective h) h
  obtain rfl : L = Ψ u := Knot.Link.ext hL
  rw [link_ofLinks]
  exact hD.isGeneric_toPeriodOne

end Ofs

variable {F F' : CurveFamily} {e : Fin F.numComponents ≃ Fin F'.numComponents}

/-- A twin with the same heights at a time reverses nothing then. -/
theorem reversedCrossings_eq_empty_of_height_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ i s, F'.height (e i) (t, s) = F.height i (t, s)) {D : LinkDiagram}
    (V : D.Drawing (F.link ht)) : V.reversedCrossings (F'.link ht) e = ∅ :=
  Finset.eq_empty_of_forall_notMem fun c hc => by
    have hr := (link_height_lt_iff ht (_, _) (_, _)).1 (V.mem_reversedCrossings.1 hc)
    exact ((h _ _).symm.trans_lt (hr.trans_eq (h _ _))).not_gt
      ((link_height_lt_iff ht _ _).1 (V.higher c))

end CurveFamily

namespace LinkCobordism

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'}
  {F F' : CurveFamily} {e : Fin F.numComponents ≃ Fin F'.numComponents}

/-- **Before the first event and after the last nothing is reversed**, the ends being equal in
height. -/
theorem reversedCrossings_eq_empty_of_regular
    (hT : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (F.link hτ))
    (hT' : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T'.IsSliceAt τ (F'.link hτ))
    (he : F.IsShadowTwin F' e) (h₀ : ∀ i s, F'.height (e i) (0, s) = F.height i (0, s))
    (h₁ : ∀ i s, F'.height (e i) (1, s) = F.height i (1, s)) {ub ud : ℝ}
    (hgen : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, τ < ub ∨ ud < τ → (F.link hτ).IsGeneric)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hout : u < ub ∨ ud < u) {D : LinkDiagram}
    (V : D.Drawing (F.link hu)) : V.reversedCrossings (F'.link hu) e = ∅ := by
  rcases hout with h | h
  · rcases hu.1.eq_or_lt with rfl | h0
    · exact CurveFamily.reversedCrossings_eq_empty_of_height_eq hu h₀ V
    have hsub : Icc 0 u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hu.2
    obtain ⟨D₀, hD₀⟩ :=
      (hgen 0 (left_mem_Icc.2 zero_le_one) (.inl (h0.trans h))).exists_isProjectionOf
    obtain ⟨V₀⟩ := hD₀.nonempty_drawing
    obtain ⟨R, hR, -⟩ := exists_hasPairStretch_regular hT hT' he h0 hsub
      (fun τ hτ => hgen τ _ (.inl (hτ.2.trans_lt h))) V₀ V
    rw [hR, CurveFamily.reversedCrossings_eq_empty_of_height_eq _ h₀ V₀]
    exact Finset.map_empty _
  · rcases hu.2.eq_or_lt with rfl | h1
    · exact CurveFamily.reversedCrossings_eq_empty_of_height_eq hu h₁ V
    have hsub : Icc u 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 le_rfl
    obtain ⟨D₁, hD₁⟩ :=
      (hgen 1 (right_mem_Icc.2 zero_le_one) (.inr (h.trans h1))).exists_isProjectionOf
    obtain ⟨V₁⟩ := hD₁.nonempty_drawing
    obtain ⟨R, hR, -⟩ := exists_hasPairStretch_regular hT hT' he h1 hsub
      (fun τ hτ => hgen τ _ (.inr (h.trans_le hτ.1))) V V₁
    rw [CurveFamily.reversedCrossings_eq_empty_of_height_eq _ h₁ V₁] at hR
    exact Finset.map_eq_empty.1 hR.symm

/-- Cobordisms between ends that are those of a moving link have one value as theirs. -/
private theorem exists_isFormalValue_of_events_cast {A B : Link} {T T' : LinkCobordism A B}
    (hA : F.link (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Icc 0 1) = A)
    (hB : F.link (right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ Icc 0 1) = B)
    (hA' : F'.link (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Icc 0 1) = A)
    (hB' : F'.link (right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ Icc 0 1) = B)
    (hT : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (F.link hτ))
    (hT' : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T'.IsSliceAt τ (F'.link hτ))
    (he : F.IsShadowTwin F' e) (he₁ : HEq e (Equiv.refl (Fin F.numComponents)))
    {ub ud : ℝ} {P : Finset ℝ} (hub : 0 < ub) (hbd : ub < ud)
    (hud : ud < 1) (hP : ∀ p ∈ P, p ∈ Ioo ub ud) (hPe : Even P.card)
    (hgen : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ≠ ub → u ≠ ud → u ∉ P → (F.link hu).IsGeneric)
    (hbirth : ∀ δ > 0, ∃ t t', ub - δ < t ∧ t < ub ∧ ub < t' ∧ t' < ub + δ ∧
      HasContact T T' he t t')
    (hdeath : ∀ δ > 0, ∃ t t', ud - δ < t ∧ t < ud ∧ ud < t' ∧ t' < ud + δ ∧
      HasContact T T' he t t')
    (hpass : ∀ p ∈ P, ∀ δ > 0, ∃ t t', p - δ < t ∧ t < p ∧ p < t' ∧ t' < p + δ ∧
      HasPassage T T' he t t')
    (hfree : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, u < ub ∨ ud < u → ∀ (D : LinkDiagram)
      (V : D.Drawing (F.link hu)), V.reversedCrossings (F'.link hu) e = ∅) :
    ∃ (D₀ D₁ : LinkDiagram) (V₀ : D₀.Drawing A) (V₁ : D₁.Drawing B) (g : _),
      T.IsFormalValue V₀ V₁ g ∧ T'.IsFormalValue V₀ V₁ g := by
  subst hA hB
  obtain ⟨D₀, hD₀⟩ := (hgen 0 (left_mem_Icc.2 zero_le_one) hub.ne (hub.trans hbd).ne
    fun h => (hP 0 h).1.not_gt hub).exists_isProjectionOf
  obtain ⟨V₀⟩ := hD₀.nonempty_drawing
  obtain ⟨D₁, hD₁⟩ := (hgen 1 (right_mem_Icc.2 zero_le_one) (hbd.trans hud).ne' hud.ne'
    fun h => (hP 1 h).2.not_gt hud).exists_isProjectionOf
  obtain ⟨V₁⟩ := hD₁.nonempty_drawing
  exact ⟨D₀, D₁, V₀, V₁, exists_isFormalValue_of_events (.refl T) (.refl T') hT hT' he he₁ hA' hB'
    hub hbd hud hP hPe hgen hbirth hdeath hpass hfree V₀ V₁⟩

end LinkCobordism

end Canon

namespace Knot.LinkCobordism

variable {n : ℕ}

/-- The trace of a family between its ends has its links as slices. -/
theorem isSliceAt_toSlab_of_family {A B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {Θ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hΘ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 i q.2) (h0 : Θ 0 = A)
    {S : LinkCobordism A B} (hS : ∀ x t, (x, t) ∈ S.carrier ↔ x ∈ (Θ t).carrier)
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    S.toSlab.IsSliceAt τ ((Canon.CurveFamily.ofLinks hΘ).link hτ) := by
  rw [Canon.CurveFamily.link_ofLinks]
  refine Canon.LinkCobordism.isTracedBy_of_slice_eq
    (c := fun i τ t => (Θ τ).toPeriodOne.curve i t)
    (fun i => (hΘ i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    (fun i τ t => (Θ τ).toPeriodOne.deriv_ne_zero i t) (fun τ hτ => ?_) ?_ τ hτ
  · refine (Set.ext fun x => ?_).trans (Θ τ).image_toPeriodOne.symm
    exact ⟨fun hx => (hS x τ).1 hx.1, fun hx => ⟨(hS x τ).2 hx, hτ.1, hτ.2⟩⟩
  · rw [h0]
    exact S.toSlab.slice_zero.isTracedSlice

variable {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A link that renumbers one in general position has a drawing. -/
private theorem exists_drawing_of_renumber {m : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (e : Fin n ≃ Fin m)
    (hL : ∀ i θ, A i θ = L (e i) θ) (hA : A.toPeriodOne.IsGeneric) :
    ∃ D : Canon.LinkDiagram, Nonempty (D.Drawing L.toPeriodOne) := by
  obtain ⟨D, hD⟩ := (hA.of_shadow_eq (L' := L.toPeriodOne) e fun (i : Fin n) =>
    funext fun t => by
      show (L (e i) (2 * π * t) 0, L (e i) (2 * π * t) 1) = _
      rw [← hL]
      rfl).exists_isProjectionOf
  exact ⟨D, hD.nonempty_drawing⟩

/-- **Twin families with a pair from birth to death have one value.** -/
theorem exists_isFormalValue_of_twinEvents
    {Φ Φ' : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2)
    (hΦ' : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ' q.1 i q.2)
    (hsh : ∀ u i τ, vertProj (Φ' u i τ) = vertProj (Φ u i τ)) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h₀ : ∀ t < ε₀, Φ t = Φ 0 ∧ Φ' t = Φ 0) (h₁ : ∀ t > 1 - ε₀, Φ t = Φ 1 ∧ Φ' t = Φ 1)
    (e₀ : Fin n ≃ Fin n₀) (e₁ : Fin n ≃ Fin n₁) (hL₀ : ∀ i θ, Φ 0 i θ = L₀ (e₀ i) θ)
    (hL₁ : ∀ i θ, Φ 1 i θ = L₁ (e₁ i) θ) (T T' : LinkCobordism L₀ L₁)
    (hT : ∀ x t, (x, t) ∈ T.carrier ↔ x ∈ (Φ t).carrier)
    (hT' : ∀ x t, (x, t) ∈ T'.carrier ↔ x ∈ (Φ' t).carrier) {ub ud : ℝ} {P : Finset ℝ}
    (hub : 0 < ub) (hbd : ub < ud) (hud : ud < 1) (hP : ∀ p ∈ P, p ∈ Ioo ub ud)
    (hPe : Even P.card)
    (hgen : ∀ u, u ≠ ub → u ≠ ud → u ∉ P → Reidemeister.IsGenericOn (2 * π)
      (fun i τ => vertProj (Φ u i τ)) fun _ => univ)
    (hcontact : ∀ u, u = ub ∨ u = ud → ∃ i j s t,
      Diagram.IsTangencyTime (fun u l x => vertProj (Φ u l x)) u i j s t ∧
        ((Φ u j t 2 < Φ u i s 2 ∧ Φ' u i s 2 < Φ' u j t 2) ∨
          (Φ u i s 2 < Φ u j t 2 ∧ Φ' u j t 2 < Φ' u i s 2)))
    (hpass : ∀ u ∈ P, ∃ i j k s t r,
      Diagram.IsTripleTime (fun u l x => vertProj (Φ u l x)) u i j k s t r ∧
        Φ u j t 2 < Φ u i s 2 ∧ Φ u k r 2 < Φ u j t 2 ∧ Φ' u k r 2 < Φ' u i s 2 ∧
          (Φ' u j t 2 < Φ' u k r 2 ∨ Φ' u i s 2 < Φ' u j t 2)) :
    ∃ (D₀ D₁ : Canon.LinkDiagram) (V₀ : D₀.Drawing L₀.toPeriodOne)
      (V₁ : D₁.Drawing L₁.toPeriodOne) (g : _),
      T.toSlab.IsFormalValue V₀ V₁ g ∧ T'.toSlab.IsFormalValue V₀ V₁ g := by
  classical
  let E : Finset ℝ := insert ub (insert ud P)
  have hmemE : ∀ {u}, u ∈ E → u = ub ∨ u = ud ∨ u ∈ P := fun h => by simpa [E] using h
  have hE : ∀ u ∈ E, u ∈ Ioo (0 : ℝ) 1 := fun u hu => by
    rcases hmemE hu with rfl | rfl | h
    exacts [⟨hub, hbd.trans hud⟩, ⟨hub.trans hbd, hud⟩,
      ⟨hub.trans (hP u h).1, (hP u h).2.trans hud⟩]
  -- the points of the events and discs that have windows
  let F₀ := Canon.CurveFamily.ofLinks hΦ
  have hdata : ∀ u ∈ E, ∃ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧
      Reidemeister.IsGenericOn (2 * π) (fun i τ => vertProj (Φ u i τ))
        (fun i => {τ | vertProj (Φ u i τ) ≠ x}) ∧
      (u ∈ P → ∃ i j k s t w,
        Diagram.IsTripleTime (fun u l x => vertProj (Φ u l x)) u i j k s t w ∧
        Φ u j t 2 < Φ u i s 2 ∧ Φ u k w 2 < Φ u j t 2 ∧ Φ' u k w 2 < Φ' u i s 2 ∧
        (Φ' u j t 2 < Φ' u k w 2 ∨ Φ' u i s 2 < Φ' u j t 2) ∧ vertProj (Φ u i s) = x ∧
        ∃ ρ, F₀.IsWindowed u ![(i, s / (2 * π)), (j, t / (2 * π)), (k, w / (2 * π))]
          (coordPairL x) ρ r) ∧
      (u ∉ P → ∃ i j s t, Diagram.IsTangencyTime (fun u l x => vertProj (Φ u l x)) u i j s t ∧
        ((Φ u j t 2 < Φ u i s 2 ∧ Φ' u i s 2 < Φ' u j t 2) ∨
          (Φ u i s 2 < Φ u j t 2 ∧ Φ' u j t 2 < Φ' u i s 2)) ∧ vertProj (Φ u i s) = x ∧
        ∃ ρ, F₀.IsWindowed u (fun c => cond c (i, s / (2 * π)) (j, t / (2 * π)))
          (coordPairL x) ρ r) := by
    intro u hu
    have hper : ∀ l, Function.Periodic (fun q => vertProj (Φ u l q)) (2 * π) := fun l q =>
      congrArg vertProj ((Φ u).periodic l q)
    by_cases hp : u ∈ P
    · obtain ⟨i, j, k, s, t, w, h, o₁, o₂, o₃, o₄⟩ := hpass u hp
      have hA := Canon.CurveFamily.isTripleAt_ofLinks hΦ h o₁ o₂
      have hx : F₀.plane i (u, s / (2 * π)) = coordPairL (vertProj (Φ u i s)) := by
        simp [F₀, Canon.CurveFamily.ofLinks, Canon.CurveFamily.two_pi_mul_div]
      obtain ⟨ρ, hρ⟩ := hA.exists_isWindowed (Ioo_subset_Icc_self (hE u hu))
      obtain ⟨r, hr, hr₀⟩ := (hρ.and self_mem_nhdsWithin).exists
      refine ⟨_, r, hr₀, Diagram.IsEventTimeAt.isGenericOn hper
        (.inr (.inr ⟨i, j, k, s, t, w, h, rfl⟩)), fun _ => ⟨i, j, k, s, t, w, h, o₁, o₂, o₃, o₄,
          rfl, ρ, hx ▸ hr⟩, absurd hp⟩
    · obtain ⟨i, j, s, t, h, o⟩ := hcontact u (by
        rcases hmemE hu with h | h | h
        exacts [.inl h, .inr h, absurd h hp])
      have hA := Canon.CurveFamily.isTangencyAt_ofLinks hΦ h
      have hx : F₀.plane i (u, s / (2 * π)) = coordPairL (vertProj (Φ u i s)) := by
        simp [F₀, Canon.CurveFamily.ofLinks, Canon.CurveFamily.two_pi_mul_div]
      obtain ⟨ρ, hρ⟩ := hA.exists_isWindowed (hE u hu)
      obtain ⟨r, hr, hr₀⟩ := (hρ.and self_mem_nhdsWithin).exists
      refine ⟨_, r, hr₀, Diagram.IsEventTimeAt.isGenericOn hper
        (.inr (.inl ⟨i, j, s, t, h, rfl⟩)), fun h' => absurd h' hp, fun _ => ⟨i, j, s, t, h, o,
          rfl, ρ, hx ▸ hr⟩⟩
  choose! x r hr hxgen hT3 hT2 using hdata
  obtain ⟨ε, Ψ, Ψ', hε, hΨ, hΨ', hΨsh⟩ :=
    Diagram.exists_isLocalisedAt hΦ hΦ' hsh hE hr hxgen
  -- the localised families and their cobordisms between the ends
  have hc : ∀ {G : ℝ → ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n},
      (∀ i, ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 i p.2) →
      ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => G 1 q.1 i q.2 := fun h i =>
    (h i).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hΘ := hc hΨ.contDiff
  have hΘ' := hc hΨ'.contDiff
  set ε₁ := min (min ε ε₀) (1 / 3)
  have hε₁ : 0 < ε₁ := lt_min (lt_min hε hε₀) (by norm_num)
  have hε₁e : ε₁ ≤ ε ∧ ε₁ ≤ ε₀ ∧ ε₁ ≤ 1 / 3 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hlo : ∀ v, ∀ t < ε₁, Ψ v t = Φ 0 ∧ Ψ' v t = Φ 0 := fun v t ht => by
    rw [hΨ.ends v t (.inl (by linarith [hε₁e.1])), hΨ'.ends v t (.inl (by linarith [hε₁e.1]))]
    exact h₀ t (by linarith [hε₁e.2.1])
  have hhi : ∀ v, ∀ t > 1 - ε₁, Ψ v t = Φ 1 ∧ Ψ' v t = Φ 1 := fun v t ht => by
    rw [hΨ.ends v t (.inr (by linarith [hε₁e.1])), hΨ'.ends v t (.inr (by linarith [hε₁e.1]))]
    exact h₁ t (by linarith [hε₁e.2.1])
  have hcast : ∀ {a b : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}, a = b →
      ∀ i θ, a i θ = b ((Equiv.refl (Fin n)) i) θ := fun h i θ => by rw [h]; rfl
  let S : LinkCobordism (Φ 0) (Φ 1) := ofFamilyBetween (Ψ 1) hΘ hε₁
    (fun t ht => (hlo 1 t ht).1.trans (hlo 1 0 hε₁).1.symm)
    (fun t ht => (hhi 1 t ht).1.trans (hhi 1 1 (by linarith)).1.symm) (Equiv.refl _)
    (Equiv.refl _) (hcast (hlo 1 0 hε₁).1) (hcast (hhi 1 1 (by linarith)).1)
  let S' : LinkCobordism (Φ 0) (Φ 1) := ofFamilyBetween (Ψ' 1) hΘ' hε₁
    (fun t ht => (hlo 1 t ht).2.trans (hlo 1 0 hε₁).2.symm)
    (fun t ht => (hhi 1 t ht).2.trans (hhi 1 1 (by linarith)).2.symm) (Equiv.refl _)
    (Equiv.refl _) (hcast (hlo 1 0 hε₁).2) (hcast (hhi 1 1 (by linarith)).2)
  have hS : ∀ x t, (x, t) ∈ S.carrier ↔ x ∈ ((Ψ 1) t).carrier := fun _ _ => Iff.rfl
  have hS' : ∀ x t, (x, t) ∈ S'.carrier ↔ x ∈ ((Ψ' 1) t).carrier := fun _ _ => Iff.rfl
  -- the moving links
  let F := Canon.CurveFamily.ofLinks hΘ
  let F' := Canon.CurveFamily.ofLinks hΘ'
  have he : F.IsShadowTwin F' (Equiv.refl (Fin n)) := fun i p => congrArg coordPairL (hΨsh 1 _ i _)
  have hslice := isSliceAt_toSlab_of_family hΘ (hlo 1 0 hε₁).1 hS
  have hslice' := isSliceAt_toSlab_of_family hΘ' (hlo 1 0 hε₁).2 hS'
  have hFgen : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ∉ E → (F.link hu).IsGeneric := fun u hu hn =>
    Canon.CurveFamily.isGeneric_link_ofLinks hu
      (hΨ.generic u (hgen u (fun h => hn (by simp [E, h])) (fun h => hn (by simp [E, h]))
        fun h => hn (by simp [E, h])))
  have hFgen' : ∀ u ∈ E, ∀ᶠ τ in 𝓝[≠] u, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      (F.link hτ).IsGeneric := fun u _ => by
    have hn : ∀ᶠ τ in 𝓝 u, τ ∈ (↑(E.erase u) : Set ℝ)ᶜ :=
      (E.erase u).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    exact eventually_nhdsWithin_iff.2 (hn.mono fun τ hτ hne hI => hFgen τ hI fun h =>
      hτ (Finset.mem_erase.2 ⟨hne, h⟩))
  have hrests : ∀ u ∈ E,
      F.RestsOff u (Canon.openRoundDisc (coordPairL (x u)) (r u)) ∧
        F'.RestsOff u (Canon.openRoundDisc (coordPairL (x u)) (r u)) := fun u hu =>
    ⟨Canon.CurveFamily.restsOff_ofLinks (hr u hu)
        (by simpa only [hΨ.event u hu] using hΨ.rest u hu),
      Canon.CurveFamily.restsOff_ofLinks (hr u hu)
        (by simpa only [hΨ'.event u hu] using hΨ'.rest u hu)⟩
  have hplane : ∀ u ∈ E, ∀ i s, F.plane i (u, s / (2 * π)) = coordPairL (vertProj (Φ u i s)) :=
    fun u hu i s => by
      show coordPairL (vertProj ((Ψ 1) u i (2 * π * (s / (2 * π))))) = _
      rw [Canon.CurveFamily.two_pi_mul_div, hΨ.event u hu 1]
  have hheight : ∀ u ∈ E, ∀ i s,
      (Canon.CurveFamily.ofLinks hΘ).height i (u, s / (2 * π)) = Φ u i s 2 ∧
      (Canon.CurveFamily.ofLinks hΘ').height i (u, s / (2 * π)) = Φ' u i s 2 := fun u hu i s => by
    show (Ψ 1) u i (2 * π * (s / (2 * π))) 2 = _ ∧ (Ψ' 1) u i (2 * π * (s / (2 * π))) 2 = _
    rw [Canon.CurveFamily.two_pi_mul_div, hΨ.event u hu 1,
      hΨ'.event u hu 1]
    exact ⟨rfl, rfl⟩
  have hgerm : ∀ u ∈ E, ∀ i s, vertProj (Φ u i s) = x u →
      (fun q : ℝ × ℝ => vertProj ((Ψ 1) q.1 i q.2)) =ᶠ[𝓝 (u, s)] fun q => vertProj (Φ q.1 i q.2) :=
    fun u hu i s hs => (hΨ.germ u hu i s hs).fun_comp vertProj
  have hsame : ∀ u ∈ E, (fun l q => vertProj ((Ψ 1) u l q)) = fun l q => vertProj (Φ u l q) :=
    fun u hu => by rw [hΨ.event u hu 1]
  -- the events
  have hcon : ∀ u, u ∈ E → u ∉ P → ∀ δ > 0, ∃ t t', u - δ < t ∧ t < u ∧ u < t' ∧ t' < u + δ ∧
      Canon.LinkCobordism.HasContact S.toSlab S'.toSlab he t t' := fun u hu hp δ hδ => by
    obtain ⟨i, j, s, t, h, o, hx, ρ, hw⟩ := hT2 u hu hp
    have hA := Canon.CurveFamily.isTangencyAt_ofLinks hΘ
      (h.congr_germ (hsame u hu) (hgerm u hu i s hx) (hgerm u hu j t (h.eq.symm.trans hx)))
    have hp₀ := (hplane u hu i s).trans (congrArg coordPairL hx)
    have hd := hrests u hu
    rw [← hp₀] at hd hw
    refine Canon.LinkCobordism.exists_hasContact hslice hslice' he (hE u hu) hA
      (Canon.CurveFamily.isWindowed_ofLinks_congr (hΨ.event u hu 1) hw) hd.1 hd.2 (hFgen' u hu)
      ?_ hδ
    exact o.imp
      (fun o => ⟨(hheight u hu j t).1.trans_lt (o.1.trans_eq (hheight u hu i s).1.symm),
        (hheight u hu i s).2.trans_lt (o.2.trans_eq (hheight u hu j t).2.symm)⟩)
      fun o => ⟨(hheight u hu i s).1.trans_lt (o.1.trans_eq (hheight u hu j t).1.symm),
        (hheight u hu j t).2.trans_lt (o.2.trans_eq (hheight u hu i s).2.symm)⟩
  have hps : ∀ u ∈ P, ∀ δ > 0, ∃ t t', u - δ < t ∧ t < u ∧ u < t' ∧ t' < u + δ ∧
      Canon.LinkCobordism.HasPassage S.toSlab S'.toSlab he t t' := fun u hp δ hδ => by
    have hu : u ∈ E := by simp [E, hp]
    obtain ⟨i, j, k, s, t, w, h, o₁, o₂, o₃, o₄, hx, ρ, hw⟩ := hT3 u hu hp
    have hxj := h.eq₁₂.symm.trans hx
    have hA := Canon.CurveFamily.isTripleAt_ofLinks hΘ
      (h.congr_germ (hsame u hu) (hgerm u hu i s hx) (hgerm u hu j t hxj)
        (hgerm u hu k w (h.eq₂₃.symm.trans hxj)))
      (by rw [hΨ.event u hu 1]; exact o₁)
      (by rw [hΨ.event u hu 1]; exact o₂)
    have hp₀ := (hplane u hu i s).trans (congrArg coordPairL hx)
    have hd := hrests u hu
    rw [← hp₀] at hd hw
    refine Canon.LinkCobordism.exists_hasPassage hslice hslice' he (hE u hu) hA
      (Canon.CurveFamily.isWindowed_ofLinks_congr (hΨ.event u hu 1) hw) hd.1 hd.2 (hFgen' u hu)
      ?_ ?_ hδ
    · exact (hheight u hu k w).2.trans_lt (o₃.trans_eq (hheight u hu i s).2.symm)
    · exact o₄.imp (fun o => (hheight u hu j t).2.trans_lt (o.trans_eq (hheight u hu k w).2.symm))
        fun o => (hheight u hu i s).2.trans_lt (o.trans_eq (hheight u hu j t).2.symm)
  have hout : ∀ u, u < ub ∨ ud < u → u ∉ E := fun u hu h => by
    rcases hmemE h with rfl | rfl | h
    exacts [hu.elim (lt_irrefl _) hbd.not_gt, hu.elim hbd.not_gt (lt_irrefl _),
      hu.elim (hP u h).1.not_gt (hP u h).2.not_gt]
  have hfree : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, u < ub ∨ ud < u → ∀ (D : Canon.LinkDiagram)
      (V : D.Drawing (F.link hu)),
      V.reversedCrossings (F'.link hu) (Equiv.refl (Fin n)) = ∅ := fun u hu ho D V =>
    Canon.LinkCobordism.reversedCrossings_eq_empty_of_regular hslice hslice' he
      (fun i s => by
        show (Ψ' 1) 0 i _ 2 = (Ψ 1) 0 i _ 2
        rw [(hlo 1 0 hε₁).2, (hlo 1 0 hε₁).1])
      (fun i s => by
        show (Ψ' 1) 1 i _ 2 = (Ψ 1) 1 i _ 2
        rw [(hhi 1 1 (by linarith)).2, (hhi 1 1 (by linarith)).1])
      (fun τ hτ h => hFgen τ hτ (hout τ h)) hu ho V
  obtain ⟨A₀, A₁, W₀, W₁, g, hg, hg'⟩ :=
    Canon.LinkCobordism.exists_isFormalValue_of_events_cast (F := F) (F' := F')
      ((Canon.CurveFamily.link_ofLinks hΘ _).trans (congrArg _ (hlo 1 0 hε₁).1))
      ((Canon.CurveFamily.link_ofLinks hΘ _).trans (congrArg _ (hhi 1 1 (by linarith)).1))
      ((Canon.CurveFamily.link_ofLinks hΘ' _).trans (congrArg _ (hlo 1 0 hε₁).2))
      ((Canon.CurveFamily.link_ofLinks hΘ' _).trans (congrArg _ (hhi 1 1 (by linarith)).2))
      hslice hslice' he HEq.rfl hub hbd hud hP hPe
      (fun u hu h₁ h₂ h₃ => hFgen u hu fun h => by
        rcases hmemE h with h | h | h
        exacts [h₁ h, h₂ h, h₃ h])
      (hcon ub (by simp [E]) fun h => (hP ub h).1.false)
      (hcon ud (by simp [E]) fun h => (hP ud h).2.false) hps hfree
  -- renumbering the ends
  obtain ⟨D₀, ⟨V₀⟩⟩ := exists_drawing_of_renumber e₀ hL₀ (by
    have := hFgen 0 (left_mem_Icc.2 zero_le_one) (hout 0 (.inl hub))
    rwa [Canon.CurveFamily.link_ofLinks, (hlo 1 0 hε₁).1] at this)
  obtain ⟨D₁, ⟨V₁⟩⟩ := exists_drawing_of_renumber e₁ hL₁ (by
    have := hFgen 1 (right_mem_Icc.2 zero_le_one) (hout 1 (.inr hud))
    rwa [Canon.CurveFamily.link_ofLinks, (hhi 1 1 (by linarith)).1] at this)
  let C₀ : LinkCobordism L₀ (Φ 0) := ofFamilyBetween (fun _ => Φ 0)
    (fun i => ((Φ 0).contDiff i).comp contDiff_snd) one_pos (fun _ _ => rfl) (fun _ _ => rfl) e₀
    (Equiv.refl _) hL₀ fun _ _ => rfl
  let C₁ : LinkCobordism (Φ 1) L₁ := ofFamilyBetween (fun _ => Φ 1)
    (fun i => ((Φ 1).contDiff i).comp contDiff_snd) one_pos (fun _ _ => rfl) (fun _ _ => rfl)
    (Equiv.refl _) e₁ (fun _ _ => rfl) hL₁
  obtain ⟨a, ha⟩ := C₀.toSlab.exists_isFormalValue V₀ W₀
  obtain ⟨b, hb⟩ := C₁.toSlab.exists_isFormalValue W₁ V₁
  have key : ∀ (G : ℝ → ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ → Link _ _ n)
      (U : LinkCobordism (Φ 0) (Φ 1)) (V : LinkCobordism L₀ L₁),
      (∀ i, ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 i p.2) →
      (∀ t, G 0 t = R t) → (∀ v, ∀ t < ε₁, G v t = Φ 0) → (∀ v, ∀ t > 1 - ε₁, G v t = Φ 1) →
      (∀ x t, (x, t) ∈ U.carrier ↔ x ∈ (G 1 t).carrier) →
      (∀ x t, (x, t) ∈ V.carrier ↔ x ∈ (R t).carrier) →
      V.IsotopicB (C₀.stack (U.stack C₁)) := by
    intro G R U V hG hG0 hl hh hU hV
    have hwb := fun v => And.intro (Real.smoothTransition.nonneg v) (Real.smoothTransition.le_one v)
    refine isotopicB_of_linkHomotopy
      (fun v t => G v (t + Real.smoothTransition v * (3 * t - 2))) (fun i => ?_) hε₁
      (fun v t ht => ?_) (fun v t ht => ?_) e₀ e₁ (fun i θ => ?_) (fun i θ => ?_) V _
      (fun x t => ?_) (fun x t => ?_)
    · exact (hG i).comp ((contDiff_fst.fst.prodMk (contDiff_fst.snd.add
        ((Real.smoothTransition.contDiff.comp contDiff_fst.fst).mul
          ((contDiff_const.mul contDiff_fst.snd).sub contDiff_const)))).prodMk contDiff_snd)
    · rw [hl v _ (by nlinarith [hwb v, hε₁e.2.2]), hl 0 _ (by simpa using hε₁)]
    · rw [hh v _ (by nlinarith [hwb v, hε₁e.2.2]),
        hh 0 _ (by simpa [Real.smoothTransition.zero] using hε₁)]
    · rw [hl 0 _ (by simpa [Real.smoothTransition.zero] using hε₁), hL₀]
    · rw [hh 0 _ (by simpa [Real.smoothTransition.zero] using hε₁), hL₁]
    · rw [hV, ← hG0]
      simp
    · show (t ≤ 1 / 2 ∧ x ∈ (Φ 0).carrier) ∨ (1 / 2 ≤ t ∧
        ((2 * t - 1 ≤ 1 / 2 ∧ (x, 2 * (2 * t - 1)) ∈ U.carrier) ∨
          (1 / 2 ≤ 2 * t - 1 ∧ x ∈ (Φ 1).carrier))) ↔ _
      rw [hU, Real.smoothTransition.one, one_mul, show t + (3 * t - 2) = 2 * (2 * t - 1) by ring]
      refine ⟨?_, fun h => ?_⟩
      · rintro (⟨h, hx⟩ | ⟨-, ⟨-, hx⟩ | ⟨h, hx⟩⟩)
        · rwa [hl 1 _ (by linarith)]
        · exact hx
        · rwa [hh 1 _ (by linarith)]
      rcases le_or_gt t (1 / 2) with h' | h'
      · exact .inl ⟨h', by rwa [hl 1 _ (by linarith)] at h⟩
      rcases le_or_gt (2 * t - 1) (1 / 2) with h'' | h''
      · exact .inr ⟨h'.le, .inl ⟨h'', h⟩⟩
      · exact .inr ⟨h'.le, .inr ⟨h''.le, by rwa [hh 1 _ (by linarith)] at h⟩⟩
  refine ⟨D₀, D₁, V₀, V₁, a ≫ g ≫ b, ?_, ?_⟩
  · exact (isFormalValue_stack ha (isFormalValue_stack hg hb)).of_isotopic
      (isIsotopicRelBoundary_toSlab (key Ψ Φ S T hΨ.contDiff hΨ.start (fun v t ht => (hlo v t ht).1)
        (fun v t ht => (hhi v t ht).1) hS hT))
  · exact (isFormalValue_stack ha (isFormalValue_stack hg' hb)).of_isotopic
      (isIsotopicRelBoundary_toSlab (key Ψ' Φ' S' T' hΨ'.contDiff hΨ'.start
        (fun v t ht => (hlo v t ht).2) (fun v t ht => (hhi v t ht).2) hS' hT'))

end Knot.LinkCobordism

end
