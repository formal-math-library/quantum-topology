/-
The cobordisms of the saddles of a pair of like parallels as columns.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ExactColumns
import Canon.Lasagna.SphereProduct.Proofs.Exchange.CoverShell
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Disc
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The columns of two saddles

One saddle joins two like parallels, another one ends at the two parallels, one of them reversed.
Over the disc under both, each of the two cobordisms is an elementary column.

## Main results

* `StatementNotions.LikePair.IsSaddleDisc.eventually_isElementaryColumn`: the two columns.
-/

open scoped Topology Manifold
open Set Filter Real Canon Lasagna Lasagna.CableBraid Metric
open Canon.LinkCobordism

noncomputable section

namespace StatementNotions.LikePair

variable {m : ℕ} {W : Winding m} {ε κ r b : ℝ} {j : Fin m} {c : ℝ × ℝ}
variable {n n₀ n₁ : ℕ} {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L'}
  {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A cobordism with the points of a set that stands still, and of a tube at places that change over
a part of the plane only, rests outside this part. -/
theorem mem_carrier_iff_of_moving {i : Fin n} {S : Knot.LinkCobordism L₀ L₁}
    {R : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {E : ℝ → ℝ × ℂ → Prop} {K : Set (ℝ × ℝ)}
    (hS : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ Knot.stereoInv (Knot.mirrorMap x) ∈ R ∨
      ∃ p, E t p ∧ T i p = Knot.mirrorMap x)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, E t p → E u p ∨ (T i p 0, T i p 1) ∈ K)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : (x 0, x 1) ∉ K) : (x, t) ∈ S.carrier ↔ (x, u) ∈ S.carrier := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier →
      (x, u) ∈ S.carrier := by
    intro t ht u hu h
    rw [hS x t ht] at h
    rw [hS x u hu]
    refine h.imp_right fun ⟨p, hp, e⟩ => ⟨p, (hE t ht u hu p hp).resolve_right fun h => hx ?_, e⟩
    rwa [e] at h
  exact ⟨key t ht u hu, key u hu t ht⟩

/-- **A saddle over the disc** that rests outside half of it is an elementary column. -/
theorem IsSaddleDisc.isElementaryColumn {X V V' : DrawnRecord}
    (hD : IsSaddleDisc W ε j b κ X.link.toPeriodOne c r) {S : Knot.LinkCobordism V.link V'.link}
    (hV : IsSmallDisc V.link.toPeriodOne c r) (hV' : IsSmallDisc V'.link.toPeriodOne c r)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3),
      (x 0, x 1) ∉ roundDisc c (r / 2) → ((x, t) ∈ S.carrier ↔ x ∈ X.link.carrier))
    {p : SpaceTime} (hp : IsOneSaddle S.toSlab p) (hpc : shadowPoint p = c) :
    S.toSlab.IsElementaryColumn c r 0 1 (-1) := by
  have hr := hD.pos
  refine isElementaryColumn_of_saddle V.frame.toDrawing V'.frame.toDrawing hr
    (K := roundDisc c (r / 2)) ?_ (fun x hx => ?_) X.frame.toDrawing.generic (fun t ht x hx => ?_)
    hD.rim hV hV' hp ?_
  · exact isClosed_le (by fun_prop) continuous_const
  · refine (show _ ≤ (r / 2) ^ 2 from hx).trans_lt ?_
    gcongr
    linarith
  · rw [Knot.Link.image_toPeriodOne, ← hrest t ht x hx]
    exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
  · rw [hpc]
    simp [roundDisc]
    positivity

/-- The disc is small for a link with reversed components. -/
theorem isSmallDisc_reorient {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsSmallDisc L.toPeriodOne c r) (a : Fin n → Bool) :
    IsSmallDisc (L.reorient a).toPeriodOne c r := by
  have hs := shadow_toPeriodOne_reorient L a
  have hc := curve_toPeriodOne_reorient L a
  obtain ⟨x, hx⟩ := h.exists_place
  refine ⟨⟨x, fun i s j u h1 h2 h3 => (hs i s).trans (hx _ _ _ _ (hs i s ▸ h1)
    ((hs i s).symm.trans (h2.trans (hs j u))) fun e =>
      h3 ((hc i s).trans (e.trans (hc j u).symm)))⟩, fun i => ?_⟩
  obtain ⟨s, hs'⟩ := h.leaves i
  exact ⟨Knot.Link.flip (a i) s, fun h' => hs' (by
    rw [← Knot.Link.flip_flip (a i) s]
    exact hs i _ ▸ h')⟩

/-- **The columns of the two saddles.**  For all narrow saddles over the disc the cobordism that
joins the two parallels and the one that ends at the parallels, some components reversed, are
elementary columns. -/
theorem IsSaddleDisc.eventually_isElementaryColumn {X : DrawnRecord}
    (hD : IsSaddleDisc W ε j b κ X.link.toPeriodOne c r) (d A : ℝ) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
    ∀ {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T : Knot.Tube L'},
      IsTurned W ε j b d A T →
      (∀ {q : Fin m → ℕ} {Y : DrawnRecord} {S : Knot.LinkCobordism X.link Y.link} {t₀ : ℝ},
        IsSmallDisc Y.link.toPeriodOne c r →
        (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ Knot.stereoInv (Knot.mirrorMap x) ∈
          coverLevel T.toSphere (q, 0) j (saddleCover s b d A) t) →
        IsOneSaddle S.toSlab (Knot.mirrorMap (T j (b, 7 / 12)), t₀) →
          S.toSlab.IsElementaryColumn c r 0 1 (-1)) ∧
      ∀ {Z : DrawnRecord} {a : Fin X.frame.n → Bool} {f : ℝ → ℝ}
        {S : Knot.LinkCobordism Z.link (X.flipRecord a).link} {t₀ : ℝ}
        {R : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}, (∀ t, f t ∈ Icc (0 : ℝ) 1) →
        IsSmallDisc Z.link.toPeriodOne c r →
        (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ Knot.stereoInv (Knot.mirrorMap x) ∈ R ∨
          ∃ θ y : ℝ, Knot.stereoInv (Knot.mirrorMap x) = T.toSphere j (θ, (7 / 12 + y : ℝ)) ∧
            y ^ 2 = (1 / 12) ^ 2 * (1 - f t * bump s b θ)) →
        IsOneSaddle S.toSlab (Knot.mirrorMap (T j (b, 7 / 12)), t₀) →
          S.toSlab.IsElementaryColumn c r 0 1 (-1) := by
  filter_upwards [eventually_mem_roundDisc W ε j b d A (half_pos hD.pos),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs hs2 L' T hT
  have hs1 : s < 1 := by linarith [hs2.2]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  replace hs := hs hT
  rw [hD.centre] at hs
  have hcentre : ∀ t₀ : ℝ, shadowPoint (Knot.mirrorMap (T j (b, 7 / 12)), t₀) = c := fun t₀ => by
    rw [← hD.centre, hT.self b _ (by norm_num), sub_self, mul_zero, add_zero]
    rfl
  refine ⟨fun {q Y S t₀} hY hS hp => ?_, fun {Z a f S t₀ R} hf hZ hS hp => ?_⟩
  · refine hD.isElementaryColumn hD.small hY (fun t ht x hx => ?_) hp (hcentre t₀)
    obtain ⟨δ, hδ, hbot⟩ := S.bottom'
    rw [← (hbot 0 hδ).1]
    refine mem_carrier_iff_of_moving (T := T) (i := j)
      (R := {p | ∃ a : Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ)), a.1 ≠ j ∧
        ∃ θ, p = T.toSphere a.1 (θ, a.point)})
      (E := fun t p => (p.2 - 7 / 12) ^ 2 = saddleCover s b d A (t, p.1)) (fun x t ht =>
        (hS x t ht).trans (or_congr_right (a := ∃ a : Strand _, _ ∧ _) ⟨fun ⟨θ, z, h, e⟩ =>
          ⟨(θ, z), h, (Knot.stereoInv_injective e).symm⟩, fun ⟨p, h, e⟩ =>
            ⟨p.1, p.2, h, congrArg Knot.stereoInv e.symm⟩⟩)) (fun t _ u _ p hp => ?_) ht h0 hx
    by_cases hb : bump s b p.1 = 0
    · left
      rw [hp, saddleCover, saddleCover, hb]
      simp
    · exact .inr (hs p.1 p.2 hb (.inl ⟨t, hp⟩))
  · refine hD.isElementaryColumn hZ (isSmallDisc_reorient hD.small a) (fun t ht x hx => ?_) hp
      (hcentre t₀)
    obtain ⟨δ, hδ, htop⟩ := S.top'
    rw [← Knot.Link.carrier_reorient X.link a, ← show _ ↔ x ∈ (X.link.reorient a).carrier from
      (htop 1 (by linarith)).1 x]
    refine mem_carrier_iff_of_moving (T := T) (i := j) (E := fun t p =>
      ∃ y : ℝ, p.2 = (7 / 12 + y : ℝ) ∧ y ^ 2 = (1 / 12) ^ 2 * (1 - f t * bump s b p.1))
      (fun x t ht => (hS x t ht).trans (or_congr_right ⟨fun ⟨θ, y, e, h⟩ =>
          ⟨(θ, (7 / 12 + y : ℝ)), ⟨y, rfl, h⟩, (Knot.stereoInv_injective e).symm⟩,
            fun ⟨p, ⟨y, hy, h⟩, e⟩ => ⟨p.1, y, by rw [← hy]; exact congrArg Knot.stereoInv e.symm,
              h⟩⟩)) (fun t _ u _ p ⟨y, hy, hp⟩ => ?_) ht h1 hx
    by_cases hb : bump s b p.1 = 0
    · refine .inl ⟨y, hy, ?_⟩
      rw [hp, hb]
      ring
    · refine .inr (hs p.1 p.2 hb (.inr ⟨y, by rw [hy]; push_cast; rfl, ?_⟩))
      rw [hp]
      nlinarith [mul_nonneg (hf t).1 (bump_nonneg hs2.1 hs1 b p.1)]

end StatementNotions.LikePair
