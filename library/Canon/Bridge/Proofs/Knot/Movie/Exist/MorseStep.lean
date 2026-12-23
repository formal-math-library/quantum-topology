import Canon.Bridge.Proofs.Knot.Movie.Exist.EventStep
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.HandleWindow

/-!
# Morse events as births, deaths and saddles

After isotopies of a short window about a Morse event the surface lies at a constant height over
a disc about the origin, rests outside a smaller one and is still at two times on the two sides of
the event. The stretch between them is then, between any frames, the elementary cobordism of a
birth, a death or a saddle, a death only at a local maximum of the time. So a Morse event has
an event step for every closed property, and one away from local maxima also for every property
closed under the movies without deaths.

## Main results

* `Canon.LinkCobordism.HoldsBetween.of_extremum`, `Canon.LinkCobordism.HoldsBetween.of_saddle`.
* `Canon.LinkCobordism.hasEventStep_of_isNondegenerateCriticalPoint`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.LinkCobordism

open _root_.Knot (IsMovieClosed MoveKind)

variable {L₀ L₁ : Link} {T T₁ T₂ : LinkCobordism L₀ L₁}
  {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X) (G : Knot.Frame Y),
    Knot.LinkCobordism F.link G.link → Prop} {deaths : Prop}
  {t a b ε r c L : ℝ} {w θ : ℝ → ℝ}

/-- A slowly changing bounded function has one fixed value, on either side of which it is
beyond the argument. -/
theorem exists_balance {f : ℝ → ℝ} {L M : ℝ} (hL : L < 1)
    (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) (hM : ∀ a, |f a| ≤ M) :
    ∃ u, ∀ c, (c < u ↔ c < f c) ∧ (c = u ↔ c = f c) ∧ (u < c ↔ f c < c) := by
  have hmono : StrictMono fun a => a - f a := fun a b hab => by
    have h := hf b a
    rw [abs_of_pos (sub_pos.2 hab)] at h
    have := mul_lt_mul_of_pos_right hL (sub_pos.2 hab)
    show a - f a < b - f b
    linarith [le_abs_self (f b - f a)]
  have hcont : Continuous fun a => a - f a :=
    continuous_id.sub (LipschitzWith.of_dist_le' (K := L) fun a b => by
      simpa [Real.dist_eq] using hf a b).continuous
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ)) hcont
    ⟨-M, by linarith [neg_le_of_abs_le (hM (-M))]⟩ ⟨M, by linarith [le_of_abs_le (hM M)]⟩
  replace hu : u - f u = 0 := hu
  refine ⟨u, fun c => ⟨?_, ?_, ?_⟩⟩
  · rw [← hmono.lt_iff_lt (a := c) (b := u)]
    simp only [hu, sub_neg]
  · rw [← hmono.injective.eq_iff (a := c) (b := u)]
    simp only [hu, sub_eq_zero]
  · rw [← hmono.lt_iff_lt (a := u) (b := c)]
    simp only [hu, sub_pos]

/-- The times of a stretch, seen from the unit interval, lie on the sides of a time. -/
theorem time_lt_and_lt (hab : a < b) (t s : ℝ) :
    (s < (t - a) / (b - a) → a + s * (b - a) < t) ∧
      ((t - a) / (b - a) < s → t < a + s * (b - a)) := by
  rw [lt_div_iff₀ (sub_pos.2 hab), div_lt_iff₀ (sub_pos.2 hab)]
  constructor <;> intro h <;> linarith

/-- The levels of a cobordism between frames that has the surface of a part. -/
theorem IsPart.mem_iff_of_sameFrames {n₀ n₁ : ℕ}
    {A₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {A₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
    {S : Knot.LinkCobordism A₀ A₁} {E : Knot.LinkCobordism F.link G.link}
    (hS : S.toSlab.IsPart T a b) (hab : a < b) (hE : Knot.LinkCobordism.SameFrames S E) :
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (x, s) ∈ E.carrier ↔ (x, a + s * (b - a)) ∈ T.carrier) ∧
      ∀ x, x ∈ F.link.carrier ↔ (x, a) ∈ T.carrier := by
  have h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (x, s) ∈ E.carrier ↔ (x, a + s * (b - a)) ∈ T.carrier :=
    fun s hs x => by
      rw [← hE.carrier_eq, ← hS.mem_iff hab.ne hs]
      exact ⟨fun h => ⟨h, hs⟩, fun h => h.1⟩
  refine ⟨h, fun x => ?_⟩
  obtain ⟨ε₀, hε₀, hb⟩ := E.bottom'
  simpa using ((hb 0 hε₀).1 x).symm.trans (h 0 ⟨le_rfl, zero_le_one⟩ x)

/-- A stretch over which the surface lies at one height over a disc, with levels of an extremum,
and rests outside holds every closed property: it is a birth or, with levels of a maximum, a
death. -/
theorem HoldsBetween.of_extremum (hP : IsMovieClosed P deaths) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hd : σ = -1 → deaths)
    (hr : 0 < r) (hε : 0 < ε) (hεr : 12 * ε ≤ r ^ 2) (hεL : 2 * ε * L < 1) (hL : 0 ≤ L)
    (hw : ∀ a, w a ∈ Icc (0 : ℝ) 1) (hwL : ∀ a b, |w a - w b| ≤ L * |a - b|)
    (hw1 : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1) (hw0 : ∀ a, r ^ 2 / 2 ≤ a → w a = 0)
    (ht : t ∈ Ioo a b)
    (hθ : ∀ τ ∈ Icc a b,
      θ τ ∈ Icc (0 : ℝ) (2 * ε) ∧ (τ < t → θ τ < ε) ∧ (t < τ → ε < θ τ))
    (hrest : ∀ τ ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 3), r ^ 2 / 2 ≤ y 0 ^ 2 + y 1 ^ 2 →
      ((y, τ) ∈ T.carrier ↔ (y, a) ∈ T.carrier))
    (hshape : ∀ τ ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 3), y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 →
      ((y, τ) ∈ T.carrier ↔
        y 2 = c ∧ w (y 0 ^ 2 + y 1 ^ 2) * θ τ = σ * y 0 ^ 2 + σ * y 1 ^ 2 + ε)) :
    T.HoldsBetween P a b := by
  intro n₀ n₁ A₀ A₁ S hS X Y F G E hE
  have hab : 0 < b - a := sub_pos.2 (ht.1.trans ht.2)
  obtain ⟨hlev, hF⟩ := hS.mem_iff_of_sameFrames (ht.1.trans ht.2) hE
  let T₀ : ℝ → ℝ := fun s => a + s * (b - a)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, T₀ s ∈ Icc a b := fun s hs =>
    IsPart.mem_Icc_of_mem_Icc (ht.1.trans ht.2).le hs
  -- the squared radius of the circle
  have hex : ∀ s : Icc (0 : ℝ) 1, ∃ u, ∀ q,
      (q < u ↔ q < σ * (w q * θ (T₀ s) - ε)) ∧ (q = u ↔ q = σ * (w q * θ (T₀ s) - ε)) ∧
        (u < q ↔ σ * (w q * θ (T₀ s) - ε) < q) := fun s => by
    obtain ⟨h0, h2⟩ := (hθ _ (hmem _ s.2)).1
    have hone : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    refine exists_balance (L := θ (T₀ s) * L) (M := 3 * ε) (by nlinarith) (fun p q => ?_)
      fun p => ?_
    · rw [show σ * (w p * θ (T₀ s) - ε) - σ * (w q * θ (T₀ s) - ε) =
        σ * θ (T₀ s) * (w p - w q) by ring, abs_mul, abs_mul, hone, one_mul, abs_of_nonneg h0,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (hwL p q) h0
    · obtain ⟨w0, w1⟩ := hw p
      rw [abs_mul, hone, one_mul, abs_le]
      constructor <;> nlinarith
  choose u hu using hex
  classical
  let ρ : ℝ → ℝ := fun s => if hs : s ∈ Icc (0 : ℝ) 1 then u ⟨s, hs⟩ else 0
  have hρ : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ρ s = u ⟨s, hs⟩ := fun s hs => dif_pos hs
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖Diagram.vertProj x - 0‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Diagram.vertProj,
      Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))]
  have hcyl : ∀ x : EuclideanSpace ℝ (Fin 3),
      x ∈ Knot.vertCylinder (Metric.closedBall 0 r) ↔ x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 := fun x => by
    rw [← hnorm, sq_le_sq₀ (norm_nonneg _) hr.le]
    simp [Knot.vertCylinder]
  have hout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ Knot.vertCylinder (Metric.closedBall 0 r) →
      ((x, s) ∈ E.carrier ↔ x ∈ F.link.carrier) := fun s hs x hx => by
    rw [hlev s hs, hF]
    exact hrest _ (hmem s hs) x (by rw [hcyl, not_le] at hx; linarith [sq_nonneg r])
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ Knot.vertCylinder (Metric.closedBall 0 r) →
      ((x, s) ∈ E.carrier ↔ x 2 = c ∧ ‖Diagram.vertProj x - 0‖ ^ 2 = ρ s) := fun s hs x hx => by
    rw [hlev s hs, hshape _ (hmem s hs) x ((hcyl x).1 hx), hnorm, hρ s hs, (hu ⟨s, hs⟩ _).2.1]
    refine and_congr_right fun _ => ?_
    rcases hσ with rfl | rfl <;> constructor <;> intro e <;> linarith
  have hτ : (t - a) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 ht.1) hab, (div_lt_one hab).2 (by linarith [ht.2])⟩
  have hside : ∀ s ∈ Icc (0 : ℝ) 1, (s < (t - a) / (b - a) → θ (T₀ s) < ε) ∧
      ((t - a) / (b - a) < s → ε < θ (T₀ s)) := fun s hs =>
    have h := time_lt_and_lt (ht.1.trans ht.2) t s
    ⟨fun e => (hθ _ (hmem s hs)).2.1 (h.1 e), fun e => (hθ _ (hmem s hs)).2.2 (h.2 e)⟩
  -- the sign and the size of the squared radius
  have hzero : w 0 = 1 := hw1 0 le_rfl (by positivity)
  have hrim : w (r ^ 2) = 0 := hw0 _ (by linarith [sq_nonneg r])
  have hsign : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), (0 < ρ s ↔ 0 < σ * (θ (T₀ s) - ε)) ∧
      (ρ s < 0 ↔ σ * (θ (T₀ s) - ε) < 0) ∧ ρ s < r ^ 2 := fun s hs => by
    obtain ⟨h1, -, h3⟩ := hu ⟨s, hs⟩ 0
    rw [hzero, one_mul, ← hρ s hs] at h1 h3
    refine ⟨h1, h3, ?_⟩
    rw [hρ s hs, (hu ⟨s, hs⟩ _).2.2, hrim]
    rcases hσ with rfl | rfl <;> linarith
  rcases hσ with rfl | rfl
  · refine hP.step (s := (MoveKind.birth,
      fun d d' => F.dartPoint d = G.dartPoint d' ∧ SameRay ℝ (F.dartDir d) (G.dartDir d'),
      fun j j' => range (F.diagram (F.loop j)) = range (G.diagram (G.loop j')),
      fun j d' => (range (F.diagram (F.loop j)) ∩ G.strand d').Nonempty,
      fun d j' => (F.strand d ∩ range (G.diagram (G.loop j'))).Nonempty)) ?_
      (fun h => nomatch h) (fun h => nomatch h)
    show Knot.IsBirthStep F G E _
    refine ⟨0, r, c, _, ρ, hr, hτ.1, hτ.2, hout, hin, fun s hs => ?_,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    obtain ⟨hpos, hneg, hlt⟩ := hsign s hs
    exact ⟨fun h => hneg.2 (by linarith [(hside s hs).1 h]),
      fun h => ⟨hpos.2 (by linarith [(hside s hs).2 h]), hlt⟩⟩
  · refine hP.step (s := (MoveKind.death,
      fun d d' => F.dartPoint d = G.dartPoint d' ∧ SameRay ℝ (F.dartDir d) (G.dartDir d'),
      fun j j' => range (F.diagram (F.loop j)) = range (G.diagram (G.loop j')),
      fun j d' => (range (F.diagram (F.loop j)) ∩ G.strand d').Nonempty,
      fun d j' => (F.strand d ∩ range (G.diagram (G.loop j'))).Nonempty)) ?_
      (fun _ => hd rfl) (fun h => nomatch h)
    show Knot.IsDeathStep F G E _
    refine ⟨0, r, c, _, ρ, hr, hτ.1, hτ.2, hout, hin, fun s hs => ?_,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    obtain ⟨hpos, hneg, hlt⟩ := hsign s hs
    exact ⟨fun h => ⟨hpos.2 (by linarith [(hside s hs).1 h]), hlt⟩,
      fun h => hneg.2 (by linarith [(hside s hs).2 h])⟩

/-- A stretch over which the surface lies at one height over a disc, with levels of a saddle,
and rests outside holds every closed property: it is a saddle over the inscribed square. -/
theorem HoldsBetween.of_saddle (hP : IsMovieClosed P deaths)
    (hr : 0 < r) (hε : 0 < ε) (hεr : 12 * ε ≤ r ^ 2) (hεL : 2 * ε * L < 1) (hL : 0 ≤ L)
    (hw : ∀ a, w a ∈ Icc (0 : ℝ) 1) (hwL : ∀ a b, |w a - w b| ≤ L * |a - b|)
    (hw1 : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1) (hw0 : ∀ a, r ^ 2 / 2 ≤ a → w a = 0)
    (ht : t ∈ Ioo a b)
    (hθ : ∀ τ ∈ Icc a b,
      θ τ ∈ Icc (0 : ℝ) (2 * ε) ∧ (τ < t → θ τ < ε) ∧ (t < τ → ε < θ τ))
    (hrest : ∀ τ ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 3), r ^ 2 / 2 ≤ y 0 ^ 2 + y 1 ^ 2 →
      ((y, τ) ∈ T.carrier ↔ (y, a) ∈ T.carrier))
    (hshape : ∀ τ ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 3), y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 →
      ((y, τ) ∈ T.carrier ↔
        y 2 = c ∧ w (y 0 ^ 2 + y 1 ^ 2) * θ τ = y 0 ^ 2 - y 1 ^ 2 + ε)) :
    T.HoldsBetween P a b := by
  intro n₀ n₁ A₀ A₁ S hS X Y F G E hE
  have hab : 0 < b - a := sub_pos.2 (ht.1.trans ht.2)
  obtain ⟨hlev, hF⟩ := hS.mem_iff_of_sameFrames (ht.1.trans ht.2) hE
  let T₀ : ℝ → ℝ := fun s => a + s * (b - a)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, T₀ s ∈ Icc a b := fun s hs =>
    IsPart.mem_Icc_of_mem_Icc (ht.1.trans ht.2).le hs
  obtain ⟨k, hk, hk2⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 2 = r ^ 2 / 2 :=
    ⟨r / Real.sqrt 2, by positivity, by rw [div_pow, Real.sq_sqrt (by norm_num)]⟩
  have hk0 : k ≠ 0 := hk.ne'
  let e := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) k hk0).toAffineEquiv
  have he : ∀ z i, e z i = k * z i := fun z i => rfl
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 3),
      x ∈ Knot.vertCylinder (e '' Knot.unitSquare) ↔ |x 0| ≤ k ∧ |x 1| ≤ k := fun x => by
    have hv : ∀ i : Fin 2, |k⁻¹ * Diagram.vertProj x i| ≤ 1 ↔ |Diagram.vertProj x i| ≤ k :=
      fun i => by rw [abs_mul, abs_inv, abs_of_pos hk, inv_mul_le_one₀ hk]
    constructor
    · rintro ⟨z, ⟨h0, h1⟩, hz⟩
      have e0 : x 0 = k * z 0 := ((congrArg (· 0) hz).symm.trans (he z 0) :)
      have e1 : x 1 = k * z 1 := ((congrArg (· 1) hz).symm.trans (he z 1) :)
      rw [e0, e1, abs_mul, abs_mul, abs_of_pos hk]
      constructor <;> nlinarith
    · rintro ⟨h0, h1⟩
      refine ⟨k⁻¹ • Diagram.vertProj x, ⟨(hv 0).2 h0, (hv 1).2 h1⟩, ?_⟩
      exact smul_inv_smul₀ hk0 _
  -- the square of the first coordinate along each line across the square
  have hex : ∀ (s : Icc (0 : ℝ) 1) (y : ℝ), ∃ v, ∀ q,
      (q < v ↔ q < y ^ 2 - ε + w (max q 0 + y ^ 2) * θ (T₀ s)) ∧
      (q = v ↔ q = y ^ 2 - ε + w (max q 0 + y ^ 2) * θ (T₀ s)) ∧
        (v < q ↔ y ^ 2 - ε + w (max q 0 + y ^ 2) * θ (T₀ s) < q) := fun s y => by
    obtain ⟨h0, h2⟩ := (hθ _ (hmem _ s.2)).1
    refine exists_balance (L := θ (T₀ s) * L) (M := y ^ 2 + 3 * ε) (by nlinarith) (fun p q => ?_)
      fun p => ?_
    · rw [add_sub_add_left_eq_sub, ← sub_mul, mul_comm, abs_mul, abs_of_nonneg h0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hwL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)) h0
      rw [add_sub_add_right_eq_sub]
      exact abs_max_sub_max_le_abs p q 0
    · obtain ⟨w0, w1⟩ := hw (max p 0 + y ^ 2)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg y]
  choose v hv using hex
  classical
  let γ : ℝ → ℝ → ℝ := fun q s => if hs : s ∈ Icc (0 : ℝ) 1 then v ⟨s, hs⟩ (k * q) / k ^ 2 else 0
  have hγ : ∀ q s (hs : s ∈ Icc (0 : ℝ) 1), γ q s = v ⟨s, hs⟩ (k * q) / k ^ 2 :=
    fun q s hs => dif_pos hs
  have hout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ Knot.vertCylinder (e '' Knot.unitSquare) →
      ((x, s) ∈ E.carrier ↔ x ∈ F.link.carrier) := fun s hs x hx => by
    rw [hlev s hs, hF]
    refine hrest _ (hmem s hs) x ?_
    rw [hsq, not_and_or, not_le, not_le] at hx
    rcases hx with h | h <;> nlinarith [sq_abs (x 0), sq_abs (x 1)]
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ Knot.vertCylinder (e '' Knot.unitSquare) →
      ((x, s) ∈ E.carrier ↔
        x 2 = c ∧ ∃ z, e z = Diagram.vertProj x ∧ z 0 ^ 2 = γ (z 1) s) := fun s hs x hx => by
    obtain ⟨h0, h1⟩ := (hsq x).1 hx
    rw [hlev s hs, hshape _ (hmem s hs) x
      (by nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)])]
    refine and_congr_right fun _ => ?_
    have key : ∀ z, e z = Diagram.vertProj x →
        (z 0 ^ 2 = γ (z 1) s ↔ x 0 ^ 2 = v ⟨s, hs⟩ (x 1)) := fun z hz => by
      have e0 : x 0 = k * z 0 := ((congrArg (· 0) hz).symm.trans (he z 0) :)
      have e1 : x 1 = k * z 1 := ((congrArg (· 1) hz).symm.trans (he z 1) :)
      rw [hγ _ _ hs, ← e1, eq_div_iff (by positivity), e0, mul_pow, mul_comm]
    have hval := (hv ⟨s, hs⟩ (x 1) (x 0 ^ 2)).2.1
    rw [max_eq_left (sq_nonneg _)] at hval
    constructor
    · intro h
      obtain ⟨z, -, hz⟩ := hx
      exact ⟨z, hz, (key z hz).2 (hval.2 (by simp only [T₀] at h ⊢; linarith))⟩
    · rintro ⟨z, hz, hz2⟩
      have := hval.1 ((key z hz).1 hz2)
      simp only [T₀] at this ⊢
      linarith
  -- the profile has the sign of the squared second coordinate less its limit
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun q => q + w q * θ (T₀ s) := fun s hs p q hpq => by
    obtain ⟨h0, h2⟩ := (hθ _ (hmem _ hs)).1
    have h := mul_le_mul_of_nonneg_left (hwL p q) h0
    rw [abs_sub_comm p q, abs_of_pos (sub_pos.2 hpq), ← mul_assoc] at h
    have h3 := mul_lt_mul_of_pos_right
      (show θ (T₀ s) * L < 1 by nlinarith) (sub_pos.2 hpq)
    show p + w p * θ (T₀ s) < q + w q * θ (T₀ s)
    nlinarith [le_abs_self (w p - w q)]
  have hsign : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ q,
      (0 < γ q s ↔ ε < (k * q) ^ 2 + w ((k * q) ^ 2) * θ (T₀ s)) ∧
      (γ q s < 0 ↔ (k * q) ^ 2 + w ((k * q) ^ 2) * θ (T₀ s) < ε) ∧
      (γ q s = 0 ↔ (k * q) ^ 2 + w ((k * q) ^ 2) * θ (T₀ s) = ε) := fun s hs q => by
    obtain ⟨h1, h2, h3⟩ := hv ⟨s, hs⟩ (k * q) 0
    simp only [max_self, zero_add] at h1 h2 h3
    have hk' : 0 < k ^ 2 := pow_pos hk 2
    rw [hγ q s hs, div_pos_iff_of_pos_right hk', div_lt_iff₀ hk', zero_mul, div_eq_zero_iff,
      or_iff_left hk'.ne']
    refine ⟨h1.trans ?_, h3.trans ?_, eq_comm.trans (h2.trans ?_)⟩ <;>
      constructor <;> intro h <;> linarith
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (-1 : ℝ) 1, γ q s < 1 := fun s hs q hq => by
    rw [hγ q s hs, div_lt_one (pow_pos hk 2), (hv ⟨s, hs⟩ (k * q) (k ^ 2)).2.2]
    have hq2 : (k * q) ^ 2 ≤ k ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg k) ((sq_le_one_iff_abs_le_one q).2 (abs_le.2 hq))
    rw [max_eq_left (sq_nonneg k), hw0 _ (by linarith [sq_nonneg (k * q)]), zero_mul]
    linarith
  have hside : ∀ s ∈ Icc (0 : ℝ) 1, (s < (t - a) / (b - a) → θ (T₀ s) < ε) ∧
      ((t - a) / (b - a) < s → ε < θ (T₀ s)) := fun s hs =>
    have h := time_lt_and_lt (ht.1.trans ht.2) t s
    ⟨fun e => (hθ _ (hmem s hs)).2.1 (h.1 e), fun e => (hθ _ (hmem s hs)).2.2 (h.2 e)⟩
  have hthrough : ∀ s ∈ Icc (0 : ℝ) 1, ε < θ (T₀ s) → Knot.IsThroughProfile fun q => γ q s :=
    fun s hs h q _ => (hsign s hs q).1.2 <| by
      have h1 := (hmono s hs).monotone (sq_nonneg (k * q))
      simp only [hw1 0 le_rfl (by positivity), one_mul, zero_add] at h1
      linarith
  have hcut : ∀ s ∈ Icc (0 : ℝ) 1, θ (T₀ s) < ε → Knot.IsCutProfile fun q => γ q s :=
    fun s hs h => by
      set m := Real.sqrt (ε - θ (T₀ s))
      have hm : 0 < m := Real.sqrt_pos.2 (sub_pos.2 h)
      have hm2 : m ^ 2 = ε - θ (T₀ s) := Real.sq_sqrt (sub_pos.2 h).le
      have hmk : m / k < 1 := (div_lt_one hk).2 <| abs_lt_of_sq_lt_sq' (by
        linarith [(hθ _ (hmem s hs)).1.1, sq_pos_of_pos hr]) hk.le |>.2
      refine ⟨-(m / k), m / k, by linarith, by linarith [div_pos hm hk], hmk, fun q _ => ?_⟩
      have hbal : m ^ 2 + w (m ^ 2) * θ (T₀ s) = ε := by
        rw [hw1 _ (sq_nonneg m) (by linarith [(hθ _ (hmem s hs)).1.1]), one_mul, hm2]
        ring
      rw [(hsign s hs q).2.1, (hsign s hs q).2.2, ← hbal]
      refine ⟨((hmono s hs).lt_iff_lt).trans ?_, ((hmono s hs).injective.eq_iff).trans ?_⟩
      · rw [sq_lt_sq, abs_of_pos hm, abs_mul, abs_of_pos hk, ← lt_div_iff₀' hk, abs_lt]
      · rw [sq_eq_sq_iff_eq_or_eq_neg, ← neg_div, eq_div_iff hk0, eq_div_iff hk0, mul_comm q k,
          or_comm]
  refine hP.step (s := (MoveKind.saddle,
      fun d d' => F.dartPoint d = G.dartPoint d' ∧ SameRay ℝ (F.dartDir d) (G.dartDir d'),
      fun j j' => range (F.diagram (F.loop j)) = range (G.diagram (G.loop j')),
      fun j d' => (range (F.diagram (F.loop j)) ∩ G.strand d').Nonempty,
      fun d j' => (F.strand d ∩ range (G.diagram (G.loop j'))).Nonempty)) ?_
    (fun h => nomatch h) (fun h => nomatch h)
  show Knot.IsSaddleStep F G E _
  exact ⟨e, c, (t - a) / (b - a), γ, div_pos (sub_pos.2 ht.1) hab,
    (div_lt_one hab).2 (by linarith [ht.2]), hout, hin, hlt,
    Or.inr fun s hs => ⟨fun h => hcut s hs ((hside s hs).1 h),
      fun h => hthrough s hs ((hside s hs).2 h)⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- An isotopy of a window that moves the points vertically by a function of their places in the
plane, in the middle of the window by the whole of it. -/
theorem exists_heightWindow {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) {δ δ₀ : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ < δ₀) :
    ∃ F, IsWindowIsotopy (t - δ₀) (t + δ₀) F ∧ (∀ z, shadowPoint (F 1 z) = shadowPoint z) ∧
      ∀ x τ, |τ - t| ≤ δ → (F 1).symm (x, τ) =
        (x - g (x 0, x 1) • EuclideanSpace.single 2 1, τ) := by
  let χ : ContDiffBump t := ⟨δ, δ₀, hδ, hδ₀⟩
  let d : ℝ → SpaceTime → SpaceTime := fun s z =>
    ((s * χ z.2 * g (z.1 0, z.1 1)) • EuclideanSpace.single 2 1, 0)
  have hd : ∀ s s' z, d s (z + d s' z) = d s z := fun s s' z => by simp [d]
  have hd' : ∀ s s' z, d s (z - d s' z) = d s z := fun s s' z => by simp [d]
  let F : ℝ → SpaceTime ≃ SpaceTime := fun s =>
    { toFun := fun z => z + d s z
      invFun := fun z => z - d s z
      left_inv := fun z => by simp only [hd, add_sub_cancel_right]
      right_inv := fun z => by simp only [hd', sub_add_cancel] }
  have hds : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => d q.1 q.2 :=
    (((contDiff_fst.mul (χ.contDiff.comp contDiff_snd.snd)).mul
      (hg.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd.fst).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd.fst)))).smul
      contDiff_const).prodMk contDiff_const
  refine ⟨F, ⟨contDiff_snd.add hds, contDiff_snd.sub hds, Equiv.ext fun z => by simp [F, d],
    fun s z => by simp [F, d], fun s z hz => ?_⟩, fun z => by simp [F, d, shadowPoint],
    fun x τ hτ => ?_⟩
  · have h0 : χ z.2 = 0 := χ.zero_of_le_dist (by
      rw [Real.dist_eq]
      simp only [mem_Ioo, not_and, not_lt] at hz
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      linarith [hz (by linarith [hlt.1])])
    simp [F, d, h0]
  · have h1 : χ τ = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hτ)
    simp [F, d, h1]

/-- Frames are carried along by two maps one after the other. -/
theorem isPositiveFrame_trans {e f : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e)
    (hf : Differentiable ℝ f)
    (h : ∀ p u v, T.IsPositiveFrame p u v →
      T₁.IsPositiveFrame (e p) (fderiv ℝ e p u) (fderiv ℝ e p v))
    (h' : ∀ p u v, T₁.IsPositiveFrame p u v →
      T₂.IsPositiveFrame (f p) (fderiv ℝ f p u) (fderiv ℝ f p v)) (p u v : SpaceTime)
    (hp : T.IsPositiveFrame p u v) :
    T₂.IsPositiveFrame (e.trans f p) (fderiv ℝ (e.trans f) p u) (fderiv ℝ (e.trans f) p v) := by
  have := h' _ _ _ (h p u v hp)
  rw [Equiv.coe_trans, fderiv_comp p (hf _) (he _)]
  exact this

/-- A Morse event of a surface has an event step for every closed property; for one that is not
asked of deaths, if no point at the time of the event is a local maximum of the time. -/
theorem hasEventStep_of_isNondegenerateCriticalPoint (hP : IsMovieClosed P deaths) {p : SpaceTime}
    (hcrit : T.IsNondegenerateCriticalPoint p) (hvert : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p)
    (hgen : T.IsGenericOver p.2 {shadowPoint p}ᶜ)
    (hmax : ∀ q ∈ T.carrier, q.2 = p.2 →
      IsLocalMaxOn (fun z : SpaceTime => z.2) T.carrier q → deaths) : T.HasEventStep P p.2 := by
  intro η hη
  obtain ⟨F₁, T₁, σ, σ', r, δ, δ₀, h, hδ, hδδ₀, hδ₀η, h0, h1, hF₁, hT₁, hfr₁, hsig, hr, hh,
    hform, hgen₀, hgen₁⟩ := exists_morseWindow hcrit hvert halone hgen hη
  set t := p.2
  have hd : ∀ {F : ℝ → SpaceTime ≃ SpaceTime} {u v : ℝ}, IsWindowIsotopy u v F →
      Differentiable ℝ (F 1) ∧ Differentiable ℝ (F 1).symm := fun hF =>
    ⟨(contDiff_apply_one hF.contDiff).differentiable (by simp),
      (contDiff_symm_apply_one hF.contDiff_symm).differentiable (by simp)⟩
  -- levels of a maximum come from a local maximum of the time
  have hdσ : σ = -1 → deaths := fun e => by
    have e' : σ' = -1 := by
      rcases hsig with ⟨e₁, -⟩ | ⟨-, e₂⟩ | ⟨e₁, -⟩
      exacts [by linarith, e₂, by linarith]
    subst e e'
    obtain ⟨q, hq, hqe⟩ : (!₂[(0 : ℝ), 0, h (0, 0)], t) ∈ F₁ 1 '' T.carrier :=
      hT₁ ▸ (hform _ t (by simpa using hδ.le) (by simpa using sq_nonneg r)).2 ⟨by simp, by simp⟩
    have hqt : q.2 = t := by rw [← hF₁.snd_eq 1 q, hqe]
    refine hmax q hq hqt ?_
    have hc : Continuous (F₁ 1) := (contDiff_apply_one hF₁.contDiff).continuous
    show ∀ᶠ z in 𝓝[T.carrier] q, z.2 ≤ q.2
    have hev : ∀ᶠ z in 𝓝 q, |(F₁ 1 z).2 - t| < δ ∧
        (F₁ 1 z).1 0 ^ 2 + (F₁ 1 z).1 1 ^ 2 < r ^ 2 := by
      refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_ |>.and
        (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_) <;>
        rw [hqe] <;> simp [hδ, hr]
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzT
    obtain ⟨-, hz2⟩ := (hform (F₁ 1 z).1 (F₁ 1 z).2 hz.1.le hz.2.le).1
      (hT₁ ▸ mem_image_of_mem _ hzT)
    rw [hqt, ← hF₁.snd_eq 1 z]
    linarith [sq_nonneg ((F₁ 1 z).1 0), sq_nonneg ((F₁ 1 z).1 1)]
  -- one height over the disc
  obtain ⟨F₂, hF₂, hsh₂, hval₂⟩ := exists_heightWindow
    (g := fun v => h 0 - h v) (contDiff_const.sub hh) t hδ hδδ₀
  obtain ⟨T₂, hT₂, hfr₂⟩ := hF₂.exists_image h0 h1 T₁
  have hgen₂ : ∀ τ U, T₁.IsGenericOver τ U → T₂.IsGenericOver τ U := fun τ U hg => by
    simpa using hg.image (hd hF₂).1 (hd hF₂).2 (hF₂.snd_eq 1) (g := Equiv.refl (ℝ × ℝ))
      differentiable_id differentiable_id (fun z _ => hsh₂ z) hT₂
  have hform₂ : T₂.HasMorseForm t σ σ' r δ fun _ => h 0 := fun y τ hτ hy => by
    rw [hT₂, mem_image_equiv, hval₂ y τ hτ, hform _ τ hτ (by simpa using hy)]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    intro _
    constructor <;> intro e <;> linarith
  -- a window that freezes the outside
  obtain ⟨w, L, -, hw, hw1, hw0, hwL, ε₀, hε₀, hfr⟩ := hform₂.exists_frozenWindow
    contDiff_const hr hδ (by linarith) (by linarith) (hgen₂ _ _ hgen₀)
    fun τ hne hτ => hgen₂ _ _ (hgen₁ τ hne (hτ.trans hδδ₀.le))
  obtain ⟨ε, hε, hεε₀, hεδ, hεr, hεL⟩ : ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ 6 * ε ≤ δ ∧ 12 * ε ≤ r ^ 2 ∧
      2 * ε * |L| < 1 := by
    refine ⟨min ε₀ (min (δ / 6) (min (r ^ 2 / 12) (1 / (2 * |L| + 1) / 2))), by positivity,
      min_le_left _ _, ?_, ?_, ?_⟩
    · linarith [((min_le_right _ _).trans (min_le_left _ _) :
        min ε₀ (min (δ / 6) (min (r ^ 2 / 12) (1 / (2 * |L| + 1) / 2))) ≤ δ / 6)]
    · linarith [((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) :
        min ε₀ (min (δ / 6) (min (r ^ 2 / 12) (1 / (2 * |L| + 1) / 2))) ≤ r ^ 2 / 12)]
    · have h' : min ε₀ (min (δ / 6) (min (r ^ 2 / 12) (1 / (2 * |L| + 1) / 2))) ≤
          1 / (2 * |L| + 1) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := (le_div_iff₀ (by positivity)).1 ((le_div_iff₀ two_pos).1 h')
      have hpos : 0 < min ε₀ (min (δ / 6) (min (r ^ 2 / 12) (1 / (2 * |L| + 1) / 2))) := by
        positivity
      linarith [mul_nonneg hpos.le (abs_nonneg L)]
  obtain ⟨F₃, hF₃', hfrozen⟩ := hfr ε hε hεε₀
  have hF₃ : IsWindowIsotopy (t - δ₀) (t + δ₀) F₃ := hF₃'.mono (by linarith) (by linarith)
  obtain ⟨T₃, hT₃, hfr₃⟩ := hF₃.exists_image h0 h1 T₂
  obtain ⟨hnear, -, hmix⟩ := hfrozen T₃ hT₃
  have hgen₃ : ∀ τ, τ ≠ t → |τ - t| ≤ δ₀ → T₃.IsGenericOver τ univ := fun τ hne hτ => by
    rcases le_or_gt |τ - t| (3 * ε) with e | e
    · exact hnear τ hne e
    · simpa using (hgen₂ _ _ (hgen₁ τ hne hτ)).image (hd hF₃).1 (hd hF₃).2 (hF₃.snd_eq 1)
        (g := Equiv.refl (ℝ × ℝ)) differentiable_id differentiable_id
        (fun z hz => by
          rw [hF₃'.eq_self 1 z fun hmem => by
            rw [hz, mem_Ioo] at hmem
            rw [lt_abs] at e
            rcases e with e | e <;> linarith [hmem.1, hmem.2]]
          rfl) hT₃
  -- stills on both sides
  have hIcc : ∀ τ, |τ - t| ≤ δ₀ → τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    rw [abs_le] at hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  set c₁ := t - ε / 2 with hc₁
  set c₂ := t + ε / 2 with hc₂
  obtain ⟨η₁, F₄, A, hη₁, hη₁ε, hsub₁, hF₄', hstill₁⟩ := T₃.exists_stillWindow
    (t := c₁) ⟨by linarith, by linarith⟩
    (hgen₃ c₁ (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩))
    (show (0 : ℝ) < ε / 4 by linarith)
  have hF₄ : IsWindowIsotopy (t - δ₀) (t + δ₀) F₄ := hF₄'.mono (by linarith) (by linarith)
  obtain ⟨Φ₁, hΦ₁⟩ := hF₄'.exists_map (L₀ := L₀) (L₁ := L₁)
    (hsub₁ (left_mem_Icc.2 (by linarith))).1 (hsub₁ (right_mem_Icc.2 (by linarith))).2
  obtain ⟨hT₄, hfr₄, -, hout₁, -⟩ := hΦ₁ T₃
  obtain ⟨hA, hgA, hlev₁⟩ := hstill₁ _ hT₄ hfr₄
  have hgen₄ : ∀ τ, τ ≠ t → |τ - t| ≤ δ₀ → (Φ₁ T₃).IsGenericOver τ univ := fun τ hne hτ => by
    by_cases hm : τ ∈ Icc (c₁ - 2 * η₁) (c₁ + 2 * η₁)
    · exact hgA τ hm
    · exact (hgen₃ τ hne hτ).congr_time (hIcc τ hτ) fun q u v hq =>
        (hout₁ q u v fun h => hm (hq ▸ Ioo_subset_Icc_self h)).symm
  obtain ⟨η₂, F₅, B, hη₂, hη₂ε, hsub₂, hF₅', hstill₂⟩ := (Φ₁ T₃).exists_stillWindow
    (t := c₂) ⟨by linarith, by linarith⟩
    (hgen₄ c₂ (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩))
    (show (0 : ℝ) < ε / 4 by linarith)
  have hF₅ : IsWindowIsotopy (t - δ₀) (t + δ₀) F₅ := hF₅'.mono (by linarith) (by linarith)
  obtain ⟨Φ₂, hΦ₂⟩ := hF₅'.exists_map (L₀ := L₀) (L₁ := L₁)
    (hsub₂ (left_mem_Icc.2 (by linarith))).1 (hsub₂ (right_mem_Icc.2 (by linarith))).2
  obtain ⟨hT₅, hfr₅, -, hout₂, -⟩ := hΦ₂ (Φ₁ T₃)
  obtain ⟨hB, hgB, hlev₂⟩ := hstill₂ _ hT₅ hfr₅
  have hwin := (((hF₁.trans hF₂).trans hF₃).trans hF₄).trans hF₅
  refine ⟨t - δ₀, c₁, c₂, t + δ₀, _, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, hwin, fun T' hT' hfr' => ?_⟩
  have hcar₅ : (Φ₂ (Φ₁ T₃)).carrier =
      ((((F₁ 1).trans (F₂ 1)).trans (F₃ 1)).trans (F₄ 1)).trans (F₅ 1) '' T.carrier := by
    rw [hT₅, hT₄, hT₃, hT₂, hT₁, image_image, image_image, image_image, image_image]
    rfl
  have h12 := hF₁.trans hF₂
  have h123 := h12.trans hF₃
  have h1234 := h123.trans hF₄
  rw [eq_of_image_eq (hd hwin).1 (hd hwin).2 hT' hcar₅ hfr'
    (isPositiveFrame_trans (hd h1234).1 (hd hF₅).1 (isPositiveFrame_trans (hd h123).1 (hd hF₄).1
      (isPositiveFrame_trans (hd h12).1 (hd hF₃).1
        (isPositiveFrame_trans (hd hF₁).1 (hd hF₂).1 hfr₁ hfr₂) hfr₃) hfr₄) hfr₅)]
  refine ⟨fun τ hτ hne => ?_, ⟨A, hA.congr (c := c₁ - ε / 4) (d := c₁ + ε / 4)
    ⟨by linarith, by linarith⟩ fun q u v hq => (hout₂ q u v fun h => ?_).symm⟩, ⟨B, hB⟩, ?_⟩
  · by_cases hm : τ ∈ Icc (c₂ - 2 * η₂) (c₂ + 2 * η₂)
    · exact hgB τ hm
    · have hτt : |τ - t| ≤ δ₀ := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hne' : τ ≠ t := fun e => hne ⟨by linarith, by linarith⟩
      exact (hgen₄ τ hne' hτt).congr_time (hIcc τ hτt) fun q u v hq =>
        (hout₂ q u v fun h => hm (hq ▸ Ioo_subset_Icc_self h)).symm
  · linarith [h.1, hq.2]
  -- the times of the slices
  choose θ₁ hθ₁ hoff₁ hmem₁ using hlev₁
  choose θ₂ hθ₂ hoff₂ hmem₂ using hlev₂
  set θ : ℝ → ℝ := fun τ => θ₁ (θ₂ τ) - t + ε with hθdef
  have hθ : ∀ τ ∈ Icc c₁ c₂,
      θ τ ∈ Icc (0 : ℝ) (2 * ε) ∧ (τ < t → θ τ < ε) ∧ (t < τ → ε < θ τ) := fun τ hτ => by
    rcases lt_or_ge τ t with hlt | hge
    · have e2 : θ₂ τ = τ := hoff₂ τ fun h => by linarith [h.1]
      have h1 := hθ₁ τ
      rw [mem_uIcc] at h1
      have : θ₁ τ ∈ Icc c₁ τ := by
        rcases h1 with ⟨l, u⟩ | ⟨l, u⟩ <;> constructor <;> linarith [hτ.1]
      simp only [hθdef, e2, mem_Icc]
      exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, fun _ => by linarith [this.2],
        fun h => absurd h hlt.asymm⟩
    · have h2 : θ₂ τ ∈ Icc τ c₂ := by
        have h2 := hθ₂ τ
        rw [mem_uIcc] at h2
        rcases h2 with ⟨l, u⟩ | ⟨l, u⟩ <;> constructor <;> linarith [hτ.2]
      have e1 : θ₁ (θ₂ τ) = θ₂ τ := hoff₁ _ fun h => by linarith [h.2, h2.1]
      simp only [hθdef, e1, mem_Icc]
      exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, fun h => absurd hge h.not_ge,
        fun _ => by linarith [h2.1]⟩
  have habs : ∀ τ ∈ Icc c₁ c₂, |θ₁ (θ₂ τ) - t| ≤ ε := fun τ hτ => by
    obtain ⟨⟨l, u⟩, -⟩ := hθ τ hτ
    simp only [hθdef] at l u
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hlevel : ∀ x τ, (x, τ) ∈ (Φ₂ (Φ₁ T₃)).carrier ↔ (x, θ₁ (θ₂ τ)) ∈ T₃.carrier :=
    fun x τ => (hmem₂ τ x).trans (hmem₁ _ x)
  have hrest : ∀ τ ∈ Icc c₁ c₂, ∀ y : EuclideanSpace ℝ (Fin 3), r ^ 2 / 2 ≤ y 0 ^ 2 + y 1 ^ 2 →
      ((y, τ) ∈ (Φ₂ (Φ₁ T₃)).carrier ↔ (y, c₁) ∈ (Φ₂ (Φ₁ T₃)).carrier) := fun τ hτ y hy => by
    rw [hlevel, hlevel, hmix y _ (habs τ hτ), hmix y _ (habs c₁ ⟨le_rfl, by linarith⟩),
      hw0 _ hy]
    simp
  have hshape : ∀ τ ∈ Icc c₁ c₂, ∀ y : EuclideanSpace ℝ (Fin 3), y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 →
      ((y, τ) ∈ (Φ₂ (Φ₁ T₃)).carrier ↔
        y 2 = h 0 ∧ w (y 0 ^ 2 + y 1 ^ 2) * θ τ = σ * y 0 ^ 2 + σ' * y 1 ^ 2 + ε) :=
    fun τ hτ y hy => by
      obtain ⟨w0, w1⟩ := hw (y 0 ^ 2 + y 1 ^ 2)
      obtain ⟨h2, h3⟩ := abs_le.1 (habs τ hτ)
      rw [hlevel, hmix y _ (habs τ hτ),
        hform₂ y _ (abs_le.2 ⟨by nlinarith, by nlinarith⟩) hy]
      refine and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩ <;>
        simp only [hθdef] at e ⊢ <;> linear_combination e
  have hwL' : ∀ a b, |w a - w b| ≤ |L| * |a - b| := fun a b =>
    (hwL a b).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _))
  have htI : t ∈ Ioo c₁ c₂ := ⟨by linarith, by linarith⟩
  rcases hsig with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .of_extremum hP (.inl rfl) hdσ hr hε hεr hεL (abs_nonneg L) hw hwL' hw1 hw0 htI hθ hrest
      hshape
  · exact .of_extremum hP (.inr rfl) hdσ hr hε hεr hεL (abs_nonneg L) hw hwL' hw1 hw0 htI hθ hrest
      hshape
  · exact .of_saddle hP hr hε hεr hεL (abs_nonneg L) hw hwL' hw1 hw0 htI hθ hrest
      fun τ hτ y hy => (hshape τ hτ y hy).trans (and_congr_right fun _ =>
        ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩)

end Canon.LinkCobordism

end
