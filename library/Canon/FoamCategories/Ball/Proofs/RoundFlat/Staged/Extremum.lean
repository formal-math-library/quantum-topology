/-
A stage with one extremum: a circle born or dead in a small round disc at one height.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Basic
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Parts
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindowValue
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn

/-!
# One extremum in a small round disc

A cobordism that rests outside a small round disc and lies inside at one height as a circle, the
square of whose radius passes through zero at one time, has one critical point, a minimum or a
maximum of the time.

## Main results

* `FloerLinks.EventValues.isOneCritical_of_extremum`: **such a cobordism is a stage with one
  critical point of an extremum.**
-/

noncomputable section

open FoamCat Set GlFoam
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap MorseFlat Canon Canon.LinkCobordism

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {L₀ L₁ W : Canon.Link} {G : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r z₀ τ v : ℝ}

/-- What the slice at one time has over a disc when it is the level of the square of the
distance from the centre at one height. -/
private def IsLevelOver (G : Canon.LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r z₀ τ v : ℝ) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin 3), (y 0 - c.1) ^ 2 + (y 1 - c.2) ^ 2 ≤ r ^ 2 →
    ((y, τ) ∈ G.carrier ↔ y 2 = z₀ ∧ (y 0 - c.1) ^ 2 + (y 1 - c.2) ^ 2 = v)

/-- Below the level zero nothing is over the disc, and this is descending. -/
private theorem steady_zero (h : IsLevelOver G c r z₀ τ v) (hv : v < 0) :
    G.IsSteadilyDescendingOver τ c r 0 := by
  refine ⟨0, ∅, fun i => i.elim0, rfl,
    ⟨fun i => i.elim0, ?_, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0⟩
  refine (eq_empty_of_forall_notMem fun x hx => ?_).trans
    (iUnion_eq_empty.2 fun i : Fin 0 => i.elim0).symm
  obtain ⟨-, hd⟩ := (h x hx.2).1 hx.1
  nlinarith [sq_nonneg (x 0 - c.1), sq_nonneg (x 1 - c.2)]

/-- Above the level zero one circle is over the disc, and it is descending, as nothing is
vertical. -/
private theorem steady_one (h : IsLevelOver G c r z₀ τ v) (hv : 0 < v) (hvr : v ≤ r ^ 2)
    (hgen : G.IsGenericOver τ univ) : G.IsSteadilyDescendingOver τ c r 1 := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s =>
    !₂[c.1 + √v * Real.cos (2 * Real.pi * s), c.2 + √v * Real.sin (2 * Real.pi * s), z₀]
  have hsq : √v ^ 2 = v := Real.sq_sqrt hv.le
  have hγd : ∀ s, (γ s 0 - c.1) ^ 2 + (γ s 1 - c.2) ^ 2 = v := fun s => by
    simp [γ, mul_pow, hsq]
    linear_combination v * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have hmem : ∀ s, ((γ s, τ) : Canon.SpaceTime) ∈ G.carrier := fun s =>
    (h _ (by rw [hγd]; exact hvr)).2 ⟨by simp [γ], hγd s⟩
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, γ s = γ u →
      s = u ∨ s = 0 ∧ u = 1 ∨ s = 1 ∧ u = 0 := fun s hs u hu he => by
    have e0 : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * u) := by
      simpa [γ, (Real.sqrt_pos.2 hv).ne'] using congrArg (fun x => x 0) he
    have e1 : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * u) := by
      simpa [γ, (Real.sqrt_pos.2 hv).ne'] using congrArg (fun x => x 1) he
    have hone : Real.cos (2 * Real.pi * (s - u)) = 1 := by
      rw [mul_sub, Real.cos_sub, e0, e1]
      linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hone
    have hsu : s - u = k := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (hk.symm.trans (mul_comm _ _))
    have h₁ : (k : ℝ) ≤ 1 := by linarith [hs.2, hu.1]
    have h₂ : (-1 : ℝ) ≤ k := by linarith [hs.1, hu.2]
    have h₁' : k ≤ 1 := by exact_mod_cast h₁
    have h₂' : -1 ≤ k := by exact_mod_cast h₂
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · push_cast at hsu
      exact .inr (.inl ⟨by linarith [hs.1, hu.2], by linarith [hs.1, hu.2]⟩)
    · exact .inl (by simpa [sub_eq_zero] using hsu)
    · push_cast at hsu
      exact .inr (.inr ⟨by linarith [hs.2, hu.1], by linarith [hs.2, hu.1]⟩)
  refine ⟨1, Finset.univ, fun _ => γ, rfl, ⟨fun _ => ?_, ?_, fun i j s hs u hu he => ?_,
    fun _ _ => ?_, fun i hi => absurd (Finset.mem_univ i) hi, fun i j s hs u hu hij hsh hne => ?_⟩,
    fun i s hs => .inl ((hgen.1 _ ⟨hmem s, rfl, mem_univ _⟩).2)⟩
  · exact Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))
  · refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨hz, hd⟩ := (h x hx.2).1 hx.1
      set w : ℂ := ⟨x 0 - c.1, x 1 - c.2⟩
      have hw : ‖w‖ = √v := by rw [Complex.norm_eq_sqrt_sq_add_sq, hd]
      have hcos : √v * Real.cos w.arg = x 0 - c.1 := by rw [← hw, Complex.norm_mul_cos_arg]
      have hsin : √v * Real.sin w.arg = x 1 - c.2 := by rw [← hw, Complex.norm_mul_sin_arg]
      refine mem_iUnion.2 ⟨0, Int.fract (w.arg / (2 * Real.pi)),
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      have hfr : 2 * Real.pi * Int.fract (w.arg / (2 * Real.pi)) =
          w.arg - ⌊w.arg / (2 * Real.pi)⌋ * (2 * Real.pi) := by
        rw [Int.fract]
        field_simp
      simp only [γ, hfr, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, hcos, hsin]
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [hz]
    · obtain ⟨-, s, -, rfl⟩ := mem_iUnion.1 hx
      exact ⟨hmem s, (hγd s).trans_le hvr⟩
  · exact ⟨Subsingleton.elim i j, (hinj s hs u hu he).imp_right fun h' => ⟨Finset.mem_univ i, h'⟩⟩
  · refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [γ]
  · obtain ⟨e0, e1⟩ := Prod.mk.inj hsh
    refine absurd (PiLp.ext fun k => ?_) hne
    fin_cases k
    exacts [e0, e1, by simp [γ]]

/-- A level has no crossings. -/
private theorem isEmpty_crossings (h : IsLevelOver G c r z₀ τ v) (hW : G.IsSliceAt τ W) {m : ℕ}
    {e : Fin m → PictureEnd} {U : VirtualTangleDiagram m} {point : Fin U.numCrossings → ℝ × ℝ}
    {ends : Fin U.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hU : W.IsFilling (.disc c r) e U point ends circle) : IsEmpty (Fin U.numCrossings) :=
  hU.isEmpty_crossings fun i s j u hd he => by
    have hht : ∀ i s, W.shadow i s ∈ Canon.roundDisc c r → W.curve i s 2 = z₀ := fun i s hd =>
      ((h _ hd).1 (hW.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩))).1
    refine PiLp.ext fun k => ?_
    fin_cases k
    exacts [congrArg Prod.fst he, congrArg Prod.snd he,
      (hht i s hd).trans (hht j u (he ▸ hd)).symm]

/-- Below the level zero there is no circle. -/
private theorem numFreeCircles_zero (h : IsLevelOver G c r z₀ τ v) (hv : v < 0)
    (hW : G.IsSliceAt τ W) {m : ℕ} {e : Fin m → PictureEnd} {U : VirtualTangleDiagram m}
    {point : Fin U.numCrossings → ℝ × ℝ} {ends : Fin U.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hU : W.IsFilling (.disc c r) e U point ends circle) : U.numFreeCircles = 0 :=
  Nat.le_zero.1 ((steady_zero h hv).isDescendingOver.numFreeCircles_le hW hU)

/-- Above the level zero there is one circle. -/
private theorem numFreeCircles_one (h : IsLevelOver G c r z₀ τ v) (hv : 0 < v) (hvr : v ≤ r ^ 2)
    (hgen : G.IsGenericOver τ univ) (hW : G.IsSliceAt τ W) {m : ℕ} [IsEmpty (Fin m)]
    {e : Fin m → PictureEnd} {U : VirtualTangleDiagram m}
    {point : Fin U.numCrossings → ℝ × ℝ} {ends : Fin U.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hU : W.IsFilling (.disc c r) e U point ends circle) : U.numFreeCircles = 1 := by
  have := isEmpty_crossings h hW hU
  set y : EuclideanSpace ℝ (Fin 3) := !₂[c.1 + √v, c.2, z₀]
  have hy : (y 0 - c.1) ^ 2 + (y 1 - c.2) ^ 2 = v := by simp [y, Real.sq_sqrt hv.le]
  refine le_antisymm ((steady_one h hv hvr hgen).isDescendingOver.numFreeCircles_le hW hU)
    (hU.numFreeCircles_pos ⟨y, hW.1.subset ((h y (hy.trans_le hvr)).2 ⟨by simp [y], hy⟩),
      (hy.trans_le hvr :)⟩)

variable {a b σ t ε : ℝ} {φ : ℝ → ℝ}

/-- A column in which the level passes through zero at one time, rising with the sign `σ`, is a
Morse window with the tangles of an extremum. -/
private theorem window_of_levels (hcol : G.IsColumn c r a b) (hσ : σ = 1 ∨ σ = -1)
    (hlevel : ∀ τ ∈ Icc a b, IsLevelOver G c r z₀ τ (φ τ)) (hφr : ∀ τ ∈ Icc a b, φ τ < r ^ 2)
    (ht : t ∈ Ioo a b) (hsign : ∀ τ ∈ Icc a b, (τ < t → σ * φ τ < 0) ∧ (t < τ → 0 < σ * φ τ))
    (hnd : G.IsNondegenerateCriticalPoint (!₂[c.1, c.2, z₀], t))
    (honly : ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint q → q = (!₂[c.1, c.2, z₀], t)) :
    G.IsMorseWindow c r a b ∧ G.HasMorseTangles c r a b 1 ∧
      ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint q →
        IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier q ∨
          IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier q := by
  set p : Canon.SpaceTime := (!₂[c.1, c.2, z₀], t)
  have hr := hcol.radius_pos
  have hA : a ∈ Icc a b := left_mem_Icc.2 hcol.lt.le
  have hB : b ∈ Icc a b := right_mem_Icc.2 hcol.lt.le
  have hp : p ∈ G.columnPiece c r a b :=
    ⟨hnd.1.1, by simp [p, Canon.roundDisc, shadowPoint, sq_nonneg], Ioo_subset_Icc_self ht⟩
  -- nearby the time is on one side of `t`
  have hnear : ∀ᶠ q in nhdsWithin p G.carrier, 0 ≤ σ * (q.2 - t) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (((by fun_prop : Continuous fun q : Canon.SpaceTime => (q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2)
        |>.continuousAt.eventually (gt_mem_nhds
          (show (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 < r ^ 2 by simp [p, sq_pos_of_pos hr]))).and
      ((continuous_snd : Continuous fun q : Canon.SpaceTime => q.2).continuousAt.eventually
        (Ioo_mem_nhds ht.1 ht.2)))] with q hq hq'
    obtain ⟨-, hd⟩ := (hlevel q.2 (Ioo_subset_Icc_self hq'.2) q.1 hq'.1.le).1 hq
    have h0 : 0 ≤ φ q.2 := by rw [← hd]; positivity
    obtain ⟨h₁, h₂⟩ := hsign q.2 (Ioo_subset_Icc_self hq'.2)
    rcases hσ with rfl | rfl
    · by_contra hne
      nlinarith [h₁ (by linarith)]
    · by_contra hne
      nlinarith [h₂ (by linarith)]
  have hva := (hsign a hA).1 ht.1
  have hvb := (hsign b hB).2 ht.2
  have hcase : IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier p ∧ φ a < 0 ∧ 0 < φ b ∨
      IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier p ∧ 0 < φ a ∧ φ b < 0 := by
    rcases hσ with rfl | rfl
    · exact .inl ⟨hnear.mono fun q hq => show t ≤ q.2 by linarith, by linarith, by linarith⟩
    · exact .inr ⟨hnear.mono fun q hq => show q.2 ≤ t by linarith, by linarith, by linarith⟩
  refine ⟨⟨hcol.isWindow, p, hp, hnd, honly, ?_⟩, ?_, fun q hq hqc =>
    (honly q hq hqc).symm ▸ hcase.imp And.left And.left⟩
  · rcases hcase with ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩
    · exact .inl ⟨hm, steady_zero (hlevel a hA) h0,
        steady_one (hlevel b hB) h1 (hφr b hB).le hcol.generic_end⟩
    · exact .inr (.inl ⟨hm, steady_one (hlevel a hA) h0 (hφr a hA).le hcol.generic_start,
        steady_zero (hlevel b hB) h1⟩)
  intro X Y hX hY K
  have hU := K.isFilling K.discHole
  have hU' := K.isFilling' K.discHole
  have hH := K.isPiece.isHoleList K.discHole
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, ColumnCut.discHole, Fin.append_left,
      PictureHole.map]
    at hU hU' hH
  have hlist : X.link.IsRimList c r (K.hole K.discHole) := hH
  have hE : IsEmpty (Fin (K.numEnds K.discHole)) := ⟨fun j => by
    obtain ⟨i, s, hs, -⟩ := hlist.1 j
    obtain ⟨θ, -, -, hθ⟩ := hlist.2.2
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (hθ j)
    have hd : ((K.hole K.discHole j).1 0 - c.1) ^ 2 + ((K.hole K.discHole j).1 1 - c.2) ^ 2 =
        r ^ 2 := by
      rw [e₁, e₂]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ j)
    obtain ⟨-, hd'⟩ := (hlevel a hA _ hd.le).1 (hX.1.symm.subset (mem_iUnion.2 ⟨i, s, hs⟩))
    exact (hφr a hA).ne (hd'.symm.trans hd)⟩
  refine ⟨isEmpty_crossings (hlevel a hA) hX hU, isEmpty_crossings (hlevel b hB) hY hU',
    funext fun o => isEmptyElim o, .inl ⟨rfl, hE, ?_⟩⟩
  rcases hcase with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩
  · exact .inl ⟨numFreeCircles_zero (hlevel a hA) h0 hX hU,
      numFreeCircles_one (hlevel b hB) h1 (hφr b hB).le hcol.generic_end hY hU'⟩
  · exact .inr ⟨numFreeCircles_one (hlevel a hA) h0 (hφr a hA).le hcol.generic_start hX hU,
      numFreeCircles_zero (hlevel b hB) h1 hY hU'⟩

variable {V : Set (ℝ × ℝ)} {n m : ℕ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {S : Knot.LinkCobordism K L} {c' : ℝ × ℝ} {r' : ℝ}

/-- **A circle born or dead in a small round disc is a stage with one extremum**: the cobordism
rests outside the disc, and inside lies at one height with the square of the distance from the
centre a level passing through zero at one time. -/
theorem isOneCritical_of_extremum (hsub : Canon.roundDisc c' r' ⊆ interior V)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r') (ht : t ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hεr : 12 * ε ≤ r' ^ 2) {θ : ℝ → ℝ}
    (hθ : ∀ τ ∈ Icc (0 : ℝ) 1,
      θ τ ∈ Icc (0 : ℝ) (2 * ε) ∧ (τ < t → θ τ < ε) ∧ (t < τ → ε < θ τ))
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3),
      r' ^ 2 / 2 ≤ (x 0 - c'.1) ^ 2 + (x 1 - c'.2) ^ 2 → ((x, τ) ∈ S.carrier ↔ x ∈ K.carrier))
    (hshape : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y : EuclideanSpace ℝ (Fin 3),
      (y 0 - c'.1) ^ 2 + (y 1 - c'.2) ^ 2 ≤ r' ^ 2 → ((y, τ) ∈ S.carrier ↔
        y 2 = z₀ ∧ θ τ = σ * ((y 0 - c'.1) ^ 2 + (y 1 - c'.2) ^ 2) + ε))
    (hcrit : ∀ p, S.toSlab.IsCriticalPoint p → p = (!₂[c'.1, c'.2, z₀], t))
    (hnd : S.toSlab.IsNondegenerateCriticalPoint (!₂[c'.1, c'.2, z₀], t)) :
    IsOneCritical V 1 c' r' S := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨hr, hsub, ⟨√(r' ^ 2 / 2), Real.sqrt_nonneg _, ?_, fun τ hτ x hx => hrest τ hτ x ?_⟩,
    fun i s hs => absurd hs ?_, fun {L₀ L₁} G {a b} hG hcol => ?_⟩
  · rw [Real.sqrt_lt' hr]
    nlinarith
  · refine le_of_not_ge fun hle => hx (le_trans (α := ℝ) hle ?_)
    exact (Real.sq_sqrt (by positivity)).ge
  · -- nothing is over the rim
    intro hd
    have hmem : K.toPeriodOne.curve i s ∈ K.carrier := by
      rw [← Knot.Link.image_toPeriodOne]
      exact mem_iUnion.2 ⟨i, s, rfl⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    replace hd : (K.toPeriodOne.curve i s 0 - c'.1) ^ 2 + (K.toPeriodOne.curve i s 1 - c'.2) ^ 2 =
        r' ^ 2 := hd
    obtain ⟨-, he⟩ := (hshape 0 h0 _ hd.le).1 ((hrest 0 h0 _ (by nlinarith)).2 hmem)
    obtain ⟨⟨h₁, h₂⟩, -⟩ := hθ 0 h0
    rw [hd] at he
    rcases hσ with rfl | rfl <;> nlinarith
  have hab := hcol.lt
  set s : ℝ → ℝ := fun τ => (τ - a) / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  have hinv : ∀ τ, a + s τ * (b - a) = τ := fun τ => by
    simp only [s, div_mul_cancel₀ _ hba.ne', add_sub_cancel]
  have hs : ∀ τ ∈ Icc a b, s τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨div_nonneg (by linarith [hτ.1]) hba.le, (div_le_one hba).2 (by linarith [hτ.2])⟩
  have hta : a + t * (b - a) ∈ Ioo a b :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  suffices h : G.IsMorseWindow c' r' a b ∧ G.HasMorseTangles c' r' a b 1 ∧
      ∀ q ∈ G.columnPiece c' r' a b, G.IsCriticalPoint q →
        IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier q ∨
          IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier q from
    ⟨h.1, h.2.1, fun q hq hqc => .inl ⟨rfl, h.2.2 q hq hqc⟩⟩
  refine window_of_levels (φ := fun τ => σ * (θ (s τ) - ε)) hcol hσ
    (fun τ hτ y hy => ?_) (fun τ hτ => ?_) hta (fun τ hτ => ?_)
    ((isNondegenerateCriticalPoint_part_iff hG hab ht hcol.subset).1 hnd) (fun q hq hqc => ?_)
  · show _ ↔ y 2 = z₀ ∧ _ = σ * (θ (s τ) - ε)
    have e := hG.mem_iff hab.ne (hs τ hτ) (x := y)
    rw [hinv, mem_carrier_toSlab_iff S (hs τ hτ), hshape _ (hs τ hτ) y hy] at e
    rw [← e]
    exact and_congr_right fun _ => ⟨fun h => by rw [h, add_sub_cancel_right, ← mul_assoc, hσσ,
      one_mul], fun h => by rw [h, ← mul_assoc, hσσ, one_mul, sub_add_cancel]⟩
  · obtain ⟨⟨h₁, h₂⟩, -⟩ := hθ _ (hs τ hτ)
    rcases hσ with rfl | rfl <;> nlinarith
  · obtain ⟨-, h₁, h₂⟩ := hθ _ (hs τ hτ)
    rw [← mul_assoc, hσσ, one_mul]
    exact ⟨fun h => sub_neg.2 (h₁ ((div_lt_iff₀ hba).2 (by linarith))),
      fun h => sub_pos.2 (h₂ ((lt_div_iff₀ hba).2 (by linarith)))⟩
  · obtain ⟨u, -, hu, hu'⟩ := exists_isCriticalPoint_part hG hcol hqc hq.2.2
    obtain ⟨hx, rfl⟩ := Prod.mk.inj (hcrit _ hu')
    exact Prod.ext hx hu

end FloerLinks.EventValues

end
