import Canon.Lemmas.HigherFusion.Ribbon.EndsComp

/-!
# The class of vertical lines

Vertical lines over a configuration, with one straightening at both faces, have the class of the
identity of its word: the two collars retract to the straightened points, which slide along the
middle line to the places of the standard strands.

## Main results

* `HigherFusion.Ribbon.IsEndsClass.eq_strands`.
-/

open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {m : ℕ} {P : PointConfig m} {M : Set (EuclideanThree × ℝ)}
  {v ν : EuclideanThree × ℝ → EuclideanThree}

/-- Moving points that are at the same places over two parameters are the same there. -/
theorem EndMoves.congr_slice {Γ Γ' : EndMoves m} {u u' : ℝ}
    (hp : ∀ i h, Γ.point i (h, u) = Γ'.point i (h, u') ∧ Γ.frame i (h, u) = Γ'.frame i (h, u'))
    (hs : ∀ i, Γ.speed i u = Γ'.speed i u') (i : Fin m) (h : ℝ) :
    Γ.point i (h, u) = Γ'.point i (h, u') ∧ Γ.velocity i (h, u) = Γ'.velocity i (h, u') ∧
      Γ.normalVector i (h, u) = Γ'.normalVector i (h, u') := by
  have key : ∀ (Δ : EndMoves m) w, HasDerivAt (fun t => Δ.point i (t, w))
      (fderiv ℝ (Δ.point i) (h, w) (1, 0)) h := fun Δ w =>
    ((Δ.point_contDiff i).differentiable (by simp) (h, w)).hasFDerivAt.comp_hasDerivAt h
      ((hasDerivAt_id h).prodMk (hasDerivAt_const h w))
  have hd := (key Γ u).congr_of_eventuallyEq (Eventually.of_forall fun t => ((hp i t).1).symm)
  refine ⟨(hp i h).1, ?_, ?_⟩
  · simp only [EndMoves.velocity, hd.unique (key Γ' u'), hs]
  · simp only [EndMoves.normalVector, (hp i h).2]

/-- Moving points at rest run vertically. -/
theorem EndMoves.velocity_of_const {Γ : EndMoves m} {u : ℝ} {i : Fin m} {c : ℝ × ℝ}
    (hc : ∀ h, Γ.point i (h, u) = c) (h : ℝ) :
    Γ.velocity i (h, u) = Γ.speed i u • toBox.symm (0, 0, 1) := by
  have key : HasDerivAt (fun t => Γ.point i (t, u)) (fderiv ℝ (Γ.point i) (h, u) (1, 0)) h :=
    ((Γ.point_contDiff i).differentiable (by simp) (h, u)).hasFDerivAt.comp_hasDerivAt h
      ((hasDerivAt_id h).prodMk (hasDerivAt_const h u))
  simp only [EndMoves.velocity, key.unique
    ((hasDerivAt_const h c).congr_of_eventuallyEq (Eventually.of_forall hc)), Prod.fst_zero,
    Prod.snd_zero]

/-- The graphs of moving points, with themselves as collars, where the points stand at the faces
on the middle line with the standard framing. -/
theorem EndMoves.isCollared_graph (Γ : EndMoves m)
    (hg : ∀ i u, ∀ h, h = 0 ∨ h = 1 → (Γ.point i (h, u)).2 = 0 ∧ Γ.frame i (h, u) = (0, -1)) :
    IsCollared (Γ.graphSet (Ioo (-1) 2)) (Γ.field Γ.velocity) (Γ.field Γ.normalVector) Γ Γ := by
  refine Γ.isRawFamily.isCollared ?_ ?_ (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun i u => hg i u 0 (.inl rfl)) (fun i u => hg i u 1 (.inr rfl))
  all_goals
    ext y
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩, h.1⟩⟩

/-- Two graphs of moving points that are at the same places over two parameters are the same
family there, with the same fields. -/
theorem EndMoves.graph_congr {Γ Γ' : EndMoves m} {u u' : ℝ}
    (hp : ∀ i h, Γ.point i (h, u) = Γ'.point i (h, u') ∧ Γ.velocity i (h, u) = Γ'.velocity i
      (h, u') ∧
      Γ.normalVector i (h, u) = Γ'.normalVector i (h, u')) (x : EuclideanThree) :
    ((x, u) ∈ Γ.graphSet (Ioo (-1) 2) ↔ (x, u') ∈ Γ'.graphSet (Ioo (-1) 2)) ∧
      ((x, u) ∈ Γ.graphSet (Ioo (-1) 2) →
        Γ'.field Γ'.velocity (x, u') = Γ.field Γ.velocity (x, u) ∧
          Γ'.field Γ'.normalVector (x, u') = Γ.field Γ.normalVector (x, u)) := by
  have hl : ∀ i h, (x, u) = Γ.lift i (h, u) ↔ (x, u') = Γ'.lift i (h, u') := fun i h => by
    simp [EndMoves.lift, (hp i h).1]
  refine ⟨and_congr_right fun _ => exists_congr fun i => hl i _, fun ⟨_, i, hi⟩ => ?_⟩
  have e : ∀ (f : Fin m → ℝ × ℝ → EuclideanThree),
      Γ.field f (x, u) = f i (height x, u) := fun f => by
    conv_lhs => rw [hi, EndMoves.field_lift]
  have e' : ∀ (f : Fin m → ℝ × ℝ → EuclideanThree),
      Γ'.field f (x, u') = f i (height x, u') := fun f => by
    conv_lhs => rw [(hl i _).1 hi, EndMoves.field_lift]
  rw [e, e', e, e']
  exact ⟨(hp i _).2.1.symm, (hp i _).2.2.symm⟩

namespace Straightening

variable (S : Straightening P)

/-- The straightened points are different, and inside the width of the box. -/
theorem base_injective : Injective S.base ∧ ∀ i, S.base i ∈ Ioo (0 : ℝ) 1 := by
  have h := fun i => (S.standard i 0 0 le_rfl).1
  refine ⟨fun i j e => S.moves.point_injective (0, 0) ?_, fun i => ?_⟩
  · simp only [h, e]
  · simpa [h] using (S.moves.point_mem i (0, 0)).1

/-- The word lists the straightened points from left to right. -/
theorem exists_ranking : ∃ σ : Fin S.word.length ≃ Fin m,
    StrictMono (fun k => S.base (σ k)) ∧ ∀ k, S.word.get k = decide (P.speed (σ k) < 0) := by
  classical
  set T := (Finset.univ : Finset (Fin m)).image fun i => toLex (S.base i, decide (P.speed i < 0))
  set L := T.sort
  have hinj : Injective fun i => toLex (S.base i, decide (P.speed i < 0)) := fun i j h =>
    S.base_injective.1 (congrArg (fun p => (ofLex p).1) h)
  have hlen : S.word.length = L.length := List.length_map _
  have hmem : ∀ k : Fin L.length, ∃ i, toLex (S.base i, decide (P.speed i < 0)) = L.get k :=
      fun k =>
    by simpa [T] using (Finset.mem_sort (s := T) (· ≤ ·)).1 (L.get_mem k)
  choose σ hσ using hmem
  have hsinj : Injective σ := fun k k' e => (Finset.sort_nodup T (· ≤ ·)).injective_get
    (by rw [← hσ k, ← hσ k', e])
  have hcard : L.length = m := by
    rw [Finset.length_sort, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨(finCongr hlen).trans (Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hsinj, by simp [hcard]⟩)), fun a b h => ?_,
    fun k => ?_⟩
  · have hlt : L.get (finCongr hlen a) < L.get (finCongr hlen b) :=
      (Finset.sortedLT_sort T).strictMono_get h
    rw [← hσ, ← hσ, Prod.Lex.toLex_lt_toLex] at hlt
    rcases hlt with hlt | ⟨e, -⟩
    · exact hlt
    · exact absurd (hsinj.eq_iff.1 (S.base_injective.1 e))
        (fun e' => h.ne (finCongr hlen |>.injective e'))
  · show S.word[(k : ℕ)] = decide (P.speed (σ (finCongr hlen k)) < 0)
    have := congrArg (fun p => (ofLex p).2) (hσ (finCongr hlen k))
    simp only [ofLex_toLex] at this
    rw [this]
    exact List.getElem_map _ ..

end Straightening

/-- **Vertical lines have the class of the identity.** -/
theorem IsEndsClass.eq_strands {S : Straightening P} {u : ℝ} {f : FramedHom S.word S.word}
    (hf : IsEndsClass M v ν S S u f) (hP : P.IsAlong (Ioo (-1) 2) M v ν) :
    f = FramedHom.strands S.word := by
  have hst : IsStill M v ν := by
    have hmem : ∀ x w w', (x, w) ∈ M → (x, w') ∈ M ∧ v (x, w') = v (x, w) ∧
        ν (x, w') = ν (x, w) := fun x w w' h => by
      have hx : height x ∈ Ioo (-1 : ℝ) 2 := hf.1.family.mem_range _ h
      obtain ⟨i, hi⟩ := (hP.1 _ hx).1 h
      have h' := (hP.1 (x, w') hx).2 ⟨i, hi⟩
      obtain ⟨a, b⟩ := hP.2 _ h hx i hi
      obtain ⟨a', b'⟩ := hP.2 _ h' hx i hi
      exact ⟨h', a'.trans a.symm, b'.trans b.symm⟩
    exact ⟨fun x w w' => ⟨fun h => (hmem x w w' h).1, fun h => (hmem x w' w h).1⟩,
      fun x w w' h => (hmem x w w' h).2.1.symm, fun x w w' h => (hmem x w w' h).2.2.symm⟩
  set st := Real.smoothTransition
  have hst' : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff
  have hst0 : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  -- the profile of the two collars
  let τ : ℝ × ℝ → ℝ := fun q => 21 * (q.1 * (1 - q.1)) - 1
  have hτ : ContDiff ℝ ∞ τ :=
    (contDiff_const.mul (contDiff_fst.mul (contDiff_const.sub contDiff_fst))).sub contDiff_const
  have hmid : ∀ h ∈ Ioo (1 / 9 : ℝ) (8 / 9), ∀ w, 1 ≤ τ (h, w) := fun h hh w => by
    simp only [τ]
    nlinarith [mul_pos (sub_pos.2 hh.1) (sub_pos.2 hh.2)]
  have hb : IsBottomFn τ :=
    ⟨fun h hh => hmid h ⟨hh.1, by linarith [hh.2]⟩, fun w => by norm_num [τ]⟩
  have ht : IsTopFn τ :=
    ⟨fun h hh => hmid h ⟨by linarith [hh.1], hh.2⟩, fun w => by norm_num [τ]⟩
  have h0 := hf.change_collars hst hτ hb hτ ht (u' := 0)
  -- the collars retract to the straightened points
  let θ : ℝ × ℝ → ℝ := fun q => (1 - st q.2) * τ (q.1, 0)
  have hθ : ContDiff ℝ ∞ θ := (contDiff_const.sub (hst'.comp contDiff_snd)).mul
    (hτ.comp (contDiff_fst.prodMk contDiff_const))
  set Γ := S.moves.comap θ hθ
  have hθ0 : ∀ h, h = 0 ∨ h = 1 → ∀ w, θ (h, w) ≤ 0 := by
    rintro h (rfl | rfl) w <;> simp only [θ, τ] <;>
      nlinarith [Real.smoothTransition.le_one w]
  have hΓ : IsCollared _ _ _ Γ Γ := Γ.isCollared_graph fun i w h hh => by
    obtain ⟨e1, e2⟩ := S.comap_standard hθ i (q := (h, w)) (hθ0 h hh w)
    exact ⟨by rw [e1], e2⟩
  have hC : IsCollared M v ν (S.moves.comap τ hτ) (S.moves.comap τ hτ) :=
    hf.1.isCollared hτ hb hτ ht S S
  have hΓ0 := S.comap_congr hτ hθ (u := 0) (u' := 0) fun h => by simp [θ, hst0]
  have hline : ∀ (i : Fin m) x, height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) →
      Γ.lift i (height x, 0) = (P.above i (height x), 0) := fun i x hx => by
    have := (S.field_fixed hτ isOpen_Ioo hmid (y := (x, 0)) hx i).1
    simpa [EndMoves.lift, (hΓ0 i (height x)).1] using this
  have h1 := hC.class_congr_mod (M' := Γ.graphSet (Ioo (-1) 2)) (v' := Γ.field Γ.velocity)
    (ν' := Γ.field Γ.normalVector) (u' := 0) h0 hΓ0 hΓ0 ?_ ?_ ?_
  rotate_left
  · intro x hx
    have hx' : height x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hP.1 (x, 0) hx']
    exact ⟨fun ⟨i, hi⟩ => ⟨hx', i, (hline i x hx).symm ▸ Prod.ext hi rfl⟩,
      fun ⟨_, i, hi⟩ => ⟨i, congrArg Prod.fst (hi.trans (hline i x hx))⟩⟩
  all_goals
    try intro x hxM hx
  · have hx' : height x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨i, hi⟩ := (hP.1 (x, 0) hx').1 hxM
    have hx'' : height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxP : ((x, 0) : EuclideanThree × ℝ) = (P.above i (height x), 0) := Prod.ext hi rfl
    have hxl : ((x, 0) : EuclideanThree × ℝ) = Γ.lift i (height x, 0) :=
      hxP.trans (hline i x hx'').symm
    have hv := ((S.field_fixed hτ isOpen_Ioo hmid (y := (x, 0)) hx'' i).2 hi).1
    have hxτ : ((x, 0) : EuclideanThree × ℝ) = (S.moves.comap τ hτ).lift i (height x, 0) :=
      hxP.trans (S.field_fixed hτ isOpen_Ioo hmid (y := (x, 0)) hx'' i).1.symm
    rw [hxτ, EndMoves.field_lift] at hv
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul, (hP.2 _ hxM hx' i hi).1, ← hv, (hΓ0 i _).2.1]
    conv_lhs => rw [hxl, EndMoves.field_lift]
  · have hx' : height x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨i, hi⟩ := (hP.1 (x, 0) hx').1 hxM
    have hx'' : height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxP : ((x, 0) : EuclideanThree × ℝ) = (P.above i (height x), 0) := Prod.ext hi rfl
    have hxl : ((x, 0) : EuclideanThree × ℝ) = Γ.lift i (height x, 0) :=
      hxP.trans (hline i x hx'').symm
    have hv := ((S.field_fixed hτ isOpen_Ioo hmid (y := (x, 0)) hx'' i).2 hi).2
    have hxτ : ((x, 0) : EuclideanThree × ℝ) = (S.moves.comap τ hτ).lift i (height x, 0) :=
      hxP.trans (S.field_fixed hτ isOpen_Ioo hmid (y := (x, 0)) hx'' i).1.symm
    rw [hxτ, EndMoves.field_lift] at hv
    refine ⟨0, ?_⟩
    rw [zero_smul, add_zero, (hP.2 _ hxM hx' i hi).2, ← hv, (hΓ0 i _).2.2]
    conv_lhs => rw [hxl, EndMoves.field_lift]
  have h2 := IsCurveClass.of_family hΓ.isBoxFamily hΓ.isFibreField hΓ.isFramingField h1
  -- the points slide to the places of the standard strands
  obtain ⟨σ, hσ, hsign⟩ := S.exists_ranking
  set W : ℝ := max 1 (S.word.length : ℝ)
  have hW : 0 < W := lt_max_of_lt_left one_pos
  let q : Fin m → ℝ := fun i => (1 / 2 + (σ.symm i : ℕ)) / W
  let p : Fin m → ℝ → ℝ := fun i w => (1 - st w) * S.base i + st w * q i
  have hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1 := fun i => by
    refine ⟨by positivity, (div_lt_one hW).2 ?_⟩
    have : ((σ.symm i : ℕ) : ℝ) + 1 ≤ (S.word.length : ℝ) := by exact_mod_cast (σ.symm i).isLt
    linarith [le_max_right (1 : ℝ) (S.word.length : ℝ)]
  have hp : ∀ w, Injective fun i => p i w := fun w => by
    have hmono : StrictMono fun k => p (σ k) w := fun a b h => by
      have h1 : S.base (σ a) < S.base (σ b) := hσ h
      have h2 : q (σ a) < q (σ b) := by
        simp only [q, Equiv.symm_apply_apply]
        exact div_lt_div_of_pos_right (by simpa using h) hW
      simp only [p]
      rcases (Real.smoothTransition.nonneg w).eq_or_lt with e | e
      · simp [st, ← e, h1]
      · nlinarith [mul_lt_mul_of_pos_left h2 e,
          mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 (Real.smoothTransition.le_one w))]
    intro i j e
    have := hmono.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using e)
    exact σ.symm.injective this
  let Δ : EndMoves m :=
    { point := fun i z => (p i z.2, 0)
      frame := fun _ _ => (0, -1)
      speed := fun i _ => P.speed i
      point_contDiff := fun i => (((contDiff_const.sub (hst'.comp contDiff_snd)).mul
        contDiff_const).add ((hst'.comp contDiff_snd).mul contDiff_const)).prodMk contDiff_const
      frame_continuous := fun _ => continuous_const
      speed_continuous := fun _ => continuous_const
      frame_ne := fun _ _ => by simp
      speed_ne := fun i _ => P.speed_ne i
      point_injective := fun z i j e => hp z.2 (congrArg Prod.fst e)
      point_mem := fun i z => by
        refine ⟨?_, by norm_num⟩
        exact convex_Ioo (0 : ℝ) 1 (S.base_injective.2 i) (hq i)
          (sub_nonneg.2 (Real.smoothTransition.le_one z.2))
          (Real.smoothTransition.nonneg z.2) (by ring) }
  have hΔ : IsCollared _ _ _ Δ Δ := Δ.isCollared_graph fun i w h _ => ⟨rfl, rfl⟩
  have hΓΔ := EndMoves.congr_slice (Γ := Γ) (Γ' := Δ) (u := 1) (u' := 0) (fun i h => by
    obtain ⟨e1, e2⟩ := S.comap_standard hθ i (q := (h, 1)) (by simp [θ, hst1])
    exact ⟨e1.trans (by simp [Δ, p, hst0]), e2⟩) fun i => S.speed_eq i 1
  have h3 := hΓ.class_congr_mod h2 hΓΔ hΓΔ (fun x _ => (EndMoves.graph_congr hΓΔ x).1)
    (fun x hx _ => ⟨1, one_pos, by rw [one_smul]; exact ((EndMoves.graph_congr hΓΔ x).2 hx).1⟩)
    fun x hx _ => ⟨0, by rw [zero_smul, add_zero]; exact ((EndMoves.graph_congr hΓΔ x).2 hx).2⟩
  have h4 := IsCurveClass.of_family hΔ.isBoxFamily hΔ.isFibreField hΔ.isFramingField h3
  -- the fields of the last member
  set C := slice (collared (Δ.graphSet (Ioo (-1) 2)) Δ Δ) 1
  have htan := hΔ.isBoxFamily.toIsCurveFamily.isTangentField_slice hΔ.isFibreField 1
  have hvel : ∀ i h, Δ.velocity i (h, 1) = P.speed i • toBox.symm (0, 0, 1) := fun i h =>
    EndMoves.velocity_of_const (Γ := Δ) (c := (p i 1, 0)) (fun _ => rfl) h
  have hC' : ∀ x, x ∈ C ↔ height x ∈ Ioo (-1 : ℝ) 2 ∧ ∃ i, toBox x = (q i, 0, height x) := by
    intro x
    have hl : ∀ i, (x, (1 : ℝ)) = Δ.lift i (height x, 1) ↔ toBox x = (q i, 0, height x) := fun i =>
      by simp [EndMoves.lift, Δ, p, hst1, ← toBox.symm_apply_eq, eq_comm]
    show (x, (1 : ℝ)) ∈ collared _ _ _ ↔ _
    simp only [collared, EndMoves.graphSet, mem_union, mem_inter_iff, mem_ofPred_eq, hl]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      exacts [h, ⟨⟨h.1, by linarith [h.2]⟩, h'⟩, ⟨⟨by linarith [h.1], h.2⟩, h'⟩]
    · rintro ⟨h, h'⟩
      rcases lt_or_ge (height x) (1 / 4) with a | a
      · exact .inr (.inl ⟨⟨h.1, a⟩, h'⟩)
      rcases lt_or_ge (3 / 4) (height x) with b | b
      · exact .inr (.inr ⟨⟨b, h.2⟩, h'⟩)
      · exact .inl ⟨⟨h, h'⟩, by linarith, by linarith⟩
  have hfield : ∀ x ∈ C, ∃ i, toBox x = (q i, 0, height x) ∧
      collaredField Δ Δ (Δ.field Δ.velocity) Δ.velocity Δ.velocity (x, 1) =
        P.speed i • toBox.symm (0, 0, 1) ∧
      collaredField Δ Δ (Δ.field Δ.normalVector) Δ.normalVector Δ.normalVector (x, 1) =
        toBox.symm (0, -1, 0) := by
    intro x hx
    obtain ⟨-, i, hi⟩ := (hC' x).1 hx
    have hl : (x, (1 : ℝ)) = Δ.lift i (height x, 1) := by
      refine Prod.ext (toBox.injective ?_) rfl
      simp [EndMoves.lift, Δ, p, hst1, hi]
    refine ⟨i, hi, ?_, ?_⟩
    · simp only [collaredField, ite_self]
      rw [hl, EndMoves.field_lift, hvel]
    · simp only [collaredField, ite_self]
      rw [hl, EndMoves.field_lift]
      rfl
  -- scaled to the width of the standard strands
  have h5 := h4.rescale htan hW one_pos
  rw [mul_one, mul_one, inv_one] at h5
  have htan' : IsTangentField (boxScale W⁻¹ 1 ⁻¹' C) _ := inv_one (G := ℝ) ▸
    htan.boxScale hW.ne' one_ne_zero
  have hz : ∀ x, x ∈ boxScale W⁻¹ 1 ⁻¹' C ↔ height x ∈ Ioo (-1 : ℝ) 2 ∧
      ∃ k : Fin S.word.length, toBox x = (1 / 2 + ((k : ℕ) : ℝ), 0, height x) := fun x => by
    have hh : height (boxScale W⁻¹ 1 x) = height x := by
      rw [← toBox_snd_snd, toBox_boxScale, one_mul, toBox_snd_snd]
    rw [mem_preimage, hC', hh, toBox_boxScale, toBox_snd_snd, one_mul]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨σ.symm i, ?_⟩
      simp only [Prod.ext_iff, q] at hi
      exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hW.ne') (hi.1.trans (div_eq_inv_mul _ _)))
        (Prod.ext hi.2.1 (toBox_snd_snd x))
    · rintro ⟨k, hk⟩
      exact ⟨σ k, by simp [hk, q, div_eq_inv_mul]⟩
  have hval : ∀ x ∈ boxScale W⁻¹ 1 ⁻¹' C, ∃ k : Fin S.word.length, toBox x =
      (1 / 2 + ((k : ℕ) : ℝ), 0, height x) ∧
      boxScale W 1 (collaredField Δ Δ (Δ.field Δ.velocity) Δ.velocity Δ.velocity
        (boxScale W⁻¹ 1 x, 1)) = P.speed (σ k) • toBox.symm (0, 0, 1) ∧
      boxScale W 1 (collaredField Δ Δ (Δ.field Δ.normalVector) Δ.normalVector Δ.normalVector
        (boxScale W⁻¹ 1 x, 1)) = toBox.symm (0, -1, 0) := by
    intro x hx
    obtain ⟨i, hi, e1, e2⟩ := hfield _ hx
    refine ⟨σ.symm i, ?_, ?_, ?_⟩
    · rw [toBox_boxScale] at hi
      simp only [Prod.ext_iff, q] at hi
      exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hW.ne') (hi.1.trans (div_eq_inv_mul _ _)))
        (Prod.ext hi.2.1 (toBox_snd_snd x))
    · rw [e1, σ.apply_symm_apply, map_smul]
      exact congrArg _ (toBox.injective (by simp [toBox_boxScale]))
    · rw [e2]
      exact toBox.injective (by simp [toBox_boxScale])
  set wv := fun x => boxScale W 1 (collaredField Δ Δ (Δ.field Δ.velocity) Δ.velocity Δ.velocity
    (boxScale W⁻¹ 1 x, 1))
  set wn := fun x => boxScale W 1 (collaredField Δ Δ (Δ.field Δ.normalVector) Δ.normalVector
    Δ.normalVector (boxScale W⁻¹ 1 x, 1))
  have hS : IsFramedCurve (boxScale W⁻¹ 1 ⁻¹' C) 1 wv wn := by
    refine ⟨htan', (continuousOn_const (c := toBox.symm ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))).congr fun x
        hx => ?_,
      fun x hx _ t => ?_, fun x hx _ => ?_⟩ <;> obtain ⟨k, -, e1, e2⟩ := hval x hx
    · exact e2
    · show wn x ≠ t • wv x
      rw [show wv x = _ from e1, show wn x = _ from e2]
      intro h
      have := congrArg (fun z => toBox z) h
      simp at this
    · refine ⟨e2, ?_⟩
      rw [show wv x = _ from e1, map_smul, ← toBox_snd_snd, toBox.apply_symm_apply]
      simpa using P.speed_ne (σ k)
  have hT : IsPresentation (FramedTangleB.strands S.word) (boxScale W⁻¹ 1 ⁻¹' C) W 1 wv wn := by
    have harc : ∀ (k : Fin S.word.length) t, t ∈ Icc (0 : ℝ) 1 →
        let x := toBox.symm (Curve.strand (1 / 2 + (k : ℕ)) 1 (S.word.get k) t)
        x ∈ boxScale W⁻¹ 1 ⁻¹' C ∧ wv x = P.speed (σ k) • toBox.symm (0, 0, 1) ∧
          wn x = toBox.symm (0, -1, 0) := by
      intro k t ht x
      have hh : height x ∈ Icc (0 : ℝ) 1 := by
        rw [← toBox_snd_snd, toBox.apply_symm_apply]
        cases S.word.get k <;> simp [ht.1, ht.2]
      have hx : x ∈ boxScale W⁻¹ 1 ⁻¹' C := (hz x).2 ⟨⟨by linarith [hh.1], by linarith [hh.2]⟩, k,
        Prod.ext (by simp [x]) (Prod.ext (by simp [x]) (toBox_snd_snd x))⟩
      obtain ⟨k', hk', e1, e2⟩ := hval x hx
      obtain rfl : k' = k := by
        have := congrArg Prod.fst hk'
        simp [x] at this
        exact (Fin.ext this).symm
      exact ⟨hx, e1, e2⟩
    refine ⟨rfl, rfl, ?_, fun k t ht => ?_, fun j => j.elim0, fun k t ht y hy r e => ?_,
      fun j => j.elim0⟩
    · show (⋃ k : Fin S.word.length, Curve.strand _ _ _ '' Icc 0 1) ∪ (⋃ j : Fin 0, range _) = _
      have hnone : ∀ c : Fin 0 → ℝ → ℝ × ℝ × ℝ, (⋃ j, range (c j)) = ∅ := fun c => iUnion_of_empty _
      rw [hnone, union_empty]
      refine Subset.antisymm (iUnion_subset fun k => image_subset_iff.2 fun t ht =>
        ⟨_, ⟨(harc k t ht).1, ?_⟩, toBox.apply_symm_apply _⟩) ?_
      · rw [mem_preimage, ← toBox_snd_snd, toBox.apply_symm_apply]
        cases S.word.get k <;> simp [ht.1, ht.2]
      · rintro _ ⟨x, ⟨hx, hh⟩, rfl⟩
        obtain ⟨k, hk, -⟩ := hval x hx
        refine mem_iUnion.2 ⟨k, if S.word.get k then 1 - height x else height x, ?_, ?_⟩
        · split_ifs <;> constructor <;> linarith [hh.1, hh.2]
        · rw [hk]
          cases S.word.get k <;> simp [Curve.strand]
    · show 0 < ⟪toBox.symm (deriv (Curve.strand _ _ _) t), wv (toBox.symm (Curve.strand _ _ _ t))⟫
      rw [(harc k t ht).2.1, Curve.deriv_strand, hsign, real_inner_smul_right]
      have hn : ⟪toBox.symm ((0 : ℝ), (0 : ℝ), (1 : ℝ)), toBox.symm ((0 : ℝ), (0 : ℝ), (1 : ℝ))⟫ =
          1 := by
        rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_three, toBox]
      rcases lt_or_gt_of_ne (P.speed_ne (σ k)) with h | h
      · simp only [h, decide_true, if_true]
        rw [show ((0 : ℝ), (0 : ℝ), -(1 : ℝ)) = -((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_neg,
          inner_neg_left, hn]
        linarith
      · simp only [decide_eq_false h.le.not_gt, Bool.false_eq_true, if_false, hn]
        linarith
    · rw [show toBox (wn (toBox.symm ((FramedTangleB.strands S.word).arc k t))) =
        ((0 : ℝ), -1, 0) by
          show toBox (wn (toBox.symm (Curve.strand _ _ _ t))) = _
          rw [(harc k t ht).2.2, toBox.apply_symm_apply]] at hy
      change y ∈ segment ℝ ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) (0, -1, 0) at hy
      rw [segment_same, mem_singleton_iff] at hy
      exact Curve.blackboard_ne_smul_deriv_strand _ _ _ t r (hy ▸ e)
  exact (hT.isClassOf hS h5).eq (FramedHom.isClassOf_mk _ _)

end HigherFusion.Ribbon
