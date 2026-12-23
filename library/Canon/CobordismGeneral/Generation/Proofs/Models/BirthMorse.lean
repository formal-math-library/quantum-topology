import Canon.CobordismGeneral.Generation.Proofs.Forms.Morse
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthCritical
import Canon.CobordismGeneral.Generation.Proofs.Models.FramingCoordinates

/-!
# Models of births where the profile is concave are Morse cells

Where the profile of a model of a birth is concave, the second derivative of the last time is
negative on the span of the framing and positive orthogonally to it.  So in coordinates whose
first ones are the products with the vectors of the framing the families have the Morse form of
the upper index.

## Main results

* `CobordismGeneral.Generation.fderiv_fderiv_comp_linear`: the second derivative along a linear map.
* `CobordismGeneral.Generation.IsProfileModel.morseFormPart_birth`: the form.
-/

open Set Filter Function Matrix Canon Canon.Bordism CobordismLow
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

/-! ### The form at a concave point -/

section Form

variable {n kk : ℕ} (B : FramingSpace kk n) {z : Fin kk} (hz : (z : ℕ) + 1 = kk) {a : ℝ}
  (ha : a < 0) {v : Coord n}

include hz ha in
/-- On the span the form of a concave fold is negative. -/
theorem birthForm_neg_of_fixed (hv : frameProjection B.1 v = v) (h0 : v ≠ 0) :
    a * ((B.1 z ⬝ᵥ v) * (B.1 z ⬝ᵥ v)) +
      (modelBilin (kk - 1) B.1 v v + modelBilin (kk - 1) B.1 v v) < 0 := by
  obtain ⟨i, hi⟩ : ∃ i, B.1 i ⬝ᵥ v ≠ 0 := by
    by_contra! hall
    exact h0 (hv.symm.trans (frameProjection_eq_zero_of_rows (funext hall)))
  set s := ∑ i : Fin kk, if (i : ℕ) < kk - 1 then (B.1 i ⬝ᵥ v) * (B.1 i ⬝ᵥ v) else 0 with hs
  have hm : modelBilin (kk - 1) B.1 v v = -s := by
    rw [modelBilin_apply, hv, sub_self, zero_dotProduct, zero_sub]
  have hterm : ∀ j : Fin kk, 0 ≤ if (j : ℕ) < kk - 1 then (B.1 j ⬝ᵥ v) * (B.1 j ⬝ᵥ v) else 0 :=
    fun j ↦ by split_ifs <;> simp [mul_self_nonneg]
  rw [hm]
  rcases (Nat.le_sub_one_of_lt i.2).eq_or_lt with e | hlt
  · obtain rfl : i = z := Fin.ext (by omega)
    nlinarith [mul_neg_of_neg_of_pos ha (mul_self_pos.2 hi),
      (Finset.sum_nonneg fun j _ ↦ hterm j : 0 ≤ s)]
  · have : 0 < s := Finset.sum_pos' (fun j _ ↦ hterm j)
      ⟨i, Finset.mem_univ _, by rw [if_pos hlt]; exact mul_self_pos.2 hi⟩
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le (mul_self_nonneg (B.1 z ⬝ᵥ v))]

/-- Orthogonally to the framing the form of a fold is positive. -/
theorem birthForm_pos_of_rows (hv : ∀ i, B.1 i ⬝ᵥ v = 0) (h0 : v ≠ 0) (a : ℝ) (z : Fin kk) :
    0 < a * ((B.1 z ⬝ᵥ v) * (B.1 z ⬝ᵥ v)) +
      (modelBilin (kk - 1) B.1 v v + modelBilin (kk - 1) B.1 v v) := by
  have hP : frameProjection B.1 v = 0 := frameProjection_eq_zero_of_rows (funext hv)
  have hs : 0 < v ⬝ᵥ v := CriticalData.dotProduct_self_pos h0
  simp [modelBilin_apply, hP, hv, hs]

end Form

/-- The second derivative of a function composed with a linear map. -/
theorem fderiv_fderiv_comp_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} (hf : ContDiff ℝ 2 f) (L : E →L[ℝ] F)
    (x v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ L)) x v w = fderiv ℝ (fderiv ℝ f) (L x) (L v) (L w) := by
  have h₁ : fderiv ℝ (f ∘ L) = fun y ↦ (fderiv ℝ f (L y)).comp L := funext fun y ↦ by
    rw [fderiv_comp y (hf.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  have h₂ : HasFDerivAt (fun y ↦ (fderiv ℝ f (L y)).comp L)
      ((((ContinuousLinearMap.compL ℝ E F ℝ).flip L).comp
        (fderiv ℝ (fderiv ℝ f) (L x))).comp L) x :=
    (((ContinuousLinearMap.compL ℝ E F ℝ).flip L).hasFDerivAt.comp (L x)
      ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero _).hasFDerivAt).comp x
        L.hasFDerivAt
  rw [h₁, h₂.fderiv]
  rfl

/-- The last time of a model of a birth is smooth along fibres. -/
theorem isSmoothAlongFibres_birthLast {j kk : ℕ} {P : Type} [TopologicalSpace P]
    (B : C(P, FramingSpace kk (j + 2))) {G : ℝ × P → ℝ} (hG : IsSmoothAlongFibres G univ) :
    IsSmoothAlongFibres
      (fun q ↦ profileLast (timedRows B) (foldProfile j G) (modelForm B (kk - 1)) q) univ :=
  IsSmoothAlongFibres.congr
    ((isSmoothAlongFibres_profileTimes (L := timedRows B) (B := modelForm B (kk - 1))
      (isSmoothAlongFibres_foldProfile hG)).comp_left
        ((ContinuousLinearMap.proj (Fin.last (j + 1))).comp
          (ContinuousLinearMap.snd ℝ (Fin (j + 1 + 1 + 1) → ℝ) (Fin (j + 1 + 1) → ℝ))))
    isOpen_univ fun q _ ↦ (profileTimes_last _ _ _ q).symm

/-! ### The families -/

namespace IsProfileModel

variable {j kk m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {k : Fin (j + 2) → ℕ}
  {D : MovingGrid P k} {μ : ℝ × P → ℝ} {B : C(P, FramingSpace kk (j + 2))} {o : Option (Fin m)}
  (h : IsProfileModel D (timedRows B) (foldProfile j μ) (modelForm B (kk - 1))
    (standardFrame (j + 1) P) o)
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

omit [T2Space P] in
/-- The second derivative of the last time of a model of a birth. -/
theorem fderiv_fderiv_birthLast {G : ℝ × P → ℝ} (hG : IsSmoothAlongFibres G univ) (h1 : 1 ≤ kk)
    (p : P) (u v w : Coord (j + 2)) :
    fderiv ℝ (fderiv ℝ fun x ↦
        profileLast (timedRows B) (foldProfile j G) (modelForm B (kk - 1)) (x, p)) u v w =
      deriv (deriv fun t ↦ G (t, p)) ((B p).1 ⟨kk - 1, by omega⟩ ⬝ᵥ u) *
          (((B p).1 ⟨kk - 1, by omega⟩ ⬝ᵥ v) * ((B p).1 ⟨kk - 1, by omega⟩ ⬝ᵥ w)) +
        (modelBilin (kk - 1) (B p).1 v w + modelBilin (kk - 1) (B p).1 w v) := by
  have hrow : ∀ x, timedRow (B p).1 x (Fin.last j) = (B p).1 ⟨kk - 1, by omega⟩ ⬝ᵥ x := fun x ↦
    timedRow_apply_row (B p).1 x (by simp; omega)
  rw [fderiv_fderiv_profileLast (isSmoothAlongFibres_foldProfile hG),
    fderiv_fderiv_foldProfile hG, timedRows_apply, modelForm_apply, hrow, hrow, hrow]

include h in
/-- **A model with a concave profile has the Morse form of the upper index.** In coordinates whose
first ones are the products with the framing, when the profile agrees along the span of the time
before the last with one concave everywhere. -/
theorem morseFormPart_birth (ho : o.isSome) (h1 : 1 ≤ kk) {G : ℝ × P → ℝ}
    (hG : IsSmoothAlongFibres G univ) (hGneg : ∀ p X, deriv (deriv fun t ↦ G (t, p)) X < 0)
    (hGeq : ∀ p X, X ∈ Ioo (D.lo (Fin.last j).castSucc 0 p)
      (D.hi (Fin.last j).castSucc (Fin.last _) p) → μ (X, p) = G (X, p)) :
    morseFormPart (j + 1) kk (h.family (framingLabel B).continuous.continuousOn g) univ := by
  obtain ⟨β, rfl⟩ := Option.isSome_iff_exists.1 ho
  have h2 : kk ≤ j + 2 := by simpa using (B (g (stdSimplex.vertex 0))).2.fintype_card_le_finrank
  obtain ⟨M, hM, hM'⟩ := exists_framing_coordinates (B.comp g) h2
  let E : ℕ := j + 2
  let ξ : Coord E × Canon.TopologicalSimplex a.len → Coord E := fun q ↦ M q.2 q.1
  let T := profileTimes (timedRows B) (foldProfile j μ) (modelForm B (kk - 1))
  let dom : Set (Coord E × Canon.TopologicalSimplex a.len) :=
    {q | T (ξ q, g q.2) ∈ D.span (g q.2)}
  have hξc : Continuous ξ := (hM.comp continuous_snd).clm_apply continuous_fst
  have hξ : IsSmoothAlongFibres ξ univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord E × (Coord E →L[ℝ] Coord E) ↦ z.2 z.1)
      (contDiff_snd.clm_apply contDiff_fst) hM univ
  have hdom : IsOpen dom := h.isOpen_dom.preimage (hξc.prodMk (g.continuous.comp continuous_snd))
  have hpatch₀ := Sites.isPatchOf_labelled h.isPlaced
    (tag := fun _ ↦ framingLabel B) (fun _ ↦ (framingLabel B).continuous.continuousOn) g (0 : Fin 1)
      fun i ↦ Subsingleton.elim (α := Fin 1) i 0
  have hpatch := hpatch₀.comp (ξ := ξ) hdom (hξ.mono (subset_univ _))
    (by
      refine BijOn.mk (fun q hq ↦ hq) (fun q _ q' _ e ↦ ?_) fun q hq ↦ ?_
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        obtain ⟨v, s⟩ := q
        obtain ⟨v', s'⟩ := q'
        obtain rfl : s = s' := e₂
        exact Prod.ext ((hM' s).1.injective e₁) rfl
      · obtain ⟨v, hv⟩ := (hM' q.2).1.surjective q.1
        refine ⟨(v, q.2), mem_ofPred_eq ▸ ?_, Prod.ext hv rfl⟩
        change T (M q.2 v, g q.2) ∈ D.span (g q.2)
        rw [hv]
        exact hq)
    (fun q _ ↦ by
      rw [show fibreDeriv ξ q = M q.2 from (M q.2).fderiv]
      exact (hM' q.2).1.injective)
  let F : Coord E × Canon.TopologicalSimplex a.len → ℝ := fun q ↦
    profileLast (timedRows B) (foldProfile j G) (modelForm B (kk - 1)) (ξ q, g q.2)
  have hlastG := isSmoothAlongFibres_birthLast B hG
  have hF : IsSmoothAlongFibres F univ :=
    ((hlastG.pullback g.continuous).mono fun _ _ ↦ trivial).comp hξ isOpen_univ isOpen_univ
      (mapsTo_univ _ _)
  refine ⟨_, dom, _, F, hpatch, hF, fun q ↦ ?_, fun q hq ↦ ⟨?_, fun hk i ↦ ?_⟩⟩
  · set p := g q.2
    set L := M q.2
    let f : Coord E → ℝ := fun x ↦
      profileLast (timedRows B) (foldProfile j G) (modelForm B (kk - 1)) (x, p)
    have hf : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.2 fun x ↦
      (hlastG.1 (x, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)
    have he : ∀ v, fibreDeriv (fibreDeriv F) q v v = fderiv ℝ (fderiv ℝ f) (L q.1) (L v) (L v) :=
      fun v ↦ fderiv_fderiv_comp_linear hf L q.1 v v
    have hz : (⟨kk - 1, by omega⟩ : Fin kk).1 + 1 = kk := by simp; omega
    have hne : ∀ v, v ≠ 0 → L v ≠ 0 := fun v hv e ↦
      hv ((hM' q.2).1.injective (e.trans (map_zero L).symm))
    refine ⟨fun v hv hk ↦ ?_, fun v hv hk ↦ ?_⟩
    · rw [he, fderiv_fderiv_birthLast (B := B) hG h1]
      exact birthForm_neg_of_fixed (B p) hz (hGneg p _) ((hM' q.2).2.2.2 v hk) (hne v hv)
    · rw [he, fderiv_fderiv_birthLast (B := B) hG h1]
      refine birthForm_pos_of_rows (B p) (fun i ↦ ?_)
        (hne v hv) _ _
      exact ((hM' q.2).2.1 v i).trans (hk (i.castLE h2) i.2)
  · refine (profileTimes_last _ _ _ _).trans ?_
    simp only [F, profileLast, foldProfile, add_left_inj]
    refine hGeq _ _ ?_
    have := hq (Fin.last j).castSucc
    simp only [T] at this
    rwa [profileTimes_castSucc] at this
  · change T (ξ q, g q.2) (rowDir i) = _
    rw [show (rowDir i : Fin (j + 2)) = Fin.castSucc ⟨j + 1 + i - kk, by omega⟩ from
      Fin.ext (by simp [val_rowDir])]
    simp only [T]
    rw [profileTimes_castSucc, timedRows_apply,
      timedRow_apply_row (B (g q.2)).1 _ (i := i) (by simp; omega)]
    exact (hM' q.2).2.1 q.1 i

end IsProfileModel

end CobordismGeneral.Generation
