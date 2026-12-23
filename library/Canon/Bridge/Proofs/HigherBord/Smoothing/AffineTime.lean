import Canon.Bridge.Proofs.HigherBord.Comparison.Room
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport

/-!
# Affine changes of time of families of bordisms

An increasing affine change of each time, varying continuously with the parameter, carries
families of bordisms to families of bordisms and roomy ones to roomy ones.

## Main definitions

* `HigherBord.FamilyMember.affineTime`: the change of a member.

## Main results

* `HigherBord.IsMemberFamily.affineTime`, `HigherBord.IsRoomyFamily.affineTime`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace HigherBord

variable {n d m : ℕ} {k : Fin d → ℕ} {P : Type} [TopologicalSpace P]

/-- The point with its `i`-th time `t` moved to `a i * t + b i`. -/
def affinePointTime (a b : Fin d → ℝ) (e : Canon.Bordism.Ambient d) : Canon.Bordism.Ambient d :=
  (e.1, fun i ↦ a i * e.2 i + b i)

/-- A tangent vector moves with its times scaled. -/
theorem surjectsOntoTimesFrom_affinePointTime {a b : Fin d → ℝ} (ha : ∀ i, a i ≠ 0)
    {A : Set (Canon.Bordism.Ambient d)} {e : Canon.Bordism.Ambient d} {i : Fin d}
    (h : SurjectsOntoTimesFrom (Submodule.span ℝ (tangentConeAt ℝ A e)) i) :
    SurjectsOntoTimesFrom
      (Submodule.span ℝ
        (tangentConeAt ℝ (affinePointTime a b '' A) (affinePointTime a b e))) i := by
  let D : Canon.Bordism.Ambient d →L[ℝ] Canon.Bordism.Ambient d :=
    (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i ↦
      a i • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))
  have hD : tangentConeAt ℝ A e ⊆
      D ⁻¹' tangentConeAt ℝ (affinePointTime a b '' A) (affinePointTime a b e) := fun v hv ↦ by
    obtain ⟨α, Fl, hFl, c, y, hy, hyA, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hFl
    refine mem_tangentConeAt_of_seq Fl c (fun t ↦ D (y t))
      (by simpa [Function.comp_def] using (D.continuous.tendsto 0).comp hy)
      (hyA.mono fun t ht ↦ ⟨e + y t, ht, ?_⟩) ?_
    · refine Prod.ext rfl (funext fun i ↦ ?_)
      simp [affinePointTime, D]
      ring
    · simpa [Function.comp_def] using (D.continuous.tendsto v).comp hlim
  intro w
  obtain ⟨v, hv, hvw⟩ := h fun i' ↦ w i' / a i'
  refine ⟨D v, ?_, fun i' hi' ↦ ?_⟩
  · have : Submodule.span ℝ (tangentConeAt ℝ A e) ≤
        (Submodule.span ℝ (tangentConeAt ℝ (affinePointTime a b '' A)
          (affinePointTime a b e))).comap D.toLinearMap :=
      Submodule.span_le.2 fun x hx ↦ Submodule.subset_span (hD hx)
    exact this hv
  · show a i' * v.2 i' = w i'
    rw [hvw i' hi', mul_div_cancel₀ _ (ha i')]

/-- A member with each time moved by an increasing affine map. -/
def FamilyMember.affineTime (a b : Fin d → ℝ) (μ : FamilyMember d m k) : FamilyMember d m k where
  lo i j := a i * μ.lo i j + b i
  hi i j := a i * μ.hi i j + b i
  part β := affinePointTime a b '' μ.part β

/-- The identical change of time. -/
theorem FamilyMember.affineTime_one (μ : FamilyMember d m k) :
    μ.affineTime (fun _ ↦ 1) (fun _ ↦ 0) = μ := by
  have h : affinePointTime (fun _ ↦ 1) (fun _ ↦ 0) = (id : Canon.Bordism.Ambient d → _) := by
    funext e
    simp [affinePointTime]
  ext <;> simp [FamilyMember.affineTime, h]

/-- Affine changes of time carry families to families. -/
theorem IsMemberFamily.affineTime {v : P → FamilyMember d m k} (hv : IsMemberFamily n v)
    (a b : C(P, Fin d → ℝ)) (ha : ∀ s i, 0 < a s i) :
    IsMemberFamily n fun s ↦ (v s).affineTime (a s) (b s) := by
  obtain ⟨F, rfl⟩ := hv
  have hai : ∀ i, Continuous fun s ↦ a s i := fun i ↦ (continuous_apply i).comp a.continuous
  have hbi : ∀ i, Continuous fun s ↦ b s i := fun i ↦ (continuous_apply i).comp b.continuous
  let I : ParamGrid k P :=
    { lo := fun i j ↦ ⟨fun s ↦ a s i * F.grid.lo i j s + b s i,
        ((hai i).mul (F.grid.lo i j).continuous).add (hbi i)⟩
      hi := fun i j ↦ ⟨fun s ↦ a s i * F.grid.hi i j s + b s i,
        ((hai i).mul (F.grid.hi i j).continuous).add (hbi i)⟩
      lo_lt_hi := fun i j s ↦
        add_lt_add_left (mul_lt_mul_of_pos_left (F.grid.lo_lt_hi i j s) (ha s i)) _
      monotone_lo := fun i s j j' h ↦
        add_le_add_left (mul_le_mul_of_nonneg_left (F.grid.monotone_lo i s h) (ha s i).le) _
      monotone_hi := fun i s j j' h ↦
        add_le_add_left (mul_le_mul_of_nonneg_left (F.grid.monotone_hi i s h) (ha s i).le) _ }
  -- the change of all points, as a homeomorphism
  let H : Canon.Bordism.Ambient d × P ≃ₜ Canon.Bordism.Ambient d × P :=
    { toFun := fun p ↦ (affinePointTime (a p.2) (b p.2) p.1, p.2)
      invFun := fun p ↦ ((p.1.1, fun i ↦ (p.1.2 i - b p.2 i) / a p.2 i), p.2)
      left_inv := fun p ↦ Prod.ext (Prod.ext rfl (funext fun i ↦ by
        simp [affinePointTime, (ha p.2 i).ne'])) rfl
      right_inv := fun p ↦ Prod.ext (Prod.ext rfl (funext fun i ↦ by
        simp [affinePointTime, mul_div_cancel₀ _ (ha p.2 i).ne'])) rfl
      continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦
        (((hai i).comp continuous_snd).mul ((continuous_apply i).comp
          (continuous_snd.comp continuous_fst))).add ((hbi i).comp continuous_snd))).prodMk
        continuous_snd
      continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦
        (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).sub
          ((hbi i).comp continuous_snd)).div ((hai i).comp continuous_snd)
            fun p ↦ (ha p.2 i).ne')).prodMk continuous_snd }
  have hbox : ∀ p, paramTime (H p) ∈ I.box ↔ paramTime p ∈ F.grid.box := fun p ↦
    forall_congr' fun i ↦ and_congr
      ((add_lt_add_iff_right _).trans (mul_lt_mul_iff_right₀ (ha p.2 i)))
      ((add_lt_add_iff_right _).trans (mul_lt_mul_iff_right₀ (ha p.2 i)))
  have hfib : ∀ β s, {e | (e, s) ∈ H '' F.part β} =
      affinePointTime (a s) (b s) '' {e | (e, s) ∈ F.part β} := fun β s ↦ by
    ext e
    constructor
    · rintro ⟨p, hp, hpe⟩
      obtain rfl : p.2 = s := congrArg Prod.snd hpe
      exact ⟨p.1, hp, congrArg Prod.fst hpe⟩
    · rintro ⟨e₀, he₀, rfl⟩
      exact ⟨(e₀, s), he₀, rfl⟩
  refine ⟨⟨I, fun β ↦ H '' F.part β, fun β ↦ ?_,
    fun β β' h ↦ Set.disjoint_image_of_injective H.injective (F.disjoint h)⟩, funext fun s ↦
      FamilyMember.ext rfl rfl (funext fun β ↦ hfib β s)⟩
  obtain ⟨N, hN⟩ := F.isFamily β
  refine ⟨N, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hbox p).2 (hN.mem_box p hp)
  · rintro _ ⟨p, hp, rfl⟩ j hj
    exact hN.eq_zero p hp j hj
  · let g : ((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin d → ℝ) × (Fin d → ℝ)) →
        (Fin N → ℝ) × (Fin d → ℝ) := fun x ↦ (x.1.1, fun i ↦ x.2.1 i * x.1.2 i + x.2.2 i)
    have hg : ContDiff ℝ ∞ g := (contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_pi.2 fun i ↦ by fun_prop)
    let G : (((Fin N → ℝ) × (Fin d → ℝ)) × P) ≃ₜ ((Fin N → ℝ) × (Fin d → ℝ)) × P :=
      { toFun := fun q ↦ (g (q.1, a q.2, b q.2), q.2)
        invFun := fun q ↦ (g (q.1, fun i ↦ (a q.2 i)⁻¹, fun i ↦ -(b q.2 i / a q.2 i)), q.2)
        left_inv := fun q ↦ Prod.ext (Prod.ext rfl (funext fun i ↦ by
          simp only [g]
          field_simp [(ha q.2 i).ne']
          ring)) rfl
        right_inv := fun q ↦ Prod.ext (Prod.ext rfl (funext fun i ↦ by
          simp only [g]
          field_simp [(ha q.2 i).ne']
          ring)) rfl
        continuous_toFun := (hg.continuous.comp (continuous_fst.prodMk
          ((a.continuous.comp continuous_snd).prodMk (b.continuous.comp continuous_snd)))).prodMk
            continuous_snd
        continuous_invFun := (hg.continuous.comp (continuous_fst.prodMk
          ((continuous_pi fun i ↦ ((hai i).comp continuous_snd).inv₀ fun q ↦ (ha q.2 i).ne').prodMk
            (continuous_pi fun i ↦ (((hbi i).comp continuous_snd).div ((hai i).comp continuous_snd)
              fun q ↦ (ha q.2 i).ne').neg)))).prodMk continuous_snd }
    have key : ∀ q, H (paramIncl N q) = paramIncl N (G q) := fun q ↦ rfl
    convert hN.isFibrewiseSubmanifold.image_openPartialHomeomorph G.toOpenPartialHomeomorph
      (subset_univ _) (fun _ _ ↦ rfl)
      (IsSmoothAlongFibres.of_contDiff_param hg (a.continuous.prodMk b.continuous) _)
      (IsSmoothAlongFibres.of_contDiff_param hg
        ((continuous_pi fun i ↦ (hai i).inv₀ fun s ↦ (ha s i).ne').prodMk
          (continuous_pi fun i ↦ ((hbi i).div (hai i) fun s ↦ (ha s i).ne').neg)) _) using 1
    ext q
    have hq : paramIncl N q = H (paramIncl N (G.symm q)) := by rw [key, G.apply_symm_apply]
    constructor
    · intro h
      rw [mem_preimage, hq, H.injective.mem_set_image] at h
      exact ⟨G.symm q, h, G.apply_symm_apply q⟩
    · rintro ⟨q', hq', rfl⟩
      exact ⟨_, hq', key q'⟩
  · intro p hp hpI
    obtain ⟨q, rfl⟩ := H.surjective p
    rw [← H.image_closure, H.injective.mem_set_image] at hp
    exact ⟨q, hN.isClosed q hp ((hbox q).1 hpI), rfl⟩
  · exact hN.bounded.subset (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩ i j hj
    have h : SurjectsOntoTimesFrom (paramTangent (F.part β) p) i := hN.submersive p hp i j
      ⟨le_of_mul_le_mul_left (le_of_add_le_add_right hj.1) (ha p.2 i),
        le_of_mul_le_mul_left (le_of_add_le_add_right hj.2) (ha p.2 i)⟩
    have := surjectsOntoTimesFrom_affinePointTime (b := b p.2) (fun i ↦ (ha p.2 i).ne') h
    unfold paramTangent
    rw [show (H p).2 = p.2 from rfl, hfib]
    exact this

/-- Affine changes of time keep roomy families roomy. -/
theorem IsRoomyFamily.affineTime {v : P → FamilyMember d m k} (hr : IsRoomyFamily v)
    (a b : C(P, Fin d → ℝ)) (ha : ∀ s i, 0 < a s i) :
    IsRoomyFamily fun s ↦ (v s).affineTime (a s) (b s) := by
  refine ⟨fun s i ↦ ⟨fun j j' h ↦ ?_, fun j j' h ↦ ?_⟩, fun s₀ ↦ ?_⟩
  · exact add_lt_add_left (mul_lt_mul_of_pos_left ((hr.1 s i).1 h) (ha s i)) _
  · exact add_lt_add_left (mul_lt_mul_of_pos_left ((hr.1 s i).2 h) (ha s i)) _
  obtain ⟨δ, hδ, hev⟩ := hr.2 s₀
  obtain ⟨c, hc, hcev⟩ : ∃ c > 0, ∀ᶠ s in 𝓝 s₀, ∀ i, c ≤ a s i := by
    rcases isEmpty_or_nonempty (Fin d) with h | h
    · exact ⟨1, one_pos, Eventually.of_forall fun _ i ↦ isEmptyElim i⟩
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty (a s₀) / 2,
        half_pos ((Finset.lt_inf'_iff _).2 fun i _ ↦ ha s₀ i), eventually_all.2 fun i ↦ ?_⟩
      refine (continuousAt_const.eventually_lt
        ((continuous_apply i).comp a.continuous).continuousAt ?_).mono fun _ h ↦ h.le
      exact (half_lt_self ((Finset.lt_inf'_iff _).2 fun i _ ↦ ha s₀ i)).trans_le
        (Finset.inf'_le _ (Finset.mem_univ i))
  refine ⟨δ * c, mul_pos hδ hc, ?_⟩
  filter_upwards [hev, hcev] with s hs hcs
  rintro β _ ⟨e, he, rfl⟩ i j ⟨h1, h2⟩
  refine surjectsOntoTimesFrom_affinePointTime (fun i ↦ (ha s i).ne') (hs β e he i j ?_)
  have hle := mul_le_mul_of_nonneg_left (hcs i) hδ.le
  simp only [FamilyMember.affineTime, affinePointTime] at h1 h2
  constructor <;> by_contra hcon <;>
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hcon) (ha s i)]

end HigherBord
