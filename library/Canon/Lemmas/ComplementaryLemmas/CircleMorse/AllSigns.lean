/-
The flow lines on the circle cancel for all orientations.
-/
import Canon.Lemmas.ComplementaryLemmas.CircleMorse.Lines

/-!
# The flow lines on the circle cancel for all orientations

The signs of the two flow lines from the lowest point to the highest point are opposite for all
orientations of the negative spaces at these points.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CircleMorse

/-- The sign of a family is that of a form that represents the orientation. -/
theorem exists_sign_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Submodule ℝ E}
    (o : Orientation ℝ V (Fin (Module.finrank ℝ V))) :
    ∃ φ : V [⋀^Fin (Module.finrank ℝ V)]→ₗ[ℝ] ℝ, ∀ {n : ℕ} {b : Fin n → E} {s : ℤ},
      IsOrientedBasis o b s → (s = 1 ∨ s = -1) ∧ ∃ (h : n = Module.finrank ℝ V) (hb : ∀ i, b i ∈ V),
        0 < s * φ fun i => ⟨b (Fin.cast h.symm i), hb _⟩ := by
  induction o using Module.Ray.ind with
  | h φ hφ =>
    refine ⟨φ, fun {n b s} ⟨hn, hb, ψ, hψ, he, hs⟩ => ⟨hs.imp (·.2) (·.2), hn, hb, ?_⟩⟩
    obtain ⟨r₁, r₂, h₁, h₂, he⟩ := ((ray_eq_iff hψ hφ).1 he).exists_pos hψ hφ
    have hv := congrArg (fun f : V [⋀^Fin _]→ₗ[ℝ] ℝ => f fun i => ⟨b (Fin.cast hn.symm i), hb _⟩) he
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at hv
    refine (mul_pos_iff_of_pos_left h₂).1 ?_
    rw [mul_left_comm, ← hv]
    rcases hs with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · simpa using mul_pos h₁ h
    · simpa using mul_neg_of_pos_of_neg h₁ h

/-- A continuous coordinate on the tangent lines near the highest point. -/
def coord (x : TangentBundle (𝓡 1) Circle) : ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) im x.1 x.2

theorem continuous_coord : Continuous coord := by
  have h := (contMDiff_im.contMDiff_tangentMap (m := ∞) (by simp)).continuous
  exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp h)

theorem coord_smul_turn (z : Circle) (a : ℝ) : coord ⟨z, a • turn z⟩ = a * re z := by
  have h : (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) im z (a • turn z) : ℝ) =
      a • (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) im z (turn z) : ℝ) := map_smul _ _ _
  exact h.trans (congrArg (a * ·) (mfderiv_im_turn z))

variable {g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
  (fun z : Circle => TangentSpace (𝓡 1) z)}

/-- The vector by which a flow line enters the highest point points to its half-circle. -/
theorem exists_smul_turn_of_tendsto {ε : ℤˣ} {γ : ℝ → Circle} {s₀ : ℝ}
    (hγ : ∀ t, γ t = flow ((ε : ℤ) : ℝ) (t + s₀)) {e : ℝ → EuclideanSpace ℝ (Fin 1)}
    {c : EuclideanSpace ℝ (Fin 1)} (hc : c ≠ 0)
    (he : ∀ t, ∃ a : ℝ, 0 < a ∧
      e t = a • (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ) : EuclideanSpace ℝ (Fin 1)))
    (h : Tendsto (fun t => (⟨γ t, e t⟩ : TangentBundle (𝓡 1) Circle)) atTop (𝓝 ⟨1, c⟩)) :
    ∃ x : ℝ, c = x • (turn 1 : EuclideanSpace ℝ (Fin 1)) ∧ ((ε : ℤ) : ℝ) * x < 0 := by
  obtain ⟨x, rfl⟩ := exists_smul_turn 1 c
  refine ⟨x, rfl, ?_⟩
  obtain rfl : γ = flow ((ε : ℤ) : ℝ) ∘ (· + s₀) := funext hγ
  have hγ' := (isMIntegralCurve_flow ((ε : ℤ) : ℝ)).comp_add s₀
  have hre := ((continuous_re.tendsto 1).comp ((tendsto_flow_atTop ((ε : ℤ) : ℝ)).comp
    (tendsto_atTop_add_const_right _ s₀ tendsto_id))).eventually
      (eventually_ge_nhds (b := (0 : ℝ)) (by rw [re_one]; exact one_pos))
  have h₁ : ((ε : ℤ) : ℝ) * coord ⟨1, x • turn 1⟩ ≤ 0 := by
    refine le_of_tendsto (((continuous_coord.tendsto _).comp h).const_mul _)
      (hre.mono fun t ht => ?_)
    obtain ⟨a, ha, e'⟩ := he t
    have e'' : e t = (a * -im (flow ((ε : ℤ) : ℝ) (t + s₀))) •
        (turn (flow ((ε : ℤ) : ℝ) (t + s₀)) : EuclideanSpace ℝ (Fin 1)) := by
      rw [e', (hγ' t).mfderiv]
      exact (congrArg (a • ·) (one_smul ℝ _)).trans (smul_smul _ _ _)
    have e₃ : coord ⟨flow ((ε : ℤ) : ℝ) (t + s₀), e t⟩ = a * -im (flow ((ε : ℤ) : ℝ) (t + s₀)) *
        re (flow ((ε : ℤ) : ℝ) (t + s₀)) := by
      rw [e'']
      exact coord_smul_turn _ _
    have ht : 0 ≤ re (flow ((ε : ℤ) : ℝ) (t + s₀)) := ht
    show ((ε : ℤ) : ℝ) * coord ⟨flow ((ε : ℤ) : ℝ) (t + s₀), e t⟩ ≤ 0
    have h₂ := mul_nonneg (mul_pos (im_flow_pos ε (t + s₀)) ha).le ht
    rw [e₃]
    linarith
  rw [coord_smul_turn, re_one, mul_one] at h₁
  refine h₁.lt_of_ne (mul_ne_zero ?_ (left_ne_zero_of_smul hc))
  exact_mod_cast ε.ne_zero

/-- The sign of a flow line determines that of the other one. -/
theorem exists_sign_pos (hg : ∀ z, g.inner z (turn z) (turn z) = 1)
    (op : MorseOrientation (𝓡 1) g univ re bottom) (oq : MorseOrientation (𝓡 1) g univ re 1) :
    ∃ r : ℝ, ∀ {ε : ℤˣ} {γ : ℝ → Circle} {s₀ : ℝ} {n : ℤ},
      (∀ t, γ t = flow ((ε : ℤ) : ℝ) (t + s₀)) → IsInducedSign (𝓡 1) g univ re op oq γ n →
        (n = 1 ∨ n = -1) ∧ 0 < n * ((ε : ℤ) : ℝ) * r := by
  obtain ⟨φp, hp⟩ := exists_sign_eq op
  obtain ⟨φq, hq⟩ := exists_sign_eq oq
  have hV := stableTangentSpace_one hg one_ne_bottom
  let v : stableTangentSpace (𝓡 1) g univ re 1 1 := ⟨turn 1, hV ▸ trivial⟩
  refine ⟨-(φp 0 * φq fun _ => v), fun {ε γ s₀ n} hγ h => ?_⟩
  obtain ⟨k, e, b, c, sp, sq, h₁, -, -, -, -, h₆, hb, hc, rfl⟩ := h
  obtain ⟨hsp, hk, hb', hp⟩ := hp hb
  obtain ⟨hsq, hk', hc', hq⟩ := hq hc
  obtain rfl : k = 0 := by rw [hk, stableTangentSpace_bottom hg, finrank_bot]
  have hc0 : c 0 ≠ 0 := by
    intro h0
    rw [φq.map_coord_zero (Fin.cast hk' 0) (Subtype.ext h0), mul_zero] at hq
    exact lt_irrefl _ hq
  obtain ⟨x, hx, hε⟩ := exists_smul_turn_of_tendsto hγ hc0 h₁ (h₆ 0)
  have hP : φp (fun i => ⟨b (Fin.cast hk.symm i), hb' _⟩) = φp 0 :=
    congrArg φp (funext fun i => (Fin.cast hk.symm i).elim0)
  have hQ : φq (fun i => ⟨c (Fin.cast hk'.symm i), hc' _⟩) = x * φq fun _ => v := by
    have e : (fun i => ⟨c (Fin.cast hk'.symm i), hc' _⟩ :
        Fin _ → stableTangentSpace (𝓡 1) g univ re 1 1) = fun _ => x • v :=
      funext fun i => Subtype.ext ((congrArg c (Fin.fin_one_eq_zero _)).trans hx)
    have hx1 : x ^ Module.finrank ℝ (stableTangentSpace (𝓡 1) g univ re 1 1) = x := by
      rw [← hk', zero_add, pow_one]
    rw [e, AlternatingMap.map_smul_univ (c := fun _ => x), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hx1, smul_eq_mul]
  rw [hP] at hp
  rw [hQ] at hq
  have h2 := mul_pos (mul_pos hp hq) (neg_pos.2 hε)
  refine ⟨by rcases hsp with rfl | rfl <;> rcases hsq with rfl | rfl <;> simp, ?_⟩
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero (right_ne_zero_of_mul hε.ne)
  refine (mul_pos_iff_of_pos_left hx2).1 (h2.trans_eq ?_)
  push_cast
  ring

open Classical in
/-- The two flow lines cancel for all orientations. -/
theorem eq_zero_of_isSignedFlowCount (hg : ∀ z, g.inner z (turn z) (turn z) = 1)
    {op : MorseOrientation (𝓡 1) g univ re bottom} {oq : MorseOrientation (𝓡 1) g univ re 1} {c : ℤ}
    (h : IsSignedFlowCount (𝓡 1) g univ re bottom 1 op oq c) : c = 0 := by
  obtain ⟨r, hr⟩ := exists_sign_pos hg op oq
  obtain ⟨T, sign, hT, hu, rfl⟩ := h
  have hu (ε : ℤˣ) := hu _ (isFlowLine hg ε)
  choose γ hγ hγ' using hu
  have hs (ε : ℤˣ) : ∃ s, ∀ t, γ ε t = flow ((ε : ℤ) : ℝ) (t + s) := by
    obtain ⟨s, h⟩ := (hγ ε).2
    exact ⟨-s, fun t => by rw [h, neg_add_cancel_right]⟩
  have hne : γ 1 ≠ γ (-1) := by
    intro e
    obtain ⟨s, h⟩ := hs 1
    obtain ⟨s', h'⟩ := hs (-1)
    exact absurd (eq_of_flow_eq ((h 0).symm.trans ((congrFun e 0).trans (h' 0)))) (by decide)
  have hT' : T = {γ 1, γ (-1)} := by
    ext β
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hβ
      obtain ⟨⟨h, -, h₀, h₁⟩, -⟩ := hT β hβ
      obtain ⟨ε, s, h⟩ := exists_eq_flow (isMIntegralCurve_iff_isMIntegralCurveOn.2
        ((isGradientTrajectoryOn_iff hg uniqueDiffOn_univ).1 h)) h₀ h₁
      have e := hγ' ε β ⟨hβ, -s, fun t => by rw [h, neg_add_cancel_right]⟩
      rcases Int.units_eq_one_or ε with rfl | rfl
      exacts [Or.inl e, Or.inr e]
    · rintro (rfl | rfl)
      exacts [(hγ 1).1, (hγ (-1)).1]
  obtain ⟨h₁, h₁'⟩ := hr (hs 1).choose_spec (hT _ (hγ 1).1).2
  obtain ⟨h₂, h₂'⟩ := hr (hs (-1)).choose_spec (hT _ (hγ (-1)).1).2
  rw [hT', Finset.sum_pair hne]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁] at h₁' ⊢ <;> rw [h₂] at h₂' ⊢ <;>
    first | rfl | (push_cast at h₁' h₂'; linarith)

end ComplementaryLemmas.CircleMorse
