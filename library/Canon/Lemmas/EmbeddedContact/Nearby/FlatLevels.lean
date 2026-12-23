/-
The currents of index one of flat structures, below two levels.
-/
import Canon.Lemmas.EmbeddedContact.Flat.OrbitType
import Canon.Lemmas.EmbeddedContact.Flat.TubeBounds
import Canon.Lemmas.EmbeddedContact.Nearby.CurrentsExist

/-!
# The currents of index one below two levels

A flat structure near a regular one has rigid currents between the orbit sets below any level, and
the thin change of the contact form keeps the directions and the types of the short closed orbits.

## Main result

* `EmbeddedContact.IsRegularStructure.exists_rigidCurrents_of_le`
-/

open Complex EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Set
open SeibergWitten (imQ imVec)
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace EmbeddedContact

universe u

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {ι : Type*}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {L L₁ : ℝ}

/-- The rigid currents between orbit sets of smaller action. -/
theorem RigidCurrents.nonempty_of_le {d : OrientationData α J}
    {X : M → ℝ × Space →L[ℝ] ℝ × Space} {T : ι → LinearTube e} (R : RigidCurrents d Γ L₁ α' X T)
    (h : L ≤ L₁) : Nonempty (RigidCurrents d Γ L α' X T) := by
  classical
  let f (m : GeneratorBelow α Γ L) : GeneratorBelow α Γ L₁ := ⟨m.1, m.2.trans_le h⟩
  let E := (Fintype.equivFin
    {k // action α (R.upper k).1.1 < L ∧ action α (R.lower k).1.1 < L}).symm
  have hf {a : GeneratorBelow α Γ L₁} (ha : action α a.1.1 < L) (m) :
      (⟨a.1, ha⟩ : GeneratorBelow α Γ L) = m ↔ a = f m := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
  exact ⟨{
    addition := R.addition
    flow := R.flow
    width := R.width
    steps := R.steps
    card := _
    upper k := ⟨(R.upper (E k).1).1, (E k).2.1⟩
    lower k := ⟨(R.lower (E k).1).1, (E k).2.2⟩
    current k := R.current (E k).1
    isLocalAddition := R.isLocalAddition
    width_pos := R.width_pos
    contDiff_flow := R.contDiff_flow
    isNondegenerateLoop := R.isNondegenerateLoop
    structure_eq := R.structure_eq
    exists_flow_zero := R.exists_flow_zero
    flow_one := R.flow_one
    sum_sign p m := by
      rw [← R.sum_sign (f p) (f m)]
      refine Finset.sum_bij (fun k _ => (E k).1) (fun k hk => ?_) (fun k _ l _ hkl =>
        E.injective (Subtype.ext hkl)) (fun k hk => ?_) fun _ _ => rfl
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hf] using hk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        obtain ⟨l, hl⟩ := E.surjective ⟨k, by rw [hk.1]; exact p.2, by rw [hk.2]; exact m.2⟩
        refine ⟨l, ?_, by rw [hl]⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hf, hl] using hk
    eq_of_toCurrent_eq k l c hk hk' h := E.injective (Subtype.ext (R.eq_of_toCurrent_eq _ _ c
      ((hf _ _).1 hk) ((hf _ _).1 hk') h))
    one_le hp := R.one_le (hp.trans_le h)
    exists_eq {p m 𝒞} h := by
      obtain ⟨k, c, hk, hk', rfl⟩ := R.exists_eq (p := f p) (m := f m) h
      obtain ⟨l, hl⟩ := E.surjective ⟨k, by rw [hk]; exact p.2, by rw [hk']; exact m.2⟩
      exact ⟨l, c, (hf _ _).2 (by rw [hl]; exact hk), (hf _ _).2 (by rw [hl]; exact hk'),
        by rw [hl]⟩ }⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The Reeb field of a thin change of a contact form is positive for the old form. -/
theorem eventually_forall_pos {κ : Type*} {Ψ : κ → ℝ × ℂ → M} {v : M → Fin 3 → ℝ} (C : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ),
      (∀ x, ∑ k, v' x k ^ 2 = 1) → (∀ x, α' x (fun _ => ∑ k, v' x k • e' k x) = 1) →
        IsFrameChange Ψ C δ e e' α α' v v' → ∀ x, 0 < α x fun _ => ∑ k, v' x k • e' k x := by
  have h0 : Tendsto (fun δ : ℝ => C * δ ^ 2 * (3 * (1 + C * δ))) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [h0.eventually_lt_const one_pos, self_mem_nhdsWithin] with
    δ hδ hδ0 e' α' v' hv' h1 h x
  by_cases hx : ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}
  · rw [← (h.eq_of_notMem x hx).1, h1]
    exact one_pos
  push Not at hx
  obtain ⟨i, p, hp, rfl⟩ := hx
  obtain ⟨E, R, hR, -, hE0, hE, hEb, -, -⟩ := h.exists_eq i
  have hC : 0 ≤ C := R.card.cast_nonneg.trans hR
  let D : ℝ × ℂ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p
  have h2 : ∑ k, v' (Ψ i p) k • e' k (Ψ i p) = D (∑ k, v' (Ψ i p) k • E k p) :=
    (Finset.sum_congr rfl fun k _ =>
      (congrArg (v' (Ψ i p) k • ·) (hE k p hp)).trans (D.map_smul _ _).symm).trans
        (map_sum D _ _).symm
  have h3 (k) : ‖E k p‖ ≤ 1 + C * δ := by
    have h3 : ‖E k (p.1, 0)‖ ≤ 1 := by
      obtain ⟨ha, hb, hc⟩ := hE0 p.1
      fin_cases k
      · exact (congrArg norm ha).trans_le (by simp)
      · exact (congrArg norm hb).trans_le (by simp)
      · exact (congrArg norm hc).trans_le (by simp)
    have h4 := (hEb k).norm_sub_le hp
    have h5 : C * ‖p.2‖ ≤ C * δ := mul_le_mul_of_nonneg_left (le_of_lt hp) hC
    have h6 := norm_sub_norm_le (E k p) (E k (p.1, 0))
    linarith
  have h4 : ‖∑ k, v' (Ψ i p) k • E k p‖ ≤ 3 * (1 + C * δ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 + C * δ) fun k _ =>
      ?_).trans_eq (by simp [mul_add]))
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ (1 : ℝ)) (norm_nonneg _)).trans
      ((one_mul _).trans_le (h3 k))
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hv' (Ψ i p)]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (v' (Ψ i p) k)) (Finset.mem_univ k)
  have h5 : |α' (Ψ i p) (fun _ => D (∑ k, v' (Ψ i p) k • E k p)) -
      α (Ψ i p) (fun _ => D (∑ k, v' (Ψ i p) k • E k p))| ≤ _ := h.abs_sub_le i p hp _
  rw [← h2, h1] at h5
  have h6 : C * ‖p.2‖ ^ 2 * ‖∑ k, v' (Ψ i p) k • E k p‖ ≤ C * δ ^ 2 * (3 * (1 + C * δ)) := by
    have : ‖p.2‖ ≤ δ := le_of_lt hp
    gcongr
  linarith [(abs_le.1 h5).2]

/-- An orbit is hyperbolic if the flow in the flat tube is. -/
theorem isHyperbolicOrbit_iff_shear_ne_zero [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (h : IsContactTube α T ρ Ψ H) (hΨ : IsReebOrbit α (fun t => Ψ (t, 0)) T)
    {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B) (hB0 : ∀ t, B (0, t) = hessian H t)
    (hB' : ∀ τ, IsNondegenerateLoop T fun t => B (τ, t)) {S : LinearTube e} (hS : S.toFun = Ψ)
    (hT : S.period = T) (hB1 : ∀ t z, B (1, t) z = S.rotation t * z - I * S.shear t * star z)
    (hN : (∃ ν : ℝ, ∀ t, S.rotation t = ν ∧ S.shear t = 0) ∨
      ∃ k c : ℝ, 0 < c ∧ exp (2 * I * k * S.period) = 1 ∧
        ∀ t, S.rotation t = k ∧ S.shear t = c * exp (2 * I * k * t)) :
    IsHyperbolicOrbit α S.orbit ↔ S.shear ≠ 0 := by
  have hN' : IsNormalForm T fun t => B (1, t) := by
    obtain ⟨ν, hν⟩ | ⟨k, c, hc, hk, h1⟩ := hN
    · exact .inl ⟨ν, fun t z => by rw [hB1, (hν t).1, (hν t).2]; simp⟩
    · obtain ⟨m, hm⟩ := exp_eq_one_iff.1 hk
      have hT0 : T ≠ 0 := hΨ.1.ne'
      have hk' : k = Real.pi * m / T := by
        rw [eq_div_iff hT0, ← hT]
        have h2 : ((k * S.period : ℝ) : ℂ) = (Real.pi * m : ℝ) := by
          have : (2 * I : ℂ) ≠ 0 := by simp
          refine mul_left_cancel₀ this ?_
          push_cast
          linear_combination hm
        exact_mod_cast h2
      refine .inr ⟨m, c, hc, fun t z => ?_⟩
      rw [hB1, (h1 t).1, (h1 t).2, hk']
      have h3 : (2 * I * (Real.pi * m / T : ℝ) * t : ℂ) = 2 * Real.pi * m * t / T * I := by
        push_cast
        ring
      rw [h3, starRingEnd_apply]
      push_cast
      linear_combination (-(c : ℂ) * exp (2 * Real.pi * m * t / T * I) * star z) * I_mul_I
  have horb : S.orbit = range fun t => Ψ (t, 0) := by
    rw [← hS]
    refine Subset.antisymm ?_ (range_subset_iff.2 fun t => ⟨(t, 0), rfl, rfl⟩)
    rintro _ ⟨⟨t, z⟩, rfl, rfl⟩
    exact ⟨t, rfl⟩
  rw [horb, h.isHyperbolicOrbit_iff hα hn hΨ hB hB0 hB' hN']
  refine not_congr ⟨fun ⟨ν, hν⟩ => ?_, fun h0 => ?_⟩
  · obtain ⟨_, h1⟩ | ⟨k, c, hc, -, h1⟩ := hN
    · exact funext fun t => (h1 t).2
    · have h2 := hν 0 1
      rw [hB1, (h1 0).1, (h1 0).2] at h2
      have h3 := congrArg im h2
      simp at h3
      exact (hc.ne' h3).elim
  · obtain ⟨ν, h1⟩ | ⟨k, c, hc, -, h1⟩ := hN
    · exact ⟨ν, fun t z => by rw [hB1, (h1 t).1, (h1 t).2]; simp⟩
    · have h2 := (h1 0).2
      rw [h0] at h2
      simp at h2
      exact (hc.ne' (ofReal_eq_zero.1 h2.symm)).elim

end

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)} {L L₁ : ℝ}
  [T2Space M] [CompactSpace M]

set_option maxHeartbeats 1000000 in
/-- The currents of index one, for two levels. -/
theorem IsRegularStructure.exists_rigidCurrents_of_le
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
    (hn : IsNondegenerateReeb α) (hJ : IsRegularStructure α J) (h : IsReebFrame o he α v)
    (hX : leftMul he v = complexStructure α J) (d : OrientationData α J) (hL : L ≤ L₁) :
    ∃ (n : ℕ) (T ρ : Fin n → ℝ) (Ψ : Fin n → ℝ × ℂ → M) (H : Fin n → ℝ × ℂ → ℝ)
      (B : Fin n → ℝ × ℝ → ℂ →L[ℝ] ℂ) (C : ℝ) (K : ℝ × M → ℍ[ℝ]),
      (∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ IsContactTube α (T i) (ρ i) (Ψ i) (H i) ∧
        ContDiff ℝ ∞ (B i) ∧ (∀ t, B i (0, t) = hessian (H i) t) ∧
        ∀ s, IsNondegenerateLoop (T i) fun t => B i (s, t)) ∧
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j})) ∧
      (∀ γ T', IsReebOrbit α γ T' → T' < L₁ → ∃ i, range γ = range fun t => Ψ i (t, 0)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ K ∧ (∀ p, ‖K p‖ = 1) ∧ (∀ x, K (0, x) = 1) ∧
      (∀ i t, turnedFrame (fun x => K (1, x)) e 0 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
        turnedFrame (fun x => K (1, x)) e 1 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
        turnedFrame (fun x => K (1, x)) e 2 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I)) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ)
        (S : Fin n → LinearTube e'), IsReebFrame o he' α' v' ∧ IsFlatBelow v' L₁ S ∧
        (∀ i, (S i).toFun = Ψ i ∧ (S i).period = T i ∧
          (∀ t z, B i (1, t) z = (S i).rotation t * z - I * (S i).shear t * star z) ∧
          (IsHyperbolicOrbit α (S i).orbit ↔ (S i).shear ≠ 0)) ∧
        (∀ x, 0 < α x fun _ => ∑ k, v' x k • e' k x) ∧
        Nonempty (RigidCurrents d Γ L α' (leftMul he' v') S) ∧
        IsFrameChange Ψ C δ (turnedFrame (fun x => K (1, x)) e) e' α α'
          (fun x => imVec (star (K (1, x)) * imQ (v x) * K (1, x))) v' := by
  obtain ⟨n, T, ρ, Ψ, H, B, r, C, K, G, -, -, hΨ, hd, hγ, hK, hK1, hK0, hframe, C', h1⟩ :=
    hJ.exists_rigidCurrents hn h hX d Γ L₁
  refine ⟨n, T, ρ, Ψ, H, B, C', K, fun i => ⟨(hΨ i).1, (hΨ i).2.2⟩, hd, hγ, hK, hK1, hK0, hframe,
    ?_⟩
  filter_upwards [h1, eventually_forall_pos (α := α) (Ψ := Ψ)
    (e := turnedFrame (fun x => K (1, x)) e)
    (v := fun x => imVec (star (K (1, x)) * imQ (v x) * K (1, x))) C'] with δ h1 hpos
  obtain ⟨e', he', α', v', S, h1, h2, h3, ⟨R⟩, -, h6, -⟩ := h1
  refine ⟨e', he', α', v', S, h1, h2, fun i => ⟨(h3 i).1, (h3 i).2.1, (h3 i).2.2, ?_⟩, ?_,
    R.nonempty_of_le hL, h6⟩
  · exact isHyperbolicOrbit_iff_shear_ne_zero h.isContactForm hn (hΨ i).2.2.1 (hΨ i).1
      (hΨ i).2.2.2.1 (hΨ i).2.2.2.2.1 (hΨ i).2.2.2.2.2 (h3 i).1 (h3 i).2.1 (h3 i).2.2
        (h2.normalForm i)
  · refine hpos e' α' v' (fun x => ?_) h1.form_apply h6
    have h7 := h1.dotProduct_self x
    simp only [dotProduct, ← sq] at h7
    exact h7

end

end EmbeddedContact
