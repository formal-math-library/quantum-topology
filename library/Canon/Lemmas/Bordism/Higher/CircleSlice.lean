import Canon.Lemmas.Bordism.Higher.Trivialisation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic

/-!
# The slices of a family of bordisms are carried into each other

In a family of embedded bordisms with one interval in the direction `i₀`, the projection to the
box coordinates from `i₀` on and to the extended simplex is a submersion.  When the family stays,
in the earlier directions, between the first and the last interval, this submersion is proper over
the boxes, and transport along a connection carries any of its fibres, the slices of the family,
to any other one.  For the level `(m, 0, 0)` of three directions the slices are curves: a closed
curve of the family over one vertex of an edge moves to one over the other vertex.

## Main results

* `HigherBord.exists_isCurve_of_isCompact`: transport curves over a proper family.
* `HigherBord.PBordSimplex.exists_homeomorph_cutSlice`: two slices are homeomorphic, by a homotopy
  of their points in the family.
* `HigherBord.PBordSimplex.exists_circle_slice`: a circle that is a slice over one vertex of an
  edge is carried to one over the other vertex.
* `HigherBord.PBordSimplex.exists_map_fibre`: every map to a family is homotopic to a map to any
  of its fibres.
* `HigherBord.PBordSimplex.M_eq_empty_of_vertex`: a family with an empty fibre is empty.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace HigherBord

section Proper

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- **Transport over a proper family.**  A connection `L` tangent to the embedded manifold `M`
lifts the constant velocity `v` along a map `P`.  Then the transport curve of `v` from a point `x`
of `M` exists on `[0, 1]` and stays in `M`, as soon as the part of `M` over the straight line from
`P x` to `P x + v` is compact. -/
theorem exists_isCurve_of_isCompact {O M : Set E} {L : E → S →L[ℝ] E} {P : E → S} {v : S} {x : E}
    (hO : IsOpen O) (hL : ContDiffOn ℝ ∞ L O)
    (hM : ∀ e ∈ M, ∃ (c : ℕ) (F : E → Fin c → ℝ), IsLocalEquation M e F)
    (htan : ∀ e ∈ M, IsTangent M e (L e v)) (hPc : ContinuousOn P O)
    (hP : ∀ (γ : ℝ → E) (t : ℝ), γ t ∈ M → HasDerivAt γ (L (γ t) v) t →
      HasDerivAt (fun s ↦ P (γ s)) v t)
    (hx : x ∈ M) (hMO : M ⊆ O)
    (hC : IsCompact {e ∈ M | ∃ τ ∈ Icc (0 : ℝ) 1, P e = P x + τ • v}) :
    ∃ γ, γ 0 = x ∧ LineTransport.IsCurve O L v γ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ M ∧ P (γ τ) = P x + τ • v := by
  set C : Set E := {e ∈ M | ∃ τ ∈ Icc (0 : ℝ) 1, P e = P x + τ • v} with hCdef
  have hCO : C ⊆ O := fun e he ↦ hMO he.1
  obtain ⟨X, hXs, hXc, hX0, N, hN, hKN, -, hX⟩ := LineTransport.exists_field hO hL hC hCO v
  obtain ⟨Θ, hΘs, h0, hΘ, -⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  have hsnd : ∀ τ, (Θ τ (x, v)).2 = v := fun τ ↦ by
    have hd : ∀ t, HasDerivAt (fun t ↦ (Θ t (x, v)).2) 0 t := fun t ↦ by
      simpa [hX0, Function.comp_def] using
        (ContinuousLinearMap.snd ℝ E S).hasFDerivAt.comp_hasDerivAt t (hΘ t (x, v))
    simpa [h0] using is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) τ 0
  let γ : ℝ → E := fun τ ↦ (Θ τ (x, v)).1
  have hγ0 : γ 0 = x := by simp [γ, h0]
  have hγc : Continuous γ :=
    continuous_fst.comp (hΘs.continuous.comp (continuous_id.prodMk continuous_const))
  have hγd : ∀ τ, (γ τ, v) ∈ N → HasDerivAt γ (L (γ τ) v) τ := fun τ hτ ↦ by
    have h := (ContinuousLinearMap.fst ℝ E S).hasFDerivAt.comp_hasDerivAt τ (hΘ τ (x, v))
    have e : Θ τ (x, v) = (γ τ, v) := Prod.ext rfl (hsnd τ)
    rw [e, hX _ hτ] at h
    exact h
  let A : Set ℝ := γ ⁻¹' C ∩ (fun τ ↦ P (γ τ) - τ • v) ⁻¹' {P x}
  have hmem : ∀ {τ}, τ ∈ A ↔ γ τ ∈ C ∧ P (γ τ) = P x + τ • v := fun {τ} ↦ by
    simp [A, sub_eq_iff_eq_add]
  have hA0 : (0 : ℝ) ∈ A :=
    hmem.2 ⟨⟨hγ0 ▸ hx, 0, left_mem_Icc.2 zero_le_one, by simp [hγ0]⟩, by simp [hγ0]⟩
  have hAc : IsClosed A := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (hC.isClosed.preimage hγc)
      isClosed_singleton
    exact (hPc.comp hγc.continuousOn fun τ hτ ↦ hCO hτ).sub (by fun_prop)
  have hall : Icc (0 : ℝ) 1 ⊆ A := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hAc.inter isClosed_Icc) hA0 ?_
    rintro τ ⟨hτA, hτ⟩
    obtain ⟨hτC, hτP⟩ := hmem.1 hτA
    have hτN : (γ τ, v) ∈ N := hKN ⟨hτC, rfl⟩
    have hevN : ∀ᶠ t in 𝓝 τ, (γ t, v) ∈ N :=
      (hγc.prodMk continuous_const).continuousAt.preimage_mem_nhds (hN.mem_nhds hτN)
    -- the curve stays in the manifold for a short time
    have hev : ∀ᶠ t in 𝓝[≥] τ, γ t ∈ M := by
      obtain ⟨c, F, hF⟩ := hM _ hτC.1
      refine hF.eventually_mem_of_hasDerivAt (X := fun e ↦ L e v) hτC.1 ?_
        (Eventually.of_forall htan) (hevN.mono hγd)
      exact ((hL.contDiffAt (hO.mem_nhds (hCO hτC))).clm_apply contDiffAt_const).of_le (by simp)
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (hev.and (hevN.filter_mono nhdsWithin_le_nhds))
    have hd : ∀ t ∈ Icc τ b, HasDerivAt (fun t ↦ P (γ t) - t • v) 0 t := fun t ht ↦ by
      exact ((hP γ t (hsub ht).1 (hγd t (hsub ht).2)).sub
        ((hasDerivAt_id t).smul_const v)).congr_deriv (by simp)
    have hconst : ∀ t ∈ Icc τ b, P (γ t) = P x + t • v := fun t ht ↦ by
      have h := constant_of_has_deriv_right_zero
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) t ht
      rw [hτP, add_sub_cancel_right] at h
      exact sub_eq_iff_eq_add.1 h
    have hgt : ∀ᶠ t in 𝓝[≥] τ, t ∈ A ∩ Icc 0 1 := by
      filter_upwards [Icc_mem_nhdsGE hb, Icc_mem_nhdsGE hτ.2] with t ht ht'
      have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans ht'.1, ht'.2⟩
      exact ⟨hmem.2 ⟨⟨(hsub ht).1, t, ht1, hconst t ht⟩, hconst t ht⟩, ht1⟩
    exact nhdsWithin_mono _ Ioi_subset_Ici_self (hgt.mono fun t ht ↦ ht.1)
  refine ⟨γ, hγ0, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have h := (hmem.1 (hall hτ)).1
    exact ⟨hCO h, hγd τ (hKN ⟨h, rfl⟩)⟩
  · exact ⟨(hmem.1 (hall hτ)).1.1, (hmem.1 (hall hτ)).2⟩

end Proper

namespace PBordSimplex

variable {r n d l : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex r n d k l) (i₀ : Fin d)

/-- Over a direction `i₀` with one interval a family carries a connection: smooth lifts, tangent
to the family, of the changes `p.2` of the simplex coordinates and `p.1` of the relative positions
between the walls in the directions from `i₀` on. -/
theorem exists_cutLift (hk : k i₀ = 0) {lo hi : Fin d → (Fin (l + 1) → ℝ) → ℝ}
    (hlo : ∀ i, ContDiff ℝ ∞ (lo i)) (hhi : ∀ i, ContDiff ℝ ∞ (hi i))
    (elo : ∀ i s, lo i s.1 = (σ.I i).a 0 s) (ehi : ∀ i s, hi i s.1 = (σ.I i).b (Fin.last _) s) :
    ∃ L : Ambient r d l →
        (({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) →L[ℝ] Ambient r d l,
      ContDiffOn ℝ ∞ L (betweenWalls lo hi) ∧ ∀ e ∈ Total.toAmbient '' σ.M,
        ∀ p : ({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ), p.2 ∈ simplexDirection l →
          IsTangent (Total.toAmbient '' σ.M) e (L e p) ∧ (L e p).2.2 = p.2 ∧
            ∀ j : {j : Fin d // i₀ ≤ j}, (L e p).2.1 j =
              wallRate (lo j) (hi j) j e p.2 + p.1 j * (hi j e.2.2 - lo j e.2.2) := by
  classical
  let O : Set (Ambient r d l) := betweenWalls lo hi
  have hO : IsOpen O := by
    simp only [O, betweenWalls, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt ((hlo i).continuous.comp (by fun_prop)) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) ((hhi i).continuous.comp (by fun_prop)))
  let M' : Set (Ambient r d l) := Total.toAmbient '' σ.M
  let t : Ambient r d l →
      Set ((({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) →L[ℝ] Ambient r d l) := fun e ↦
    {L | e ∈ M' → ∀ p : ({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ),
      p.2 ∈ simplexDirection l → IsTangent M' e (L p) ∧ (L p).2.2 = p.2 ∧
        ∀ j : {j : Fin d // i₀ ≤ j}, (L p).2.1 j =
          wallRate (lo j) (hi j) j e p.2 + p.1 j * (hi j e.2.2 - lo j e.2.2)}
  have ht : ∀ e, Convex ℝ (t e) := by
    intro e L₁ h₁ L₂ h₂ a b _ _ hab he p hp
    obtain ⟨t₁, p₁, c₁⟩ := h₁ he p hp
    obtain ⟨t₂, p₂, c₂⟩ := h₂ he p hp
    refine ⟨fun c F hF ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp [t₁ c F hF, t₂ c F hF]
    · simp [p₁, p₂, ← add_smul, hab]
    · simp [c₁ i, c₂ i, ← add_mul, hab]
  obtain ⟨L, hL, hLt⟩ := exists_contDiffOn_forall_mem_convex hO ht fun e he ↦ by
    by_cases heM : e ∈ M'
    case neg =>
      -- away from the family there is no condition
      have hcl : e ∉ closure M' := fun hc ↦ heM <| by
        have hsum : ∑ i, e.2.2 i = 1 := by
          have hs : IsClosed {y : Ambient r d l | ∑ i, y.2.2 i = 1} :=
            isClosed_eq (by fun_prop) continuous_const
          exact closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2.2.2) hs hc
        refine mem_toAmbient_image.2 ⟨hsum, σ.isClosed _ ?_ fun i ↦ ?_⟩
        · rw [Total.isInducing_toAmbient.closure_eq_preimage_closure_image]
          exact hc
        · rw [← elo, ← ehi]
          exact he i
      exact ⟨0, (closure M')ᶜ, isClosed_closure.isOpen_compl, hcl, contDiffOn_const,
        fun y hy _ hyM ↦ absurd (subset_closure hyM) hy⟩
    obtain ⟨x, hx, rfl⟩ := heM
    let π : (Fin (l + 1) → ℝ) →L[ℝ] (Fin (l + 1) → ℝ) :=
      ContinuousLinearMap.id ℝ _ -
        (∑ j, (ContinuousLinearMap.proj j : (Fin (l + 1) → ℝ) →L[ℝ] ℝ)).smulRight
          (Pi.single 0 1)
    have hπ : ∀ v, π v ∈ simplexDirection l := fun v ↦ by
      simp [π, mem_simplexDirection, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hπv : ∀ v ∈ simplexDirection l, π v = v := fun v hv ↦ by
      simp [π, (mem_simplexDirection _).1 hv]
    have hsimp : ∀ y ∈ M', ∀ w, IsTangent M' y w → w.2.2 ∈ simplexDirection l := by
      rintro _ ⟨y, hy, rfl⟩ w hw
      obtain ⟨-, c, F, -, hF, hle, -⟩ := σ.submersion y hy
      exact hle w (hw c F hF)
    have hcut : IsSubmersiveOnAt (n + l) M' (cutProj r d l i₀)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
      obtain ⟨hb₁, hb₂⟩ := σ.subset_box x hx i₀
      refine σ.cut_submersive i₀ 0 x hx hb₁.le ?_
      rw [show (0 : Fin (k i₀ + 1)) = Fin.last (k i₀) from Fin.ext (by simp [hk])]
      exact hb₂.le
    let W : Ambient r d l → (({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) →L[ℝ]
        ({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ) := fun y ↦
      (ContinuousLinearMap.pi fun j : {j : Fin d // i₀ ≤ j} ↦
        ((wallRate (lo j) (hi j) j y).comp (π.comp (ContinuousLinearMap.snd ℝ _ _)) +
          (hi j y.2.2 - lo j y.2.2) • (ContinuousLinearMap.proj j).comp
            (ContinuousLinearMap.fst ℝ _ _))).prod (π.comp (ContinuousLinearMap.snd ℝ _ _))
    have hW : ContDiffOn ℝ ∞ W O := by
      refine contDiffOn_clm_apply.2 fun p y hy ↦ ContDiffAt.contDiffWithinAt ?_
      refine (contDiffAt_pi.2 fun j ↦ ?_).prodMk contDiffAt_const
      have hs : ContDiffAt ℝ ∞ (fun z : Ambient r d l ↦ z.2.2) y := contDiffAt_snd.snd
      have h1 : ContDiffAt ℝ ∞ (fun z : Ambient r d l ↦ z.2.1 j) y :=
        contDiffAt_pi.1 contDiffAt_snd.fst j.1
      have hl := (hlo j).contDiffAt.comp y hs
      have hh := (hhi j).contDiffAt.comp y hs
      have dl := ((hlo j).fderiv_right (m := ∞) le_rfl).contDiffAt.comp y hs
      have dh := ((hhi j).fderiv_right (m := ∞) le_rfl).contDiffAt.comp y hs
      have hne : hi j y.2.2 - lo j y.2.2 ≠ 0 := by linarith [(hy j).1, (hy j).2]
      exact ((dl.add (((h1.sub hl).div (hh.sub hl) hne).smul (dh.sub dl))).clm_apply
        contDiffAt_const).add ((hh.sub hl).mul contDiffAt_const)
    obtain ⟨L, U, hU, hxU, hLs, hL⟩ := IsSubmersiveOnAt.exists_tangent_lift
      (P := LinearMap.toContinuousLinearMap (cutProj r d l i₀)) (W := W) hcut
      (fun y hy w hw ↦ ⟨trivial, hsimp y hy w hw⟩)
      (Filter.Eventually.mono (hO.mem_nhds he) fun y hy ↦ hW.contDiffAt (hO.mem_nhds hy))
      (fun y v ↦ ⟨trivial, hπ v.2⟩)
    refine ⟨L, U, hU, hxU, hLs, fun y hy _ hyM p hp ↦ ?_⟩
    obtain ⟨htan, hP⟩ := hL y hy hyM p
    refine ⟨htan, ?_, fun j ↦ ?_⟩
    · simpa [cutProj, W, hπv p.2 hp] using congrArg Prod.snd hP
    · have h := congrFun (congrArg Prod.fst hP) j
      simpa [cutProj, W, hπv p.2 hp, mul_comm] using h
  refine ⟨L, hL, fun e he ↦ hLt e ?_ he⟩
  obtain ⟨x, hx, rfl⟩ := he
  intro i
  obtain ⟨h₁, h₂⟩ := σ.subset_box x hx i
  exact ⟨(elo i x.2.2).trans_lt h₁, h₂.trans_eq (ehi i x.2.2).symm⟩

variable {i₀} in
/-- Let a family have one interval in the direction `i₀` and let it, in the directions before
`i₀`, stay between the first and the last interval.  Then the transport curves of the connection
exist as long as the relative positions stay between the walls. -/
theorem exists_cutCurve {lo hi : Fin d → (Fin (l + 1) → ℝ) → ℝ}
    (hlo : ∀ i, ContDiff ℝ ∞ (lo i)) (hhi : ∀ i, ContDiff ℝ ∞ (hi i))
    (elo : ∀ i s, lo i s.1 = (σ.I i).a 0 s) (ehi : ∀ i s, hi i s.1 = (σ.I i).b (Fin.last _) s)
    (hends : ∀ i < i₀, ∀ x ∈ σ.M,
      (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last _) x.2.2)
    {L : Ambient r d l → (({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) →L[ℝ] Ambient r d l}
    (hL : ContDiffOn ℝ ∞ L (betweenWalls lo hi))
    {p : ({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ)} (hp : p.2 ∈ simplexDirection l)
    (hLM : ∀ e ∈ Total.toAmbient '' σ.M,
      IsTangent (Total.toAmbient '' σ.M) e (L e p) ∧ (L e p).2.2 = p.2 ∧
        ∀ j : {j : Fin d // i₀ ≤ j}, (L e p).2.1 j =
          wallRate (lo j) (hi j) j e p.2 + p.1 j * (hi j e.2.2 - lo j e.2.2))
    {e : Ambient r d l} (he : e ∈ Total.toAmbient '' σ.M)
    (hpe : ∀ j : {j : Fin d // i₀ ≤ j}, boxFrac (lo j) (hi j) j e + p.1 j ∈ Ioo (0 : ℝ) 1) :
    ∃ γ, γ 0 = e ∧ LineTransport.IsCurve (betweenWalls lo hi) L p γ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ Total.toAmbient '' σ.M ∧ (γ τ).2.2 = e.2.2 + τ • p.2 ∧
        ∀ j : {j : Fin d // i₀ ≤ j},
          boxFrac (lo j) (hi j) j (γ τ) = boxFrac (lo j) (hi j) j e + τ * p.1 j := by
  classical
  let O : Set (Ambient r d l) := betweenWalls lo hi
  have hO : IsOpen O := by
    simp only [O, betweenWalls, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt ((hlo i).continuous.comp (by fun_prop)) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) ((hhi i).continuous.comp (by fun_prop)))
  let M' : Set (Ambient r d l) := Total.toAmbient '' σ.M
  have hMO : M' ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩ i
    obtain ⟨h₁, h₂⟩ := σ.subset_box x hx i
    exact ⟨(elo i x.2.2).trans_lt h₁, h₂.trans_eq (ehi i x.2.2).symm⟩
  have hlt : ∀ i (s : ExtSimplex l), lo i s.1 < hi i s.1 := fun i s ↦ by
    rw [elo, ehi]
    exact ((σ.I i).lt 0 s).trans_le ((σ.I i).b_mono 0 _ (Fin.zero_le _) s)
  let P : Ambient r d l → ({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ) := fun e ↦
    (fun j ↦ boxFrac (lo j) (hi j) j e, e.2.2)
  have hPc : ContinuousOn P O := by
    refine (continuousOn_pi.2 fun j ↦ ?_).prodMk (by fun_prop)
    have h1 := (hlo j).continuous
    have h2 := (hhi j).continuous
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
    linarith [(hy j).1, (hy j).2]
  have hP : ∀ (γ : ℝ → Ambient r d l) (t : ℝ), γ t ∈ M' → HasDerivAt γ (L (γ t) p) t →
      HasDerivAt (fun s ↦ P (γ s)) p t := by
    intro γ t ht hγ
    obtain ⟨-, h22, h21⟩ := hLM _ ht
    have hd22 : HasDerivAt (fun t ↦ (γ t).2.2) p.2 t := by
      have h := ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
        ).hasFDerivAt.comp_hasDerivAt t hγ
      simpa [Function.comp_def, h22] using h
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun j ↦ ?_) hd22
    have hp : HasDerivAt (fun t ↦ (γ t).2.1 j) ((L (γ t) p).2.1 j) t :=
      ((ContinuousLinearMap.proj j.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))))
        ).hasFDerivAt.comp_hasDerivAt t hγ
    have hl := ((hlo j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd22
    have hh := ((hhi j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd22
    have hne : hi j (γ t).2.2 - lo j (γ t).2.2 ≠ 0 := by
      linarith [(hMO ht j).1, (hMO ht j).2]
    refine ((hp.sub hl).div (hh.sub hl) hne).congr_deriv ?_
    simp only [h21, wallRate, boxFrac, add_apply, Pi.sub_apply, smul_apply, sub_apply,
      smul_eq_mul, Function.comp_apply]
    field_simp
    ring
  have hM : ∀ e ∈ M', ∃ (c : ℕ) (F : Ambient r d l → Fin c → ℝ), IsLocalEquation M' e F := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨-, c, F, -, hF, -, -⟩ := σ.submersion y hy
    exact ⟨c, F, hF⟩
  -- the family is compact over the line
  have hC : IsCompact {e' ∈ M' | ∃ τ ∈ Icc (0 : ℝ) 1, P e' = P e + τ • p} := by
    obtain ⟨x, hx, rfl⟩ := he
    choose lo₁ hlo₁ elo₁ using fun i ↦ (σ.I i).smooth_b 0
    choose hi₁ hhi₁ ehi₁ using fun i ↦ (σ.I i).smooth_a (Fin.last _)
    have hsum : ∀ τ : ℝ, ∑ j, (x.2.2.1 + τ • p.2) j = 1 := fun τ ↦ by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, (mem_simplexDirection _).1 hp, x.2.2.2]
    let line : ℝ → ExtSimplex l := fun τ ↦ ⟨x.2.2.1 + τ • p.2, hsum τ⟩
    have hline : Continuous line := Continuous.subtype_mk (by fun_prop) _
    let T : (Fin d → ℝ) × ℝ → Fin d → ℝ := fun q i ↦
      lo i (line q.2).1 + q.1 i * (hi i (line q.2).1 - lo i (line q.2).1)
    have hT : Continuous T := continuous_pi fun i ↦ by
      have h1 := (hlo i).continuous
      have h2 := (hhi i).continuous
      have h5 : Continuous fun q : (Fin d → ℝ) × ℝ ↦ (line q.2).1 :=
        continuous_subtype_val.comp (hline.comp continuous_snd)
      fun_prop
    let D : Set ((Fin d → ℝ) × ℝ) := ((univ.pi fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) ∩
      ({q | ∀ j : {j : Fin d // i₀ ≤ j},
          q.1 j = boxFrac (lo j) (hi j) j x.toAmbient + q.2 * p.1 j} ∩
        {q | ∀ i : {i : Fin d // i < i₀},
          lo₁ i (line q.2).1 ≤ T q i ∧ T q i ≤ hi₁ i (line q.2).1})
    have hD : IsCompact D := by
      refine ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc).inter_right
        (IsClosed.inter ?_ ?_)
      · simp only [ofPred_forall]
        exact isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop)
      · simp only [ofPred_forall]
        refine isClosed_iInter fun i ↦ ?_
        have h3 := (hlo₁ i).continuous
        have h4 := (hhi₁ i).continuous
        have h5 : Continuous fun q : (Fin d → ℝ) × ℝ ↦ (line q.2).1 :=
          continuous_subtype_val.comp (hline.comp continuous_snd)
        have h6 : Continuous fun q ↦ T q i := (continuous_apply i.1).comp hT
        exact (isClosed_le (h3.comp h5) h6).inter (isClosed_le h6 (h4.comp h5))
    let Q : Set ((Fin d → ℝ) × ExtSimplex l) := (fun q ↦ (T q, line q.2)) '' D
    have hQ : IsCompact Q := hD.image (hT.prodMk (hline.comp continuous_snd))
    have hfr : ∀ y ∈ σ.M, ∀ i, boxFrac (lo i) (hi i) i y.toAmbient ∈ Ioo (0 : ℝ) 1 := by
      intro y hy i
      have h := hMO ⟨y, hy, rfl⟩ i
      have hpos := sub_pos.2 (hlt i y.2.2)
      exact ⟨div_pos (sub_pos.2 h.1) hpos, (div_lt_one hpos).2 (sub_lt_sub_right h.2 _)⟩
    have hQbox : Q ⊆ boxFamily σ.I := by
      rintro _ ⟨⟨u, τ⟩, ⟨⟨hu, hτ⟩, hu₁, hu₂⟩, rfl⟩ i
      rcases lt_or_ge i i₀ with hi' | hi'
      · obtain ⟨h₁, h₂⟩ := hu₂ ⟨i, hi'⟩
        rw [elo₁] at h₁
        rw [ehi₁] at h₂
        exact ⟨((σ.I i).lt 0 _).trans_le h₁, h₂.trans_lt ((σ.I i).lt _ _)⟩
      · have h : u i ∈ Ioo (0 : ℝ) 1 := by
          rw [show u i = _ from hu₁ ⟨i, hi'⟩]
          have := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem (hfr x hx i) (hpe ⟨i, hi'⟩) hτ
          simpa using this
        have hpos := sub_pos.2 (hlt i (line τ))
        constructor
        · rw [← elo]
          show lo i _ < lo i _ + u i * (hi i _ - lo i _)
          linarith [mul_pos h.1 hpos]
        · rw [← ehi]
          show lo i _ + u i * (hi i _ - lo i _) < hi i _
          linarith [mul_lt_of_lt_one_left hpos h.2]
    convert (σ.proper Q hQbox hQ).image Total.continuous_toAmbient using 1
    ext e'
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, τ, hτ, hPe⟩
      have hs : y.2.2 = line τ := Subtype.ext (congrArg Prod.snd hPe)
      have hT' : T (fun i ↦ boxFrac (lo i) (hi i) i y.toAmbient, τ) = y.2.1 := by
        funext i
        have h := (sub_pos.2 (hlt i y.2.2)).ne'
        simp only [T, boxFrac, Total.toAmbient, ← hs]
        field_simp
        ring
      refine ⟨y, ⟨hy, ⟨(fun i ↦ boxFrac (lo i) (hi i) i y.toAmbient, τ),
        ⟨⟨fun i _ ↦ Ioo_subset_Icc_self (hfr y hy i), hτ⟩,
          fun j ↦ congrFun (congrArg Prod.fst hPe) j, fun i ↦ ?_⟩,
        Prod.ext hT' hs.symm⟩⟩, rfl⟩
      rw [hT', elo₁, ehi₁, ← hs]
      exact hends i i.2 y hy
    · rintro ⟨y, ⟨hy, ⟨⟨u, τ⟩, ⟨⟨hu, hτ⟩, hu₁, hu₂⟩, hq⟩⟩, rfl⟩
      have hs : line τ = y.2.2 := congrArg Prod.snd hq
      refine ⟨⟨y, hy, rfl⟩, τ, hτ, Prod.ext (funext fun j ↦ ?_) (congrArg Subtype.val hs.symm)⟩
      refine Eq.trans ?_ (hu₁ j)
      have h := (sub_pos.2 (hlt j y.2.2)).ne'
      have hj : lo j (line τ).1 + u j * (hi j (line τ).1 - lo j (line τ).1) = y.2.1 j :=
        congrFun (congrArg Prod.fst hq) j
      show (y.2.1 j - lo j y.2.2.1) / (hi j y.2.2.1 - lo j y.2.2.1) = u j
      rw [← hj, hs]
      field_simp
      ring
  obtain ⟨γ, hγ0, hγ, hγM⟩ := exists_isCurve_of_isCompact hO hL hM (fun e he ↦ (hLM e he).1) hPc hP
    he hMO hC
  exact ⟨γ, hγ0, hγ, fun τ hτ ↦ ⟨(hγM τ hτ).1, congrArg Prod.snd (hγM τ hτ).2,
    fun j ↦ congrFun (congrArg Prod.fst (hγM τ hτ).2) j⟩⟩

/-- The points of a family over the point `s` of the extended simplex whose box coordinates in the
directions from `i₀` on are those of `t`. -/
def cutSlice (t : Fin d → ℝ) (s : ExtSimplex l) : Set σ.M :=
  {x | x.1.2.2 = s ∧ ∀ j, i₀ ≤ j → x.1.2.1 j = t j}

variable {i₀} in
/-- **Slices are carried into each other.**  Let a family have one interval in the direction `i₀`
and let it, in the directions before `i₀`, stay between the first and the last interval.  Then any
two of its slices at heights inside the boxes are homeomorphic, and the homeomorphism moves the
points of the first slice to the second by a homotopy in the family. -/
theorem exists_homeomorph_cutSlice (hk : k i₀ = 0)
    (hends : ∀ i < i₀, ∀ x ∈ σ.M,
      (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last _) x.2.2)
    {t t' : Fin d → ℝ} {s s' : ExtSimplex l}
    (ht : ∀ j, i₀ ≤ j → t j ∈ Ioo ((σ.I j).a 0 s) ((σ.I j).b (Fin.last _) s))
    (ht' : ∀ j, i₀ ≤ j → t' j ∈ Ioo ((σ.I j).a 0 s') ((σ.I j).b (Fin.last _) s')) :
    ∃ h : σ.cutSlice i₀ t s ≃ₜ σ.cutSlice i₀ t' s',
      ContinuousMap.Homotopic ⟨fun x ↦ x.1, continuous_subtype_val⟩
        ⟨fun x ↦ (h x).1, continuous_subtype_val.comp h.continuous⟩ := by
  choose lo hlo elo using fun i ↦ (σ.I i).smooth_a 0
  choose hi hhi ehi using fun i ↦ (σ.I i).smooth_b (Fin.last _)
  obtain ⟨L, hL, hLM⟩ := σ.exists_cutLift i₀ hk hlo hhi elo ehi
  set O : Set (Ambient r d l) := betweenWalls lo hi
  have hO : IsOpen O := by
    simp only [O, betweenWalls, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt ((hlo i).continuous.comp (by fun_prop)) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) ((hhi i).continuous.comp (by fun_prop)))
  have hlt : ∀ i (s : ExtSimplex l), 0 < hi i s.1 - lo i s.1 := fun i s ↦ by
    rw [elo, ehi]
    exact sub_pos.2 (((σ.I i).lt 0 s).trans_le ((σ.I i).b_mono 0 _ (Fin.zero_le _) s))
  let φ : σ.M ≃ₜ Total.toAmbient '' σ.M :=
    Topology.IsEmbedding.homeomorphImage ⟨Total.isInducing_toAmbient, Total.toAmbient_injective⟩ σ.M
  have hφ : ∀ e : Total.toAmbient '' σ.M, (φ.symm e).1.toAmbient = e.1 := fun e ↦
    congrArg Subtype.val (φ.apply_symm_apply e)
  -- the relative positions of the heights
  let u : (Fin d → ℝ) → ExtSimplex l → Fin d → ℝ := fun t s j ↦
    (t j - lo j s.1) / (hi j s.1 - lo j s.1)
  have hu : ∀ {t : Fin d → ℝ} {s : ExtSimplex l},
      (∀ j, i₀ ≤ j → t j ∈ Ioo ((σ.I j).a 0 s) ((σ.I j).b (Fin.last _) s)) →
        ∀ j, i₀ ≤ j → u t s j ∈ Ioo (0 : ℝ) 1 := fun {t s} ht j hj ↦ by
    obtain ⟨h₁, h₂⟩ := ht j hj
    rw [← elo] at h₁
    rw [← ehi] at h₂
    exact ⟨div_pos (sub_pos.2 h₁) (hlt j s), (div_lt_one (hlt j s)).2 (sub_lt_sub_right h₂ _)⟩
  have hslice : ∀ {t : Fin d → ℝ} {s : ExtSimplex l} {x : σ.M}, x ∈ σ.cutSlice i₀ t s ↔
      x.1.toAmbient.2.2 = s.1 ∧
        ∀ j : {j : Fin d // i₀ ≤ j}, boxFrac (lo j) (hi j) j x.1.toAmbient = u t s j := by
    intro t s x
    refine ⟨fun h ↦ ⟨congrArg Subtype.val h.1, fun j ↦ ?_⟩, fun h ↦ ?_⟩
    · rw [boxFrac, show x.1.toAmbient.2.2 = s.1 from congrArg Subtype.val h.1,
        show x.1.toAmbient.2.1 j = t j from h.2 j j.2]
    · refine ⟨Subtype.ext h.1, fun j hj ↦ ?_⟩
      have h2 := h.2 ⟨j, hj⟩
      rw [boxFrac, h.1] at h2
      have h3 : x.1.toAmbient.2.1 j = t j := by simpa [u, div_left_inj' (hlt j s).ne'] using h2
      exact h3
  -- the displacement from one height to another
  let p : (Fin d → ℝ) → (Fin d → ℝ) → ExtSimplex l → ExtSimplex l →
      ({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ) := fun t t' s s' ↦
    (fun j ↦ u t' s' j - u t s j, s'.1 - s.1)
  have hcurve : ∀ {t t' : Fin d → ℝ} {s s' : ExtSimplex l},
      (∀ j, i₀ ≤ j → u t s j ∈ Ioo (0 : ℝ) 1) → (∀ j, i₀ ≤ j → u t' s' j ∈ Ioo (0 : ℝ) 1) →
        ∀ x ∈ σ.cutSlice i₀ t s, ∀ τ ∈ Icc (0 : ℝ) 1,
          ∃ γ, γ 0 = x.1.toAmbient ∧ LineTransport.IsCurve O L (τ • p t t' s s') γ ∧
            γ 1 ∈ Total.toAmbient '' σ.M ∧ (γ 1).2.2 = s.1 + τ • (s'.1 - s.1) ∧
              ∀ j : {j : Fin d // i₀ ≤ j}, boxFrac (lo j) (hi j) j (γ 1) =
                u t s j + τ * (u t' s' j - u t s j) := by
    intro t t' s s' hu hu' x hx τ hτ
    obtain ⟨hx₁, hx₂⟩ := hslice.1 hx
    have hp : (τ • p t t' s s').2 ∈ simplexDirection l := Submodule.smul_mem _ _ <| by
      simp [p, mem_simplexDirection, Finset.sum_sub_distrib, s.2, s'.2]
    obtain ⟨γ, hγ0, hγ, hγM⟩ := σ.exists_cutCurve hlo hhi elo ehi hends hL hp
      (fun e he ↦ hLM e he _ hp) ⟨x.1, x.2, rfl⟩ fun j ↦ by
        rw [hx₂]
        exact (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem (hu j j.2) (hu' j j.2) hτ
    obtain ⟨h₁, h₂, h₃⟩ := hγM 1 (right_mem_Icc.2 zero_le_one)
    refine ⟨γ, hγ0, hγ, h₁, ?_, fun j ↦ ?_⟩
    · rw [h₂, hx₁, one_smul]
      rfl
    · rw [h₃, hx₂, one_mul]
      rfl
  -- the motion of one slice to another
  let F : ∀ {t t' : Fin d → ℝ} {s s' : ExtSimplex l},
      (∀ j, i₀ ≤ j → u t s j ∈ Ioo (0 : ℝ) 1) → (∀ j, i₀ ≤ j → u t' s' j ∈ Ioo (0 : ℝ) 1) →
        C(unitInterval × σ.cutSlice i₀ t s, σ.M) := fun {t t' s s'} hu hu' ↦
    ⟨fun q ↦ φ.symm ⟨LineTransport.endPoint O L q.2.1.1.toAmbient ((q.1 : ℝ) • p t t' s s'), by
        obtain ⟨γ, hγ0, hγ, hγM, -⟩ := hcurve hu hu' q.2.1 q.2.2 q.1 q.1.2
        rw [LineTransport.endPoint_eq hO hL hγ hγ0]
        exact hγM⟩, by
      refine φ.symm.continuous.comp (Continuous.subtype_mk
        (continuous_iff_continuousAt.2 fun q ↦ ?_) _)
      obtain ⟨γ, hγ0, hγ, -⟩ := hcurve hu hu' q.2.1 q.2.2 q.1 q.1.2
      have h := (LineTransport.contDiffAt_endPoint hO hL hγ).continuousAt
      rw [hγ0] at h
      refine h.comp_of_eq (f := fun q : unitInterval × σ.cutSlice i₀ t s ↦
        (q.2.1.1.toAmbient, (q.1 : ℝ) • p t t' s s')) ?_ rfl
      refine Continuous.continuousAt (Continuous.prodMk (Total.continuous_toAmbient.comp ?_) ?_)
      · fun_prop
      · fun_prop⟩
  have hF0 : ∀ {t t' : Fin d → ℝ} {s s' : ExtSimplex l}
      (hu : ∀ j, i₀ ≤ j → u t s j ∈ Ioo (0 : ℝ) 1) (hu' : ∀ j, i₀ ≤ j → u t' s' j ∈ Ioo (0 : ℝ) 1)
      (x : σ.cutSlice i₀ t s), F hu hu' (0, x) = x.1 := by
    intro t t' s s' hu hu' x
    obtain ⟨γ, hγ0, hγ, -⟩ := hcurve hu hu' x.1 x.2 0 (left_mem_Icc.2 zero_le_one)
    have hxO : x.1.1.toAmbient ∈ O := hγ0 ▸ (hγ 0 (left_mem_Icc.2 zero_le_one)).1
    have hc : LineTransport.IsCurve O L ((0 : ℝ) • p t t' s s') fun _ ↦ x.1.1.toAmbient :=
      fun τ _ ↦ ⟨hxO, by simpa using hasDerivAt_const τ x.1.1.toAmbient⟩
    refine Subtype.ext (Total.toAmbient_injective ((hφ _).trans ?_))
    exact LineTransport.endPoint_eq hO hL hc rfl
  have hF1 : ∀ {t t' : Fin d → ℝ} {s s' : ExtSimplex l}
      (hu : ∀ j, i₀ ≤ j → u t s j ∈ Ioo (0 : ℝ) 1) (hu' : ∀ j, i₀ ≤ j → u t' s' j ∈ Ioo (0 : ℝ) 1)
      (x : σ.cutSlice i₀ t s), F hu hu' (1, x) ∈ σ.cutSlice i₀ t' s' := by
    intro t t' s s' hu hu' x
    obtain ⟨γ, hγ0, hγ, -, h₁, h₂⟩ := hcurve hu hu' x.1 x.2 1 (right_mem_Icc.2 zero_le_one)
    have he : (F hu hu' (1, x)).1.toAmbient = γ 1 :=
      (hφ _).trans (LineTransport.endPoint_eq hO hL hγ hγ0)
    refine hslice.2 ⟨?_, fun j ↦ ?_⟩
    · rw [he, h₁, one_smul, add_sub_cancel]
    · rw [he, h₂, one_mul, add_sub_cancel]
  have hF2 : ∀ {t t' : Fin d → ℝ} {s s' : ExtSimplex l}
      (hu : ∀ j, i₀ ≤ j → u t s j ∈ Ioo (0 : ℝ) 1) (hu' : ∀ j, i₀ ≤ j → u t' s' j ∈ Ioo (0 : ℝ) 1)
      (x : σ.cutSlice i₀ t s), F hu' hu (1, ⟨F hu hu' (1, x), hF1 hu hu' x⟩) = x.1 := by
    intro t t' s s' hu hu' x
    obtain ⟨γ, hγ0, hγ, -⟩ := hcurve hu hu' x.1 x.2 1 (right_mem_Icc.2 zero_le_one)
    refine Subtype.ext (Total.toAmbient_injective ((hφ _).trans ?_))
    have h := LineTransport.endPoint_endPoint_neg hO hL hγ
    rw [hγ0] at h
    refine Eq.trans ?_ h
    show LineTransport.endPoint O L (F hu hu' (1, x)).1.toAmbient _ = _
    rw [show (F hu hu' (1, x)).1.toAmbient = _ from hφ _]
    congr 1
    simp [p, Prod.ext_iff, funext_iff]
  let h : σ.cutSlice i₀ t s ≃ₜ σ.cutSlice i₀ t' s' :=
    { toFun x := ⟨F (hu ht) (hu ht') (1, x), hF1 (hu ht) (hu ht') x⟩
      invFun x := ⟨F (hu ht') (hu ht) (1, x), hF1 (hu ht') (hu ht) x⟩
      left_inv x := Subtype.ext (hF2 (hu ht) (hu ht') x)
      right_inv x := Subtype.ext (hF2 (hu ht') (hu ht) x)
      continuous_toFun := ((F (hu ht) (hu ht')).continuous.comp (by fun_prop)).subtype_mk _
      continuous_invFun := ((F (hu ht') (hu ht)).continuous.comp (by fun_prop)).subtype_mk _ }
  exact ⟨h, ⟨⟨F (hu ht) (hu ht'), fun x ↦ hF0 (hu ht) (hu ht') x, fun x ↦ rfl⟩⟩⟩

variable {i₀} in
/-- Any map to a slice of a family is carried, by a homotopy in the family, to a map to any other
slice; an injective map stays injective, and a map onto the slice stays one. -/
theorem exists_map_cutSlice {Z : Type*} [TopologicalSpace Z] (hk : k i₀ = 0)
    (hends : ∀ i < i₀, ∀ x ∈ σ.M,
      (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last _) x.2.2)
    {t t' : Fin d → ℝ} {s s' : ExtSimplex l}
    (ht : ∀ j, i₀ ≤ j → t j ∈ Ioo ((σ.I j).a 0 s) ((σ.I j).b (Fin.last _) s))
    (ht' : ∀ j, i₀ ≤ j → t' j ∈ Ioo ((σ.I j).a 0 s') ((σ.I j).b (Fin.last _) s'))
    (c : C(Z, σ.M)) (hc : ∀ z, c z ∈ σ.cutSlice i₀ t s) :
    ∃ c' : C(Z, σ.M), c.Homotopic c' ∧ (∀ z, c' z ∈ σ.cutSlice i₀ t' s') ∧
      (Function.Injective c → Function.Injective c') ∧
      (range c = σ.cutSlice i₀ t s → range c' = σ.cutSlice i₀ t' s') := by
  obtain ⟨h, hh⟩ := σ.exists_homeomorph_cutSlice hk hends ht ht'
  let f : C(Z, σ.cutSlice i₀ t s) := ⟨fun z ↦ ⟨c z, hc z⟩, c.continuous.subtype_mk _⟩
  refine ⟨⟨fun z ↦ (h (f z)).1, by fun_prop⟩, hh.comp (.refl f), fun z ↦ (h (f z)).2,
    fun hi z z' hz ↦ hi ?_, fun hr ↦ Subset.antisymm ?_ fun x hx ↦ ?_⟩
  · exact congrArg Subtype.val (h.injective (Subtype.ext hz))
  · rintro _ ⟨z, rfl⟩
    exact (h (f z)).2
  · obtain ⟨z, hz⟩ : (h.symm ⟨x, hx⟩).1 ∈ range c := by
      rw [hr]
      exact (h.symm ⟨x, hx⟩).2
    refine ⟨z, ?_⟩
    have e : f z = h.symm ⟨x, hx⟩ := Subtype.ext hz
    show (h (f z)).1 = x
    rw [e, h.apply_symm_apply]

/-- Every map to a family is homotopic to a map to any of its fibres. -/
theorem exists_map_fibre {Z : Type*} [TopologicalSpace Z] (c : C(Z, σ.M)) (s : ExtSimplex l) :
    ∃ c' : C(Z, σ.M), c.Homotopic c' ∧ ∀ z, (c' z).1.2.2 = s := by
  obtain ⟨Θ, Ψ, hΘM, hΨM, hinv, hΘ, hΨ⟩ := σ.exists_trivialization s
  let φ : σ.M ≃ₜ Total.toAmbient '' σ.M :=
    Topology.IsEmbedding.homeomorphImage ⟨Total.isInducing_toAmbient, Total.toAmbient_injective⟩ σ.M
  -- the motion in the product of the fibre with the simplex
  let E : unitInterval × Z → Ambient r d l := fun q ↦
    ((Θ (c q.2).1.toAmbient).1, (Θ (c q.2).1.toAmbient).2.1,
      (c q.2).1.2.2.1 + (q.1 : ℝ) • (s.1 - (c q.2).1.2.2.1))
  have hE : ∀ q, E q ∈ Total.toAmbient '' {y | ((y.1, y.2.1, s) : Total r d l) ∈ σ.M} := by
    intro q
    obtain ⟨y, hy, hyΘ⟩ := hΘM ⟨(c q.2).1, (c q.2).2, rfl⟩
    refine ⟨(y.1, y.2.1, ⟨(c q.2).1.2.2.1 + (q.1 : ℝ) • (s.1 - (c q.2).1.2.2.1), ?_⟩), hy, ?_⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, s.2,
        (c q.2).1.2.2.2]
    · simp only [E, ← hyΘ]
      rfl
  have hEc : Continuous E := by
    have h : Continuous fun q : unitInterval × Z ↦ Θ (c q.2).1.toAmbient :=
      continuous_iff_continuousAt.2 fun q ↦
        ((hΘ _ ⟨_, (c q.2).2, rfl⟩).1.continuousAt).comp_of_eq
          (f := fun q : unitInterval × Z ↦ (c q.2).1.toAmbient)
          (Continuous.continuousAt (Total.continuous_toAmbient.comp (by fun_prop))) rfl
    have h' : Continuous fun q : unitInterval × Z ↦ (c q.2).1.2.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp (by fun_prop)))
    exact (continuous_fst.comp h).prodMk ((continuous_fst.comp (continuous_snd.comp h)).prodMk
      (h'.add ((continuous_subtype_val.comp continuous_fst).smul (continuous_const.sub h'))))
  let H : C(unitInterval × Z, σ.M) := ⟨fun q ↦ φ.symm ⟨Ψ (E q), hΨM (hE q)⟩,
    φ.symm.continuous.comp (Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q ↦
      ((hΨ _ (hE q)).1.continuousAt).comp hEc.continuousAt) _)⟩
  have hH : ∀ q, (H q).1.toAmbient = Ψ (E q) := fun q ↦
    congrArg Subtype.val (φ.apply_symm_apply ⟨Ψ (E q), hΨM (hE q)⟩)
  refine ⟨⟨fun z ↦ H (1, z), by fun_prop⟩, ⟨⟨H, fun z ↦ ?_, fun z ↦ rfl⟩⟩, fun z ↦ ?_⟩
  · refine Subtype.ext (Total.toAmbient_injective ((hH _).trans ?_))
    have h : E (0, z) = Θ (c z).1.toAmbient := by
      have h1 : (Θ (c z).1.toAmbient).2.2 = (c z).1.2.2.1 := (hΘ _ ⟨_, (c z).2, rfl⟩).2
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp [E, h1]
    rw [h]
    exact hinv.1 ⟨_, (c z).2, rfl⟩
  · refine Subtype.ext ?_
    have h1 : (H (1, z)).1.toAmbient.2.2 = (E (1, z)).2.2 := by
      rw [hH]
      exact (hΨ _ (hE (1, z))).2
    refine h1.trans ?_
    simp [E]

/-- A family with an empty fibre over one vertex is empty. -/
theorem M_eq_empty_of_vertex (i : Fin (l + 1)) (h : ∀ x ∈ σ.M, x.2.2 ≠ ExtSimplex.vertex i) :
    σ.M = ∅ := by
  obtain ⟨Θ, -, hΘ, -⟩ := σ.exists_trivialization (ExtSimplex.vertex i)
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨y, hy, -⟩ := hΘ (mem_image_of_mem _ hx)
  exact h _ hy rfl

section Circle

variable {r : ℕ} {k : Fin 3 → ℕ}

/-- The points of an edge of the level `(m, 0, 0)` over its vertex `i` at the heights `h₁` and `h₂`
in the second and third direction. -/
def slice (σ : PBordSimplex r 3 3 k 1) (i : Fin 2) (h₁ h₂ : ℝ) : Set σ.M :=
  {x | x.1.2.2 = ExtSimplex.vertex i ∧ x.1.2.1 1 = h₁ ∧ x.1.2.1 2 = h₂}

/-- A slice in the second and third direction is a slice from the second direction on. -/
theorem slice_eq (σ : PBordSimplex r 3 3 k 1) (i : Fin 2) (h₁ h₂ : ℝ) :
    σ.slice i h₁ h₂ = σ.cutSlice 1 ![0, h₁, h₂] (ExtSimplex.vertex i) := by
  ext x
  simp [slice, cutSlice, Fin.forall_fin_succ]

/-- **A circle that is a slice over one vertex of an edge is carried to the slice over the other
vertex** by a homotopy in the family. -/
theorem exists_circle_slice (σ : PBordSimplex r 3 3 k 1) (h1 : k 1 = 0) (h2 : k 2 = 0)
    (hends : ∀ x ∈ σ.M, (σ.I 0).b 0 x.2.2 < x.2.1 0 ∧ x.2.1 0 < (σ.I 0).a (Fin.last (k 0)) x.2.2)
    {i j : Fin 2} {s₁ s₂ t₁ t₂ : ℝ}
    (hs₁ : s₁ ∈ Ioo ((σ.I 1).a 0 (ExtSimplex.vertex i)) ((σ.I 1).b 0 (ExtSimplex.vertex i)))
    (hs₂ : s₂ ∈ Ioo ((σ.I 2).a 0 (ExtSimplex.vertex i)) ((σ.I 2).b 0 (ExtSimplex.vertex i)))
    (ht₁ : t₁ ∈ Ioo ((σ.I 1).a 0 (ExtSimplex.vertex j)) ((σ.I 1).b 0 (ExtSimplex.vertex j)))
    (ht₂ : t₂ ∈ Ioo ((σ.I 2).a 0 (ExtSimplex.vertex j)) ((σ.I 2).b 0 (ExtSimplex.vertex j)))
    {c : C(Circle, σ.M)} (hc : Function.Injective c) (hr : range c = σ.slice i s₁ s₂) :
    ∃ c' : C(Circle, σ.M),
      Function.Injective c' ∧ range c' = σ.slice j t₁ t₂ ∧ c.Homotopic c' := by
  have hl : ∀ {i : Fin 3}, k i = 0 → Fin.last (k i) = 0 := fun h ↦ Fin.ext (by simp [h])
  have hbox : ∀ {i : Fin 2} {s₁ s₂ : ℝ},
      s₁ ∈ Ioo ((σ.I 1).a 0 (ExtSimplex.vertex i)) ((σ.I 1).b 0 (ExtSimplex.vertex i)) →
      s₂ ∈ Ioo ((σ.I 2).a 0 (ExtSimplex.vertex i)) ((σ.I 2).b 0 (ExtSimplex.vertex i)) →
      ∀ j : Fin 3, 1 ≤ j → (![0, s₁, s₂] : Fin 3 → ℝ) j ∈
        Ioo ((σ.I j).a 0 (ExtSimplex.vertex i)) ((σ.I j).b (Fin.last _) (ExtSimplex.vertex i)) := by
    intro i s₁ s₂ hs₁ hs₂ j hj
    fin_cases j
    · simp at hj
    · simpa [hl h1] using hs₁
    · simpa [hl h2] using hs₂
  obtain ⟨c', hcc, -, hi, hr'⟩ := σ.exists_map_cutSlice (i₀ := 1) h1
    (fun i hi x hx ↦ by
      obtain rfl : i = 0 := by omega
      exact ⟨(hends x hx).1.le, (hends x hx).2.le⟩)
    (hbox hs₁ hs₂) (hbox ht₁ ht₂) c fun z ↦ by
      rw [← slice_eq, ← hr]
      exact mem_range_self z
  exact ⟨c', hi hc, by rw [slice_eq]; exact hr' (by rw [hr, slice_eq]), hcc⟩

end Circle

end PBordSimplex

end HigherBord
