import Canon.Lemmas.Bordism.Higher.SlabCuts
import Canon.Lemmas.IntegralTransform.Surface.Families

/-!
# A family over one interval retracts to a fibre

Cut along one direction, the part of a family over an open interval deforms onto its fibre over
any height of the interval: every point moves along the curve of a field tangent to the family
that has constant speed in height.  So an object of the bordisms cut along one direction, a
manifold over one interval, has the homotopy type of its fibre over the midpoint.

## Main results

* `HigherBord.PBordSimplex.exists_heightCurve`: transport curves of the height.
* `HigherBord.PBordSimplex.isHomotopyEquiv_fibreIncl`: the fibre is a deformation retract.
* `HigherBord.PBordSimplex.isHomotopyEquiv_inclusion_fibre`: the same in `ℝ^∞ × ℝ`, for a family
  over one interval.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace HigherBord.PBordSimplex

variable {r n : ℕ} {k : Fin (1 + 0) → ℕ} (σ : PBordSimplex r n (1 + 0) k 0)

/-- A point of the family over an open interval has, for the unit height field, a transport curve
to every height of the interval, inside the family, with constant speed in height. -/
theorem exists_heightCurve {a b : ℝ} {j : Fin (k 0 + 1)}
    (ha : a = (σ.I 0).a j (ExtSimplex.vertex 0)) (hb : b = (σ.I 0).b j (ExtSimplex.vertex 0))
    {L : Ambient r (1 + 0) 0 → ℝ →L[ℝ] (Ambient r (1 + 0) 0)}
    (hL : ContDiffOn ℝ ∞ L {e | e.2.1 0 ∈ Ioo a b})
    (hLA : ∀ e ∈ Total.toAmbient '' σ.M, e.2.1 0 ∈ Ioo a b →
      IsTangent (Total.toAmbient '' σ.M) e (L e 1) ∧ (L e 1).2.1 0 = 1)
    {e₀ : Ambient r (1 + 0) 0} (he₀ : e₀ ∈ Total.toAmbient '' σ.M)
    (ht₀ : e₀.2.1 0 ∈ Ioo a b) {v : ℝ} (hv : e₀.2.1 0 + v ∈ Ioo a b) :
    ∃ γ, γ 0 = e₀ ∧ LineTransport.IsCurve {e | e.2.1 0 ∈ Ioo a b} L v γ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        γ τ ∈ Total.toAmbient '' σ.M ∧ (γ τ).2.1 0 = e₀.2.1 0 + τ * v := by
  set A : Set (Ambient r (1 + 0) 0) := Total.toAmbient '' σ.M
  set O : Set (Ambient r (1 + 0) 0) := {e | e.2.1 0 ∈ Ioo a b}
  set t₀ := e₀.2.1 0 with htdef
  have hsub : uIcc t₀ (t₀ + v) ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset ht₀ hv
  set C : Set (Ambient r (1 + 0) 0) := {e ∈ A | e.2.1 0 ∈ uIcc t₀ (t₀ + v)}
  have hC : IsCompact C := σ.isCompact_heightPart j (ha ▸ hb ▸ hsub)
  have hO : IsOpen O := isOpen_Ioo.preimage (by fun_prop)
  obtain ⟨K₁, hK₁, hCK₁, hK₁O⟩ := exists_compact_between hC hO fun e he => hsub he.2
  obtain ⟨K₂, hK₂, hK₁₂, hK₂O⟩ := exists_compact_between hK₁ hO hK₁O
  obtain ⟨χ, hχs, -, hχsupp, hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, Ambient r (1 + 0) 0) (n := ⊤) isOpen_interior
      hK₁.isClosed hK₁₂
  have hts : tsupport χ ⊆ K₂ :=
    closure_minimal (hχsupp ▸ interior_subset) hK₂.isClosed
  let X : Ambient r (1 + 0) 0 → Ambient r (1 + 0) 0 := fun e => χ e • L e v
  have hXs : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun e => by
    by_cases he : e ∈ tsupport χ
    · exact hχs.contDiff.contDiffAt.smul
        ((hL.contDiffAt (hO.mem_nhds (hK₂O (hts he)))).clm_apply contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : Ambient r (1 + 0) 0))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds he] with w hw
      simp [X, image_eq_zero_of_notMem_tsupport hw]
  have hXc : HasCompactSupport X :=
    HasCompactSupport.of_support_subset_isCompact hK₂ fun e he =>
      hts (subset_tsupport χ fun h => he (by simp [X, h]))
  have hLv : ∀ e, L e v = v • L e 1 := fun e => by
    conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul]
  have htan : ∀ e ∈ A, IsTangent A e (X e) := fun e he c F hF => by
    by_cases h : χ e = 0
    · simp [X, h]
    · simp [X, hLv, (hLA e he (hK₂O (hts (subset_tsupport χ h)))).1 c F hF]
  have hspeed : ∀ e₁ ∈ A, e₁.2.1 0 ∈ uIcc t₀ (t₀ + v) →
      ∀ᶠ e in 𝓝 e₁, e ∈ A → (X e).2.1 0 = v := fun e₁ he₁ ht => by
    filter_upwards [mem_interior_iff_mem_nhds.1 (hCK₁ ⟨he₁, ht⟩)] with e he heA
    simp [X, hLv, (hχone e).1 he, (hLA e heA (hK₁O he)).2]
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  have key : ∀ τ ∈ Icc (0 : ℝ) 1, Θ τ e₀ ∈ A ∧ (Θ τ e₀).2.1 0 = t₀ + τ * v := by
    have h := σ.mem_of_heightField (g := fun _ => v) hXs htan hC hspeed (K' := 0)
      (LipschitzWith.const v) (φ := fun s t => t + s * v)
      (fun s t => by simpa using ((hasDerivAt_id s).mul_const v).const_add t) (fun t => by simp)
      (γ := fun s => Θ s e₀) (fun s => hΘ s e₀) (by rw [hΘ0]; exact he₀)
      (by simp [hΘ0, htdef])
      (fun s hs => by
        show (Θ 0 e₀).2.1 0 + s * v ∈ uIcc t₀ (t₀ + v)
        rw [hΘ0, ← htdef, ← segment_eq_uIcc, segment_eq_image']
        exact ⟨s, hs, by simp⟩)
    intro τ hτ
    have := h τ hτ
    rw [hΘ0] at this
    exact this
  refine ⟨fun τ => Θ τ e₀, hΘ0 e₀, fun τ hτ => ?_, key⟩
  obtain ⟨hA, hh⟩ := key τ hτ
  have hmem : (Θ τ e₀).2.1 0 ∈ uIcc t₀ (t₀ + v) := by
    rw [hh, ← segment_eq_uIcc, segment_eq_image']
    exact ⟨τ, hτ, by simp⟩
  refine ⟨hsub hmem, ?_⟩
  simpa [X, (hχone _).1 (interior_subset (hCK₁ ⟨hA, hmem⟩))] using hΘ τ e₀

/-- **The fibre over a height of an open interval is a deformation retract** of the part of the
family over the interval. -/
theorem isHomotopyEquiv_fibreIncl (j : Fin (k 0 + 1)) {c : ℝ}
    (hc : c ∈ Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0)))
    (φ : C({e ∈ Total.toAmbient '' σ.M | e.2.1 0 = c},
      {e ∈ Total.toAmbient '' σ.M | e.2.1 0 ∈
        Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0))}))
    (hφ : ∀ e, (φ e).1 = e.1) : φ.IsHomotopyEquiv := by
  obtain ⟨L, hL, hLA⟩ := σ.exists_unitHeightField j
  revert φ hφ
  set a := (σ.I 0).a j (ExtSimplex.vertex 0) with ha
  set b := (σ.I 0).b j (ExtSimplex.vertex 0) with hb
  intro φ hφ
  let O : Set (Ambient r (1 + 0) 0) := {e | e.2.1 0 ∈ Ioo a b}
  have hO : IsOpen O := isOpen_Ioo.preimage (by fun_prop)
  -- the point on the way from `x` to the height `c` at time `s`
  let P : ↥{e ∈ Total.toAmbient '' σ.M | e.2.1 0 ∈ Ioo a b} → unitInterval → Ambient r (1 + 0) 0 :=
    fun x s => LineTransport.endPoint O L x.1 ((s : ℝ) * (c - x.1.2.1 0))
  have hP : ∀ x s, P x s ∈ Total.toAmbient '' σ.M ∧
      (P x s).2.1 0 = x.1.2.1 0 + (s : ℝ) * (c - x.1.2.1 0) ∧
      ((s : ℝ) * (c - x.1.2.1 0) = 0 → P x s = x.1) ∧
      ContinuousAt (fun p : _ × unitInterval => P p.1 p.2) (x, s) := by
    intro x s
    have hend : x.1.2.1 0 + (s : ℝ) * (c - x.1.2.1 0) ∈ Ioo a b :=
      (convex_Ioo a b).add_smul_sub_mem x.2.2 hc s.2
    obtain ⟨γ, h0, hγ, hA⟩ := σ.exists_heightCurve ha hb hL hLA x.2.1 x.2.2 hend
    have he : P x s = γ 1 := LineTransport.endPoint_eq hO hL hγ h0
    obtain ⟨h1, h2⟩ := hA 1 (right_mem_Icc.2 zero_le_one)
    refine ⟨he ▸ h1, by rw [he, h2, one_mul], fun hz => ?_, ?_⟩
    · have hconst : LineTransport.IsCurve O L ((s : ℝ) * (c - x.1.2.1 0)) fun _ => x.1 :=
        fun t _ => ⟨x.2.2, by simpa [hz] using hasDerivAt_const t x.1⟩
      exact LineTransport.endPoint_eq hO hL hconst rfl
    · have h := (LineTransport.contDiffAt_endPoint hO hL hγ).continuousAt
      rw [h0] at h
      exact h.comp_of_eq
        (f := fun p : ↥{e ∈ Total.toAmbient '' σ.M | e.2.1 0 ∈ Ioo a b} × unitInterval =>
          (p.1.1, (p.2 : ℝ) * (c - p.1.1.2.1 0)))
        (by fun_prop) rfl
  have hPc : Continuous fun p : _ × unitInterval => P p.1 p.2 :=
    continuous_iff_continuousAt.2 fun p => (hP p.1 p.2).2.2.2
  have hPmem : ∀ x s, (P x s).2.1 0 ∈ Ioo a b := fun x s => by
    rw [(hP x s).2.1]
    exact (convex_Ioo a b).add_smul_sub_mem x.2.2 hc s.2
  let g : C({e ∈ Total.toAmbient '' σ.M | e.2.1 0 ∈ Ioo a b},
      {e ∈ Total.toAmbient '' σ.M | e.2.1 0 = c}) :=
    ⟨fun x => ⟨P x 1, (hP x 1).1, by simp [(hP x 1).2.1]⟩,
      (hPc.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  refine ⟨g, ?_, ?_⟩
  · suffices e : g.comp φ = ContinuousMap.id _ by rw [e]
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    show P (φ x) 1 = x.1
    rw [(hP (φ x) 1).2.2.1 (by rw [hφ, x.2.2, sub_self, mul_zero]), hφ]
  · refine (ContinuousMap.Homotopic.symm ⟨⟨⟨fun p =>
      ⟨P p.2 p.1, (hP p.2 p.1).1, hPmem p.2 p.1⟩,
      (hPc.comp continuous_swap).subtype_mk _⟩, fun x => Subtype.ext ?_,
        fun x => Subtype.ext ?_⟩⟩)
    · exact (hP x 0).2.2.1 (by simp)
    · exact (hφ (g x)).symm

/-- The inclusion of the fibre over a height of the interval of a family over one interval, in
`ℝ^∞ × ℝ`, is a homotopy equivalence. -/
theorem isHomotopyEquiv_inclusion_fibre (hk : k 0 = 0) {c : ℝ}
    (hc : c ∈ Ioo ((σ.I 0).a 0 (ExtSimplex.vertex 0)) ((σ.I 0).b 0 (ExtSimplex.vertex 0)))
    (φ : C(↥(Total.toInf '' σ.M ∩ {y | y.2.1 0 = c}), ↥(Total.toInf '' σ.M)))
    (hφ : ∀ x, (φ x).1 = x.1) : φ.IsHomotopyEquiv := by
  set a := (σ.I 0).a 0 (ExtSimplex.vertex 0)
  set b := (σ.I 0).b 0 (ExtSimplex.vertex 0)
  have hv : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := fun s => Subsingleton.elim _ _
  have hbox : ∀ x ∈ σ.M, x.2.1 0 ∈ Ioo a b := fun x hx => by
    have h := σ.subset_box x hx 0
    rw [hv x.2.2, show Fin.last (k 0) = 0 from Fin.ext (by simp [hk])] at h
    exact h
  -- the coordinates below `r` and their extension by zero
  let down : TotalInf (1 + 0) 0 → Ambient r (1 + 0) 0 := fun y =>
    (fun i => y.1 i, y.2.1, y.2.2.1)
  let up : Ambient r (1 + 0) 0 → TotalInf (1 + 0) 0 := fun e =>
    Total.toInf (e.1, e.2.1, ExtSimplex.vertex 0)
  have hup : ∀ x : Total r (1 + 0) 0, up x.toAmbient = x.toInf := fun x =>
    congrArg Total.toInf (Prod.ext rfl (Prod.ext rfl (hv x.2.2).symm))
  have hdown : ∀ x : Total r (1 + 0) 0, down x.toInf = x.toAmbient := fun x =>
    Prod.ext (funext fun i => by simp [down, Total.toInf, extendZero, Total.toAmbient]) rfl
  have hcd : Continuous down := by fun_prop
  have hcu : Continuous up := IntegralTransform.Surface.continuous_toInf.comp (by fun_prop)
  have hF : ∀ y ∈ Total.toInf '' σ.M ∩ {y | y.2.1 0 = c},
      down y ∈ {e ∈ Total.toAmbient '' σ.M | e.2.1 0 = c} := by
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨⟨x, hx, (hdown x).symm⟩, hy⟩
  have hF' : ∀ e ∈ {e ∈ Total.toAmbient '' σ.M | e.2.1 0 = c},
      up e ∈ Total.toInf '' σ.M ∩ {y | y.2.1 0 = c} := by
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨⟨x, hx, (hup x).symm⟩, hy⟩
  have hP : ∀ y ∈ Total.toInf '' σ.M,
      down y ∈ {e ∈ Total.toAmbient '' σ.M | e.2.1 0 ∈ Ioo a b} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx, (hdown x).symm⟩, hbox x hx⟩
  have hP' : ∀ e ∈ {e ∈ Total.toAmbient '' σ.M | e.2.1 0 ∈ Ioo a b},
      up e ∈ Total.toInf '' σ.M := by
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    exact ⟨x, hx, (hup x).symm⟩
  have hud : ∀ y ∈ Total.toInf '' σ.M, up (down y) = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hdown, hup]
  have hdu : ∀ e ∈ Total.toAmbient '' σ.M, down (up e) = e := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hup, hdown]
  let hA : ↥(Total.toInf '' σ.M ∩ {y | y.2.1 0 = c}) ≃ₜ
      ↥{e ∈ Total.toAmbient '' σ.M | e.2.1 0 = c} :=
    { toFun := fun y => ⟨down y.1, hF y.1 y.2⟩
      invFun := fun e => ⟨up e.1, hF' e.1 e.2⟩
      left_inv := fun y => Subtype.ext (hud y.1 y.2.1)
      right_inv := fun e => Subtype.ext (hdu e.1 e.2.1)
      continuous_toFun := (hcd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hcu.comp continuous_subtype_val).subtype_mk _ }
  let hB : ↥(Total.toInf '' σ.M) ≃ₜ ↥{e ∈ Total.toAmbient '' σ.M | e.2.1 0 ∈ Ioo a b} :=
    { toFun := fun y => ⟨down y.1, hP y.1 y.2⟩
      invFun := fun e => ⟨up e.1, hP' e.1 e.2⟩
      left_inv := fun y => Subtype.ext (hud y.1 y.2)
      right_inv := fun e => Subtype.ext (hdu e.1 e.2.1)
      continuous_toFun := (hcd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hcu.comp continuous_subtype_val).subtype_mk _ }
  let ψ := ((⟨hB, hB.continuous⟩ : C(_, _)).comp φ).comp ⟨hA.symm, hA.symm.continuous⟩
  obtain ⟨g, hg₁, hg₂⟩ := σ.isHomotopyEquiv_fibreIncl 0 hc ψ fun e => by
    show down (φ (hA.symm e)).1 = e.1
    rw [hφ]
    exact hdu e.1 e.2.1
  refine ⟨((⟨hA.symm, hA.symm.continuous⟩ : C(_, _)).comp g).comp ⟨hB, hB.continuous⟩, ?_, ?_⟩
  · have h := ((ContinuousMap.Homotopic.refl
      (⟨hA.symm, hA.symm.continuous⟩ : C(_, _))).comp hg₁).comp
        (ContinuousMap.Homotopic.refl (⟨hA, hA.continuous⟩ : C(_, _)))
    convert h using 1 <;> ext x <;> simp [ψ]
  · have h := ((ContinuousMap.Homotopic.refl
      (⟨hB.symm, hB.symm.continuous⟩ : C(_, _))).comp hg₂).comp
        (ContinuousMap.Homotopic.refl (⟨hB, hB.continuous⟩ : C(_, _)))
    convert h using 1 <;> ext x <;> simp [ψ]

end HigherBord.PBordSimplex
