/-
The tube of a dotted presentation given by columns on a hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.DotTube
import Canon.Knot.LinkingNumber

/-!
# Tubes at the feet of the columns

The rays of a column meet the hollow ball on the sphere off the holes.  Read through the low
region these feet are tubes in the 3-sphere; with the standard tubes of the holes they make the
framed link with dots of the handlebody of hollow ball and columns.

## Main definitions

* `Kirby.columnFoot`.

## Main results

* `Kirby.IsColumns.columnFoot_spec`, `Kirby.IsColumns.exists_tubes`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The 3-sphere. -/
private abbrev S3 := sphere (0 : E4) 1

/-- Smooth periodic embedded solid tori in the sphere are the tube of a link. -/
theorem exists_link_tube {n : ℕ} (F : Fin n → ℝ × ℂ → E4) (hn : ∀ i p, ‖F i p‖ = 1)
    (hs : ∀ i, ContDiff ℝ ∞ (F i)) (hp : ∀ i t z, F i (t + 2 * Real.pi, z) = F i (t, z))
    (hd : ∀ i p, Injective (fderiv ℝ (F i) p))
    (hinj : ∀ i j p q, F i p = F j q →
      i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) :
    ∃ (L : Knot.Link (𝓡 3) S3 n) (T : Knot.Tube L), ∀ i p, (T i p).1 = F i p := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  let G : Fin n → ℝ × ℂ → S3 := fun i p => ⟨F i p, mem_sphere_zero_iff_norm.2 (hn i p)⟩
  have hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (G i) := fun i =>
    ContMDiff.codRestrict_sphere
      (by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact (hs i).contMDiff)
      fun p => mem_sphere_zero_iff_norm.2 (hn i p)
  have hmd : ∀ i p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G i) p) := fun i p => by
    have h := mfderiv_comp p (contMDiff_coe_sphere.mdifferentiable (n := ∞) (by simp) (G i p))
      ((hG i).mdifferentiable (by simp) p)
    have he : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E4) (F i) p = fderiv ℝ (F i) p := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    intro u v e
    refine hd i p ?_
    rw [← he]
    exact (DFunLike.congr_fun h u).trans ((congrArg _ e).trans (DFunLike.congr_fun h v).symm)
  refine ⟨{ toFun := fun i t => G i (t, 0)
            contMDiff' := fun i =>
              _root_.Knot.Tube.contMDiff_comp_curve (hG i) contDiff_id contDiff_const
            periodic' := fun i t => Subtype.ext (hp i t 0)
            mfderiv_ne_zero' := fun i t => _root_.Knot.Tube.mfderiv_comp_ne_zero (hG i)
              (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hmd i _)
            injective' := fun i j s t e =>
              ⟨(hinj i j _ _ (congrArg Subtype.val e)).1,
                (hinj i j _ _ (congrArg Subtype.val e)).2.2⟩ },
    { toFun := G
      contMDiff' := hG
      periodic' := fun i t z => Subtype.ext (hp i t z)
      mfderiv_injective' := hmd
      injective' := fun i j s t w w' e => hinj i j _ _ (congrArg Subtype.val e)
      core' := fun i t => rfl }, fun i p => rfl⟩

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : Manifold.Orientation (𝓡 4) W} {f : W → ℝ} {φ : ℝ → W → W} {X : W → E4} {a b : ℝ} {k m : ℕ}
  {c : Fin k → ℂ} {ε δ ρ : ℝ} {Φ : E4 → W} {U : Set E4} {B : Fin m → ℂ × ℂ → W}

/-- The point of the hollow ball at which the ray of a column through a point meets it. -/
def columnFoot (φ : ℝ → W → W) (Φ : E4 → W) (U : Set E4) (c : Fin k → ℂ) (ε : ℝ)
    (B : ℂ × ℂ → W) (ρ : ℝ) (q : ℂ × ℂ) : E4 :=
  invFunOn Φ U (boxExtend φ B (rayPoint (columnRadius φ Φ c ε B ρ q) q))

/-- The foot of the handle tube of radius `r` at a parameter of the tube. -/
def footArg (r : ℝ) (p : ℝ × ℂ) : ℂ × ℂ := ((Circle.exp p.1 : ℂ), columnDisc r p.2)

/-- The parameters of the tube of radius `r` stay inside the column. -/
theorem footArg_spec {r : ℝ} (hr : 0 < r) (hrδ : r * √2 < δ) (p : ℝ × ℂ) :
    (footArg r p).1 ≠ 0 ∧ ‖(footArg r p).2‖ < δ :=
  ⟨Circle.coe_ne_zero _, (norm_columnDisc_lt hr _).trans hrδ⟩

variable [T2Space W]

namespace IsColumns

variable (hC : IsColumns f φ b Φ c ε B δ ρ) (h : IsHandleOrder f X φ a b)
  (hR : IsLowRegion o f φ a c ε Φ U) (hB : IsBoxSystem f X φ a B)

include hC h hR hB

/-- The foot lies on the sphere off the holes, and the low region carries it to the point of the
column. -/
theorem columnFoot_spec (j : Fin m) {q : ℂ × ℂ} (hu : q.1 ≠ 0) (hw : ‖q.2‖ ≤ δ) :
    columnFoot φ Φ U c ε (B j) ρ q ∈ U ∧ ‖columnFoot φ Φ U c ε (B j) ρ q‖ = 1 ∧
      columnFoot φ Φ U c ε (B j) ρ q ∈ squeezedHollow c ε 1 ∧
      (∀ i, ε < ‖secondCoord (columnFoot φ Φ U c ε (B j) ρ q) - c i‖) ∧
      Φ (columnFoot φ Φ U c ε (B j) ρ q) =
        boxExtend φ (B j) (rayPoint (columnRadius φ Φ c ε (B j) ρ q) q) := by
  obtain ⟨hR0, hz, -⟩ := hC.radius_spec j hu hw
  set x := rayPoint (columnRadius φ Φ c ε (B j) ρ q) q
  have hpos : 0 < columnRadius φ Φ c ε (B j) ρ q :=
    (inv_pos.2 (zero_lt_one.trans_le hC.one_le)).trans hR0.1
  have hx1 : ‖x.1‖ = columnRadius φ Φ c ε (B j) ρ q := norm_rayPoint hpos.le hu
  have hx0 : x.1 ≠ 0 := norm_pos_iff.1 (hx1 ▸ hpos)
  have hxρ : ‖x.1‖ ≤ ρ := hx1 ▸ hR0.2.le
  have hreach := hB.mem_levelReach h j (hC.mem_boxOrbits hxρ hw).1 hx0
  obtain ⟨p, hp, hpo, hpe⟩ := hR.exists_exit h hreach
  have hT : exitTime φ (Φ '' squeezedHollow c ε 1) (boxExtend φ (B j) x) = 0 := hz
  rw [hT, h.isFlow.map_zero] at hpe
  have hfoot : columnFoot φ Φ U c ε (B j) ρ q = p := by
    rw [columnFoot, ← hpe]
    exact hR.injOn.leftInvOn_invFunOn (hR.hollow_subset hp)
  have hoff := hC.offHoles j x hx0 hxρ hw p hp hpe
  have h1 : stretchSq 1 p = 1 := hp.1.eq_of_not_lt fun hlt => hpo ⟨hlt, hoff⟩
  rw [stretchSq, one_pow, div_one, ← norm_sq_eq_add] at h1
  rw [hfoot]
  exact ⟨hR.hollow_subset hp, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1, hp,
    hoff, hpe⟩

/-- The feet make smooth embedded solid tori in the sphere, for different columns disjoint. -/
theorem footTube_spec {r : ℝ} (hr : 0 < r) (hrδ : r * √2 < δ) :
    (∀ j, ContDiff ℝ ∞ fun p => columnFoot φ Φ U c ε (B j) ρ (footArg r p)) ∧
    (∀ j p, Injective (fderiv ℝ (fun p => columnFoot φ Φ U c ε (B j) ρ (footArg r p)) p)) ∧
    ∀ i j p q,
      columnFoot φ Φ U c ε (B i) ρ (footArg r p) = columnFoot φ Φ U c ε (B j) ρ (footArg r q) →
      i = j ∧ p.2 = q.2 ∧ ∃ n : ℤ, p.1 - q.1 = n * (2 * Real.pi) := by
  set R : Fin m → ℝ × ℂ → ℝ := fun j p => columnRadius φ Φ c ε (B j) ρ (footArg r p) with hRdef
  set Q : Fin m → ℝ × ℂ → ℂ × ℂ := fun j p => rayPoint (R j p) (footArg r p) with hQdef
  have hQ : ∀ j p, Q j p = (R j p • (Circle.exp p.1 : ℂ), columnDisc r p.2) := fun j p => by
    simp [hQdef, rayPoint, footArg]
  have hrad : ∀ j p, R j p ∈ Ioo ρ⁻¹ ρ := fun j p =>
    (hC.radius_spec j (footArg_spec hr hrδ p).1 (footArg_spec hr hrδ p).2.le).1
  have hRpos : ∀ j p, 0 < R j p := fun j p =>
    (inv_pos.2 (zero_lt_one.trans_le hC.one_le)).trans (hrad j p).1
  have hQn : ∀ j p, ‖(Q j p).1‖ = R j p := fun j p => by
    rw [hQ, norm_smul_of_nonneg (hRpos j p).le, Circle.norm_coe, mul_one]
  have hQmem : ∀ j p, Q j p ∈ boxOrbits ∧ ‖(Q j p).2‖ < 2 := fun j p =>
    hC.mem_boxOrbits ((hQn j p).le.trans (hrad j p).2.le)
      (by rw [hQ]; exact (footArg_spec hr hrδ p).2.le)
  have hspec := fun j p =>
    hC.columnFoot_spec h hR hB j (footArg_spec hr hrδ p).1 (footArg_spec hr hrδ p).2.le
  have hexp : ContDiff ℝ ∞ fun p : ℝ × ℂ => (Circle.exp p.1 : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have hRs : ∀ j, ContDiff ℝ ∞ (R j) := fun j => contDiff_iff_contDiffAt.2 fun p =>
    ContDiffAt.comp (g := columnRadius φ Φ c ε (B j) ρ) (f := footArg r) p
      (hC.contDiffAt_columnRadius j (footArg_spec hr hrδ p).1 (footArg_spec hr hrδ p).2)
      (hexp.prodMk ((contDiff_columnDisc r).comp contDiff_snd)).contDiffAt
  have hQs : ∀ j, ContDiff ℝ ∞ (Q j) := fun j => by
    rw [funext (hQ j)]
    exact ((hRs j).smul hexp).prodMk ((contDiff_columnDisc r).comp contDiff_snd)
  have hbox : ∀ j p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (fun p => boxExtend φ (B j) (Q j p)) p :=
    fun j p => ((hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow (hQmem j p).1).contMDiffAt.comp p
      (hQs j).contMDiff.contMDiffAt
  have hFs : ∀ j, ContDiff ℝ ∞ fun p => columnFoot φ Φ U c ε (B j) ρ (footArg r p) := fun j =>
    contDiff_iff_contDiffAt.2 fun p => contMDiffAt_iff_contDiffAt.1 <|
      ContMDiffAt.comp (g := invFunOn Φ U) (f := fun p => boxExtend φ (B j) (Q j p)) p
        ((hspec j p).2.2.2.2 ▸ hR.contMDiffAt_invFunOn (hspec j p).1) (hbox j p)
  refine ⟨hFs, fun j p => ?_, fun i j p q e => ?_⟩
  · -- the differential
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hΦ := (hR.localDiffeo _ (hspec j p).1).contMDiffAt.mdifferentiableAt (by simp)
    have hBox := ((hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow (hQmem j p).1)
    have h1 := hΦ.hasMFDerivAt.comp p ((hFs j).differentiable (by simp) p).hasFDerivAt.hasMFDerivAt
    have h2 := (hBox.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      ((hQs j).differentiable (by simp) p).hasFDerivAt.hasMFDerivAt
    have he : (Φ ∘ fun p => columnFoot φ Φ U c ε (B j) ρ (footArg r p)) =
        boxExtend φ (B j) ∘ Q j := funext fun p => (hspec j p).2.2.2.2
    rw [he] at h1
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
    have h4 : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (boxExtend φ (B j)) (Q j p) (fderiv ℝ (Q j) p v) = 0 := by
      refine h3.symm.trans ?_
      show mfderiv (𝓡 4) (𝓡 4) Φ _ (fderiv ℝ _ p v) = 0
      exact (congrArg _ hv).trans (map_zero _)
    have hQv : fderiv ℝ (Q j) p v = 0 :=
      (hBox.mfderivToContinuousLinearEquiv (by simp)).injective
        (h4.trans (map_zero _).symm)
    have hd : HasFDerivAt (Q j) _ p :=
      (funext (hQ j)).symm ▸ (((hRs j).differentiable (by simp) p).hasFDerivAt.fun_smul
        (hexp.differentiable (by simp) p).hasFDerivAt).prodMk
          (((contDiff_columnDisc r).differentiable (by simp) p.2).hasFDerivAt.comp p
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)))
    rw [hd.fderiv] at hQv
    have hv2 : v.2 = 0 := injective_fderiv_columnDisc hr p.2
      ((congrArg Prod.snd hQv).trans (map_zero _).symm)
    have hv1 := congrArg Prod.fst hQv
    have he1 : fderiv ℝ (fun p : ℝ × ℂ => (Circle.exp p.1 : ℂ)) p v =
        v.1 • ((Circle.exp p.1 : ℂ) * Complex.I) := by
      have h5 : HasFDerivAt (fun p : ℝ × ℂ => (Circle.exp p.1 : ℂ)) _ p :=
        ((Complex.ofRealCLM.hasFDerivAt.comp p
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ))).mul_const Complex.I).cexp
      rw [h5.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', Complex.ofRealCLM_apply, Circle.coe_exp,
        Complex.real_smul, smul_eq_mul, Function.comp_apply]
      ring
    simp only [ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, Prod.fst_zero, he1,
      Complex.real_smul] at hv1
    have h6 : ((R j p : ℂ) * (v.1 : ℂ) * Complex.I + (fderiv ℝ (R j) p v : ℂ)) *
        (Circle.exp p.1 : ℂ) = 0 := by
      rw [← hv1]; ring
    have h7 := congrArg Complex.im ((mul_eq_zero.1 h6).resolve_right (Circle.coe_ne_zero _))
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, mul_zero, mul_one, zero_mul,
      sub_zero, add_zero] at h7
    exact Prod.ext ((mul_eq_zero.1 h7).resolve_left (hRpos j p).ne') hv2
  · have he := congrArg Φ e
    rw [(hspec i p).2.2.2.2, (hspec j q).2.2.2.2] at he
    obtain ⟨rfl, hpq⟩ :=
      hB.boxExtend_injective h (hQmem i p).1 (hQmem j q).1 (hQmem i p).2 (hQmem j q).2 he
    change Q i p = Q i q at hpq
    have h2 : p.2 = q.2 := injective_columnDisc hr (by simpa [hQ] using congrArg Prod.snd hpq)
    have h1 := congrArg Prod.fst hpq
    have hn := congrArg norm h1
    rw [hQn, hQn] at hn
    rw [hQ, hQ, hn] at h1
    obtain ⟨n, hn'⟩ := Circle.exp_eq_exp.1
      (Circle.ext (smul_right_injective ℂ (hRpos i q).ne' h1))
    exact ⟨rfl, h2, n, by linarith⟩

/-- **The tube of the presentation.**  The standard tubes of the holes and the feet of the
columns of radius `r` make a framed link with dots of the hollow ball with the columns. -/
theorem exists_tubes {r : ℝ} (hr : 0 < r) (hrδ : r * √2 < δ) :
    ∃ (L : Knot.IntFramedLink (𝓡 3) S3 (k + m)) (T : Knot.Tube L.toLink),
      (∀ i, L.framing (Fin.castAdd m i) = 0 ∧
        T (Fin.castAdd m i) '' (univ ×ˢ closedBall (0 : ℂ) 1) =
          {x : S3 | ‖secondCoord x - c i‖ ≤ ε}) ∧
      (∀ j, (T.corePair (Fin.natAdd k j)).sphereLinkingNumber 0 1 = L.framing (Fin.natAdd k j)) ∧
      ∀ j p, (T (Fin.natAdd k j) p).1 = columnFoot φ Φ U c ε (B j) ρ (footArg r p) := by
  obtain ⟨hFs, hFd, hFi⟩ := hC.footTube_spec h hR hB hr hrδ
  obtain ⟨hfin, hε, hlt, hsep⟩ := hR.config
  -- the feet keep a distance from the holes
  have hgap : ∀ i, ∃ e > ε, ∀ j p,
      e < ‖secondCoord (columnFoot φ Φ U c ε (B j) ρ (footArg r p)) - c i‖ := by
    intro i
    have hone : ∀ j, ∀ᶠ e in 𝓝[>] ε, ∀ p,
        e < ‖secondCoord (columnFoot φ Φ U c ε (B j) ρ (footArg r p)) - c i‖ := by
      intro j
      set S : Set (ℂ × ℂ) := sphere 0 1 ×ˢ closedBall 0 (r * √2)
      have hS : ∀ q ∈ S, q.1 ≠ 0 ∧ ‖q.2‖ ≤ δ := fun q hq =>
        ⟨ne_zero_of_mem_unit_sphere ⟨q.1, hq.1⟩,
          (mem_closedBall_zero_iff.1 hq.2).trans hrδ.le⟩
      have hcont : ContinuousOn (fun q => ‖secondCoord (columnFoot φ Φ U c ε (B j) ρ q) - c i‖)
          S := fun q hq => by
        obtain ⟨hu, hw⟩ := hS q hq
        obtain ⟨hUq, -, -, -, hΦq⟩ := hC.columnFoot_spec h hR hB j hu hw
        have hR' : ContinuousWithinAt (columnRadius φ Φ c ε (B j) ρ) S q :=
          (hC.continuousWithinAt_columnRadius j hu hw).mono hS
        have h1 : ContinuousWithinAt (fun q => rayPoint (columnRadius φ Φ c ε (B j) ρ q) q) S q :=
          ContinuousAt.comp_continuousWithinAt (f := fun q => (columnRadius φ Φ c ε (B j) ρ q, q))
            (contDiffAt_rayPoint _ hu).continuousAt (hR'.prodMk continuousWithinAt_id)
        obtain ⟨hr1, -⟩ := hC.radius_spec j hu hw
        have hmem := hC.mem_boxOrbits (q := rayPoint (columnRadius φ Φ c ε (B j) ρ q) q)
          (by rw [norm_rayPoint ((inv_pos.2 (zero_lt_one.trans_le hC.one_le)).trans hr1.1).le hu]
              exact hr1.2.le) hw
        have h2 := ((hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow hmem.1).contMDiffAt
          |>.continuousAt.comp_continuousWithinAt
            (f := fun q => rayPoint (columnRadius φ Φ c ε (B j) ρ q) q) h1
        have h3 : ContinuousWithinAt (columnFoot φ Φ U c ε (B j) ρ) S q :=
          (hR.contMDiffAt_invFunOn hUq).continuousAt.comp_continuousWithinAt_of_eq h2 hΦq.symm
        exact (((continuous_secondCoord.sub continuous_const).norm).continuousAt
          |>.comp_continuousWithinAt h3)
      obtain ⟨q₀, hq₀, hmin⟩ := ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)
        : IsCompact S).exists_isMinOn ⟨(1, 0), by simp; positivity⟩ hcont
      have hlt' := (hC.columnFoot_spec h hR hB j (hS q₀ hq₀).1 (hS q₀ hq₀).2).2.2.2.1 i
      filter_upwards [(eventually_lt_nhds hlt').filter_mono nhdsWithin_le_nhds] with e he p
      exact he.trans_le (hmin (show footArg r p ∈ S from
        ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe _),
          mem_closedBall_zero_iff.2 (norm_columnDisc_lt hr _).le⟩))
    obtain ⟨e, he, he'⟩ := ((eventually_all.2 hone).and self_mem_nhdsWithin).exists
    exact ⟨e, he', he⟩
  choose e he hge using hgap
  obtain ⟨ε', ⟨hd1, hd2, hd3⟩, hεε' : ε < ε'⟩ :
      ∃ ε', ((∀ i, ‖c i‖ + ε' < 1) ∧ (∀ i i', i ≠ i' → 2 * ε' < ‖c i - c i'‖) ∧
        ∀ i, ε' < e i) ∧ ε < ε' := by
    refine ((Eventually.and (Eventually.and ?_ (Eventually.and ?_ ?_)) self_mem_nhdsWithin) :
      ∀ᶠ ε' in 𝓝[>] ε, _).exists
    · exact eventually_all.2 fun i => ((continuous_const.add continuous_id).continuousAt
        |>.eventually_lt continuousAt_const (hlt _ ⟨i, rfl⟩)).filter_mono nhdsWithin_le_nhds
    · refine eventually_all.2 fun i => eventually_all.2 fun i' => ?_
      by_cases hne : i = i'
      · exact Eventually.of_forall fun _ h' => absurd hne h'
      · exact (((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
          (hsep _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ fun e => hne (hR.injective e))).filter_mono
            nhdsWithin_le_nhds).mono fun _ h' _ => h'
    · exact eventually_all.2 fun i =>
        (eventually_lt_nhds (he i)).filter_mono nhdsWithin_le_nhds
  -- all tubes
  set F : Fin (k + m) → ℝ × ℂ → E4 := Fin.append (fun i => dotPoint (c i) ε ε')
    (fun j p => columnFoot φ Φ U c ε (B j) ρ (footArg r p)) with hF
  have hdot : ∀ i p, ‖secondCoord (dotPoint (c i) ε ε' p) - c i‖ < ε' := fun i p => by
    rw [secondCoord_dotPoint, add_sub_cancel_left]
    exact norm_dotDisc_lt hε hεε' _
  obtain ⟨L₀, T, hT⟩ := exists_link_tube F
    (Fin.addCases (fun i p => by simpa [hF] using norm_dotPoint hε hεε' (hd1 i) p)
      fun j p => by
        simpa [hF] using (hC.columnFoot_spec h hR hB j (footArg_spec hr hrδ p).1
          (footArg_spec hr hrδ p).2.le).2.1)
    (Fin.addCases (fun i => by simpa [hF] using contDiff_dotPoint hε hεε' (hd1 i))
      fun j => by simpa [hF] using hFs j)
    (Fin.addCases (fun i t z => by simp [hF, dotPoint, Circle.periodic_exp t])
      fun j t z => by simp only [hF, Fin.append_right, footArg, Circle.periodic_exp t])
    (Fin.addCases (fun i p => by simpa [hF] using injective_fderiv_dotPoint hε hεε' (hd1 i) p)
      fun j p => by simpa [hF] using hFd j p)
    (fun i j p q e' => by
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [hF, Fin.append_left] at e'
          rcases eq_or_ne i j with rfl | hne
          · exact ⟨rfl, eq_of_dotPoint_eq hε hεε' (hd1 i) e'⟩
          · have h1 := hdot i p
            rw [e'] at h1
            linarith [hdot j q, hd2 i j hne, norm_sub_le_norm_sub_add_norm_sub (c i)
              (secondCoord (dotPoint (c j) ε ε' q)) (c j),
              norm_sub_rev (c i) (secondCoord (dotPoint (c j) ε ε' q))]
        | right j =>
          simp only [hF, Fin.append_left, Fin.append_right] at e'
          have h1 := hdot i p
          rw [e'] at h1
          linarith [hge i j q, hd3 i]
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [hF, Fin.append_left, Fin.append_right] at e'
          have h1 := hdot j q
          rw [← e'] at h1
          linarith [hge j i p, hd3 j]
        | right j =>
          simp only [hF, Fin.append_right] at e'
          obtain ⟨rfl, h2⟩ := hFi i j p q e'
          exact ⟨rfl, h2⟩)
  refine ⟨⟨L₀, Fin.append (fun _ => 0) fun j => (T.corePair (Fin.natAdd k j)).sphereLinkingNumber
    0 1⟩, T, fun i => ⟨by simp, ?_⟩, fun j => by simp,
    fun j p => by rw [hT]; simp [hF]⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    show ‖secondCoord (T (Fin.castAdd m i) p).1 - c i‖ ≤ ε
    rw [hT, hF, Fin.append_left, secondCoord_dotPoint, add_sub_cancel_left]
    exact (norm_dotDisc_le_iff hε hεε' _).2 (mem_closedBall_zero_iff.1 hp.2)
  · intro hx
    obtain ⟨t, z, hz, hzx⟩ := exists_dotPoint_eq hε hεε' (hd1 i)
      (mem_sphere_zero_iff_norm.1 x.2) hx
    exact ⟨(t, z), ⟨trivial, mem_closedBall_zero_iff.2 hz⟩,
      Subtype.ext (by rw [hT, hF, Fin.append_left, hzx])⟩

end IsColumns

end Kirby

end
