/-
Regular zeros of an equation with one constant crossing added.
-/
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularModel
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# Adding a constant crossing to the equation of a strip

Let the coefficients in `d + 1` coordinates be those of a strip equation in the last `d`
coordinates and `∂/∂s + i ∂/∂t + i κ` in the first, with `κ` not a multiple of `π`.  A regular
zero of the smaller equation with a zero first coordinate is then a regular zero: the linearised
operator is the sum of the old one and of an operator that is onto.

## Main results

* `FloerAnalysis.Stab.sectionMap`: a real linear map that keeps real vectors acts on sections.
* `FloerAnalysis.Stab.isRegularZero_cons`: the regular zero.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Stab

variable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The triple of one linear map on jets. -/
abbrev jetLift (L : (Fin m → ℂ) →L[ℝ] (Fin n → ℂ)) : TR.Jet m →L[ℝ] TR.Jet n :=
  L.prodMap (L.prodMap L)

/-- The image of a section under a linear map that keeps real vectors is a section. -/
theorem compLp_mem_stripSections (L : (Fin m → ℂ) →L[ℝ] (Fin n → ℂ))
    (hL : ∀ v ∈ CR.realSubspace m, L v ∈ CR.realSubspace n) (ξ : TR.StripSections m p) :
    (jetLift L).compLp (CR.jet ξ) ∈
      stripBoundarySpace (fun _ => CR.realSubspace n) (fun _ => CR.realSubspace n) p := by
  have he := (jetLift L).coeFn_compLp (CR.jet ξ)
  obtain ⟨⟨hs, ht⟩, -⟩ := ξ.2
  refine ⟨⟨(hs.clm_comp L).congr ?_ ?_, (ht.clm_comp L).congr ?_ ?_⟩,
    fun x => L (CR.rep ξ x), L.continuous.comp_continuousOn (CR.continuousOn_rep ξ), ?_,
    fun t => ⟨hL _ (CR.rep_mem_left ξ t), hL _ (CR.rep_mem_right ξ t)⟩⟩
  iterate 4 exact he.mono fun x hx => by dsimp only; rw [hx]; rfl
  filter_upwards [he, CR.rep_ae_eq ξ] with x hx hr
  rw [hx, ← hr]
  rfl

/-- A linear map that keeps real vectors, acting on sections. -/
def sectionMap (L : (Fin m → ℂ) →L[ℝ] (Fin n → ℂ))
    (hL : ∀ v ∈ CR.realSubspace m, L v ∈ CR.realSubspace n) :
    TR.StripSections m p →L[ℝ] TR.StripSections n p :=
  (((jetLift L).compLpL p (volume.restrict strip)).comp
    (stripBoundarySpace (fun _ => CR.realSubspace m) (fun _ => CR.realSubspace m) p).subtypeL)
    |>.codRestrict _ (compLp_mem_stripSections L hL)

variable {L : (Fin m → ℂ) →L[ℝ] (Fin n → ℂ)}
  {hL : ∀ v ∈ CR.realSubspace m, L v ∈ CR.realSubspace n}

/-- The jet of the image is the image of the jet. -/
theorem jet_sectionMap_ae (ξ : TR.StripSections m p) :
    CR.jet (sectionMap L hL ξ) =ᵐ[volume.restrict strip] fun x => jetLift L (CR.jet ξ x) :=
  (jetLift L).coeFn_compLp (CR.jet ξ)

/-- The representative of the image is the image of the representative. -/
theorem rep_sectionMap (ξ : TR.StripSections m p) (x : ℝ × ℝ) :
    CR.rep (sectionMap L hL ξ) x = L (CR.rep ξ x) := by
  by_cases hx : x ∈ strip
  · refine CR.rep_eqOn _ (L.continuous.comp_continuousOn (CR.continuousOn_rep ξ)) ?_ hx
    filter_upwards [jet_sectionMap_ae (hL := hL) ξ, CR.rep_ae_eq ξ] with y hy hr
    rw [hy]
    exact congrArg L hr
  · rw [CR.rep_of_notMem _ hx, CR.rep_of_notMem _ hx, map_zero]

/-- Two linear maps whose composite is the identity act as inverse to one side. -/
theorem sectionMap_sectionMap_eq_self {M : (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)}
    {hM : ∀ v ∈ CR.realSubspace n, M v ∈ CR.realSubspace m} (h : ∀ v, M (L v) = v)
    (ξ : TR.StripSections m p) : sectionMap M hM (sectionMap L hL ξ) = ξ := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [jet_sectionMap_ae (hL := hM) (sectionMap L hL ξ),
    jet_sectionMap_ae (hL := hL) ξ] with x h₁ h₂
  exact h₁.trans ((congrArg (jetLift M) h₂).trans (Prod.ext (h _) (Prod.ext (h _) (h _))))

/-- Two linear maps whose composite is zero act with composite zero. -/
theorem sectionMap_sectionMap_eq_zero {k : ℕ} {M : (Fin n → ℂ) →L[ℝ] (Fin k → ℂ)}
    {hM : ∀ v ∈ CR.realSubspace n, M v ∈ CR.realSubspace k} (h : ∀ v, M (L v) = 0)
    (ξ : TR.StripSections m p) : sectionMap M hM (sectionMap L hL ξ) = 0 := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [jet_sectionMap_ae (hL := hM) (sectionMap L hL ξ),
    jet_sectionMap_ae (hL := hL) ξ, Lp.coeFn_zero (TR.Jet k) p (volume.restrict strip)]
    with x h₁ h₂ h₃
  exact h₁.trans ((congrArg (jetLift M) h₂).trans
    ((Prod.ext (h _) (Prod.ext (h _) (h _))).trans h₃.symm))

variable {d : ℕ}

/-- The first coordinate, as a vector of one entry. -/
def headCLM (d : ℕ) : (Fin (d + 1) → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0

/-- The last `d` coordinates. -/
def tailCLM (d : ℕ) : (Fin (d + 1) → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj k.succ

/-- The vectors with one entry, in the first coordinate. -/
def headIncl (d : ℕ) : (Fin 1 → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.proj 0) fun _ => 0)

/-- The vectors of `d` entries, in the last coordinates. -/
def tailIncl (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  ContinuousLinearMap.pi (Fin.cons 0 fun k => ContinuousLinearMap.proj k)

/-- The two inclusions put a vector together. -/
theorem headIncl_add_tailIncl (w : Fin 1 → ℂ) (v : Fin d → ℂ) :
    headIncl d w + tailIncl d v = Fin.cons (w 0) v := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [headIncl, tailIncl]

/-- The first coordinate of a real vector is real. -/
theorem headCLM_mem {d : ℕ} {v : Fin (d + 1) → ℂ} (hv : v ∈ CR.realSubspace (d + 1)) :
    headCLM d v ∈ CR.realSubspace 1 := fun _ => hv 0

/-- The last coordinates of a real vector are real. -/
theorem tailCLM_mem {d : ℕ} {v : Fin (d + 1) → ℂ} (hv : v ∈ CR.realSubspace (d + 1)) :
    tailCLM d v ∈ CR.realSubspace d := fun k => hv k.succ

/-- A real entry in the first coordinate gives a real vector. -/
theorem headIncl_mem {d : ℕ} {v : Fin 1 → ℂ} (hv : v ∈ CR.realSubspace 1) :
    headIncl d v ∈ CR.realSubspace (d + 1) := fun k => by
  refine Fin.cases ?_ (fun i => ?_) k
  · simpa [headIncl] using hv 0
  · simp [headIncl]

/-- Real entries in the last coordinates give a real vector. -/
theorem tailIncl_mem {d : ℕ} {v : Fin d → ℂ} (hv : v ∈ CR.realSubspace d) :
    tailIncl d v ∈ CR.realSubspace (d + 1) := fun k => by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [tailIncl]
  · simpa [tailIncl] using hv i

/-- The first coordinate of a section. -/
abbrev headSection (d : ℕ) : TR.StripSections (d + 1) p →L[ℝ] TR.StripSections 1 p :=
  sectionMap (headCLM d) fun _ => headCLM_mem

/-- The last coordinates of a section. -/
abbrev tailSection (d : ℕ) : TR.StripSections (d + 1) p →L[ℝ] TR.StripSections d p :=
  sectionMap (tailCLM d) fun _ => tailCLM_mem

/-- The operator `∂/∂s + i ∂/∂t + i κ` of a constant crossing. -/
def crossingOperator (κ : ℝ) :
    TR.StripSections 1 p →L[ℝ] Lp (Fin 1 → ℂ) p (volume.restrict strip) :=
  CR.crOperator (CR.diagTerm fun _ _ => κ)

/-- The value of the operator of a constant crossing. -/
theorem crossingOperator_ae (κ : ℝ) (ξ : TR.StripSections 1 p) :
    crossingOperator κ ξ =ᵐ[volume.restrict strip] fun x => (CR.jet ξ x).2.1 +
      Complex.I • (CR.jet ξ x).2.2 + CR.diagTerm (fun _ _ => κ) x (CR.jet ξ x).1 :=
  CR.isCauchyRiemannOperator_crOperator
    (CR.continuous_diagTerm (κ := fun (_ : Fin 1) (_ : ℝ) => κ)
      fun _ => continuous_const).continuousOn
    ⟨|κ|, fun _ _ => CR.norm_diagTerm_le (abs_nonneg _) fun _ => le_rfl⟩ ξ

/-- The linear operator made of the operator of a constant crossing and an operator of the last
coordinates. -/
def consOperator (κ : ℝ)
    (F : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip)) :
    TR.StripSections (d + 1) p →L[ℝ] Lp (Fin (d + 1) → ℂ) p (volume.restrict strip) :=
  ((headIncl d).compLpL p (volume.restrict strip)).comp
      ((crossingOperator κ).comp (headSection d)) +
    ((tailIncl d).compLpL p (volume.restrict strip)).comp (F.comp (tailSection d))

/-- The operator with a constant crossing added is onto when the old one is. -/
theorem surjective_consOperator (hp : 2 < p) (hp' : p ≠ ⊤) {κ : ℝ}
    (hκ : ∀ n : ℤ, κ ≠ n * Real.pi)
    {F : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip)}
    (hF : Function.Surjective F) : Function.Surjective (consOperator κ F) := by
  intro g
  obtain ⟨w, hw⟩ := surjective_crOperator_const hp hp' (fun _ : Fin 1 => κ) (fun _ => hκ)
    ((headCLM d).compLpL p (volume.restrict strip) g)
  obtain ⟨η, hη⟩ := hF ((tailCLM d).compLpL p (volume.restrict strip) g)
  set h := sectionMap (p := p) (headIncl d) (fun _ => headIncl_mem) w +
    sectionMap (tailIncl d) (fun _ => tailIncl_mem) η with hh
  have hh0 : headSection d h = w := by
    rw [hh, map_add, sectionMap_sectionMap_eq_self (fun v => by
      funext k; fin_cases k; simp [headCLM, headIncl]),
      sectionMap_sectionMap_eq_zero (fun v => by funext k; simp [headCLM, tailIncl]), add_zero]
  have hh1 : tailSection d h = η := by
    rw [hh, map_add, sectionMap_sectionMap_eq_zero (fun v => by
      funext k; simp [tailCLM, headIncl]),
      sectionMap_sectionMap_eq_self (fun v => by funext k; simp [tailCLM, tailIncl]), zero_add]
  refine ⟨h, ?_⟩
  simp only [consOperator, add_apply, ContinuousLinearMap.comp_apply, hh0, hh1]
  change crossingOperator κ w = _ at hw
  rw [hw, hη]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add
      ((headIncl d).compLpL p (volume.restrict strip)
        ((headCLM d).compLpL p (volume.restrict strip) g))
      ((tailIncl d).compLpL p (volume.restrict strip)
        ((tailCLM d).compLpL p (volume.restrict strip) g)),
    (headIncl d).coeFn_compLpL ((headCLM d).compLpL p (volume.restrict strip) g),
    (tailIncl d).coeFn_compLpL ((tailCLM d).compLpL p (volume.restrict strip) g),
    (headCLM d).coeFn_compLpL (μ := volume.restrict strip) g,
    (tailCLM d).coeFn_compLpL (μ := volume.restrict strip) g] with q h₁ h₂ h₃ h₄ h₅
  refine (h₁.trans (congrArg₂ (· + ·) h₂ h₃)).trans ?_
  rw [h₄, h₅, headIncl_add_tailIncl]
  exact Fin.cons_self_tail (g q)

/-- The jet expression of the coefficients with a crossing added, in the two parts. -/
theorem cons_jetExpr {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {κ : ℝ}
    {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} {a' : TR.LeadCoeff (d + 1) P}
    {b' : TR.ZeroCoeff (d + 1) P} {q : ℝ × ℝ} {c : P} {j : TR.Jet (d + 1)}
    (ha : a' q (c, j.1) j.2.2 =
      Fin.cons (Complex.I * j.2.2 0) (a q (c, Fin.tail j.1) (Fin.tail j.2.2)))
    (hb : b' q (c, j.1) = Fin.cons ((κ : ℂ) * Complex.I * j.1 0) (b q (c, Fin.tail j.1))) :
    headIncl d ((jetLift (headCLM d) j).2.1 + Complex.I • (jetLift (headCLM d) j).2.2 +
        CR.diagTerm (fun _ _ => κ) q (jetLift (headCLM d) j).1) +
      tailIncl d (TR.jetExpr a b q (c, jetLift (tailCLM d) j)) =
    TR.jetExpr a' b' q (c, j) := by
  rw [headIncl_add_tailIncl, TR.jetExpr, TR.jetExpr, ha, hb]
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [headCLM, tailCLM, jetLift, Fin.tail_def]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Near a section the equation with a crossing added is the sum of its two parts. -/
theorem stripMap_cons_eq (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ ρ' R : ℝ}
    {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} (hab : TR.IsStripCoeff U ρ R a b)
    (hρ' : ρ' ≤ ρ) {a' : TR.LeadCoeff (d + 1) P} {b' : TR.ZeroCoeff (d + 1) P} {κ : ℝ}
    (hform : ∀ x ∈ strip, ∀ c ∈ U, ∀ v ∈ ball (0 : Fin (d + 1) → ℂ) ρ',
      (∀ w, a' x (c, v) w =
        Fin.cons (Complex.I * w 0) (a x (c, Fin.tail v) (Fin.tail w))) ∧
      b' x (c, v) = Fin.cons ((κ : ℂ) * Complex.I * v 0) (b x (c, Fin.tail v)))
    {z : P × TR.StripSections (d + 1) p} (hz : z ∈ TR.stripDomain U ρ') :
    TR.stripMap a' b' z = (headIncl d).compLpL p (volume.restrict strip)
        (crossingOperator κ (headSection d z.2)) +
      (tailIncl d).compLpL p (volume.restrict strip)
        (TR.stripMap a b (z.1, tailSection d z.2)) := by
  obtain ⟨hzU, s, hs, hle⟩ := hz
  have htail : ((z.1, tailSection d z.2) : P × TR.StripSections d p) ∈ TR.stripDomain U ρ :=
    ⟨hzU, s, hs.trans_le hρ', fun q => by
      rw [rep_sectionMap]
      exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hle q))).2 fun k =>
        (norm_le_pi_norm (CR.rep z.2 q) k.succ).trans (hle q)⟩
  set G := (headIncl d).compLpL p (volume.restrict strip)
      (crossingOperator κ (headSection d z.2)) +
    (tailIncl d).compLpL p (volume.restrict strip) (TR.stripMap a b (z.1, tailSection d z.2))
    with hG
  have hval : (G : ℝ × ℝ → Fin (d + 1) → ℂ) =ᵐ[volume.restrict strip]
      fun q => TR.jetExpr a' b' q (z.1, CR.jet z.2 q) := by
    filter_upwards [Lp.coeFn_add ((headIncl d).compLpL p (volume.restrict strip)
        (crossingOperator κ (headSection d z.2)))
        ((tailIncl d).compLpL p (volume.restrict strip)
          (TR.stripMap a b (z.1, tailSection d z.2))),
      (headIncl d).coeFn_compLpL (μ := volume.restrict strip)
        (crossingOperator κ (headSection d z.2)),
      (tailIncl d).coeFn_compLpL (TR.stripMap a b (z.1, tailSection d z.2)),
      crossingOperator_ae κ (headSection d z.2), TR.stripMap_ae hp hp' hab htail,
      jet_sectionMap_ae (hL := fun _ => headCLM_mem) z.2,
      jet_sectionMap_ae (hL := fun _ => tailCLM_mem) z.2,
      CR.rep_ae_eq z.2, TR.ae_mem_stripSet] with q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    have hv : (CR.jet z.2 q).1 ∈ ball (0 : Fin (d + 1) → ℂ) ρ' :=
      mem_ball_zero_iff.2 (((congrArg (fun v => ‖v‖) h₈).trans_le (hle q)).trans_lt hs)
    obtain ⟨ha, hb⟩ := hform q h₉ z.1 hzU _ hv
    refine (h₁.trans (congrArg₂ (· + ·) h₂ h₃)).trans ?_
    rw [h₄, h₅]
    change CR.jet (headSection d z.2) q = _ at h₆
    change CR.jet (tailSection d z.2) q = _ at h₇
    erw [h₆, h₇]
    exact cons_jetExpr (ha _) hb
  have hm : MemLp (fun q => TR.jetExpr a' b' q (z.1, CR.jet z.2 q)) p
      (volume.restrict strip) := (Lp.memLp G).ae_eq hval
  rw [TR.stripMap, dif_pos hm]
  exact Lp.ext (hm.coeFn_toLp.trans hval.symm)

/-- A map that is, near a point, a linear map of the second variable plus a map conjugated by
linear maps: its value and its derivative in the second variable. -/
theorem fderiv_add_conj {Q E F G H : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Γ : E →L[ℝ] H) (K : G →L[ℝ] H) (T : E →L[ℝ] F) {g : Q × E → H} {f : Q × F → G} {c : Q}
    {η : E} {ξ : F} (hev : ∀ᶠ z in 𝓝 (c, η), g z = Γ z.2 + K (f (z.1, T z.2))) (hη : T η = ξ)
    (hf : DifferentiableAt ℝ f (c, ξ)) :
    g (c, η) = Γ η + K (f (c, ξ)) ∧
      (fderiv ℝ g (c, η)).comp (ContinuousLinearMap.inr ℝ Q E) =
        Γ + K.comp (((fderiv ℝ f (c, ξ)).comp (ContinuousLinearMap.inr ℝ Q F)).comp T) := by
  subst hη
  set Λ := (ContinuousLinearMap.fst ℝ Q E).prod (T.comp (ContinuousLinearMap.snd ℝ Q E))
  have hd : HasFDerivAt g ((Γ.comp (ContinuousLinearMap.snd ℝ Q E)) +
      K.comp ((fderiv ℝ f (c, T η)).comp Λ)) (c, η) :=
    ((Γ.comp (ContinuousLinearMap.snd ℝ Q E)).hasFDerivAt.add (K.hasFDerivAt.comp (c, η)
      (hf.hasFDerivAt.comp (c, η) Λ.hasFDerivAt))).congr_of_eventuallyEq hev
  refine ⟨hev.self_of_nhds, ?_⟩
  rw [hd.fderiv]
  ext h
  simp [Λ]

/-- **A regular zero with a constant crossing added is regular.** -/
theorem isRegularZero_cons (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ ρ' R : ℝ}
    {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} (hab : TR.IsStripCoeff U ρ R a b)
    (hρ' : ρ' ≤ ρ) {a' : TR.LeadCoeff (d + 1) P} {b' : TR.ZeroCoeff (d + 1) P} {κ : ℝ}
    (hκ : ∀ n : ℤ, κ ≠ n * Real.pi)
    (hform : ∀ x ∈ strip, ∀ c ∈ U, ∀ v ∈ ball (0 : Fin (d + 1) → ℂ) ρ',
      (∀ w, a' x (c, v) w =
        Fin.cons (Complex.I * w 0) (a x (c, Fin.tail v) (Fin.tail w))) ∧
      b' x (c, v) = Fin.cons ((κ : ℂ) * Complex.I * v 0) (b x (c, Fin.tail v)))
    {c₀ : P} (hc₀ : c₀ ∈ U) {ξ : TR.StripSections d p} {r : ℝ} (hr : r < ρ')
    (hξ : ∀ q, ‖CR.rep ξ q‖ ≤ r) (hreg : TR.IsRegularZero a b (c₀, ξ)) :
    ∃ ξ' : TR.StripSections (d + 1) p, (∀ q, CR.rep ξ' q = Fin.cons 0 (CR.rep ξ q)) ∧
      TR.IsRegularZero a' b' (c₀, ξ') := by
  set ξ' : TR.StripSections (d + 1) p := sectionMap (tailIncl d) (fun _ => tailIncl_mem) ξ
  have hrep : ∀ q, CR.rep ξ' q = Fin.cons 0 (CR.rep ξ q) := fun q => by
    rw [rep_sectionMap]
    funext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp [tailIncl]
  have h11 : tailSection d ξ' = ξ := sectionMap_sectionMap_eq_self (fun v => by
    funext k
    simp [tailCLM, tailIncl]) ξ
  have h01 : headSection d ξ' = 0 := sectionMap_sectionMap_eq_zero (fun v => by
    funext k
    simp [headCLM, tailIncl]) ξ
  refine ⟨ξ', hrep, ?_⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hξ (0, 0))
  have hz₀ : ((c₀, ξ') : P × TR.StripSections (d + 1) p) ∈ TR.stripDomain U ρ' :=
    ⟨hc₀, r, hr, fun q => by
      rw [hrep]
      refine (pi_norm_le_iff_of_nonneg hr0).2 fun k => ?_
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [hr0]
      · simpa using (norm_le_pi_norm _ i).trans (hξ q)⟩
  have hmem : ((c₀, ξ) : P × TR.StripSections d p) ∈ TR.stripDomain U ρ :=
    ⟨hc₀, r, hr.trans_le hρ', hξ⟩
  have hd : DifferentiableAt ℝ (TR.stripMap (p := p) a b) (c₀, ξ) :=
    ((TR.contDiffOn_stripMap hp hp' hab).contDiffAt
      ((TR.isOpen_stripDomain hp hp' hab.isOpen ρ).mem_nhds hmem)).differentiableAt (by simp)
  obtain ⟨hv, hD⟩ := fderiv_add_conj (g := TR.stripMap a' b') (c := c₀) (η := ξ')
    (((headIncl d).compLpL p (volume.restrict strip)).comp
      ((crossingOperator κ).comp (headSection d)))
    ((tailIncl d).compLpL p (volume.restrict strip)) (tailSection d)
    (Filter.eventually_of_mem ((TR.isOpen_stripDomain hp hp' hab.isOpen ρ').mem_nhds hz₀)
      fun z hz => stripMap_cons_eq hp hp' hab hρ' hform hz) h11 hd
  refine ⟨?_, ?_⟩
  · rw [hv, hreg.1, map_zero, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h01, map_zero, map_zero]
  · rw [hD]
    exact surjective_consOperator hp hp' hκ hreg.2

end FloerAnalysis.Stab
