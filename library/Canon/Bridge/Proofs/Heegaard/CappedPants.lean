/-
Pairs of pants with two boundary circles capped by discs.
-/
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Manifold3.HeegaardMove
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Pants with two caps

When two boundary circles of a pair of pants in `T` bound singular discs in `T`, so does the
third: an inversion about a hole turns any boundary circle into the outer one.

## Main results

* `Bridge.BoundsSingularDisc.of_pants`.
-/

open Set Metric Topology

noncomputable section

namespace Bridge

variable {M : Type*} [TopologicalSpace M] {T s : Set M}

/-- Every simple closed parametrisation of `s` extends to a continuous map of the disc into
`T`. -/
def BoundsSingularDisc (T s : Set M) : Prop :=
  ∀ e : Circle → M, IsEmbedding e → range e = s →
    ∃ F : closedBall (0 : ℂ) 1 → M, Continuous F ∧ (∀ z, F z ∈ T) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = e u

/-- One parametrisation that extends over the disc is enough. -/
theorem BoundsSingularDisc.of_disc {e : Circle → M} (he : IsEmbedding e) (hr : range e = s)
    {F : closedBall (0 : ℂ) 1 → M} (hF : Continuous F) (hFT : ∀ z, F z ∈ T)
    (hFe : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = e u) :
    BoundsSingularDisc T s := by
  intro e' he' hr'
  obtain ⟨ρ, hρ⟩ := Manifold3.exists_circle_reparametrisation he' he (hr'.trans hr.symm)
  obtain ⟨C, -, hCρ⟩ := Manifold3.exists_disc_reparametrisation ρ
  refine ⟨F ∘ C, hF.comp C.continuous, fun z => hFT _, fun z u hz => ?_⟩
  rw [Function.comp_apply, hFe (C z) (ρ u) (hCρ z u hz), hρ]

/-- A point of the unit disc read in a round disc. -/
theorem norm_smul_sub_div {c : ℂ} {r : ℝ} (hr : 0 < r) (ζ : ℂ) :
    ‖(ζ - c) / (r : ℂ)‖ = ‖ζ - c‖ / r := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- A planar model: a continuous map of a round disc with two round holes, injective and into
`T`, whose inner circles bound singular discs, shows that the outer circle bounds one. -/
theorem BoundsSingularDisc.of_model [T2Space M] {R r₁ r₂ : ℝ} {c₁ c₂ : ℂ} (h₁ : 0 < r₁)
    (h₂ : 0 < r₂) (hR₁ : ‖c₁‖ + r₁ < R) (hR₂ : ‖c₂‖ + r₂ < R) (hd : r₁ + r₂ < ‖c₁ - c₂‖)
    {f : ℂ → M}
    (hf : ContinuousOn f {z | ‖z‖ ≤ R ∧ r₁ ≤ ‖z - c₁‖ ∧ r₂ ≤ ‖z - c₂‖})
    (hinj : InjOn f {z | ‖z‖ ≤ R ∧ r₁ ≤ ‖z - c₁‖ ∧ r₂ ≤ ‖z - c₂‖})
    (hfT : MapsTo f {z | ‖z‖ ≤ R ∧ r₁ ≤ ‖z - c₁‖ ∧ r₂ ≤ ‖z - c₂‖} T)
    (hb₁ : BoundsSingularDisc T (f '' {z | ‖z - c₁‖ = r₁}))
    (hb₂ : BoundsSingularDisc T (f '' {z | ‖z - c₂‖ = r₂})) :
    BoundsSingularDisc T (f '' {z | ‖z‖ = R}) := by
  classical
  set K : Set ℂ := {z | ‖z‖ ≤ R ∧ r₁ ≤ ‖z - c₁‖ ∧ r₂ ≤ ‖z - c₂‖} with hK
  have hR : 0 < R := by linarith [norm_nonneg c₁]
  have hsep : ∀ z, ‖z - c₁‖ ≤ r₁ → r₂ < ‖z - c₂‖ := fun z hz => by
    have := norm_sub_le_norm_sub_add_norm_sub c₁ z c₂
    rw [norm_sub_rev c₁ z] at this
    linarith
  have hin₁ : ∀ z, ‖z - c₁‖ ≤ r₁ → ‖z‖ ≤ R := fun z hz => by
    have := norm_le_norm_add_norm_sub' z c₁
    linarith
  have hin₂ : ∀ z, ‖z - c₂‖ ≤ r₂ → ‖z‖ ≤ R := fun z hz => by
    have := norm_le_norm_add_norm_sub' z c₂
    linarith
  have hcirc : ∀ {c : ℂ} {r : ℝ}, 0 < r → (∀ z, ‖z - c‖ = r → z ∈ K) →
      IsEmbedding (fun u : Circle => f (c + (r : ℂ) * u)) ∧
        range (fun u : Circle => f (c + (r : ℂ) * u)) = f '' {z | ‖z - c‖ = r} := by
    intro c r hr hsub
    have hmem : ∀ u : Circle, ‖c + (r : ℂ) * u - c‖ = r := fun u => by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    constructor
    · refine ((hf.comp_continuous (by fun_prop) fun u => hsub _ (hmem u)).isClosedEmbedding
        fun u v huv => ?_).isEmbedding
      have h := hinj (hsub _ (hmem u)) (hsub _ (hmem v)) huv
      exact Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
        (add_left_cancel h))
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨u, rfl⟩
        exact mem_image_of_mem f (hmem u)
      · rintro _ ⟨z, hz, rfl⟩
        have hu : (z - c) / (r : ℂ) ∈ Submonoid.unitSphere ℂ := by
          show _ ∈ sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_smul_sub_div hr]
          exact (div_eq_one_iff_eq hr.ne').2 hz
        refine ⟨⟨_, hu⟩, congrArg f ?_⟩
        show c + (r : ℂ) * ((z - c) / (r : ℂ)) = z
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]
  obtain ⟨he₁, hr₁⟩ := hcirc (c := c₁) h₁ fun z hz =>
    ⟨hin₁ z hz.le, hz.ge, (hsep z hz.le).le⟩
  obtain ⟨he₂, hr₂⟩ := hcirc (c := c₂) h₂ fun z hz =>
    ⟨hin₂ z hz.le, le_of_not_ge fun h => by linarith [hsep z h], hz.ge⟩
  obtain ⟨F₁, hF₁c, hF₁T, hF₁e⟩ := hb₁ _ he₁ hr₁
  obtain ⟨F₂, hF₂c, hF₂T, hF₂e⟩ := hb₂ _ he₂ hr₂
  -- the capped map
  let clamp : ℂ → closedBall (0 : ℂ) 1 := fun w => ⟨(max ‖w‖ 1)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (le_max_of_le_right zero_le_one),
      inv_mul_le_iff₀ (lt_max_of_lt_right one_pos), mul_one]
    exact le_max_left _ _⟩
  have hclamp : Continuous clamp := ((continuous_norm.max continuous_const).inv₀ fun w =>
    (lt_max_of_lt_right one_pos).ne').smul continuous_id |>.subtype_mk _
  have hclampid : ∀ w : ℂ, ‖w‖ ≤ 1 → (clamp w : ℂ) = w := fun w hw => by
    show (max ‖w‖ 1)⁻¹ • w = w
    rw [max_eq_right hw, inv_one, one_smul]
  let G : ℂ → M := fun z => if ‖z - c₁‖ ≤ r₁ then F₁ (clamp ((z - c₁) / (r₁ : ℂ)))
    else if ‖z - c₂‖ ≤ r₂ then F₂ (clamp ((z - c₂) / (r₂ : ℂ))) else f z
  have hG₁ : ∀ z, ‖z - c₁‖ ≤ r₁ → G z = F₁ (clamp ((z - c₁) / (r₁ : ℂ))) :=
    fun z hz => if_pos hz
  have hG₂ : ∀ z, ‖z - c₂‖ ≤ r₂ → G z = F₂ (clamp ((z - c₂) / (r₂ : ℂ))) := fun z hz => by
    simp only [G]
    rw [if_neg fun h => by linarith [hsep z h], if_pos hz]
  have hrim : ∀ {c : ℂ} {r : ℝ} {F : closedBall (0 : ℂ) 1 → M}, 0 < r →
      (∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = f (c + (r : ℂ) * u)) →
      ∀ z, ‖z - c‖ = r → F (clamp ((z - c) / (r : ℂ))) = f z := by
    intro c r F hr hFe z hz
    have h1 : ‖(z - c) / (r : ℂ)‖ = 1 := by
      rw [norm_smul_sub_div hr, hz, div_self hr.ne']
    have hu : (z - c) / (r : ℂ) ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.2 h1
    rw [hFe _ ⟨_, hu⟩ (hclampid _ h1.le)]
    refine congrArg f ?_
    show c + (r : ℂ) * ((z - c) / (r : ℂ)) = z
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]
  have hGK : EqOn G f K := fun z hz => by
    by_cases h : ‖z - c₁‖ ≤ r₁
    · rw [hG₁ z h]
      exact hrim h₁ hF₁e z (le_antisymm h hz.2.1)
    by_cases h' : ‖z - c₂‖ ≤ r₂
    · rw [hG₂ z h']
      exact hrim h₂ hF₂e z (le_antisymm h' hz.2.2)
    simp [G, h, h']
  have hcl : ∀ c : ℂ, ∀ r : ℝ, IsClosed {z : ℂ | ‖z - c‖ ≤ r} := fun c r =>
    isClosed_le (by fun_prop) continuous_const
  have hKcl : IsClosed K := (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
  have hcont : ContinuousOn G ({z | ‖z - c₁‖ ≤ r₁} ∪ {z | ‖z - c₂‖ ≤ r₂} ∪ K) := by
    refine ((?_ : ContinuousOn G _).union_of_isClosed ?_ (hcl c₁ r₁) (hcl c₂ r₂)).union_of_isClosed
      (hf.congr hGK) ((hcl c₁ r₁).union (hcl c₂ r₂)) hKcl
    · have h : Continuous fun z : ℂ => F₁ (clamp ((z - c₁) / (r₁ : ℂ))) :=
        hF₁c.comp (hclamp.comp ((continuous_id.sub continuous_const).div_const _))
      exact h.continuousOn.congr hG₁
    · have h : Continuous fun z : ℂ => F₂ (clamp ((z - c₂) / (r₂ : ℂ))) :=
        hF₂c.comp (hclamp.comp ((continuous_id.sub continuous_const).div_const _))
      exact h.continuousOn.congr hG₂
  have hcover : ∀ z : ℂ, ‖z‖ ≤ R →
      z ∈ {z | ‖z - c₁‖ ≤ r₁} ∪ {z | ‖z - c₂‖ ≤ r₂} ∪ K := fun z hz => by
    by_cases h : ‖z - c₁‖ ≤ r₁
    · exact Or.inl (Or.inl h)
    by_cases h' : ‖z - c₂‖ ≤ r₂
    · exact Or.inl (Or.inr h')
    exact Or.inr ⟨hz, (not_le.1 h).le, (not_le.1 h').le⟩
  obtain ⟨he₀, hr₀⟩ := hcirc (c := 0) hR fun z hz => by
    rw [sub_zero] at hz
    refine ⟨hz.le, le_of_not_ge fun h => ?_, le_of_not_ge fun h => ?_⟩
    · linarith [norm_le_norm_add_norm_sub' z c₁]
    · linarith [norm_le_norm_add_norm_sub' z c₂]
  simp only [sub_zero, zero_add] at he₀ hr₀
  have hmem : ∀ w : closedBall (0 : ℂ) 1, ‖(R : ℂ) * (w : ℂ)‖ ≤ R := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.1 w.2)
  refine of_disc he₀ hr₀ (F := fun w => G ((R : ℂ) * (w : ℂ)))
    (hcont.comp_continuous (by fun_prop) fun w => hcover _ (hmem w)) (fun w => ?_)
    fun w u hw => ?_
  · rcases hcover _ (hmem w) with (h | h) | h
    · rw [hG₁ _ h]; exact hF₁T _
    · rw [hG₂ _ h]; exact hF₂T _
    · rw [hGK h]; exact hfT h
  · rw [hw]
    refine hGK ⟨?_, le_of_not_ge fun h => ?_, le_of_not_ge fun h => ?_⟩
    · exact hw ▸ hmem w
    all_goals
      have hn : ‖(R : ℂ) * (u : ℂ)‖ = R := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
      linarith [norm_le_norm_add_norm_sub' ((R : ℂ) * (u : ℂ)) c₁,
        norm_le_norm_add_norm_sub' ((R : ℂ) * (u : ℂ)) c₂]

/-- The squared distance to a real centre. -/
theorem sq_norm_sub_ofReal (z : ℂ) (a : ℝ) :
    ‖z - (a : ℂ)‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A pulled back model of the standard pants. -/
theorem BoundsSingularDisc.of_pants_aux [T2Space M] (P : C(Manifold3.discWithHoles 2, M))
    (hP : IsEmbedding P) (hPT : ∀ z, P z ∈ T) {R r₁ r₂ : ℝ} {c₁ c₂ : ℂ} (h₁ : 0 < r₁)
    (h₂ : 0 < r₂) (hR₁ : ‖c₁‖ + r₁ < R) (hR₂ : ‖c₂‖ + r₂ < R) (hd : r₁ + r₂ < ‖c₁ - c₂‖)
    {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ {z | ‖z‖ ≤ R ∧ r₁ ≤ ‖z - c₁‖ ∧ r₂ ≤ ‖z - c₂‖})
    (hmaps : MapsTo φ {z | ‖z‖ ≤ R ∧ r₁ ≤ ‖z - c₁‖ ∧ r₂ ≤ ‖z - c₂‖}
      (Manifold3.discWithHoles 2))
    (hinv : ∀ z, ‖z‖ ≤ R → r₁ ≤ ‖z - c₁‖ → r₂ ≤ ‖z - c₂‖ → ψ (φ z) = z)
    {A₀ A₁ A₂ : Set ℂ} (hA₀ : φ '' {z | ‖z‖ = R} = A₀) (hA₁ : φ '' {z | ‖z - c₁‖ = r₁} = A₁)
    (hA₂ : φ '' {z | ‖z - c₂‖ = r₂} = A₂)
    (hb₁ : BoundsSingularDisc T (P '' (Subtype.val ⁻¹' A₁)))
    (hb₂ : BoundsSingularDisc T (P '' (Subtype.val ⁻¹' A₂))) :
    BoundsSingularDisc T (P '' (Subtype.val ⁻¹' A₀)) := by
  classical
  have h0 : (3 : ℂ) ∈ Manifold3.discWithHoles 2 := by
    refine ⟨by norm_num, fun k hk => ?_⟩
    interval_cases k <;> norm_num
  let g : ℂ → M := fun w =>
    if h : w ∈ Manifold3.discWithHoles 2 then P ⟨w, h⟩ else P ⟨3, h0⟩
  have hg : ContinuousOn g (Manifold3.discWithHoles 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact P.continuous.congr fun w => by simp [g]
  have hgi : InjOn g (Manifold3.discWithHoles 2) := fun v hv w hw he => by
    simp only [g, dif_pos hv, dif_pos hw] at he
    exact congrArg Subtype.val (hP.injective he)
  have himage : ∀ (B : Set ℂ), B ⊆ {z | ‖z‖ ≤ R ∧ r₁ ≤ ‖z - c₁‖ ∧ r₂ ≤ ‖z - c₂‖} →
      (g ∘ φ) '' B = P '' (Subtype.val ⁻¹' (φ '' B)) := fun B hB => by
    rw [image_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨φ z, hmaps (hB hz)⟩, mem_image_of_mem φ hz, by simp [g, hmaps (hB hz)]⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨w, hw, by simp [g]⟩
  have hS₀ : {z : ℂ | ‖z‖ = R} ⊆ {z | ‖z‖ ≤ R ∧ r₁ ≤ ‖z - c₁‖ ∧ r₂ ≤ ‖z - c₂‖} :=
    fun z (hz : ‖z‖ = R) => ⟨hz.le, by linarith [norm_le_norm_add_norm_sub' z c₁],
      by linarith [norm_le_norm_add_norm_sub' z c₂]⟩
  have hS₁ : {z : ℂ | ‖z - c₁‖ = r₁} ⊆ {z | ‖z‖ ≤ R ∧ r₁ ≤ ‖z - c₁‖ ∧ r₂ ≤ ‖z - c₂‖} :=
    fun z (hz : ‖z - c₁‖ = r₁) => ⟨by linarith [norm_le_norm_add_norm_sub' z c₁], hz.ge, by
      have := norm_sub_le_norm_sub_add_norm_sub c₁ z c₂
      rw [norm_sub_rev c₁ z] at this
      linarith⟩
  have hS₂ : {z : ℂ | ‖z - c₂‖ = r₂} ⊆ {z | ‖z‖ ≤ R ∧ r₁ ≤ ‖z - c₁‖ ∧ r₂ ≤ ‖z - c₂‖} :=
    fun z (hz : ‖z - c₂‖ = r₂) => ⟨by linarith [norm_le_norm_add_norm_sub' z c₂], by
      have := norm_sub_le_norm_sub_add_norm_sub c₁ z c₂
      rw [norm_sub_rev c₁ z] at this
      linarith, hz.ge⟩
  rw [← hA₀, ← himage _ hS₀]
  refine of_model h₁ h₂ hR₁ hR₂ hd (hg.comp hφ hmaps)
    (hgi.comp (fun z hz w hw he => by rw [← hinv z hz.1 hz.2.1 hz.2.2, he,
      hinv w hw.1 hw.2.1 hw.2.2]) hmaps) (fun z hz => ?_) ?_ ?_
  · simp only [Function.comp_apply, g, dif_pos (hmaps hz)]
    exact hPT _
  · rwa [himage _ hS₁, hA₁]
  · rwa [himage _ hS₂, hA₂]

/-- The image of a circle under an inversion. -/
theorem image_inv_add_eq {a : ℂ} {A B : Set ℂ} (hA : (0 : ℂ) ∉ A) (hB : a ∉ B)
    (h : ∀ z : ℂ, z ≠ 0 → (a + z⁻¹ ∈ B ↔ z ∈ A)) :
    (fun z : ℂ => a + z⁻¹) '' A = B := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (h z fun h0 => hA (h0 ▸ hz)).2 hz
  · have hne : (w - a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 fun he => hB (he ▸ hw))
    refine ⟨(w - a)⁻¹, (h _ hne).1 ?_, ?_⟩
    · rwa [inv_inv, add_sub_cancel]
    · show a + ((w - a)⁻¹)⁻¹ = w
      rw [inv_inv, add_sub_cancel]

/-- A circle about a real centre, inverted about a real centre, in squares. -/
theorem norm_ofReal_add_inv_sub_sq (z : ℂ) (hz : z ≠ 0) (a b : ℝ) :
    ‖(a : ℂ) + z⁻¹ - (b : ℂ)‖ ^ 2 * ‖z‖ ^ 2 =
      (a - b) ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * (a - b) * z.re + 1 := by
  have h : ((a : ℂ) + z⁻¹ - (b : ℂ)) * z = ((a - b : ℝ) : ℂ) * z + 1 := by
    field_simp
    push_cast
    ring
  rw [← mul_pow, ← norm_mul, h, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The three boundary circles of a pair of pants: if two bound singular discs in `T`, so does
the third. -/
theorem BoundsSingularDisc.of_pants [T2Space M] (P : C(Manifold3.discWithHoles 2, M))
    (hP : IsEmbedding P) (hPT : ∀ z, P z ∈ T) :
    (BoundsSingularDisc T (P '' {z | ‖(z : ℂ)‖ = 1 / 4}) →
      BoundsSingularDisc T (P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}) →
      BoundsSingularDisc T (P '' {z | ‖(z : ℂ)‖ = 3})) ∧
    (BoundsSingularDisc T (P '' {z | ‖(z : ℂ)‖ = 3}) →
      BoundsSingularDisc T (P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}) →
      BoundsSingularDisc T (P '' {z | ‖(z : ℂ)‖ = 1 / 4})) ∧
    (BoundsSingularDisc T (P '' {z | ‖(z : ℂ)‖ = 3}) →
      BoundsSingularDisc T (P '' {z | ‖(z : ℂ)‖ = 1 / 4}) →
      BoundsSingularDisc T (P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4})) := by
  have hmem : ∀ z : ℂ, z ∈ Manifold3.discWithHoles 2 ↔
      ‖z‖ ≤ 3 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ := fun z => by
    constructor
    · intro h
      exact ⟨by simpa using h.1.trans (by norm_num), by simpa using h.2 0 (by norm_num),
        by simpa using h.2 1 (by norm_num)⟩
    · intro h
      refine ⟨h.1.trans (by norm_num), fun k hk => ?_⟩
      interval_cases k
      · simpa using h.2.1
      · simpa using h.2.2
  have hsqe : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x = y ↔ x ^ 2 = y ^ 2) := fun x y hx hy =>
    (pow_left_inj₀ hx hy two_ne_zero).symm
  have hsql : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x ≤ y ↔ x ^ 2 ≤ y ^ 2) := fun x y hx hy =>
    (pow_le_pow_iff_left₀ hx hy two_ne_zero).symm
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  · refine of_pants_aux P hP hPT (R := 3) (r₁ := 1 / 4) (r₂ := 1 / 4) (c₁ := 0) (c₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (φ := id) (ψ := id)
      continuousOn_id (fun z hz => (hmem z).2 (by simpa using hz)) (fun _ _ _ _ => rfl)
      (image_id _) (image_id _) (image_id _) ?_ h₂
    simpa using h₁
  · -- the hole about `0` becomes the outer circle
    have key : ∀ z : ℂ, z ≠ 0 → ∀ b : ℝ,
        ‖((0 : ℝ) : ℂ) + z⁻¹ - (b : ℂ)‖ ^ 2 * ‖z‖ ^ 2 =
          b ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * b * z.re + 1 := fun z hz b => by
      rw [norm_ofReal_add_inv_sub_sq z hz 0 b]; ring
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      simpa using sq_norm_sub_ofReal z 0
    refine of_pants_aux P hP hPT (R := 4) (r₁ := 1 / 3) (r₂ := 4 / 15) (c₁ := 0)
      (c₂ := ((16 / 15 : ℝ) : ℂ)) (by norm_num) (by norm_num) (by norm_num)
      (by rw [Complex.norm_real]; norm_num)
      (by rw [zero_sub, norm_neg, Complex.norm_real]; norm_num)
      (φ := fun z => 0 + z⁻¹) (ψ := fun w => w⁻¹) ?_ ?_ (fun z _ _ _ => by simp)
      (A₀ := {w : ℂ | ‖w‖ = 1 / 4}) (A₁ := {w : ℂ | ‖w‖ = 3})
      (A₂ := {w : ℂ | ‖w - 1‖ = 1 / 4}) ?_ ?_ ?_ h₁ h₂
    · refine continuousOn_const.add (continuousOn_inv₀.mono fun z hz h0 => ?_)
      obtain ⟨-, h, -⟩ := hz
      simp only [mem_singleton_iff] at h0
      norm_num [h0] at h
    · rintro z ⟨hz, hz₁, hz₂⟩
      rw [sub_zero] at hz₁
      have hne : z ≠ 0 := fun h0 => by norm_num [h0] at hz₁
      have hpos : 0 < ‖z‖ := norm_pos_iff.2 hne
      rw [hmem]
      simp only [zero_add, norm_inv]
      refine ⟨by rw [inv_le_iff_one_le_mul₀ hpos]; linarith,
        by rw [one_div, inv_le_inv₀ (by norm_num) hpos]; linarith, ?_⟩
      rw [hsql _ _ (by norm_num) (norm_nonneg _)] at hz₂ ⊢
      have hk := key z hne 1
      rw [sq_norm_sub_ofReal] at hz₂
      norm_num at hk
      nlinarith [hsq z, pow_pos hpos 2]
    · refine image_inv_add_eq (by simp) (by norm_num) fun z hz => ?_
      simp only [mem_ofPred_eq, zero_add, norm_inv]
      rw [inv_eq_iff_eq_inv]
      norm_num
    · refine image_inv_add_eq (by norm_num) (by norm_num) fun z hz => ?_
      simp only [mem_ofPred_eq, zero_add, norm_inv, sub_zero]
      rw [inv_eq_iff_eq_inv]
      norm_num
    · refine image_inv_add_eq ?_ (by norm_num) fun z hz => ?_
      · intro h
        simp only [mem_ofPred_eq, zero_sub, norm_neg, Complex.norm_real] at h
        norm_num at h
      simp only [mem_ofPred_eq]
      rw [hsqe _ _ (norm_nonneg _) (by norm_num), hsqe _ _ (norm_nonneg _) (by norm_num),
        sq_norm_sub_ofReal]
      have hk := key z hz 1
      norm_num at hk ⊢
      have hpos : 0 < ‖z‖ ^ 2 := by positivity
      constructor <;> intro h <;> nlinarith [hsq z]
  · -- the hole about `1` becomes the outer circle
    have key : ∀ z : ℂ, z ≠ 0 → ∀ b : ℝ,
        ‖((1 : ℝ) : ℂ) + z⁻¹ - (b : ℂ)‖ ^ 2 * ‖z‖ ^ 2 =
          (1 - b) ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * (1 - b) * z.re + 1 := fun z hz b =>
      norm_ofReal_add_inv_sub_sq z hz 1 b
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      simpa using sq_norm_sub_ofReal z 0
    refine of_pants_aux P hP hPT (R := 4) (r₁ := 3 / 8) (r₂ := 4 / 15) (c₁ := ((1 / 8 : ℝ) : ℂ))
      (c₂ := ((-16 / 15 : ℝ) : ℂ)) (by norm_num) (by norm_num)
      (by rw [Complex.norm_real]; norm_num) (by rw [Complex.norm_real]; norm_num)
      (by rw [← Complex.ofReal_sub, Complex.norm_real]; norm_num)
      (φ := fun z => 1 + z⁻¹) (ψ := fun w => (w - 1)⁻¹) ?_ ?_ (fun z _ _ _ => by simp)
      (A₀ := {w : ℂ | ‖w - 1‖ = 1 / 4}) (A₁ := {w : ℂ | ‖w‖ = 3})
      (A₂ := {w : ℂ | ‖w‖ = 1 / 4}) ?_ ?_ ?_ h₁ h₂
    · refine continuousOn_const.add (continuousOn_inv₀.mono fun z hz h0 => ?_)
      obtain ⟨-, h, -⟩ := hz
      simp only [mem_singleton_iff] at h0
      rw [h0, zero_sub, norm_neg, Complex.norm_real] at h
      norm_num at h
    · rintro z ⟨hz, hz₁, hz₂⟩
      have hne : z ≠ 0 := fun h0 => by
        rw [h0, zero_sub, norm_neg, Complex.norm_real] at hz₁
        norm_num at hz₁
      have hpos : 0 < ‖z‖ := norm_pos_iff.2 hne
      rw [hsql _ _ (by norm_num) (norm_nonneg _), sq_norm_sub_ofReal] at hz₁ hz₂
      have hk := key z hne 0
      norm_num at hk
      rw [hmem]
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · rw [hsql _ _ (norm_nonneg _) (by norm_num)]
        nlinarith [hsq z, pow_pos hpos 2]
      · rw [hsql _ _ (by norm_num) (norm_nonneg _)]
        nlinarith [hsq z, pow_pos hpos 2]
      · rw [add_sub_cancel_left, norm_inv, one_div, inv_le_inv₀ (by norm_num) hpos]
        exact hz
    · refine image_inv_add_eq (by simp) (by norm_num) fun z hz => ?_
      simp only [mem_ofPred_eq, add_sub_cancel_left, norm_inv]
      rw [inv_eq_iff_eq_inv]
      norm_num
    all_goals
      refine image_inv_add_eq ?_ (by norm_num) fun z hz => ?_
      · intro h
        simp only [mem_ofPred_eq, zero_sub, norm_neg, Complex.norm_real] at h
        norm_num at h
      simp only [mem_ofPred_eq]
      rw [hsqe _ _ (norm_nonneg _) (by norm_num), hsqe _ _ (norm_nonneg _) (by norm_num),
        sq_norm_sub_ofReal]
      have hk := key z hz 0
      norm_num at hk ⊢
      have hpos : 0 < ‖z‖ ^ 2 := by positivity
      constructor <;> intro h <;> nlinarith [hsq z]

end Bridge

end
