/-
The flat connections of the Poincaré sphere in a frame: exactly two irreducible gauge classes.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertBlocksGroup
import Canon.InstantonFloer.Closed.Proofs.Poincare.DegreeSplit.Link235
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.FrameBridge
import Canon.Lemmas.Manifold3.Brieskorn.SeifertBlocks

/-!
# The irreducible flat classes of the link of `z₀² + z₁³ + z₂⁵`

The link has Seifert blocks of the multiplicities 2, 3, 5 whose slopes add up to `-1/30`, and a
presentation of its group by the fibre and the circles around the ends.  So in any frame, of
either orientation, the irreducible flat connections form exactly two gauge classes, those of
`(1, (1, 1, 1))` and `(1, (1, 1, 3))`.

## Main results

* `InstantonFloer.Closed.Poincare.exists_presentedBlocks`: blocks, slopes and presentation.
* `InstantonFloer.Closed.Poincare.exists_two_classes`: the two classes in a frame.
* `InstantonFloer.Closed.Poincare.exists_two_classes_flow`: with their spectral flows `0` and `4`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)
open FarTopology.InstantonClosed Gauge.SeifertLeadingTerm

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Closed.Poincare

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] in
/-- The link of `z₀² + z₁³ + z₂⁵` has blocks with slopes of sum `-1/30` and a presented group. -/
theorem exists_presentedBlocks [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (h : Manifold3.IsBrieskornManifold ![2, 3, 5] M o) :
    PathConnectedSpace M ∧
      ∃ (α a b : Fin 3 → ℤ) (B : Manifold3.SeifertBlocks o α ![2, 3, 5] a b) (x₀ : M)
        (t : FundamentalGroup M x₀) (x : Fin 3 → FundamentalGroup M x₀),
        B.IsPresentation x₀ t x ∧ 15 * α 0 + 10 * α 1 + 6 * α 2 = -1 := by
  obtain ⟨α, a, b, ⟨B⟩, hsum⟩ :=
    Manifold3.exists_seifertBlocks_of_isBrieskornManifold h (fun i => by fin_cases i <;> simp)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
  have hcast : (fun i => ((![2, 3, 5] : Fin 3 → ℕ) i : ℤ)) = ![2, 3, 5] := by
    funext i
    fin_cases i <;> rfl
  rw [hcast] at B
  obtain ⟨hM, x₀, t, x, P⟩ := B.exists_isPresentation fun i => by fin_cases i <;> simp
  refine ⟨hM, α, a, b, B, x₀, t, x, P, ?_⟩
  have hq : (15 * α 0 + 10 * α 1 + 6 * α 2 : ℚ) = -1 := by
    simp [Fin.sum_univ_three, Fin.prod_univ_three] at hsum
    linarith
  exact_mod_cast hq

variable [CompactSpace M] [ConnectedSpace M] {o o' : Manifold.Orientation (𝓡 3) M}
  {α a b : Fin 3 → ℤ} {B : Manifold3.SeifertBlocks o α ![2, 3, 5] a b} {x₀ : M}
  {t : FundamentalGroup M x₀} {x : Fin 3 → FundamentalGroup M x₀}

/-- The classes of the blocks. -/
theorem classes_blocks_235 (hα : 15 * α 0 + 10 * α 1 + 6 * α 2 = -1) :
    classes (fun i => ((![2, 3, 5] : Fin 3 → ℤ) i).toNat) (fun i => -α i) =
      {((1 : ℕ), ![1, 1, 1]), ((1 : ℕ), ![1, 1, 3])} := by
  rw [toNat_235 rfl rfl rfl, classes_235 hα]

/-- **Exactly two irreducible flat classes** in a frame of either orientation. -/
theorem exists_two_classes (P : B.IsPresentation x₀ t x)
    (hα : 15 * α 0 + 10 * α 1 + 6 * α 2 = -1) (e : OrientedFrame o') :
    ∃ (A₁ A₂ : Form M) (h₁ : IsConnection A₁) (h₂ : IsConnection A₂),
      (starCurvature e A₁ = 0 ∧ IsIrreducible e A₁ ∧
        B.HasFibreData (gaugeConnection e h₁) (1, ![1, 1, 1])) ∧
      (starCurvature e A₂ = 0 ∧ IsIrreducible e A₂ ∧
        B.HasFibreData (gaugeConnection e h₂) (1, ![1, 1, 3])) ∧
      (¬ ∃ g ∈ gaugeGroup M, A₂ = gaugeTransform e g A₁) ∧
      ∀ A, IsConnection A → starCurvature e A = 0 → IsIrreducible e A →
        (∃ g ∈ gaugeGroup M, A = gaugeTransform e g A₁) ∨
          ∃ g ∈ gaugeGroup M, A = gaugeTransform e g A₂ := by
  have hβ : ∀ i, 0 < (![2, 3, 5] : Fin 3 → ℤ) i := fun i => by fin_cases i <;> simp
  have hc := classes_blocks_235 (α := α) hα
  have key : ∀ d ∈ classes (fun i => ((![2, 3, 5] : Fin 3 → ℤ) i).toNat) (fun i => -α i),
      ∃ (A : Form M) (hA : IsConnection A), starCurvature e A = 0 ∧ IsIrreducible e A ∧
        B.HasFibreData (gaugeConnection e hA) d := fun d hd => by
    obtain ⟨C, hC, hCi, hCd⟩ := P.exists_connection hβ hd
    obtain ⟨A, hA, rfl⟩ := exists_gaugeConnection_eq e C
    exact ⟨A, hA, (isFlat_gaugeConnection_iff hA).1 hC,
      (isIrreducible_gaugeConnection_iff hA).1 hCi, hCd⟩
  obtain ⟨A₁, h₁, f₁, i₁, d₁⟩ := key (1, ![1, 1, 1]) (by simp [hc])
  obtain ⟨A₂, h₂, f₂, i₂, d₂⟩ := key (1, ![1, 1, 3]) (by simp [hc])
  refine ⟨A₁, A₂, h₁, h₂, ⟨f₁, i₁, d₁⟩, ⟨f₂, i₂, d₂⟩, fun hg => ?_, fun A hA hf hi => ?_⟩
  · have h := P.class_unique hβ (isFlat_gaugeConnection h₁ f₁) (isFlat_gaugeConnection h₂ f₂)
      ((gaugeEquivalent_gaugeConnection_iff h₁ h₂).2 hg) (by simp [hc]) (by simp [hc]) d₁ d₂
    exact absurd (congrArg (fun d : ℕ × (Fin 3 → ℕ) => d.2 2) h) (by simp)
  · have hflat := isFlat_gaugeConnection (e := e) hA hf
    obtain ⟨d, hd, hdA⟩ :=
      P.exists_mem_classes hβ _ hflat ((isIrreducible_gaugeConnection_iff hA).2 hi)
    have hto : ∀ {A' : Form M} (h' : IsConnection A'), starCurvature e A' = 0 →
        IsIrreducible e A' → B.HasFibreData (gaugeConnection e h') d →
        ∃ g ∈ gaugeGroup M, A = gaugeTransform e g A' := fun {A'} h' f' i' d' =>
      (gaugeEquivalent_gaugeConnection_iff h' hA).1 (P.gaugeEquivalent hβ
        (isFlat_gaugeConnection h' f') ((isIrreducible_gaugeConnection_iff h').2 i') hflat d' hdA)
    rw [hc, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Or.inl (hto h₁ f₁ i₁ d₁)
    · exact Or.inr (hto h₂ f₂ i₂ d₂)

/-- **Two classes with flows `0` and `4`**: on the link of `z₀² + z₁³ + z₂⁵`, in a frame of either
orientation `o'`, the irreducible flat connections form two gauge classes, whose spectral flows for
the orientation of the link are `0` and `4` in some order, for every metric. -/
theorem exists_two_classes_flow (h : Manifold3.IsBrieskornManifold ![2, 3, 5] M o)
    (hH1 : ∀ A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (e : OrientedFrame o') :
    ∃ (A₁ A₂ : Form M) (h₁ : IsConnection A₁) (h₂ : IsConnection A₂),
      (starCurvature e A₁ = 0 ∧ IsIrreducible e A₁) ∧
      (starCurvature e A₂ = 0 ∧ IsIrreducible e A₂) ∧
      (¬ ∃ g ∈ gaugeGroup M, A₂ = gaugeTransform e g A₁) ∧
      (∀ A, IsConnection A → starCurvature e A = 0 → IsIrreducible e A →
        (∃ g ∈ gaugeGroup M, A = gaugeTransform e g A₁) ∨
          ∃ g ∈ gaugeGroup M, A = gaugeTransform e g A₂) ∧
      ∀ (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (j j' : ZMod 8),
        Gauge.IsSpectralFlow g o (gaugeConnection e h₁) j →
          Gauge.IsSpectralFlow g o (gaugeConnection e h₂) j' →
            (j = 0 ∧ j' = 4) ∨ (j = 4 ∧ j' = 0) := by
  obtain ⟨-, α, a, b, B, x₀, t, x, P, hα⟩ := exists_presentedBlocks h
  obtain ⟨A₁, A₂, h₁, h₂, ⟨f₁, i₁, d₁⟩, ⟨f₂, i₂, d₂⟩, hne, hall⟩ := exists_two_classes P hα e
  exact ⟨A₁, A₂, h₁, h₂, ⟨f₁, i₁⟩, ⟨f₂, i₂⟩, hne, hall, fun g j j' hj hj' =>
    isSpectralFlow_235 P rfl rfl rfl hα hH1 g (isFlat_gaugeConnection h₁ f₁)
      ((isIrreducible_gaugeConnection_iff h₁).2 i₁) d₁ (isFlat_gaugeConnection h₂ f₂)
      ((isIrreducible_gaugeConnection_iff h₂).2 i₂) d₂ hj hj'⟩

end InstantonFloer.Closed.Poincare

end
