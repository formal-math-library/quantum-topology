/-
The sign of a regular disc with a crossing glued in and carried by a map.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockDiskSign
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CrossedChart
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.PushedFrames
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.SplitFrame
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegular

/-!
# The sign of a disc with a crossing glued in

A regular disc of the symmetric product with a crossing point glued in, carried by a local
diffeomorphism to a space with a path that the map intertwines with the split one, has the sign of
the disc, the system of signs restricted and the framings those glued and carried.

## Main definitions

* `FarFloer.Signs.CarriesCrossed`: the map carries the split path of one path to the other.

## Main results

* `FarFloer.Signs.hasDiskSign_crossed`: the sign of the carried disc is that of the disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer SymmetricProductSpace SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Continuation FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin (d + 1) → ℂ) Y]

/-- `Θ` carries a split path that is `J` at the points of the coordinate `φ` to `J'`. -/
def CarriesCrossed (e : OpenPartialHomeomorph S S') (W : Set S') (φ : OpenPartialHomeomorph S' ℂ)
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace S' (d + 1)) Y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y) : Prop :=
  ∃ (K : ℝ → S' → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J₀ : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))),
    IsSplit e W K J₀ ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.source, ∀ x, K s q x = J s x) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Θ.source, ∀ w : Fin (d + 1) → ℂ,
      mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ z (J₀ s z w) =
        J' s (Θ z) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ z w)

/-- The rotation of the crossing after `i` is the turn. -/
theorem smul_I_endRotation_crossAngle (s : ℝ) (w : Fin 1 → ℂ) :
    Complex.I • TR.endRotation crossAngle s w = Stab.turn s • w := by
  rw [endRotation_crossAngle, scalarBlock_apply, smul_smul, I_mul_exp_crossAngle]

variable [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y]
  {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'} {a b : Fin d → Set S}
  {Tα Tβ : Set (SymmetricProductSpace S' (d + 1))} {φ : OpenPartialHomeomorph S' ℂ}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace S' (d + 1)) Y} {Tα' Tβ' : Set Y}
  {F : FramedTori (d := d) (torus a) (torus b)} {F' : FramedTori (d := d + 1) Tα' Tβ'}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y)}
  {o : CoherentOrientation 𝒥 (torus a) (torus b)} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
  {sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →
    (ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) → StripBorder (d + 1) → ℤ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
  {P : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y} {θ : ℝ → ℝ} {T T' : ℝ}
  {x y : ↥(torus a ∩ torus b)}
  {ψ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y}
  {x' y' : ↥(Tα' ∩ Tβ')} {ψ' : WhitneyClass Tα' Tβ' (x' : Y) y'}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ζα ζβ : S' → ℂ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {w : C(closedBall (0 : ℂ) 1, Y)}

/-- **A regular disc with a crossing glued in and carried by a map has the sign of the disc**,
the system of signs restricted. -/
theorem hasDiskSign_crossed (hd : 0 < d) (hp : 2 < p) (hp' : p ≠ ⊤) (hsys : IsSignSystem sgn)
    (hflat : IsFlatCrossing e W A B c a b Tα Tβ ζα ζβ) (hφ : IsCrossingCoord φ W A B c)
    (hφd : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm 0 v = (ζα c * v : ℂ))
    (hΘ : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source)
    (hΘ' : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ.symm Θ.target)
    (hα : ∀ z ∈ Θ.source, Θ z ∈ Tα' ↔ z ∈ Tα) (hβ : ∀ z ∈ Θ.source, Θ z ∈ Tβ' ↔ z ∈ Tβ)
    (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally)
    (hFα : ∀ z ∈ torus a, gluePoint e (z, c) ∈ Θ.source → ∀ v,
      F'.frameα (Θ (gluePoint e (z, c))) v = pushDeriv Θ (gluePoint e (z, c))
        (glueDeriv e (z, c)
          (blockMap (lastSplitting d) ((F.frameα z).restrictScalars ℝ) (scalarBlock (ζα c)) v)))
    (hFβ : ∀ z ∈ torus b, gluePoint e (z, c) ∈ Θ.source → ∀ v,
      F'.frameβ (Θ (gluePoint e (z, c))) v = pushDeriv Θ (gluePoint e (z, c))
        (glueDeriv e (z, c)
          (blockMap (lastSplitting d) ((F.frameβ z).restrictScalars ℝ) (scalarBlock (ζβ c)) v)))
    (hangle : ∀ z ∈ torus a ∩ torus b, gluePoint e (z, c) ∈ Θ.source →
      F'.angle (Θ (gluePoint e (z, c))) = withCrossing (F.angle z))
    (hL : IsStraightJoining (torus a) (torus b) (fun _ => J) T)
    (hL' : IsStraightJoining Tα' Tβ' (fun _ => J') T') (hJm' : J' ∈ 𝒥')
    (ho : ∀ r g, o.sign ψ J r g =
      orientationSign (restrictSigns sgn) F (x : SymmetricProductSpace S d) y J r g)
    (ho' : ∀ r g, o'.sign ψ' J' r g = orientationSign sgn F' (x' : Y) y' J' r g)
    (hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα' Tβ' (P τ)) (hPc : ContinuousOn P (Icc 0 1))
    (hP1 : P 1 = Scaling.scaledPath (fun _ _ => 1) J')
    (hP0 : ∀ᶠ z in 𝓝ˢ (Tα' ∪ Tβ'), ∀ (s : ℝ) (v : Fin (d + 1) → ℂ), P 0 s z v = Complex.I • v)
    (hθ : ContDiff ℝ ∞ θ) (hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1) (hθ0 : θ 0 = 0) (hθ1 : θ 1 = 1)
    (hcar : CarriesCrossed e W φ Θ J J') (hcarP : ∀ τ ∈ Icc (0 : ℝ) 1,
      CarriesCrossed e W φ Θ (Scaling.scaledPath (fun _ _ => θ τ) J) (P τ))
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b)
      (x : SymmetricProductSpace S d) y ψ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (x : SymmetricProductSpace S d) y)
    (hreg : TR.IsRegularDisc p J (torus a) (torus b) (x : SymmetricProductSpace S d) y u)
    (hs : ∀ z, (∀ r ∈ points (u z), r ∈ e.source) ∧ gluePoint e (u z, c) ∈ Θ.source)
    (hxΘ : gluePoint e ((x : SymmetricProductSpace S d), c) ∈ Θ.source)
    (hyΘ : gluePoint e ((y : SymmetricProductSpace S d), c) ∈ Θ.source)
    (hx' : (x' : Y) = Θ (gluePoint e ((x : SymmetricProductSpace S d), c)))
    (hy' : (y' : Y) = Θ (gluePoint e ((y : SymmetricProductSpace S d), c)))
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin (d + 1) → ℂ) J' Tα' Tβ' (x' : Y) y' ψ')
    (hwu : ∀ z, w z = Θ (gluePoint e (u z, c)))
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ε : ℤ}
    (h : o.HasDiskSign J ψ O ε) (huO : u ∈ O) {O' : Set C(closedBall (0 : ℂ) 1, Y)}
    (hO' : O' ∈ unparametrizedModuli 𝓘(ℝ, Fin (d + 1) → ℂ) J' Tα' Tβ' (x' : Y) y' ψ')
    (hwO' : w ∈ O') :
    o'.HasDiskSign J' ψ' O' ε := by
  have he := hflat.contMDiffOn
  have hes := hflat.contMDiffOn_symm
  have hcW : c ∈ W := hφ.source_subset hφ.mem_source
  -- a neighbourhood of the disc and the crossing that is glued into the domain
  set Ω := piece d e W ∩ gluePoint (d := d) e ⁻¹' Θ.source with hΩ
  have hΩo : IsOpen Ω := (show ContinuousOn (gluePoint (d := d) e) (piece d e W) from fun q hq =>
    (contMDiffAt_gluePoint he hes hq).continuousAt.continuousWithinAt).isOpen_inter_preimage
      (isOpen_piece hflat.isOpen) Θ.open_source
  have hK : IsCompact
      (range u ∪ {(x : SymmetricProductSpace S d), (y : SymmetricProductSpace S d)}) :=
    (isCompact_range u.continuous).union (Set.toFinite _).isCompact
  obtain ⟨N, Vc, hN, hVc, hKN, hcV, hNΩ⟩ := generalized_tube_lemma hK (isCompact_singleton (x := c))
    hΩo (by
      rintro ⟨z, q⟩ ⟨hz, rfl⟩
      rcases hz with ⟨z', rfl⟩ | rfl | rfl
      · exact ⟨⟨(hs z').1, hcW⟩, (hs z').2⟩
      · exact ⟨mem_piece_of_mem_torus hflat.lower_source x.2.1 hcW, hxΘ⟩
      · exact ⟨mem_piece_of_mem_torus hflat.lower_source y.2.1 hcW, hyΘ⟩)
  set φ' := φ.restrOpen Vc hVc with hφ'def
  have hsub : φ'.source ⊆ φ.source := inter_subset_left
  have htsub : φ'.target ⊆ φ.target := inter_subset_left
  have hcφ : c ∈ φ'.source := ⟨hφ.mem_source, hcV rfl⟩
  have hφ' : IsCrossingCoord φ' W A B c :=
    { mem_source := hcφ
      apply_self := hφ.apply_self
      source_subset := hsub.trans hφ.source_subset
      contMDiffOn := hφ.contMDiffOn.mono hsub
      contMDiffOn_symm := hφ.contMDiffOn_symm.mono htsub
      mem_left_iff := fun q hq => hφ.mem_left_iff q (hsub hq)
      mem_right_iff := fun q hq => hφ.mem_right_iff q (hsub hq) }
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 φ'.open_target 0 hφ'.zero_mem_target
  -- a chart family of the disc inside it
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hC₀, ξ₀, hu₀, -⟩ := hreg
  obtain ⟨Φ, Ψ, V, W₁, ρ, R, hC, hρδ, hmaps, ξ, hξ, -⟩ := hC₀.exists_recentre hp hp' hu₀
    ((mapPoints d e).open_source.inter hN)
    (⟨(mem_piece_of_mem_torus hflat.lower_source x.2.1 hcW).1, hKN (Or.inr (Or.inl rfl))⟩)
    (⟨(mem_piece_of_mem_torus hflat.lower_source y.2.1 hcW).1, hKN (Or.inr (Or.inr rfl))⟩)
    (fun z => ⟨(hs z).1, hKN (Or.inl ⟨z, rfl⟩)⟩) hδ
  have hmaps' : MapsTo Φ V (mapPoints d e).source := fun q hq => (hmaps hq).1
  have hin : MapsTo (glueChart e φ' Φ) (glueSource φ' V) Θ.source := fun q hq =>
    (hNΩ (mk_mem_prod (hmaps hq.1).2 (φ'.map_target hq.2).2)).2
  obtain ⟨Ψ', W', hC'⟩ := exists_isDiscChart_crossedChart he hes hφ' hmaps' hin hΘ hΘ' hflat.isOpen
    hflat.disjoint hC ((ball_subset_ball hρδ).trans hball) hflat.lower_new hflat.upper_new
    hflat.lower_source hflat.upper_source
    (fun z hz => hflat.torus_lower ▸ hα z hz) (fun z hz => hflat.torus_upper ▸ hβ z hz)
  rw [← hx', ← hy'] at hC'
  set f := CR.rep ξ with hfdef
  have hf : IsDecayingSection ρ f := isDecayingSection_rep hC hsm hends hξ
  -- small values lie in the domain
  have hdom : ∀ q ∈ HeegaardFloer.strip, ∀ v ∈ ball (0 : Fin (d + 1) → ℂ) ρ,
      (q, v) ∈ crossedSource φ' V := fun q hq v hv => by
    rw [mem_ball_zero_iff] at hv
    refine ⟨hC.subset_source ⟨hq, mem_ball_zero_iff.2 ?_⟩, (ball_subset_ball hρδ).trans hball ?_⟩
    · rw [tail_rotateFirst]
      exact (norm_fst_lastSplitting_le v).trans_lt hv
    · rw [mem_ball_zero_iff]
      show ‖Stab.turn q.1 * v (Fin.last d)‖ < ρ
      rw [norm_mul, show ‖Stab.turn q.1‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
      exact (norm_le_pi_norm v (Fin.last d)).trans_lt hv
  -- points and derivatives on the sections with the crossing constant
  have hlast : ∀ v₀ : Fin d → ℂ, ((lastSplitting d).inl v₀) (Fin.last d) = 0 := fun v₀ => by
    simp [lastSplitting, FibreSplitting.inl]
  have hsym : ∀ s : ℝ, φ'.symm (Stab.turn s * 0) = c := fun s => by
    rw [mul_zero]; exact hφ'.symm_zero
  have hpt : ∀ (q : ℝ × ℝ) (v₀ : Fin d → ℂ), crossedChart Θ e φ' Φ (q, (lastSplitting d).inl v₀) =
      Θ (gluePoint e (Φ (q, v₀), c)) := fun q v₀ => by
    simp only [crossedChart, glueChart, tail_rotateFirst, FibreSplitting.fst_inl,
      rotateFirst_apply_zero, hlast, hsym]
  have hmem : ∀ q ∈ HeegaardFloer.strip, ∀ v₀ ∈ ball (0 : Fin d → ℂ) ρ,
      (q, (lastSplitting d).inl v₀) ∈ crossedSource φ' V ∧
        gluePoint e (Φ (q, v₀), c) ∈ Θ.source := fun q hq v₀ hv => by
    have h1 := hdom q hq _ (mem_ball_zero_iff.2
      ((norm_inl_lastSplitting v₀).trans_lt (mem_ball_zero_iff.1 hv)))
    refine ⟨h1, ?_⟩
    have h2 := hin h1
    simp only [glueChart, tail_rotateFirst, FibreSplitting.fst_inl, rotateFirst_apply_zero, hlast,
      hsym] at h2
    exact h2
  have hG : ∀ (Q : SymmetricProductSpace S d × S') (k₁ : Fin d → ℂ) (k₂ : ℂ),
      (show Fin (d + 1) → ℂ from mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (gluePoint (d := d) e) Q ((k₁, k₂) : (Fin d → ℂ) × ℂ)) =
      glueDeriv e Q ((lastSplitting d).inl k₁ + (lastSplitting d).inr fun _ => k₂) :=
    fun Q k₁ k₂ => by simp [glueDeriv_apply]; rfl
  have hglue : ∀ q ∈ HeegaardFloer.strip, ∀ v₀ ∈ ball (0 : Fin d → ℂ) ρ, ∀ k : Fin (d + 1) → ℂ,
      GLUB.fibreDeriv (crossedChart Θ e φ' Φ) (q, (lastSplitting d).inl v₀) k =
        pushDeriv Θ (gluePoint e (Φ (q, v₀), c)) (glueDeriv e (Φ (q, v₀), c)
          ((lastSplitting d).inl (GLUB.fibreDeriv Φ (q, v₀) ((lastSplitting d).fst k)) +
            (lastSplitting d).inr ((ζα c * Stab.turn q.1) • (lastSplitting d).snd k))) := by
    intro q hq v₀ hv k
    refine (fibreDeriv_crossedChart he hes hφ' hmaps' hin hΘ hC.isOpen_source hC.contMDiffOn
      (hmem q hq v₀ hv).1 k).trans ((congrArg (pushDeriv Θ _) (hG _ _ _)).trans ?_)
    simp only [glueChart, tail_rotateFirst, FibreSplitting.fst_inl, rotateFirst_apply_zero, hlast,
      mul_zero, hφ'.symm_zero]
    refine congrArg (fun z => pushDeriv Θ _ (glueDeriv e _ ((lastSplitting d).inl _ +
      (lastSplitting d).inr z))) (funext fun i => ?_)
    rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact (show ∀ z : ℂ, z = 0 → ∀ k₂ : ℂ,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ'.symm z k₂ = (ζα c * k₂ : ℂ) by
      rintro z rfl k₂; exact hφd k₂) _ (by rw [hlast, mul_zero]) _
  have hsurf : ∀ {q : ℝ × ℝ}, q ∈ HeegaardFloer.strip → f q ∈ ball (0 : Fin d → ℂ) ρ := fun hq =>
    mem_ball_zero_iff.2 (hf.norm_lt hq)
  obtain ⟨hJc, -, -, hhol⟩ := id hu
  have hfW := fun q hq => hξ.eq_inverse hC (q := q) hq
  have hfs := TR.contMDiffOn_stripForm_of_smooth hsm
  have heq : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ f q (1, 0) +
      GLUB.chartA Φ J (q, f q) (fderiv ℝ f q (0, 1)) + GLUB.chartB Φ J (q, f q) = 0 := by
    intro q hq
    have hqs : q ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
    have hU : HeegaardFloer.strip ∈ 𝓝 q :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hev : f =ᶠ[𝓝 q] fun q' => Ψ (q', stripForm u q') :=
      mem_of_superset hU fun q' hq' => (hfW q' hq').2.symm
    rw [hev.fderiv_eq, hev.eq_of_nhds]
    exact GLUB.chart_equation_of_flat_equation hC (hfs.contMDiffAt hU) (hfW q hqs).1
      (GLUB.flat_equation_of_isHolomorphicDisk hJc.1 hhol hq.1)
  have hcoef : ∀ {J₁ J₁'}, CarriesCrossed e W φ Θ J₁ J₁' → ∀ q ∈ HeegaardFloer.strip,
      ∀ v ∈ ball (0 : Fin (d + 1) → ℂ) ρ,
      GLUB.chartA (crossedChart Θ e φ' Φ) J₁' (q, v) = blockMap (lastSplitting d)
          (GLUB.chartA Φ J₁ (q, (lastSplitting d).fst v)) (Gauge.mulI 1) ∧
        GLUB.chartB (crossedChart Θ e φ' Φ) J₁' (q, v) =
          (lastSplitting d).inl (GLUB.chartB Φ J₁ (q, (lastSplitting d).fst v)) +
            (lastSplitting d).inr (diagI crossAngle ((lastSplitting d).snd v)) := by
    rintro J₁ J₁' ⟨K, J₀, hsplit, hKJ, hint⟩ q hq v hv
    have hm := hdom q hq v hv
    exact crossedChart_coefficients he hes hφ' hmaps' hin hΘ hΘ' hC.isOpen_source hC.contMDiffOn
      hflat.disjoint hm hq.1 (hC.isInvertible _ (hC.subset_source ⟨hq, mem_ball_zero_iff.2
        ((norm_fst_lastSplitting_le v).trans_lt (mem_ball_zero_iff.1 hv))⟩)) hsplit
      (hKJ _ hq.1 _ (hsub (φ'.map_target hm.2)) _)
      (fun z hz => hint _ hq.1 z hz)
  have h0ball : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_self hC.radius_pos
  refine hasDiskSign_inl hd hsys hL hL' hJm' hF hF' ho ho' hP hPc hP1 hP0 hθ hθm hθ0 hθ1 hC hC' hf
    hu hξ.2 hw (fun q hq => ?_) heq (fun q hq v hv => (hcoef hcar q hq v hv).1)
    (fun q hq v hv => (hcoef hcar q hq v hv).2) (fun τ hτ q hq => ?_) (fun q hq k l hkl => ?_)
    ?_ ?_ (fun t k z hz => ?_) (fun t k z hz => ?_) (fun s hsI k z hz => ?_)
    (fun s hsI k z hz => ?_) h huO hO' hwO'
  · rw [hpt q, ← hξ.2 q hq]
    simp only [stripForm, diskExtension]
    split_ifs <;> exact hwu _
  · have h1 := (hcoef (hcarP τ hτ) q hq _ (mem_ball_zero_iff.2
      ((norm_inl_lastSplitting _).trans_lt (hf.norm_lt hq)))).1
    rwa [FibreSplitting.fst_inl] at h1
  · have hqs : q ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
    refine (flatDeriv_crossedChart_time he hes hφ' hmaps' hin hΘ hC.isOpen_source hC.contMDiffOn
      (hmem q hqs _ (hsurf hqs)).1 (hlast _) (hlast k)).trans
      ((congrArg (pushDeriv Θ _) (hG _ _ _)).trans ?_)
    rw [hglue q hqs _ (hsurf hqs)]
    simp only [glueChart, tail_rotateFirst, FibreSplitting.fst_inl, rotateFirst_apply_zero, hlast,
      mul_zero, hφ'.symm_zero, FibreSplitting.snd_inl, smul_zero, hkl]
    rfl
  · rw [hx']
    exact hangle _ x.2 hxΘ
  · rw [hy']
    exact hangle _ y.2 hyΘ
  · have hq : ((0 : ℝ), t) ∈ HeegaardFloer.strip := ⟨by simp, mem_univ _⟩
    have hT : Φ ((0, t), f (0, t)) ∈ torus b :=
      (hC.edge_zero t _ (hsurf hq)).2 (hf.edge _ hq (Or.inl rfl))
    rw [hpt, hglue _ hq _ (hsurf hq), hz, hFβ _ hT (hmem _ hq _ (hsurf hq)).2]
    simp [blockMap, hflat.cross, mul_comm (ζα c) Complex.I]
  · have hq : ((1 : ℝ), t) ∈ HeegaardFloer.strip := ⟨by simp, mem_univ _⟩
    have hT : Φ ((1, t), f (1, t)) ∈ torus a :=
      (hC.edge_one t _ (hsurf hq)).2 (hf.edge _ hq (Or.inr rfl))
    rw [hpt, hglue _ hq _ (hsurf hq), hz, hFα _ hT (hmem _ hq _ (hsurf hq)).2]
    simp [blockMap]
  · have hq : ((s, -(R + 1)) : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨hsI, mem_univ _⟩
    have h1 := hglue _ hq 0 h0ball k
    rw [map_zero] at h1
    rw [h1, hC.zero_neg _ (hC.subset_source ⟨hq, h0ball⟩)
      (show -(R + 1) < -R by linarith), hz, hx', hFβ _ x.2.2 hxΘ]
    simp [blockMap, ← smul_I_endRotation_crossAngle, hflat.cross, mul_smul,
      smul_comm (ζα c) Complex.I, -TR.endRotation_apply]
  · have hq : ((s, R + 1) : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨hsI, mem_univ _⟩
    have h1 := hglue _ hq 0 h0ball k
    rw [map_zero] at h1
    rw [h1, hC.zero_pos _ (hC.subset_source ⟨hq, h0ball⟩)
      (show R < R + 1 by linarith), hz, hy', hFβ _ y.2.2 hyΘ]
    simp [blockMap, ← smul_I_endRotation_crossAngle, hflat.cross, mul_smul,
      smul_comm (ζα c) Complex.I, -TR.endRotation_apply]

end FarFloer.Signs

end
