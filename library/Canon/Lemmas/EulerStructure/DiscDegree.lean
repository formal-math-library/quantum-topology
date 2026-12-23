/-
The pole degree of a distinguished field on a meridian disc of the solid torus.
-/
import Canon.Lemmas.EulerStructure.DistinguishedField
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Topology.PoleDegree

/-!
# The degree of the fields of the solid torus on a meridian disc

A field of the solid torus of the standard tube of the great circle is read on the meridian disc
`t = 0` in the coordinates of the tube; its pole degree depends on its homology class alone.
Passing to the opposite changes the degree `n` to `-1 - n` and the twist along the core run
backwards changes it to `n - 1`.  So a distinguished field has the degree `-1`.

## Main results

* `Knot.SphereTube.hasPoleDegree_of_isDistinguishedField`: the degree of a distinguished field.
* `Knot.SphereTube.not_isDistinguishedField_torusField`: a field along the core is not
  distinguished.
-/

open scoped Manifold ContDiff
open Set Metric PoleDegree ComplexConjugate

noncomputable section

namespace Knot.SphereTube

open Manifold3.IsChargeStructure Manifold3.UnknotCharge

/-- The point of the meridian disc with the disc coordinate `ζ`. -/
def meridianPoint (ζ : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := tube 0 0 (0, ζ)

/-- The coordinates in the tube of a vector of `ℝ⁴` tangent at a point of the meridian disc. -/
def discCoord (ζ : ℂ) (V : EuclideanSpace ℝ (Fin 4)) : ℝ × ℂ :=
  (rho (0, ζ) * V 1,
    (rho (0, ζ) : ℂ) * ((V 2 : ℂ) + (V 3 : ℂ) * Complex.I - (V 0 : ℂ) * ζ))

/-- A field of the sphere on the meridian disc, in the coordinates of the tube. -/
def discField (u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x) (ζ : ℂ) :
    ℝ × ℂ :=
  discCoord ζ (mvfderiv (𝓡 3)
    (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
    (meridianPoint ζ)
    (u (meridianPoint ζ)))

/-- The disc field of the image of a vector of the tube is that vector. -/
theorem discField_eq {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    {ζ : ℂ} {v : ℝ × ℂ}
    (h : u (meridianPoint ζ) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (0, ζ) v) :
    discField u ζ = v := by
  unfold discField
  rw [h]
  change discCoord ζ (mvfderiv (𝓡 3)
    (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
    (tubeMap 0 (0, ζ)) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap 0) (0, ζ) v)) = v
  rw [mvfderiv_coe_mfderiv_tubeMap]
  obtain ⟨a, δ⟩ := v
  have hd : fderiv ℝ (tubeFun 0) (0, ζ) (a, δ) =
      a • fderiv ℝ (tubeFun 0) (0, ζ) (1, 0) + fderiv ℝ (tubeFun 0) (0, ζ) (0, δ) := by
    rw [← map_smul, ← map_add]
    congr 1
    simp
  obtain ⟨g0, g1, g2, g3⟩ := fderiv_tubeFun_circle 0 (0, ζ)
  obtain ⟨c, d0, d1, d2, d3⟩ := fderiv_tubeFun_disc 0 (0, ζ) δ
  have htw : ∀ w : ℂ, twist 0 (0, w) = w := fun w => by simp [twist]
  have hρ := (rho_pos (0, ζ)).ne'
  simp only [htw, Int.cast_zero, neg_zero, zero_mul, mul_zero, Real.cos_zero, Real.sin_zero,
    mul_one] at g0 g1 g2 g3 d0 d1 d2 d3
  unfold discCoord
  rw [hd]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g0, g1, g2, g3, d0, d1, d2, d3]
  refine Prod.ext ?_ ?_
  · field_simp
    ring
  · apply Complex.ext <;> simp <;> field_simp

/-- Every vector at a point of the meridian disc is the image of a vector of the tube. -/
theorem exists_discField_eq
    (u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x) (ζ : ℂ) :
    u (meridianPoint ζ) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (0, ζ) (discField u ζ) := by
  obtain ⟨v, hv⟩ := ((tube 0).mfderiv_self_bijective 0 ((0 : ℝ), ζ)).2 (u (meridianPoint ζ))
  have h : u (meridianPoint ζ) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (0, ζ) v := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hv.symm
  rw [discField_eq h]
  exact h

/-- The disc field at a point of the collar of the image of a vector of the chart. -/
theorem discField_collar {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    {ζ : ℂ} {p w : ℝ × ℝ × ℝ}
    (hp : Tube.polarMap 1 (-1 / 2) p = (0, ζ))
    (h : u (innerCollar (tube 0) 0 p) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (innerCollar (tube 0) 0) p w) :
    discField u ζ = fderiv ℝ (Tube.polarMap 1 (-1 / 2)) p w := by
  have key : ∀ (q : ℝ × ℂ) (v : ℝ × ℂ), q = (0, ζ) →
      u (tube 0 0 q) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) q v →
      discField u ζ = v := by
    rintro q v rfl h
    exact discField_eq h
  have e : innerCollar (tube 0) 0 = fun q => tube 0 0 (Tube.polarMap 1 (-1 / 2) q) :=
    collar_eq_polar (tube 0) 0 (-1)
  rw [e] at h
  exact key _ _ hp (h.trans (Tube.mfderiv_comp_polarMap _ _ _ _ p w))

/-- The meridian disc lies in the solid torus. -/
theorem meridianPoint_mem {ζ : ℂ} (h : ζ ∈ closedBall (0 : ℂ) 1) :
    meridianPoint ζ ∈ solidTorus (tube 0) 0 :=
  ⟨(0, ζ), ⟨mem_univ _, h⟩, rfl⟩

/-- The disc field of a family of fields is continuous in the parameter and the point. -/
theorem continuousOn_discField {X : Type*} [TopologicalSpace X] {K : Set X}
    {F : X → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x} {γ : X → ℂ}
    (hγ : ContinuousOn γ K)
    (hF : ContinuousOn (fun a => (⟨meridianPoint (γ a), F a (meridianPoint (γ a))⟩ :
      TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) K) :
    ContinuousOn (fun a => discField (F a) (γ a)) K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hT : Continuous (tangentMap (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))) :=
    ContMDiff.continuous_tangentMap (n := ∞) contMDiff_coe_sphere (by simp)
  have hg : Continuous fun q : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) q.proj
          q.2 :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).continuous).comp hT
  have hV := hg.comp_continuousOn hF
  have hρ : Continuous fun ζ : ℂ => rho (0, ζ) := by
    unfold rho
    fun_prop
  have hρ' := Complex.continuous_ofReal.comp_continuousOn (hρ.comp_continuousOn hγ)
  have hj : ∀ j : Fin 4, ContinuousOn (fun a => mvfderiv (𝓡 3)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (meridianPoint (γ a))
        (F a (meridianPoint (γ a))) j) K := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hV
  have hj' : ∀ j : Fin 4, ContinuousOn (fun a => ((mvfderiv (𝓡 3)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (meridianPoint (γ a))
        (F a (meridianPoint (γ a))) j : ℝ) : ℂ)) K := fun j =>
    Complex.continuous_ofReal.comp_continuousOn (hj j)
  unfold discField discCoord
  exact ((hρ.comp_continuousOn hγ).mul (hj 1)).prodMk
    (hρ'.mul (((hj' 2).add ((hj' 3).mul continuousOn_const)).sub ((hj' 0).mul hγ)))

variable {u v : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}

/-- The disc field of a relative field of the solid torus: continuous, without zeros, pointing
outwards on the boundary. -/
theorem discField_spec (h : IsRelativeOn {innerCollar (tube 0) 0} (solidTorus (tube 0) 0) u) :
    ContinuousOn (discField u) (closedBall 0 1) ∧
      (∀ ζ ∈ closedBall (0 : ℂ) 1, discField u ζ ≠ 0) ∧
      ∀ θ, 0 < ((discField u (rim θ)).2 * conj (rim θ)).re := by
  refine ⟨continuousOn_discField continuousOn_id (h.1.comp ?_ fun ζ hζ => meridianPoint_mem hζ),
    fun ζ hζ h0 => h.2.1 _ (meridianPoint_mem hζ) ?_, fun θ => ?_⟩
  · exact ((tube 0).contMDiff 0).continuous.comp_continuousOn
      (continuousOn_const.prodMk continuousOn_id)
  · rw [exists_discField_eq u ζ, h0]
    exact map_zero _
  · have hp : innerCollar (tube 0) 0 (0, θ, 0) = meridianPoint (rim θ) := by
      simp [innerCollar, collar, meridianPoint, rim]
    obtain ⟨w, hw, hneg⟩ := h.2.2 _ (mem_singleton _) (0, θ, 0) rfl
      (hp ▸ meridianPoint_mem (rim_mem θ))
    have hd := discField_collar (u := u) (ζ := rim θ) (by simp [Tube.polarMap, rim]) hw
    rw [hd, Tube.fderiv_polarMap]
    have hn : Complex.exp (θ * Complex.I) * conj (Complex.exp (θ * Complex.I)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [rim]
    dsimp only
    rw [add_mul, mul_assoc, mul_assoc, mul_assoc, mul_comm ((w.2.1 : ℂ) * Complex.I),
      ← mul_assoc (Complex.exp _), hn]
    simp
    linarith

/-- A relative field has a degree. -/
theorem exists_degree (h : IsRelativeOn {innerCollar (tube 0) 0} (solidTorus (tube 0) 0) u) :
    ∃ n, HasPoleDegree (discField u) n := by
  obtain ⟨hc, h0, hb⟩ := discField_spec h
  refine exists_hasPoleDegree hc h0 fun θ e => ?_
  have := hb θ
  rw [e, zero_mul] at this
  simp at this

/-- Homologous fields have the same degree. -/
theorem degree_congr {n : ℤ}
    (h : HomologousOn {innerCollar (tube 0) 0} (solidTorus (tube 0) 0) u v)
    (hu : HasPoleDegree (discField u) n) : HasPoleDegree (discField v) n := by
  set x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := tube 0 0 (Real.pi, 0) with hx
  have hxR : x ∈ solidTorus (tube 0) 0 := ⟨_, ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, rfl⟩
  obtain ⟨F, hF, hout, h01⟩ := h.2.2 x hxR
  have hconn : IsPreconnected (solidTorus (tube 0) 0) :=
    (isPreconnected_univ.prod (convex_closedBall (0 : ℂ) 1).isPreconnected).image _
      ((tube 0).contMDiff 0).continuous.continuousOn
  have hA : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      meridianPoint ζ ∈ connectedComponentIn (solidTorus (tube 0) 0) x \ {x} := by
    refine fun ζ hζ => ⟨hconn.subset_connectedComponentIn hxR subset_rfl (meridianPoint_mem hζ),
      fun e => ?_⟩
    obtain ⟨-, -, k, hk⟩ := (tube 0).injective (mem_singleton_iff.1 e)
    have h2 : ((2 * k + 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h3
      omega
    · exact Real.pi_ne_zero h3
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ closedBall (0 : ℂ) 1, discField (F t) ζ ≠ 0 :=
    fun t ht ζ hζ h0 => (hout t ht).1 _ (hA ζ hζ) (by
      rw [exists_discField_eq (F t) ζ, h0]
      exact map_zero _)
  refine hasPoleDegree_homotopy (F := fun p : ℝ × ℂ => discField (F p.1) p.2) ?_
    (fun p hp => hne p.1 hp.1 p.2 hp.2) (fun t ht θ => ?_) (fun ζ hζ => ?_) (fun ζ hζ => ?_) hu
  · exact continuousOn_discField continuousOn_snd
      (hF.comp (continuousOn_fst.prodMk (((tube 0).contMDiff 0).continuous.comp_continuousOn
        (continuousOn_const.prodMk continuousOn_snd))) fun p hp => ⟨hp.1, hA _ hp.2⟩)
  · intro e
    have hp : innerCollar (tube 0) 0 (0, θ, 0) = meridianPoint (rim θ) := by
      simp [innerCollar, collar, meridianPoint, rim]
    obtain ⟨w, hw, hneg⟩ := (hout t ht).2 _ (mem_singleton _) (0, θ, 0) rfl
      (hp ▸ hA _ (rim_mem θ))
    have hd := discField_collar (u := F t) (ζ := rim θ) (by simp [Tube.polarMap, rim]) hw
    dsimp only at e
    rw [hd, Tube.fderiv_polarMap] at e
    dsimp only at e
    have e' : ((-1 / 2 * w.2.2 : ℝ) : ℂ) + (w.2.1 : ℂ) * Complex.I = 0 := by
      refine (mul_eq_zero.1 (?_ : (((-1 / 2 * w.2.2 : ℝ) : ℂ) + (w.2.1 : ℂ) * Complex.I) *
        Complex.exp (θ * Complex.I) = 0)).resolve_right (Complex.exp_ne_zero _)
      push_cast at e ⊢
      linear_combination e
    have := congrArg Complex.re e'
    simp at this
    linarith
  · dsimp only [discField]
    rw [(h01 _ (hA ζ hζ)).1]
  · dsimp only [discField]
    rw [(h01 _ (hA ζ hζ)).2]

/-- Passing to the opposite of a field in normal form on the collar changes the degree `n` to
`-1 - n`. -/
theorem degree_opposite {ū : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    {n : ℤ}
    (h : IsOppositeOn {innerCollar (tube 0) 0} (solidTorus (tube 0) 0) u ū)
    (hu : HasPoleDegree (discField u) n) : HasPoleDegree (discField ū) (-1 - n) := by
  obtain ⟨s, hs, hsx, hw⟩ := hu
  set e : ℂ → ℂ := fun ζ => ζ / (‖ζ‖ : ℂ) with he
  set φ : ℂ → ℝ := fun ζ => Real.pi * (2 - 2 * ‖ζ‖) with hφ
  set fc : ℂ → ℝ × ℂ := fun ζ => (Real.sin (φ ζ), ((Real.cos (φ ζ) / 2 : ℝ) : ℂ) * e ζ) with hfc
  have hee : ∀ ζ : ℂ, ζ ≠ 0 → conj (e ζ) * e ζ = 1 := fun ζ hζ => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he, norm_div, Complex.norm_real,
      norm_norm, div_self (norm_ne_zero_iff.2 hζ)]
    norm_num
  have hcol : ∀ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 →
      discField u ζ = (0, e ζ / 2) ∧ discField ū ζ = fc ζ := by
    intro ζ h2 h1
    set p : ℝ × ℝ × ℝ := (0, Complex.arg ζ, 2 - 2 * ‖ζ‖) with hpdef
    have hr : (1 : ℝ) + -1 / 2 * p.2.2 = ‖ζ‖ := by simp [hpdef]; ring
    have hexp : Complex.exp (Complex.arg ζ * Complex.I) = e ζ := by
      rw [he]
      dsimp only
      rw [eq_div_iff (Complex.ofReal_ne_zero.2 (by linarith : ‖ζ‖ ≠ 0)), mul_comm,
        Complex.norm_mul_exp_arg_mul_I]
    have hp : innerCollar (tube 0) 0 p = meridianPoint ζ := by
      rw [innerCollar, collar_eq_polar]
      dsimp only [Tube.polarMap]
      rw [hr, Complex.norm_mul_exp_arg_mul_I]
      rfl
    have hpol : Tube.polarMap 1 (-1 / 2) p = (0, ζ) := by
      dsimp only [Tube.polarMap]
      rw [hr, Complex.norm_mul_exp_arg_mul_I]
    obtain ⟨hu', hū'⟩ := h.1 _ (mem_singleton _) p ⟨by simp [hpdef]; linarith,
      by simp [hpdef]; linarith⟩
    rw [hu'] at hū'
    set d := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (innerCollar (tube 0) 0) p
    refine ⟨(discField_collar hpol hu').trans ?_,
      (discField_collar hpol (hū'.trans ((congrArg₂ (· + ·) (d.map_smul _ _)
        (d.map_smul _ _)).symm.trans (d.map_add _ _).symm))).trans ?_⟩
    · rw [Tube.fderiv_polarMap, hexp]
      refine Prod.ext rfl ?_
      push_cast
      ring
    · refine (Tube.fderiv_polarMap _ _ p (Real.cos (Real.pi * p.2.2) • ((0, 0, -1) : ℝ × ℝ × ℝ) +
        Real.sin (Real.pi * p.2.2) • ((1, 0, 0) : ℝ × ℝ × ℝ))).trans ?_
      rw [hexp, hfc, hφ]
      simp [hpdef]
      ring_nf
  have hinner : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 2 → discField ū ζ = -discField u ζ := by
    intro ζ h2
    have hneg : ū (meridianPoint ζ) = -u (meridianPoint ζ) := by
      by_cases hc : ∀ c ∈ ({innerCollar (tube 0) 0} :
          Set (ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), ∀ p : ℝ × ℝ × ℝ,
          p.2.2 ∈ Icc (0 : ℝ) 1 → meridianPoint ζ ≠ c p
      · exact h.2 _ (meridianPoint_mem (mem_closedBall_zero_iff.2 (h2.trans (by norm_num)))) hc
      · push Not at hc
        obtain ⟨c, hc', p, hp, hpe⟩ := hc
        rw [mem_singleton_iff] at hc'
        subst hc'
        obtain ⟨-, hζ, -⟩ := (tube 0).injective hpe
        have hn := congrArg norm hζ
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by linarith [hp.2])] at hn
        have h1 : p.2.2 = 1 := le_antisymm hp.2 (by linarith)
        obtain ⟨-, hū'⟩ := h.1 _ (mem_singleton _) p hp
        rw [hpe, hū', h1, mul_one, Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul, add_zero]
    have := exists_discField_eq u ζ
    refine discField_eq (hneg.trans ?_)
    rw [this]
    exact (map_neg _ _).symm
  set inner : ℂ → ℂ × ℂ := fun ζ => (-conj (s ζ).2, conj (s ζ).1) with hin
  set μ : ℂ → ℂ := fun ζ => -2 * (conj (e ζ) * conj (s ζ).1) with hμ
  set outer : ℂ → ℂ × ℂ := fun ζ =>
    (μ ζ * ((len (fc ζ) + (fc ζ).1 : ℝ) : ℂ), μ ζ * (fc ζ).2) with hout
  have hlenfc : ∀ ζ : ℂ, ζ ≠ 0 →
      len (fc ζ) = Real.sqrt (Real.sin (φ ζ) ^ 2 + (Real.cos (φ ζ) / 2) ^ 2) := fun ζ hζ => by
    unfold len
    rw [hfc]
    dsimp only
    have he1 : ‖e ζ‖ = 1 := by simp [he, hζ]
    rw [norm_mul, Complex.norm_real, he1, mul_one, Real.norm_eq_abs, sq_abs]
  have hs12 : ∀ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → (s ζ).2 = e ζ * (s ζ).1 ∧ (s ζ).1 ≠ 0 := by
    intro ζ h2 h1
    obtain ⟨hS, hS0⟩ := hsx ζ (mem_closedBall_zero_iff.2 h1)
    have hz : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hl : len (discField u ζ) = 1 / 2 := by
      rw [(hcol ζ h2 h1).1, len, he]
      simp [norm_ne_zero_iff.2 hz]
    have h3 := hS.2
    rw [hl, (hcol ζ h2 h1).1] at h3
    push_cast at h3
    have hne : (discField u ζ).2 ≠ 0 := by
      rw [(hcol ζ h2 h1).1]
      refine div_ne_zero ?_ two_ne_zero
      intro e0
      simpa [e0] using hee ζ hz
    exact ⟨by linear_combination (-2 : ℂ) * h3, hS.fst_ne_zero hS0 hne⟩
  have hjoin : ∀ ζ : ℂ, ‖ζ‖ = 1 / 2 → inner ζ = outer ζ := by
    intro ζ hr
    have hz : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨hs2, -⟩ := hs12 ζ hr.ge (hr.trans_le (by norm_num))
    have hφ1 : φ ζ = Real.pi := by rw [hφ]; dsimp only; rw [hr]; ring
    have hl : len (fc ζ) = 1 / 2 := by
      rw [hlenfc ζ hz, hφ1, Real.sin_pi, Real.cos_pi]
      rw [show (0 : ℝ) ^ 2 + (-1 / 2) ^ 2 = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    simp only [hin, hout, hl, hμ]
    simp only [hfc, hφ1, Real.sin_pi, Real.cos_pi, hs2, map_mul]
    push_cast
    refine Prod.ext (by ring) ?_
    dsimp only
    linear_combination -conj (s ζ).1 * hee ζ hz
  classical
  set S : ℂ → ℂ × ℂ := fun ζ => if ‖ζ‖ ≤ 1 / 2 then inner ζ else outer ζ with hS
  have hec : ContinuousOn e {ζ : ℂ | ζ ≠ 0} :=
    continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun ζ hζ => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hζ)
  have hScont : ContinuousOn S (closedBall 0 1) := by
    have hA : IsClosed {ζ : ℂ | ‖ζ‖ ≤ 1 / 2} := isClosed_le continuous_norm continuous_const
    have hB : IsClosed {ζ : ℂ | 1 / 2 ≤ ‖ζ‖} := isClosed_le continuous_const continuous_norm
    have h1 : ContinuousOn S (closedBall 0 1 ∩ {ζ : ℂ | ‖ζ‖ ≤ 1 / 2}) := by
      refine ContinuousOn.congr ?_ fun ζ hζ => if_pos hζ.2
      have hs' := hs.mono (inter_subset_left (t := {ζ : ℂ | ‖ζ‖ ≤ 1 / 2}))
      exact ((Complex.continuous_conj.comp_continuousOn hs'.snd).neg).prodMk
        (Complex.continuous_conj.comp_continuousOn hs'.fst)
    have h2 : ContinuousOn S (closedBall 0 1 ∩ {ζ : ℂ | 1 / 2 ≤ ‖ζ‖}) := by
      refine ContinuousOn.congr ?_ (fun ζ hζ => ?_ : ∀ ζ ∈ _, S ζ = outer ζ)
      · have hs' := hs.mono (inter_subset_left (t := {ζ : ℂ | 1 / 2 ≤ ‖ζ‖}))
        have he' : ContinuousOn e (closedBall 0 1 ∩ {ζ : ℂ | 1 / 2 ≤ ‖ζ‖}) :=
          hec.mono fun ζ hζ => norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hζ.2)
        have hφc : Continuous φ := by rw [hφ]; fun_prop
        have hfcc : ContinuousOn fc (closedBall 0 1 ∩ {ζ : ℂ | 1 / 2 ≤ ‖ζ‖}) :=
          (Real.continuous_sin.comp hφc).continuousOn.prodMk
            ((Complex.continuous_ofReal.comp
              ((Real.continuous_cos.comp hφc).div_const 2)).continuousOn.mul he')
        have hμc : ContinuousOn μ (closedBall 0 1 ∩ {ζ : ℂ | 1 / 2 ≤ ‖ζ‖}) :=
          continuousOn_const.mul ((Complex.continuous_conj.comp_continuousOn he').mul
            (Complex.continuous_conj.comp_continuousOn hs'.fst))
        exact (hμc.mul (Complex.continuous_ofReal.comp_continuousOn
          ((continuous_len.comp_continuousOn hfcc).add hfcc.fst))).prodMk (hμc.mul hfcc.snd)
      · rw [hS]
        dsimp only
        split_ifs with h
        · exact hjoin ζ (le_antisymm h hζ.2)
        · rfl
    refine (h1.union_of_isClosed h2 (isClosed_closedBall.inter hA)
      (isClosed_closedBall.inter hB)).mono fun ζ hζ => ?_
    rcases le_total ‖ζ‖ (1 / 2) with h | h
    · exact Or.inl ⟨hζ, h⟩
    · exact Or.inr ⟨hζ, h⟩
  refine ⟨S, hScont, fun ζ hζ => ?_, ?_⟩
  · have hζ1 := mem_closedBall_zero_iff.1 hζ
    obtain ⟨hsp, hs0⟩ := hsx ζ hζ
    by_cases h2 : ‖ζ‖ ≤ 1 / 2
    · rw [hS]
      dsimp only
      rw [if_pos h2, hinner ζ h2]
      refine ⟨?_, ?_⟩
      · have hl : len (-discField u ζ) = len (discField u ζ) := by simp [len]
        have h1 := congrArg conj hsp.1
        have h2 := congrArg conj hsp.2
        simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at h1 h2
        unfold IsSpinor
        rw [hl]
        simp only [hin, Prod.fst_neg, Prod.snd_neg, map_neg]
        push_cast at h1 h2 ⊢
        exact ⟨by linear_combination -h2, by linear_combination h1⟩
      · intro e0
        have e1 := congrArg Prod.fst e0
        have e2 := congrArg Prod.snd e0
        simp only [hin, Prod.fst_zero, Prod.snd_zero, neg_eq_zero,
          map_eq_zero] at e1 e2
        exact hs0 (Prod.ext e2 e1)
    · rw [not_le] at h2
      have hz : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
      rw [hS]
      dsimp only
      rw [if_neg (not_le.2 h2), (hcol ζ h2.le hζ1).2]
      have hsin : 0 ≤ Real.sin (φ ζ) := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;>
          simp only [hφ] <;> nlinarith [Real.pi_pos]
      have hpos : 0 < len (fc ζ) + (fc ζ).1 := by
        refine add_pos_of_pos_of_nonneg ?_ hsin
        rw [hlenfc ζ hz]
        refine Real.sqrt_pos.2 ?_
        nlinarith [Real.sin_sq_add_cos_sq (φ ζ), sq_nonneg (Real.sin (φ ζ)),
          sq_nonneg (Real.cos (φ ζ))]
      refine ⟨?_, ?_⟩
      · exact IsSpinor.mul (s := (((len (fc ζ) + (fc ζ).1 : ℝ) : ℂ), (fc ζ).2))
          ⟨by linear_combination mul_conj_snd (fc ζ), by ring⟩ (μ ζ)
      · intro e0
        have e1 := congrArg Prod.fst e0
        simp only [hout, Prod.fst_zero, mul_eq_zero, Complex.ofReal_eq_zero, hpos.ne',
          or_false, hμ, map_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, false_or] at e1
        rcases e1 with e1 | e1
        · simpa [e1] using hee ζ hz
        · exact (hs12 ζ h2.le hζ1).2 e1
  · have h1 := winds_rim.conj.mul hw.conj
    have h2 : Winds (fun _ => (-1 : ℂ)) 0 :=
      winds_of_ne_zero (g := fun _ => (-1 : ℂ)) continuousOn_const fun _ _ => by norm_num
    obtain ⟨ℓ, hℓ, hexp, hn⟩ := h2.mul h1
    refine ⟨ℓ, hℓ, fun θ => ?_, by rw [hn]; push_cast; ring⟩
    rw [hexp]
    have hn1 := norm_rim θ
    have hr : ¬ ‖rim θ‖ ≤ 1 / 2 := by rw [hn1]; norm_num
    have hl : len (fc (rim θ)) = 1 / 2 := by
      rw [hlenfc _ (norm_pos_iff.1 (by rw [hn1]; norm_num))]
      simp [hφ, hn1]
    simp only [hS, if_neg hr, hout, hμ, hl]
    simp [hfc, hφ, he, hn1]
    ring

/-- The differential of a scaled tube run backwards. -/
theorem mfderiv_rev_scale {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {m : ℕ} {L : Link (𝓡 3) M m} (T : Tube L) {c : ℝ} (hc : c ≠ 0) (i : Fin m) (p w : ℝ × ℂ) :
    @Eq (EuclideanSpace ℝ (Fin 3))
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ((T.scale c hc).rev i) p w)
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (-p.1, (c : ℂ) * conj p.2)
        (-w.1, (c : ℂ) * conj w.2)) :=
  (mfderiv_rev _ i _ w).trans (Tube.mfderiv_scale _ _ _ i _ _)

/-- The twist along the core run backwards changes the degree `n` to `n - 1`. -/
theorem degree_twist {l : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {V : Tube l}
    {n : ℤ} {c : ℝ} (hV : ∀ (t : ℝ) (w : ℂ), V 0 (t, w) = tube 0 0 (-t, (c : ℂ) * conj w))
    (h : IsTwistOn (solidTorus (tube 0) 0) V u v)
    (hu : HasPoleDegree (discField u) n) : HasPoleDegree (discField v) (n - 1) := by
  obtain ⟨s, hs, hsx, hw⟩ := hu
  have hc0 : c ≠ 0 := fun e => by
    have := (V.injective (i := 0) (j := 0) (s := 0) (t := 0) (w := 0) (w' := 1)
      (by rw [hV, hV, e]; simp)).2.1
    simp at this
  have hfun : V 0 = ((tube 0).scale c hc0).rev 0 := funext fun p => by
    rw [← Prod.mk.eta (p := p), hV]
    rfl
  set ρ : ℝ := |c| with hρdef
  have hρ : 0 < ρ := abs_pos.2 hc0
  have hρ1 : ρ ≤ 1 := by
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, he⟩ := interior_subset (h.1 (show V 0 (0, 1) ∈ V.closedTube from
      mem_iUnion.2 ⟨0, (0, 1), ⟨mem_univ _, by simp⟩, rfl⟩))
    rw [hV] at he
    obtain ⟨-, hw', -⟩ := (tube 0).injective he
    rw [mem_closedBall_zero_iff, hw'] at hw
    simpa using hw
  have hin : ∀ ζ : ℂ, ‖ζ‖ ≤ ρ → discField u ζ = (1, 0) ∧
      discField v ζ = (-Real.cos (Real.pi * (‖ζ‖ / ρ)),
        ((Real.sin (Real.pi * (‖ζ‖ / ρ)) / (‖ζ‖ / ρ) : ℝ) : ℂ) * ζ) := by
    intro ζ hζ
    set ω' : ℂ := ((c⁻¹ : ℝ) : ℂ) * conj ζ with hω
    have hn : ‖ω'‖ = ‖ζ‖ / ρ := by
      rw [hω, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs, abs_inv,
        div_eq_inv_mul]
    obtain ⟨hu', hv'⟩ := h.2.1 0 ω' (by rwa [hn, div_le_one hρ])
    have hc : (c : ℂ) * conj ω' = ζ := by
      rw [hω, map_mul, Complex.conj_conj, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hc0, Complex.ofReal_one, one_mul]
    have hp : V 0 (0, ω') = meridianPoint ζ := by
      rw [hV, neg_zero, hc]
      rfl
    have hd (w) : @Eq (EuclideanSpace ℝ (Fin 3))
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (0, ω') w)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (0, ζ) (-w.1, (c : ℂ) * conj w.2)) := by
      rw [hfun]
      refine (mfderiv_rev_scale (tube 0) hc0 0 (0, ω') w).trans ?_
      rw [neg_zero, hc]
    rw [hp] at hu' hv'
    refine ⟨(discField_eq (hu'.trans (hd _))).trans ?_,
      (discField_eq (hv'.trans (hd _))).trans ?_⟩
    · refine Prod.ext ?_ ?_
      · exact neg_neg 1
      · change (c : ℂ) * conj (0 : ℂ) = 0
        simp
    · refine Prod.ext (by rw [hn]) ?_
      dsimp only
      rw [map_mul, Complex.conj_ofReal, hn, mul_left_comm, hc]
  have hout : ∀ ζ : ℂ, ρ < ‖ζ‖ → ‖ζ‖ ≤ 1 → discField v ζ = discField u ζ := by
    intro ζ h2 h1
    have hnot : meridianPoint ζ ∉ V.closedTube := by
      intro hm
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hm
      obtain rfl := Subsingleton.elim i 0
      rw [hV] at he
      obtain ⟨-, hζ, -⟩ := (tube 0).injective he
      rw [mem_closedBall_zero_iff] at hw
      have := congrArg norm hζ
      rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, ← hρdef] at this
      nlinarith [norm_nonneg w]
    unfold discField
    rw [h.2.2 _ (meridianPoint_mem (mem_closedBall_zero_iff.2 h1)) hnot]
  set e : ℂ → ℂ := fun ζ => ζ / (‖ζ‖ : ℂ) with he
  set cs : ℂ → ℝ := fun ζ => Real.cos (Real.pi * (‖ζ‖ / ρ)) with hcs
  set ks : ℂ → ℝ := fun ζ => ρ * Real.sin (Real.pi * (‖ζ‖ / ρ)) with hks
  set L : ℂ → ℝ := fun ζ => Real.sqrt (cs ζ ^ 2 + ks ζ ^ 2) with hL
  set inner : ℂ → ℂ × ℂ := fun ζ =>
    ((s ζ).1 / 2 * (conj (e ζ) * ((ks ζ + L ζ - cs ζ : ℝ) : ℂ)),
      (s ζ).1 / 2 * ((ks ζ + L ζ + cs ζ : ℝ) : ℂ)) with hinn
  set outer : ℂ → ℂ × ℂ := fun ζ => (conj (e ζ) * (s ζ).1, conj (e ζ) * (s ζ).2) with hou
  have hee : ∀ ζ : ℂ, ζ ≠ 0 → e ζ * conj (e ζ) = 1 := fun ζ hζ => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he, norm_div, Complex.norm_real,
      norm_norm, div_self (norm_ne_zero_iff.2 hζ)]
    norm_num
  have hs1 : ∀ ζ : ℂ, ‖ζ‖ ≤ ρ → (s ζ).2 = 0 ∧ (s ζ).1 ≠ 0 := by
    intro ζ hζ
    obtain ⟨hS, hS0⟩ := hsx ζ (mem_closedBall_zero_iff.2 (hζ.trans hρ1))
    have h3 := hS.2
    rw [(hin ζ hζ).1] at h3
    simp [len] at h3
    exact ⟨h3, fun h4 => hS0 (Prod.ext h4 h3)⟩
  have hjoin : ∀ ζ : ℂ, ‖ζ‖ = ρ → inner ζ = outer ζ := by
    intro ζ hr
    have hc1 : cs ζ = -1 := by rw [hcs]; dsimp only; rw [hr, div_self hρ.ne']; norm_num
    have hk0 : ks ζ = 0 := by rw [hks]; dsimp only; rw [hr, div_self hρ.ne']; norm_num
    have hl1 : L ζ = 1 := by rw [hL]; dsimp only; rw [hc1, hk0]; norm_num
    simp only [hinn, hou, hc1, hk0, hl1, (hs1 ζ hr.le).1]
    push_cast
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  classical
  set S : ℂ → ℂ × ℂ := fun ζ => if ‖ζ‖ ≤ ρ then inner ζ else outer ζ with hS
  have hec : ContinuousOn e {ζ : ℂ | ζ ≠ 0} :=
    continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun ζ hζ => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hζ)
  have hcsc : Continuous cs := by rw [hcs]; fun_prop
  have hksc : Continuous ks := by rw [hks]; fun_prop
  have hLc : Continuous L := by rw [hL]; fun_prop
  have hprod : Continuous fun ζ : ℂ => conj (e ζ) * ((ks ζ + L ζ - cs ζ : ℝ) : ℂ) := by
    rw [continuous_iff_continuousAt]
    intro ζ
    have hH : Continuous fun ζ : ℂ => ks ζ + L ζ - cs ζ := (hksc.add hLc).sub hcsc
    rcases eq_or_ne ζ 0 with rfl | hζ
    · have h0 : ks 0 + L 0 - cs 0 = 0 := by simp [hks, hL, hcs]
      rw [ContinuousAt, h0, Complex.ofReal_zero, mul_zero]
      refine squeeze_zero_norm (a := fun ζ : ℂ => |ks ζ + L ζ - cs ζ|) (fun ζ => ?_) ?_
      · rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        rw [he, norm_div, Complex.norm_real, norm_norm]
        exact div_self_le_one _
      · have := (continuous_abs.comp hH).tendsto 0
        simpa [Function.comp_def, h0] using this
    · exact (Complex.continuous_conj.continuousAt.comp
        (hec.continuousAt (isOpen_ne.mem_nhds hζ))).mul
        (Complex.continuous_ofReal.comp hH).continuousAt
  have hScont : ContinuousOn S (closedBall 0 1) := by
    have hA : IsClosed {ζ : ℂ | ‖ζ‖ ≤ ρ} := isClosed_le continuous_norm continuous_const
    have hB : IsClosed {ζ : ℂ | ρ ≤ ‖ζ‖} := isClosed_le continuous_const continuous_norm
    have h1 : ContinuousOn S (closedBall 0 1 ∩ {ζ : ℂ | ‖ζ‖ ≤ ρ}) := by
      refine ContinuousOn.congr ?_ fun ζ hζ => if_pos hζ.2
      have hs' := (hs.mono (inter_subset_left (t := {ζ : ℂ | ‖ζ‖ ≤ ρ}))).fst.div_const 2
      exact (hs'.mul hprod.continuousOn).prodMk
        (hs'.mul (Complex.continuous_ofReal.comp ((hksc.add hLc).add hcsc)).continuousOn)
    have h2 : ContinuousOn S (closedBall 0 1 ∩ {ζ : ℂ | ρ ≤ ‖ζ‖}) := by
      refine ContinuousOn.congr ?_ (fun ζ hζ => ?_ : ∀ ζ ∈ _, S ζ = outer ζ)
      · have hs' := hs.mono (inter_subset_left (t := {ζ : ℂ | ρ ≤ ‖ζ‖}))
        have he' : ContinuousOn (fun ζ => conj (e ζ)) (closedBall 0 1 ∩ {ζ : ℂ | ρ ≤ ‖ζ‖}) :=
          Complex.continuous_conj.comp_continuousOn
            (hec.mono fun ζ hζ => norm_pos_iff.1 (lt_of_lt_of_le hρ hζ.2))
        exact (he'.mul hs'.fst).prodMk (he'.mul hs'.snd)
      · rw [hS]
        dsimp only
        split_ifs with h
        · exact hjoin ζ (le_antisymm h hζ.2)
        · rfl
    refine (h1.union_of_isClosed h2 (isClosed_closedBall.inter hA)
      (isClosed_closedBall.inter hB)).mono fun ζ hζ => ?_
    rcases le_total ‖ζ‖ ρ with h | h
    · exact Or.inl ⟨hζ, h⟩
    · exact Or.inr ⟨hζ, h⟩
  refine ⟨S, hScont, fun ζ hζ => ?_, ?_⟩
  · have hζ1 := mem_closedBall_zero_iff.1 hζ
    obtain ⟨hsp, hs0⟩ := hsx ζ hζ
    by_cases h2 : ‖ζ‖ ≤ ρ
    · rw [hS]
      dsimp only
      rw [if_pos h2, (hin ζ h2).2]
      have hk : 0 ≤ ks ζ := mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hρ).2 h2)))
      set c : ℂ := ((Real.sin (Real.pi * (‖ζ‖ / ρ)) / (‖ζ‖ / ρ) : ℝ) : ℂ) * ζ with hc
      have hcv : c = (ks ζ : ℂ) * e ζ := by
        rw [hc, hks, he, div_div_eq_mul_div]
        push_cast
        ring
      have hl : len (-cs ζ, c) = L ζ := by
        unfold len
        rw [hL]
        dsimp only
        rw [neg_sq, hcv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
        rcases eq_or_ne ζ 0 with rfl | hz
        · simp [hks]
        · rw [he, norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.2 hz), mul_one]
      have hLsq : (L ζ : ℂ) ^ 2 = (cs ζ : ℂ) ^ 2 + (ks ζ : ℂ) ^ 2 := by
        have : L ζ ^ 2 = cs ζ ^ 2 + ks ζ ^ 2 := Real.sq_sqrt (by positivity)
        exact_mod_cast this
      have hid : (ks ζ : ℂ) * ((ks ζ : ℂ) + L ζ - cs ζ) * (e ζ * conj (e ζ)) =
          ((L ζ : ℂ) - cs ζ) * ((ks ζ : ℂ) + L ζ + cs ζ) := by
        rcases eq_or_ne ζ 0 with rfl | hz
        · simp [hks, hcs, hL]
        · rw [hee ζ hz]
          linear_combination -hLsq
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change conj c * _ = ((len (-cs ζ, c) - -cs ζ : ℝ) : ℂ) * _
        rw [hl, hcv, map_mul, Complex.conj_ofReal]
        simp only [hinn]
        push_cast
        linear_combination (-((s ζ).1 / 2) * conj (e ζ)) * hLsq
      · change c * _ = ((len (-cs ζ, c) + -cs ζ : ℝ) : ℂ) * _
        rw [hl, hcv]
        simp only [hinn]
        push_cast
        linear_combination ((s ζ).1 / 2) * hid
      · intro e0
        have e1 := congrArg Prod.fst e0
        have e2 := congrArg Prod.snd e0
        simp only [hinn, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, Complex.ofReal_eq_zero,
          div_eq_zero_iff, (hs1 ζ h2).2, OfNat.ofNat_ne_zero, or_false, false_or, map_eq_zero]
          at e1 e2
        have hL0 : 0 ≤ L ζ := Real.sqrt_nonneg _
        have hk0 : ks ζ = 0 ∧ L ζ = -cs ζ := by
          have hLc' : -cs ζ ≤ L ζ := by
            refine Real.le_sqrt_of_sq_le ?_
            nlinarith [sq_nonneg (ks ζ)]
          exact ⟨by linarith, by linarith⟩
        have hcs1 : cs ζ ^ 2 = 1 := by
          have hsin : Real.sin (Real.pi * (‖ζ‖ / ρ)) = 0 := by
            have := hk0.1
            simp only [hks] at this
            exact (mul_eq_zero.1 this).resolve_left hρ.ne'
          simp only [hcs]
          nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (‖ζ‖ / ρ)), hsin]
        rcases e1 with e1 | e1
        · have hz : ζ = 0 := by
            by_contra hz
            simpa [e1] using hee ζ hz
          subst hz
          simp [hks, hcs, hL] at e2
        · nlinarith [hk0.1, hk0.2]
    · rw [not_le] at h2
      rw [hS]
      dsimp only
      rw [if_neg (not_le.2 h2), hout ζ h2 hζ1]
      refine ⟨hsp.mul _, fun e0 => hs0 ?_⟩
      have hz : ζ ≠ 0 := norm_pos_iff.1 (hρ.trans h2)
      have hne : conj (e ζ) ≠ 0 := fun h => by simpa [h] using hee ζ hz
      exact Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e0)).resolve_left hne)
        ((mul_eq_zero.1 (congrArg Prod.snd e0)).resolve_left hne)
  · obtain ⟨ℓ, hℓ, hexp, hn⟩ := winds_rim.conj.mul hw
    refine ⟨ℓ, hℓ, fun θ => ?_, by rw [hn]; push_cast; ring⟩
    rw [hexp]
    have hr : S (rim θ) = outer (rim θ) := by
      rw [hS]
      dsimp only
      split_ifs with hle
      · exact hjoin _ (le_antisymm hle (by rw [norm_rim]; exact hρ1))
      · rfl
    simp only [hr, hou]
    simp [he, norm_rim]

/-- **The degree of a distinguished field is `-1`.** -/
theorem hasPoleDegree_of_isDistinguishedField
    {z : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (h : IsDistinguishedField (tube 0) 0 z) : HasPoleDegree (discField z) (-1) := by
  obtain ⟨c, l, V, hV, ū, ⟨u', hu', hop⟩, w, v', hw, htw, hv⟩ := h
  obtain ⟨n, hn⟩ := exists_degree hu'.1
  have h2 := degree_twist hV htw (degree_congr hw (degree_opposite hop (degree_congr hu' hn)))
  have h3 := degree_congr hv h2
  have := hn.unique (discField_spec hu'.1).2.1 h3
  have e : n = -1 := by omega
  subst e
  exact hn

/-- A field which runs along the core near it and is nowhere against it is not distinguished: on
the meridian disc it has the degree `0`. -/
theorem not_isDistinguishedField_torusField {A B : ℝ → ℝ} (hA : ∀ q, 0 ≤ A q) :
    ¬ IsDistinguishedField (tube 0) 0 (torusField A B fun _ => 0) := by
  intro h
  have hrel : IsRelativeOn {innerCollar (tube 0) 0} (solidTorus (tube 0) 0)
      (torusField A B fun _ => 0) := by
    obtain ⟨c, l, V, -, ū, ⟨u', hu', -⟩, -⟩ := h
    exact hu'.1
  obtain ⟨hc, h0, -⟩ := discField_spec hrel
  have h1 : HasPoleDegree (discField (torusField A B fun _ => 0)) 0 := by
    refine hasPoleDegree_of_not_south hc fun ζ hζ => ?_
    have := discField_eq (torusField_tube A B (fun _ => 0) 0 (0, ζ))
    have ha : 0 ≤ (discField (torusField A B fun _ => 0) ζ).1 := by
      rw [this]
      exact hA _
    exact (add_pos_of_pos_of_nonneg (len_pos (h0 ζ hζ)) ha).ne'
  have := h1.unique h0 (hasPoleDegree_of_isDistinguishedField h)
  omega

end Knot.SphereTube
