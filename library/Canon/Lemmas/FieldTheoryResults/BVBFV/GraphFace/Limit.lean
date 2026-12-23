/-
The limit of a product of forms at a face in the bulk.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.FaceLinear
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Points

/-!
# The limit of a product of forms at a face in the bulk

When points come together at an interior point, with given relative positions, the product of the
factors of a graph tends to a form on the velocities of the outer configuration and of the relative
positions.  The limit is constant along the rays of relative positions and does not see radial
velocities, since a change of the scale changes the configurations near the face as a scaling of the
relative positions does.

## Main results

* `FieldTheoryResults.BVBFV.exists_faceLimit`: **the limit.**
-/

open Filter Function Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements QuantisationTheory.BVBFV

variable {n k m j r : ℕ} {P : PolarisedManifold n} (σ : Fin (j + 2) ⊕ Fin r ≃ Fin k)
  {x : Fin (r + 1) → P.M} {y : Fin m → P.N}

/-- The outer configuration of a face as a list of points. -/
theorem cons_outerBulk :
    (Fin.cons (x 0) (outerBulk P (interiorCollapse P σ x y).1 σ) : Fin (r + 1) → P.M) = x :=
  funext fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [interiorCollapse, Fin.tail]

/-- The coordinates of a configuration on a face. -/
theorem interiorModelMap_zero_mem_straightRegion :
    interiorModelMap σ 0 (straightBase P x y, (0 : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))) ∈
      straightRegion P (interiorCollapse P σ x y).1 y := by
  have h : interiorModelMap σ 0 (straightBase P x y, (0 : Fin (j + 1) → _)) =
      straightBase P (interiorCollapse P σ x y).1 y := by
    refine Prod.ext (funext fun v => ?_) rfl
    obtain ⟨i | i, rfl⟩ := σ.surjective v
    · simp [interiorModelMap_fst_inl, straightBase, interiorCollapse]
    · simp [interiorModelMap_fst_inr, straightBase, interiorCollapse, Fin.tail]
  exact h ▸ straightBase_mem_region P _ y

/-- At scale zero distinct relative positions lie in the region of the blown-up coordinates. -/
theorem base_mem_interiorBlowupRegion (hx : Injective x) (hy : Injective y)
    (hxi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v))
    {s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (hs : Injective (Fin.cons 0 s : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1)))) :
    ((0 : ℝ), straightBase P x y, s) ∈
      interiorBlowupRegion σ P (interiorCollapse P σ x y).1 y (x 0) := by
  refine ⟨le_rfl, hs, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩
  · rw [cons_outerBulk]
    exact straightBase_mem_interior hx hy hxi
  · rw [interiorBlowup, interiorModelMap_eq_add, zero_smul, add_zero]
    exact interiorModelMap_zero_mem_straightRegion σ

variable {G : GaugeData n P.M P.N} {S : List (PointFactor n k m P.M P.N)}

/-- **The limit of a product of factors at a face in the bulk**: a product of forms on the
velocities of the outer configuration and of the relative positions.  It is constant along rays and
does not see radial velocities.  On the slices it is the density of the face. -/
theorem exists_faceLimit (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hS : ∀ f ∈ S, f.IsRegular) (hx : Injective x) (hy : Injective y)
    (hxi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) :
    ∃ B : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) → List (HomForm (InteriorModel n j r m)),
      (∀ u : RelativePositions n j, Injective (relativePoints u) →
        ∀ {D : ℕ} (v : Fin D → RelativePositions n j) (w : Fin D → ConfigurationVector n (r + 1) m),
          Tendsto (fun t => wedgeValue (valueList G S (facePoints σ x t u) y) fun i =>
              faceVelocity σ (x 0) t u (v i) (straightTangent P x y (straightBase P x y) (w i)))
            (𝓝[>] 0) (𝓝 (wedgeValue (B (relativeTail u)) fun i => (w i, relativeTail (v i))))) ∧
      (∀ s, Injective (Fin.cons 0 s : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) →
        ∀ ρ : ℝ, 0 < ρ → ∀ {D : ℕ} (c : Fin D → ℝ)
          (v : Fin D → Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))
          (w : Fin D → ConfigurationVector n (r + 1) m),
          wedgeValue (B (ρ • s)) (fun i => (w i, ρ • (v i - c i • s))) =
            wedgeValue (B s) fun i => (w i, v i)) ∧
      ∀ (ε : ℝ) (u : ConfigurationVector n j 1), u ∈ interiorDomain ε →
        interiorDensity σ P (interiorCollapse P σ x y).1 y G S ε (straightBase P x y, u) =
          wedgeValue (B (interiorSlice ε u)) (Fin.append
            (fun i => (configurationBasis n (r + 1) m i, 0))
            fun i => (0, interiorSlice 0 (configurationBasis n j 1 i))) := by
  set X := (interiorCollapse P σ x y).1 with hX
  set b := straightBase P x y
  have hlocus : (X, y) ∈ interiorLocus P σ := fun i => by simp [hX, interiorCollapse]
  have hz₀ : x 0 = X (σ (Sum.inl 0)) := by simp [hX, interiorCollapse]
  have hR : ∀ {s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))},
      Injective (Fin.cons 0 s : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) →
      ((0 : ℝ), b, s) ∈ interiorBlowupRegion σ P X y (x 0) := fun hs =>
    base_mem_interiorBlowupRegion σ hx hy hxi hs
  choose! Φ hΦ hΦeq using fun f hf => exists_interiorExtension (G := G) heta hlocus hz₀ (hS f hf)
  let V : ℝ × InteriorModel n j r m → List (HomForm (ℝ × InteriorModel n j r m)) := fun z =>
    S.map fun f => ⟨f.degree, Φ f z⟩
  have hval : ∀ z ∈ interiorBlowupRegion σ P X y (x 0), 0 < z.1 →
      ∀ {D : ℕ} (fr : Fin D → ℝ × InteriorModel n j r m),
      wedgeValue (S.map fun f => (⟨f.degree, straightValue P X y G (interiorBlowup σ z) f⟩ :
          HomForm (ConfigurationVector n k m))) (fderiv ℝ (interiorBlowup σ) z ∘ fr) =
        wedgeValue (V z) fr := fun z hz hz1 D fr => by
    refine (wedgeValue_map_congr S (fun f => f.degree)
      (fun f => straightValue P X y G (interiorBlowup σ z) f) (fun f => Φ f z)
      (fderiv ℝ (interiorBlowup σ) z) id (fun f hf a => ?_) fr).trans rfl
    rw [hΦeq f hf _ hz hz1]
    rfl
  have hlim : ∀ {s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))},
      Injective (Fin.cons 0 s : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) →
      ∀ {D : ℕ} {p : ℝ → ℝ × InteriorModel n j r m} {fr : ℝ → Fin D → ℝ × InteriorModel n j r m}
        {fr₀ : Fin D → ℝ × InteriorModel n j r m}, Tendsto p (𝓝[>] 0) (𝓝 (0, b, s)) →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ interiorBlowupRegion σ P X y (x 0)) →
        Tendsto fr (𝓝[>] 0) (𝓝 fr₀) →
        Tendsto (fun t => wedgeValue (V (p t)) (fr t)) (𝓝[>] 0)
          (𝓝 (wedgeValue (V (0, b, s)) fr₀)) := by
    intro s hs D p fr fr₀ hp hev hfr
    have hc : ContinuousOn (fun z : (ℝ × InteriorModel n j r m) ×
        (Fin D → ℝ × InteriorModel n j r m) => wedgeValue (V z.1) z.2)
        (interiorBlowupRegion σ P X y (x 0) ×ˢ univ) :=
      continuousOn_wedgeValue S (fun f => f.degree)
        (fun (z : (ℝ × InteriorModel n j r m) × (Fin D → ℝ × InteriorModel n j r m)) f => Φ f z.1)
        (fun f hf => (hΦ f hf).comp continuous_fst.continuousOn fun z hz => hz.1)
        (fun z => z.2) continuous_snd.continuousOn
    exact (hc (_, _) ⟨hR hs, mem_univ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hp.prodMk_nhds hfr, hev.mono fun t h => ⟨h, mem_univ _⟩⟩)
  have hid : ∀ s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)),
      Tendsto (fun t : ℝ => ((t, b, s) : ℝ × InteriorModel n j r m)) (𝓝[>] 0) (𝓝 (0, b, s)) :=
    fun s => ((continuous_id.prodMk continuous_const).tendsto' 0 _ rfl).mono_left
      nhdsWithin_le_nhds
  refine ⟨fun s => (V (0, b, s)).map (·.comp (ContinuousLinearMap.inr ℝ ℝ _)),
    fun u hu D v w => ?_, fun s hs ρ hρ D c v w => ?_, fun ε u hu => ?_⟩
  · have hs : Injective (Fin.cons 0 (relativeTail u) : Fin (j + 2) → _) := by
      rwa [cons_relativeTail]
    have hev := eventually_mem_interiorBlowupRegion hlocus hz₀ (hR hs)
    rw [wedgeValue_map_comp]
    refine (hlim hs (hid _) hev tendsto_const_nhds).congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    set z := interiorBlowup σ (t, b, relativeTail u)
    have hz : z ∈ straightInterior P X y := ht.2.2.2.2 ht0
    have hy' : straightBoundary P y z = y := straightBoundary_straightBase P x y
    refine (hval _ ht ht0 _).symm.trans (Eq.trans ?_ (congrArg₂ (fun a c => wedgeValue
      (valueList G S a c) fun i => faceVelocity σ (x 0) t u (v i) (straightTangent P x y b (w i)))
        (facePoints_eq σ x y t u) hy'.symm).symm)
    refine (wedgeValue_map_congr S (fun f => f.degree)
      (fun f => straightValue P X y G z f)
      (fun f => f.value G (straightBulk P X z) (straightBoundary P y z)) id
      (straightTangent P X y z) (fun f hf a => ?_) _).trans (congrArg _ (funext fun i => ?_))
    · exact (DFunLike.congr_fun (straightValue_eq hincl hz.1.1 f) a).symm
    · rw [faceVelocity_eq hz]
      exact congrArg (straightTangent P X y z) ((fderiv_interiorBlowup_zero t _ _).trans
        (interiorModelMap_one_smul σ t _ _).symm)
  · have hs' : Injective (Fin.cons 0 (ρ • s) : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) := by
      have h : (Fin.cons 0 (ρ • s) : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) =
          fun a => ρ • (Fin.cons 0 s : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) a :=
        funext fun a => by refine Fin.cases ?_ (fun a => ?_) a <;> simp
      rw [h]
      exact (smul_right_injective _ hρ.ne').comp hs
    have hev' := eventually_mem_interiorBlowupRegion hlocus hz₀ (hR hs')
    have hmul : Tendsto (fun t : ℝ => t * ρ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨((continuous_mul_const ρ).tendsto' 0 0 (zero_mul ρ)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t ht => mul_pos ht hρ⟩
    have hev := hmul.eventually (eventually_mem_interiorBlowupRegion hlocus hz₀ (hR hs))
    rw [wedgeValue_map_comp, wedgeValue_map_comp]
    refine tendsto_nhds_unique (hlim hs' (hid _) hev' tendsto_const_nhds)
      ((hlim hs ((hid s).comp hmul) hev (fr := fun t i => (-(c i * (t * ρ)), (w i, v i)))
        (tendsto_pi_nhds.2 fun i => ?_)).congr' ?_)
    · have h : Tendsto (fun t : ℝ => -(c i * (t * ρ))) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun t : ℝ => -(c i * (t * ρ))).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds
      exact h.prodMk_nhds tendsto_const_nhds
    · filter_upwards [hev, hev', self_mem_nhdsWithin] with t ht ht' (ht0 : 0 < t)
      have hz : interiorBlowup σ (t * ρ, b, s) = interiorBlowup σ (t, b, ρ • s) :=
        (interiorModelMap_smul σ t ρ b s).symm
      refine (hval _ ht (mul_pos ht0 hρ) _).symm.trans (Eq.trans ?_ (hval _ ht' ht0 _))
      rw [hz]
      refine congrArg _ (funext fun i => ?_)
      refine (fderiv_interiorBlowup_apply σ (t * ρ) _ b (w i) s (v i)).trans (Eq.trans ?_
        (fderiv_interiorBlowup_apply σ t 0 b (w i) (ρ • s) (ρ • (v i - c i • s))).symm)
      refine congrArg (fun a => interiorModelMap σ 1 (w i, a)) ?_
      module
  · have hs : Injective (Fin.cons 0 (interiorSlice ε u) : Fin (j + 2) → _) := by
      rwa [show (Fin.cons 0 (interiorSlice ε u) : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) =
        interiorRelative ε u from funext fun i => by
          obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [interiorSlice, interiorRelative]]
    have hev := eventually_mem_interiorBlowupRegion hlocus hz₀ (hR hs)
    have hfr : ContinuousLinearMap.inr ℝ ℝ (InteriorModel n j r m) ∘ Fin.append
        (fun i => (configurationBasis n (r + 1) m i, 0))
        (fun i => (0, interiorSlice 0 (configurationBasis n j 1 i))) = interiorDensityFrame :=
      funext fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp [interiorDensityFrame]
    rw [wedgeValue_map_comp, hfr]
    refine tendsto_nhds_unique ((exists_interiorDensity_limit heta hlocus hz₀ hS ε).2 (b, u)
      (hR hs)) ((hlim hs (hid _) hev tendsto_const_nhds).congr' ?_)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
    exact (hval _ ht ht0 _).symm

end FieldTheoryResults.BVBFV
