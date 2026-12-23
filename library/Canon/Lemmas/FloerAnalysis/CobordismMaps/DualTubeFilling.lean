/-
The manifold of a dual tube, and of a dual tube of that, as fillings of the knot.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube
import Canon.Lemmas.FloerAnalysis.SURG.Filling
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# Fillings of dual tubes

The manifold of a dual tube of `T` is the filling of the knot with the coefficient `0`, and that
of a dual tube of the dual tube the filling with the coefficient `1`.  Off the knot both fillings
are the inverse of the identification with the manifold, so the three manifolds of a surgery
triangle share the complement, and the base points correspond.

## Main definitions

* `FloerAnalysis.fillingOfEquiv`: gluing data from an identification off the cores.
* `FloerAnalysis.DualTube.filling`, `FloerAnalysis.DualTube.fillingTwice`: the two fillings.

## Main results

* `FloerAnalysis.DualTube.filling_extend`, `FloerAnalysis.DualTube.fillingTwice_extend`: off the
  knot they are the inverse of the identification.
-/

open Set Filter Function FloerAnalysis.Surgery
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open Knot.Tube

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}

/-- A point is in the complement of a knot when it is off its range. -/
theorem mem_complement_iff_notMem_range {x : X.carrier} :
    x ∈ K.complement ↔ x ∉ range (K 0) := by
  rw [K.mem_complement]
  exact ⟨fun h ⟨s, hs⟩ => h 0 s hs, fun h i s hs => h ⟨s, Subsingleton.elim i 0 ▸ hs⟩⟩

/-- **Gluing data from an identification off the cores** that carries a parametrised solid torus
to the tube by the matrix of the coefficient. -/
def fillingOfEquiv {K' : Knot.Link (𝓡 3) X'.carrier 1} (j : X'.carrier ≃ X.carrier)
    (hcore : ∀ y, j y ∈ range (K 0) ↔ y ∈ range (K' 0))
    (hj : ∀ y ∉ range (K' 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j y ∧
      X'.orientation.PreservesAt X.orientation j y)
    {h : ℝ × ℂ → X'.carrier} (hh : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h)
    (hho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      X'.orientation h)
    (hK' : range (K' 0) ⊆ range h) {p q r s : ℤ} (hdet : s * p - q * r = 1)
    (hglue : ∀ t u θ : ℝ, j (h (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      T 0 ((q : ℝ) * θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I))) :
    Filling X.orientation T p q r s X'.carrier X'.orientation where
  e y := j.symm y.1
  h := h
  isOpenEmbedding := by
    have hout : ∀ y : K.complement, j.symm y.1 ∉ range (K' 0) := fun y hy =>
      (mem_complement_iff_notMem_range.1 y.2) (j.apply_symm_apply y.1 ▸ (hcore _).2 hy)
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_
      (j.symm.injective.comp Subtype.val_injective) fun S hS => ?_
    · refine continuous_iff_continuousAt.2 fun y => ?_
      exact (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt
        (hj _ (hout y)).1).continuousAt.comp continuous_subtype_val.continuousAt
    · have hO : IsOpen (Subtype.val '' S) := K.complement.isOpen.isOpenMap_subtype_val S hS
      have he : (fun y : K.complement => j.symm y.1) '' S =
          (range (K' 0))ᶜ ∩ j ⁻¹' (Subtype.val '' S) := by
        refine Set.ext fun z => ⟨?_, fun ⟨_, y, hy, hz⟩ => ⟨y, hy, by
          show j.symm y.1 = z
          rw [hz, Equiv.symm_apply_apply]⟩⟩
        rintro ⟨y, hy, rfl⟩
        exact ⟨hout y, y, hy, (j.apply_symm_apply y.1).symm⟩
      rw [he]
      exact ContinuousOn.isOpen_inter_preimage
        (fun z hz => (hj z hz).1.contMDiffAt.continuousAt.continuousWithinAt)
        (Knot.Tube.isOpen_compl_range K' 0) hO
  contMDiff_e y := ContMDiffAt.comp (f := Subtype.val) (g := j.symm) y
    (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (hj _ fun hy =>
      (mem_complement_iff_notMem_range.1 y.2) (j.apply_symm_apply y.1 ▸ (hcore _).2 hy)).1)
    contMDiff_subtype_val.contMDiffAt
  orientation := by
    refine ⟨X.orientation.restrictOpens K.complement, X.orientation.restrictOpens_preserves _,
      fun y => ?_⟩
    have hy : j.symm y.1 ∉ range (K' 0) := fun hy =>
      (mem_complement_iff_notMem_range.1 y.2) (j.apply_symm_apply y.1 ▸ (hcore _).2 hy)
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := j) (hj _ hy).2 ?_
      ((hj _ hy).1.contMDiffAt.mdifferentiableAt (by simp))
      ((ContMDiffAt.comp (f := Subtype.val) (g := j.symm) y
        (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (hj _ hy).1)
        contMDiff_subtype_val.contMDiffAt).mdifferentiableAt (by simp))
    rw [show (j ∘ fun z : K.complement => j.symm z.1) = Subtype.val from
      funext fun z => j.apply_symm_apply z.1]
    exact X.orientation.restrictOpens_preserves _ y
  contMDiff_h := hh
  preserves_h := hho
  cover := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ range (K' 0)
    · exact Or.inr (hK' hz)
    · exact Or.inl ⟨⟨j z, mem_complement_iff_notMem_range.2 fun hm => hz ((hcore z).1 hm)⟩,
        j.symm_apply_apply z⟩
  det := hdet
  glue y t u θ hy := by
    rw [Equiv.symm_apply_eq, hy]
    exact (hglue t u θ).symm

/-- Off the knot the extension of the gluing data is the inverse of the identification. -/
theorem fillingOfEquiv_extend {K' : Knot.Link (𝓡 3) X'.carrier 1} (j : X'.carrier ≃ X.carrier)
    (hcore : ∀ y, j y ∈ range (K 0) ↔ y ∈ range (K' 0))
    (hj : ∀ y ∉ range (K' 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j y ∧
      X'.orientation.PreservesAt X.orientation j y)
    {h : ℝ × ℂ → X'.carrier} (hh : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h)
    (hho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      X'.orientation h)
    (hK' : range (K' 0) ⊆ range h) {p q r s : ℤ} (hdet : s * p - q * r = 1)
    (hglue : ∀ t u θ : ℝ, j (h (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      T 0 ((q : ℝ) * θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)))
    {x : X.carrier} (hx : x ∈ K.complement) :
    (fillingOfEquiv j hcore hj hh hho hK' hdet hglue).extend x = j.symm x :=
  Filling.extend_apply _ ⟨x, hx⟩

namespace DualTube

/-- A point in the polar coordinates of a tube. -/
theorem exp_eq_dualPolarMap (t u θ : ℝ) :
    (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) = dualPolarMap (t, ⟨u, θ⟩) := by
  rw [dualPolarMap, Complex.mk_eq_add_mul_I]

variable (D : DualTube X X' T)

/-- **The filling with the coefficient zero.** -/
def filling : Filling X.orientation T 0 1 (-1) 0 X'.carrier X'.orientation :=
  fillingOfEquiv (h := D.tube.twist (fun _ => 1) 0) D.toBase D.toBase_mem_core_iff
    (fun y hy => ⟨D.isLocalDiffeomorphAt_toBase hy, D.preservesAt_toBase y hy⟩)
    ((D.tube.twist fun _ => 1).contMDiff_self 0)
    (twist_preserves _ (D.preservesOrientation 0))
    (by rintro _ ⟨a, rfl⟩; exact ⟨(a, 0), (D.tube.twist fun _ => 1).core 0 a⟩)
    (by norm_num)
    (fun t u θ => by
      rw [twist_apply_exp, exp_eq_dualPolarMap, D.toBase_dualPolarMap, dualTurn_apply,
        exp_eq_dualPolarMap, dualPolarMap, dualPolarMap]
      refine congrArg (T 0) (Prod.ext ?_ (congrArg Complex.exp ?_))
      · push_cast; ring
      · apply Complex.ext <;> simp)

/-- Off the knot the filling with coefficient zero is the inverse of the identification. -/
theorem filling_extend {x : X.carrier} (hx : x ∈ K.complement) :
    D.filling.extend x = D.toBase.symm x :=
  fillingOfEquiv_extend _ _ _ _ _ _ _ _ hx

variable {X₀ X₁ : BasedThreeManifold} (D₀ : DualTube X X₀ T) (D₁ : DualTube X₀ X₁ D₀.tube)

/-- **The filling with the coefficient one.** -/
def fillingTwice : Filling X.orientation T 1 1 0 1 X₁.carrier X₁.orientation :=
  fillingOfEquiv (h := (D₁.tube.rev.twist fun _ => 1) 0) (D₁.toBase.trans D₀.toBase)
    (fun y => (D₀.toBase_mem_core_iff _).trans (D₁.toBase_mem_core_iff y))
    (fun y hy => by
      have hy₀ : D₁.toBase y ∉ range (D₀.knot 0) := fun h => hy ((D₁.toBase_mem_core_iff y).1 h)
      exact ⟨IsLocalDiffeomorphAt.comp _ _ (D₁.isLocalDiffeomorphAt_toBase hy)
          (D₀.isLocalDiffeomorphAt_toBase hy₀),
        (D₀.preservesAt_toBase _ hy₀).comp (D₁.preservesAt_toBase y hy)
          ((D₀.isLocalDiffeomorphAt_toBase hy₀).mdifferentiableAt (by simp))
          ((D₁.isLocalDiffeomorphAt_toBase hy).mdifferentiableAt (by simp))⟩)
    ((D₁.tube.rev.twist fun _ => 1).contMDiff_self 0)
    (twist_preserves _ (rev_preserves (D₁.preservesOrientation 0)))
    (by
      rintro _ ⟨a, rfl⟩
      refine ⟨(-a, 0), ?_⟩
      rw [Knot.Tube.twist_apply, mul_zero, Knot.Tube.rev_apply, neg_neg, map_zero]
      exact D₁.tube.core 0 a)
    (by norm_num)
    (fun t u θ => by
      rw [twist_apply_exp, Knot.Tube.rev_apply, ← Complex.exp_conj]
      rw [show (starRingEnd ℂ) ((u : ℂ) + ((θ + ((1 : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (u : ℂ) + ((-(θ + t) : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp]
      rw [exp_eq_dualPolarMap, Equiv.trans_apply, D₁.toBase_dualPolarMap, D₀.toBase_dualPolarMap,
        exp_eq_dualPolarMap]
      simp only [dualTurn_apply, dualPolarMap]
      refine congrArg (T 0) (Prod.ext ?_ (congrArg Complex.exp ?_))
      · push_cast; ring
      · apply Complex.ext <;> simp)

/-- Off the knot the filling with coefficient one is the inverse of both identifications. -/
theorem fillingTwice_extend {x : X.carrier} (hx : x ∈ K.complement) :
    (fillingTwice D₀ D₁).extend x = D₁.toBase.symm (D₀.toBase.symm x) :=
  fillingOfEquiv_extend _ _ _ _ _ _ _ _ hx

/-- The base points correspond in the filling with coefficient zero. -/
theorem filling_extend_basepoint (hb : X.basepoint ∈ K.complement) :
    D.filling.extend X.basepoint = X'.basepoint := by
  rw [D.filling_extend hb, Equiv.symm_apply_eq, D.toBase_basepoint]

/-- The base points correspond in the filling with coefficient one. -/
theorem fillingTwice_extend_basepoint (hb : X.basepoint ∈ K.complement) :
    (fillingTwice D₀ D₁).extend X.basepoint = X₁.basepoint := by
  rw [fillingTwice_extend D₀ D₁ hb, Equiv.symm_apply_eq, Equiv.symm_apply_eq,
    D₁.toBase_basepoint, D₀.toBase_basepoint]

end DualTube

end FloerAnalysis

end
