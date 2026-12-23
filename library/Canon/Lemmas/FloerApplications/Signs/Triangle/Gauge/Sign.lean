/-
Signs of the framings of the operators on the triangle for the complex family, read in gauges.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.SignConstant
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Unique
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GaugeSign

/-!
# Orientations on the triangle at the complex family

For a complex family the operator of a representative on the triangle is a normal form in a gauge,
so orientations of the normal forms orient it.  The orientation does not depend on the gauge.

## Main definitions

* `FarFloer.Signs.IsTriangleModelSigns`: orientations for all generic ends.
* `FarFloer.Signs.triangleGaugeSign`: the sign of a border read in a gauge.

## Main results

* `FarFloer.Signs.IsTriangleGauge.intertwines`: a gauge carries the operator to the normal form.
* `FarFloer.Signs.triangleGaugeSign_eq_triangleGaugeSign`: independence of the gauge.
* `FarFloer.Signs.triangleGaugeSign_mul_relSign`: two framings differ by their relative sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle triangleTargets triangleSections
  triangleForms triangleOperator)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The sign functions `sgn` orient the normal forms on the triangle for all generic ends. -/
abbrev IsTriangleModelSigns (sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) : Prop :=
  ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → IsTriangleModelSign a b c (sgn a b c)

/-- A border changed by fields that agree on the triangle. -/
theorem changeBorder_congr_triangle {f : StripBorder d} (hψ : ∀ j, f.ψ j ∈ triangleTargets d)
    (hQ : ∀ i, (fun u => f.Q u i) ∈ triangleForms d)
    {G G' H H' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : EqOn G' G triangleStrip)
    (h' : EqOn H' H triangleStrip) : changeBorder G' H' f = changeBorder G H f := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  replace hψ : ∀ j, ψ j ∈ triangleTargets d := hψ
  replace hQ : ∀ i, (fun u => Q u i) ∈ triangleForms d := hQ
  have e1 : (fun j => fieldMul H' (ψ j)) = fun j => fieldMul H (ψ j) :=
    funext fun j => funext fun p => by
      by_cases hp : p ∈ triangleStrip
      · simp only [fieldMul_apply, h' hp]
      · simp only [fieldMul_apply, (hψ j).1 p hp, map_zero]
  have e2 : (fun u => Q (fieldMul G' u)) = fun u => Q (fieldMul G u) := funext fun u =>
    funext fun i => by
      obtain ⟨p, ℓ, hp, hl⟩ := hQ i
      have hl' : ∀ v, Q v i = ℓ (v p) := congrFun hl
      rw [hl', hl', fieldMul_apply, fieldMul_apply, h hp]
  exact congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d)) e1 e2

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The potential in a gauge depends on the gauge on the triangle only. -/
theorem eqOn_gaugePotential_triangle {r : StripRep d X}
    {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : EqOn G' G triangleStrip) :
    EqOn (gaugePotential r G') (gaugePotential r G) triangleStrip := fun p hp => by
  have he : G' =ᶠ[𝓝[strip] p] G :=
    (eventually_nhdsWithin_of_forall fun q hq => (hq : q ∈ strip)).and
      (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp.2)) |>.mono fun q hq => h hq
  simp only [gaugePotential, h hp, he.fderivWithin_eq (h hp)]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {k k' : ℤ}
  {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f g : StripBorder d}

/-- The angles at the three corners are generic, however shifted. -/
theorem isGeneric_corners (hr : IsOverTriangle r K ψ) (k : ℤ) :
    IsGeneric (F.ab.angle x) ∧ IsGeneric (F.bc.angle y) ∧
      IsGeneric (shiftEnd k (F.ac.angle v)) := by
  obtain ⟨hx, hy, hv⟩ := mem_inter_of_isOverTriangle hr
  exact ⟨F.ab.isGeneric x hx, F.bc.isGeneric y hy,
    isGeneric_shiftEnd k (F.ac.isGeneric v hv)⟩

/-- The sign of the border `f` of the operator at a complex family, read in the gauge `G`. -/
def triangleGaugeSign (sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (F : FramedTriple (d := d) Tα Tβ Tγ) (r : StripRep d X) (x y v : X) (k : ℤ)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d) : ℤ :=
  sgn (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) (gaugePotential r G)
    (changeBorder G (fun p => Ring.inverse (G p)) f)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

namespace IsTriangleGauge

/-- The operator of the representative preserves decay. -/
theorem triangleOperator_mem_targets (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : u ∈ triangleSections d) : triangleOperator r K u ∈ triangleTargets d := by
  obtain ⟨w, hw, rfl⟩ := (hG.change hr hK).bijOn_back.surjOn hu
  have hm : triangleModelOperator (gaugePotential r G) w ∈ triangleTargets d := by
    rw [← triangleFieldOperator_mulI]
    exact triangleFieldOperator_mem_targets (hG.isTrianglePotential hr hK).isTriangleField ⟨w, hw⟩
  convert (hG.mapsTo_targets hr hK).1 hm using 1
  rw [hG.triangleModelOperator_eq hr hK hw.1.2.1]
  funext p
  show _ = G p (Ring.inverse (G p) (triangleOperator r K ((hG.change hr hK).back w) p))
  by_cases hp : p ∈ triangleStrip
  · exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hp)) _).symm
  · simp [triangleOperator, hp]

/-- **A gauge carries the operator to the normal form.** -/
theorem intertwines (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) :
    (hG.change hr hK).Intertwines (triangleOperator r K)
      (triangleModelOperator (gaugePotential r G)) where
  isLinearMap := isLinearMap_triangleOperator r K
  mapsTo _ hu := hG.triangleOperator_mem_targets hr hK hu
  eq _ hu := hG.triangleModelOperator_eq hr hK hu.1.2.1

/-- The changed border frames the normal form. -/
theorem isTriangleFraming (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K)
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    IsTriangleFraming (changeBorder G (fun p => Ring.inverse (G p)) f) (gaugePotential r G) :=
  (hG.change hr hK).isFraming (hG.intertwines hr hK) hf

end IsTriangleGauge

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) (hsgn : IsTriangleModelSigns sgn)
include hr hK hsgn

/-- Joined gauges give the same sign. -/
theorem GaugeJoined.triangleGaugeSign_eq (hj : GaugeJoined F r x y v k G G')
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleGaugeSign sgn F r x y v k G' f = triangleGaugeSign sgn F r x y v k G f := by
  obtain ⟨Γ, h0, h1, hΓ, hΓc, hΓi, hSc⟩ := hj
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hr k
  have hs := hsgn _ _ _ ha hb hc
  have hi : ∀ {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, EqOn A B triangleStrip →
      EqOn (fun p => Ring.inverse (A p)) (fun p => Ring.inverse (B p)) triangleStrip :=
    fun h p hp => congrArg Ring.inverse (h hp)
  have hx : ∀ (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), EqOn (extendOne A) A triangleStrip :=
    fun A p hp => extendOne_of_mem hp
  have key := hs.fieldMul_eq ha hb hc (fun σ hσ => (hΓ σ hσ).isTrianglePotential hr hK) hSc
    hΓc hΓi f hf.1 hf.2.1 fun σ hσ => by
      show IsTriangleFraming (changeBorder _ _ f) _
      rw [changeBorder_congr_triangle hf.1 hf.2.1 (hx _) (hx _)]
      exact (hΓ σ hσ).isTriangleFraming hr hK hf
  change sgn _ _ _ _ (changeBorder _ _ f) = sgn _ _ _ _ (changeBorder _ _ f) at key
  rw [changeBorder_congr_triangle hf.1 hf.2.1 (hx _) (hx _),
    changeBorder_congr_triangle hf.1 hf.2.1 (hx _) (hx _)] at key
  simp only [triangleGaugeSign]
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  rw [changeBorder_congr_triangle hf.1 hf.2.1 h0.symm (hi h0.symm),
    changeBorder_congr_triangle hf.1 hf.2.1 h1.symm (hi h1.symm),
    hs.congr ha hb hc ((hΓ 0 m0).isTrianglePotential hr hK)
      (eqOn_gaugePotential_triangle h0.symm) ((hΓ 0 m0).isTriangleFraming hr hK hf),
    hs.congr ha hb hc ((hΓ 1 m1).isTrianglePotential hr hK)
      (eqOn_gaugePotential_triangle h1.symm) ((hΓ 1 m1).isTriangleFraming hr hK hf)]
  exact key

/-- **The sign does not depend on the gauge.** -/
theorem triangleGaugeSign_eq_triangleGaugeSign (hG : IsTriangleGauge F r x y v k G)
    (hG' : IsTriangleGauge F r x y v k' G')
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleGaugeSign sgn F r x y v k' G' f = triangleGaugeSign sgn F r x y v k G f := by
  have hk : shiftEnd k' (F.ac.angle v) = shiftEnd k (F.ac.angle v) := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      exact Subsingleton.elim _ _
    · rw [hG.shift_eq h hr hG']
  have hG'' : IsTriangleGauge F r x y v k G' := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact hG'.of_subsingleton h
    · exact hG.shift_eq h hr hG' ▸ hG'
  obtain ⟨G₁, j₁, j₂⟩ := hG.exists_joined hr hK hG''
  have e₁ := j₁.triangleGaugeSign_eq hr hK hsgn hf
  have e₂ := j₂.triangleGaugeSign_eq hr hK hsgn hf
  rw [← e₁, e₂]
  simp only [triangleGaugeSign, hk]

/-- The sign of a framing is `1` or `-1`. -/
theorem triangleGaugeSign_eq_one_or (hG : IsTriangleGauge F r x y v k G)
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleGaugeSign sgn F r x y v k G f = 1 ∨ triangleGaugeSign sgn F r x y v k G f = -1 := by
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hr k
  exact (hsgn _ _ _ ha hb hc).eq_one_or _ _ (hG.isTrianglePotential hr hK)
    (hG.isTriangleFraming hr hK hf)

/-- **Two framings differ by their relative sign.** -/
theorem triangleGaugeSign_mul_relSign (hG : IsTriangleGauge F r x y v k G)
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hg : g.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleGaugeSign sgn F r x y v k G g = triangleGaugeSign sgn F r x y v k G f *
      relSign (triangleOperator r K) (triangleSections d) (triangleTargets d) (triangleForms d)
        f g := by
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hr k
  rw [triangleGaugeSign, triangleGaugeSign, (hsgn _ _ _ ha hb hc).mul_relSign _ _ _
    (hG.isTrianglePotential hr hK) (hG.isTriangleFraming hr hK hf)
    (hG.isTriangleFraming hr hK hg)]
  exact congrArg _ ((hG.change hr hK).relSign_transport (hG.intertwines hr hK) hf hg)

end FarFloer.Signs
