/-
Relative Chern numbers for two contact forms.
-/
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Index.SameOrientation
import Canon.Lemmas.EmbeddedContact.Index.ZeroOrder
import Canon.Lemmas.Manifold.FieldAlongMap
import Canon.Lemmas.Manifold.FormAlongMap
import Canon.Lemmas.Manifold3.ReebField

/-!
# Relative Chern numbers for two contact forms

The projection along the Reeb field of a contact form `α'` takes the planes of another contact form
to those of `α'`, if the Reeb field is transverse to them. It takes sections to sections with the
same zeros, so the relative Chern numbers are the same for both forms.

## Main results

* `EmbeddedContact.hasFDerivAt_form_section`: the value of a one-form on a section, at a zero.
* `EmbeddedContact.zeroSign_sub_smul`: the signs of the zeros.
* `EmbeddedContact.HasRelativeChernNumber.of_isReebVector`: the relative Chern numbers.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}

section Section

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {f : D → M}
  {s r : D → EuclideanSpace ℝ (Fin 3)} {z : D}

/-- The derivative of a section, in the charts. -/
theorem hasFDerivAt_section
    (hs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z) :
    HasFDerivAt (fun ζ => (tangentCoordChange (𝓡 3) (f ((chartAt ℂ z).symm ζ)) (f z)
      (f ((chartAt ℂ z).symm ζ)) (s ((chartAt ℂ z).symm ζ)) : EuclideanSpace ℝ (Fin 3)))
      (sectionDeriv f s z) (chartAt ℂ z z) := by
  have h1 := ((Bundle.contMDiffAt_totalSpace.1 hs).2.mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ] at h1
  exact hasFDerivWithinAt_univ.1 h1

/-- **A one-form on a section** that is zero at a point: the derivative there. -/
theorem hasFDerivAt_form_section {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β)
    (hs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z) (h0 : s z = 0) :
    HasFDerivAt (fun ζ => β (f ((chartAt ℂ z).symm ζ)) fun _ => s ((chartAt ℂ z).symm ζ))
      ((Reeb.linearForm (β (f z))).comp (sectionDeriv f s z)) (chartAt ℂ z z) := by
  set e := chartAt ℂ z
  have ha : e.symm (e z) = z := e.left_inv (mem_chart_source ℂ z)
  have hec : ContinuousAt e.symm (e z) := e.continuousAt_symm (e.map_source (mem_chart_source ℂ z))
  have hf : ContinuousAt f z := (Bundle.contMDiffAt_totalSpace.1 hs).1.continuousAt
  let B := Manifold.formInChartB (𝓡 3) (f z) β
  let A (ζ : ℂ) := Reeb.linearForm (B (extChartAt (𝓡 3) (f z) (f (e.symm ζ))))
  have hB : ContinuousAt B (extChartAt (𝓡 3) (f z) (f z)) :=
    ((hβ (f z)).contDiffAt (extChartAt_target_mem_nhds (I := 𝓡 3) (f z))).continuousAt
  have hA : ContinuousAt A (e z) :=
    Reeb.linearForm.continuous.continuousAt.comp ((hB.comp (f := fun z' =>
      extChartAt (𝓡 3) (f z) (f z')) ((continuousAt_extChartAt (I := 𝓡 3) (f z)).comp
        hf)).comp_of_eq hec ha)
  have h1 := hasFDerivAt_clm_apply_of_eq_zero hA (hasFDerivAt_section hs) (by
    rw [ha, h0]
    exact map_zero _)
  refine (h1.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [hec.eventually (by
      rw [ha]; exact hf (extChartAt_source_mem_nhds (I := 𝓡 3) (f z)))] with ζ hζ
    have h2 (u : EuclideanSpace ℝ (Fin 3)) : tangentCoordChange (𝓡 3) (f z) (f (e.symm ζ))
        (f (e.symm ζ)) (tangentCoordChange (𝓡 3) (f (e.symm ζ)) (f z) (f (e.symm ζ)) u) = u :=
      (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hζ⟩, mem_extChartAt_source _⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source _))
    refine Eq.trans ?_ (congrArg (fun y : M => β y fun _ => tangentCoordChange (𝓡 3) (f z) y y
      (tangentCoordChange (𝓡 3) (f (e.symm ζ)) (f z) (f (e.symm ζ)) (s (e.symm ζ))))
        ((extChartAt (𝓡 3) (f z)).left_inv hζ).symm)
    exact congrArg (β (f (e.symm ζ))) (funext fun _ => (h2 _).symm)
  · have h2 : B (extChartAt (𝓡 3) (f z) (f z)) = β (f z) :=
      ContinuousAlternatingMap.ext fun v => Manifold.formInChart_self (f z) β v
    simp only [A, ha, h2]

/-- **Multiples of another section** with coefficients that are zero at a point: the derivative. -/
theorem sectionDeriv_sub_smul {a : D → ℝ} {a' : ℂ →L[ℝ] ℝ}
    (hs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z)
    (hr : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, r z⟩ : TangentBundle (𝓡 3) M)) z)
    (hsr : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z - a z • r z⟩ : TangentBundle (𝓡 3) M)) z)
    (ha : HasFDerivAt (fun ζ => a ((chartAt ℂ z).symm ζ)) a' (chartAt ℂ z z)) (ha0 : a z = 0) :
    sectionDeriv f (fun z => s z - a z • r z) z = sectionDeriv f s z - a'.smulRight (r z) := by
  have h0 : (chartAt ℂ z).symm (chartAt ℂ z z) = z := (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
  refine (hasFDerivAt_section hsr).unique (((hasFDerivAt_section hs).sub
    (ha.smul (hasFDerivAt_section hr))).congr_fderiv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun ζ => (map_sub _ _ _).trans (congrArg _ (map_smul _ _ _))))
  simp only [h0, ha0, zero_smul, zero_add]
  exact congrArg (fun v => sectionDeriv f s z - a'.smulRight v)
    (tangentCoordChange_self (mem_extChartAt_source _))

/-- **The signs of zeros** of a section of the planes of `α` and of its projection to those of `α'`
along the Reeb field of `α'`. -/
theorem zeroSign_sub_smul (hα : IsContactForm o α) (hα' : IsContactForm o α')
    (hR : IsReebVector α' (f z) (r z)) (hpos : 0 < α (f z) fun _ => r z)
    (hs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z)
    (hr : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, r z⟩ : TangentBundle (𝓡 3) M)) z)
    (hsr : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z - α' (f z) (fun _ => s z) • r z⟩ : TangentBundle (𝓡 3) M)) z)
    (hker : ∀ᶠ z in 𝓝 z, α (f z) (fun _ => s z) = 0) (h0 : s z = 0) :
    zeroSign α' f (fun z => s z - α' (f z) (fun _ => s z) • r z) z = zeroSign α f s z := by
  have he : (chartAt ℂ z).symm (chartAt ℂ z z) = z := (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
  have hd := sectionDeriv_sub_smul hs hr hsr (hasFDerivAt_form_section hα'.1 hs h0)
    (h0 ▸ (α' (f z)).map_coord_zero 0 rfl)
  have hk (v : ℂ) : α (f z) (fun _ => sectionDeriv f s z v) = 0 := by
    have h1 := (chartAt ℂ z).continuousAt_symm ((chartAt ℂ z).map_source (mem_chart_source ℂ z))
    have h2 : (fun ζ => α (f ((chartAt ℂ z).symm ζ)) fun _ => s ((chartAt ℂ z).symm ζ))
        =ᶠ[𝓝 (chartAt ℂ z z)] fun _ => 0 :=
      h1.eventually (p := fun z => α (f z) (fun _ => s z) = 0) (by rwa [he])
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) ((hasFDerivAt_form_section hα.1 hs h0).unique
      ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq h2))
  let η (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) β (f z)
  have hw (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (a b c : EuclideanSpace ℝ (Fin 3)) :
      volume β (f z) ![(1, 0), (0, a), (0, b), (0, c)] =
        β (f z) (fun _ => a) * η β ![b, c] - β (f z) (fun _ => b) * η β ![a, c]
          + β (f z) (fun _ => c) * η β ![a, b] := by
    have h1 (d : EuclideanSpace ℝ (Fin 3)) : (fun _ => d) = (![d] : Fin 1 → _) := by
      funext i
      fin_cases i
      rfl
    rw [volume_line, h1 a, h1 b, h1 c]
    exact Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := M) (ContinuousLinearMap.mul ℝ ℝ) β
      (Manifold.extDeriv (𝓡 3) β) (f z) a b c
  have hr0 (v : EuclideanSpace ℝ (Fin 3)) : η α' ![r z, v] = 0 := hR.2 v
  have hr1 : Reeb.bilinearForm (η α') (r z) = 0 :=
    ContinuousLinearMap.ext fun v => (Reeb.bilinearForm_apply _ _ _).trans (hr0 v)
  have hr2 (v : EuclideanSpace ℝ (Fin 3)) : Reeb.bilinearForm (η α') v (r z) = 0 := by
    rw [Reeb.bilinearForm_swap, hr1]
    exact neg_zero
  have h4 (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
      η α' ![v - a • r z, w - b • r z] = η α' ![v, w] := by
    rw [← Reeb.bilinearForm_apply, ← Reeb.bilinearForm_apply]
    simp [hr1, hr2]
  obtain ⟨c, hc, h⟩ := exists_volume_eq_mul hα hα' (f z)
  have h1 := h ![(1, 0), (0, r z), (0, sectionDeriv f s z 1), (0, sectionDeriv f s z Complex.I)]
  rw [hw, hw, hk, hk, hR.1, hr0, hr0, one_mul, mul_zero, mul_zero, sub_zero, add_zero, zero_mul,
    zero_mul, sub_zero, add_zero, ← mul_assoc] at h1
  rw [zeroSign, zeroSign, hd]
  refine (congrArg (fun x : ℝ => (SignType.sign x : ℤ)) ((h4 _ _ _ _).trans h1)).trans ?_
  rw [sign_mul, sign_pos (mul_pos hc hpos), one_mul]
  rfl

end Section

/-- **Relative Chern numbers** for two contact forms, if the Reeb field of one is positive for the
other. -/
theorem HasRelativeChernNumber.of_isReebVector (hα : IsContactForm o α) (hα' : IsContactForm o α')
    {R ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} (hR : ∀ x, IsReebVector α' x (R x))
    (hpos : ∀ x, 0 < α x fun _ => R x) (hψ : ∀ x, ψ' x = ψ x - α' x (fun _ => ψ x) • R x)
    {u : Parametrisation M} (hu : IsFramedSurface α' ψ' u) {c : ℤ}
    (h : HasRelativeChernNumber α ψ u c) : HasRelativeChernNumber α' ψ' u c := by
  obtain ⟨-, s, K, hK, hKi, hs, hker, hsψ, Z, hZ, hZ0, rfl⟩ := h
  have := hu.2.2.1
  let f (z : u.Domain) : M := (u.map z).2
  let r (z : u.Domain) : EuclideanSpace ℝ (Fin 3) := R (f z)
  let s' (z : u.Domain) : EuclideanSpace ℝ (Fin 3) := s z - α' (f z) (fun _ => s z) • r z
  have hU (z) (hz : z ∈ u.interior) : u.interior ∈ 𝓝 z := u.isOpen_interior.mem_nhds hz
  have hs1 (z) (hz : z ∈ u.interior) := (hs z hz).contMDiffAt (hU z hz)
  have hf (z) (hz : z ∈ u.interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z :=
    (Bundle.contMDiffAt_totalSpace.1 (hs1 z hz)).1
  have hr1 (z) (hz : z ∈ u.interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, r z⟩ : TangentBundle (𝓡 3) M)) z := by
    obtain rfl : R = Reeb.field hα' := funext fun x => Reeb.eq_field hα' (hR x)
    exact (Reeb.contMDiff_reebField hα').contMDiffAt.comp z (hf z hz)
  have hs2 (z) (hz : z ∈ u.interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s' z⟩ : TangentBundle (𝓡 3) M)) z := by
    refine (Manifold.contMDiffAt_add_along (hs1 z hz) (Manifold.contMDiffAt_smul_along
      (hα'.1.contMDiffAt_along (hf z hz) fun _ => hs1 z hz).neg (hr1 z hz))).congr_of_eventuallyEq
        (.of_forall fun z => congrArg (Bundle.TotalSpace.mk (f z)) ?_)
    exact (sub_eq_add_neg _ _).trans (congrArg _ (neg_smul _ _).symm)
  have hsign (z) (hz : z ∈ u.interior) (h0 : s z = 0) : zeroSign α' f s' z = zeroSign α f s z :=
    zeroSign_sub_smul hα hα' (hR _) (hpos _) (hs1 z hz) (hr1 z hz) (hs2 z hz)
      (eventually_of_mem (hU z hz) hker) h0
  have hlin (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (z) (a : ℝ)
      (v w : EuclideanSpace ℝ (Fin 3)) : β (f z) (fun _ => v - a • w) =
        β (f z) (fun _ => v) - a * β (f z) (fun _ => w) :=
    (map_sub (Reeb.linearForm (β (f z))) _ _).trans (congrArg _ (map_smul _ _ _))
  refine ⟨hu, s', K, hK, hKi, fun z hz => (hs2 z hz).contMDiffWithinAt, fun z hz => ?_,
    fun z hz => ?_, Z, hZ.trans (Set.ext fun z => and_congr_right fun hz => ⟨fun h0 => ?_,
      fun h0 => ?_⟩), fun z hz => ?_, Finset.sum_congr rfl fun z hz => ?_⟩
  · exact (hlin α' z _ _ _).trans (by rw [(hR (f z)).1, mul_one, sub_self])
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v - α' (f z) (fun _ => v) • r z)
      (hsψ z hz)).trans (hψ _).symm
  · change s z - α' (f z) (fun _ => s z) • r z = 0
    rw [h0, zero_sub, neg_eq_zero]
    exact (congrArg (· • r z) (map_zero (Reeb.linearForm (α' (f z))))).trans (zero_smul _ _)
  · have h1 : s z = α' (f z) (fun _ => s z) • r z := sub_eq_zero.1 h0
    have h2 : (0 : ℝ) = 0 - α' (f z) (fun _ => s z) * α (f z) fun _ => r z := by
      refine (map_zero (Reeb.linearForm (α (f z)))).symm.trans ((congrArg _ h0.symm).trans
        ((hlin α z _ _ _).trans (congrArg (· - _) (hker z hz))))
    rw [zero_sub, zero_eq_neg, mul_eq_zero] at h2
    rw [h1, h2.resolve_right (hpos _).ne', zero_smul]
  · have h1 := hZ.subset hz
    exact (hsign z h1.1 h1.2).trans_ne (hZ0 z hz)
  · have h1 := hZ.subset hz
    exact hsign z h1.1 h1.2

end EmbeddedContact
