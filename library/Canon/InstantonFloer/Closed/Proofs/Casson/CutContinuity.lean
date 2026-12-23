/-
Continuity of the chain maps of a family of cut complexes.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutAssembly
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.ConeContinuity

/-!
# Families of cut complexes

The chain map of a cut complex is given on the two pieces by its fields.  When these move
continuously in parameter and point together on their pieces and the finite complex moves
continuously, the chain map moves continuously in square mean.

## Main results

* `FarTopology.InstantonClosed.Casson.CutFields.continuous_coneData`: continuity.
-/

open Set Module InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {Q : Type*} [TopologicalSpace Q]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Jointly continuous values of a linear family at a continuously moving vector. -/
theorem continuousOn_apply_vector {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {W : Submodule ℝ (PairFields e)} {L : Q → F →ₗ[ℝ] W} {v : Q → F}
    (hv : Continuous v) {S : Set M}
    (hL : ∀ f, ContinuousOn (fun p : Q × M => (L p.1 f).1 p.2) (univ ×ˢ S)) :
    ContinuousOn (fun p : Q × M => (L p.1 (v p.1)).1 p.2) (univ ×ˢ S) := by
  set b := stdOrthonormalBasis ℝ F
  have h : ContinuousOn (fun p : Q × M => ∑ i, ⟪b i, v p.1⟫ • (L p.1 (b i)).1 p.2)
      (univ ×ˢ S) := continuousOn_finsetSum _ fun i _ =>
    ((continuous_const.inner (𝕜 := ℝ) (hv.comp continuous_fst)).continuousOn :
      ContinuousOn (fun p : Q × M => ⟪b i, v p.1⟫) (univ ×ˢ S)).smul (hL (b i))
  refine h.congr fun p _ => ?_
  conv_lhs => rw [← b.sum_repr' (v p.1)]
  let ev : PairFields e →ₗ[ℝ] imaginaryValues :=
    { toFun := fun u => u p.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  show ev ((L p.1 (∑ i, ⟪b i, v p.1⟫ • b i)).1) = _
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
  rfl

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Sums, differences and negatives of jointly continuous values. -/
theorem continuousOn_value_add_sub_neg {W : Submodule ℝ (PairFields e)} {u v : Q → W}
    {S : Set (Q × M)} (hu : ContinuousOn (fun p : Q × M => (u p.1).1 p.2) S)
    (hv : ContinuousOn (fun p : Q × M => (v p.1).1 p.2) S) :
    ContinuousOn (fun p : Q × M => (u p.1 + v p.1).1 p.2) S ∧
      ContinuousOn (fun p : Q × M => (u p.1 - v p.1).1 p.2) S ∧
      ContinuousOn (fun p : Q × M => (-u p.1).1 p.2) S :=
  ⟨hu.add hv, hu.sub hv, hu.neg⟩

omit [T2Space M] in
/-- Fields continuous in parameter and point on two pieces which cover move continuously. -/
theorem continuous_fields_of_pieces {W : Submodule ℝ (PairFields e)} {v : Q → W} {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {u w : Q → W}
    (eu : ∀ q, restrict W U (v q) = restrict W U (u q))
    (ew : ∀ q, restrict W V (v q) = restrict W V (w q))
    (hu : ContinuousOn (fun p : Q × M => (u p.1).1 p.2) (univ ×ˢ U))
    (hw : ContinuousOn (fun p : Q × M => (w p.1).1 p.2) (univ ×ˢ V)) : Continuous v := by
  refine continuous_induced_rng.2 (continuous_frameFields ?_)
  exact continuous_uncurry_of_pieces (v := fun q x => (v q).1 x) hU hV hUV
    (hu.congr fun p hp => restrict_eq_iff.1 (eu p.1) p.2 hp.2)
    (hw.congr fun p hp => restrict_eq_iff.1 (ew p.1) p.2 hp.2)

variable {F₀ F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]
  [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] [FiniteDimensional ℝ F₃]
  {P : PerturbationFamily e} {U V : Set M} {val : functionFields e →ₗ[ℝ] F₀}

omit [FiniteDimensional ℝ F₂] in
/-- The chain map of a cut complex on the two pieces. -/
theorem CutFields.restrict_coneData {π : P.Element} {A : Form M} {hA : A ∈ criticalSet P π}
    (c : CutFields hA U V val F₁ F₂ F₃) (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ)
    (hev : vanishing (functionFields e) (U ∩ V) ≤ LinearMap.ker val)
    (hPU : IsLocalOn (formHessian P π hA.1) U) (hPV : IsLocalOn (formHessian P π hA.1) V)
    (h : (c.cutData hU hV hcov hev hPU hPV).IsExact) :
    (∀ a, restrict (functionFields e) U ((CutData.coneData h).Φ₀ a) =
          restrict (functionFields e) U (c.gap (c.J a) - c.parU a) ∧
        restrict (functionFields e) V ((CutData.coneData h).Φ₀ a) =
          restrict (functionFields e) V (-c.parV a)) ∧
      (∀ f, restrict (formFields e) U ((CutData.coneData h).Φ₁ f) =
          restrict (formFields e) U (c.cut (c.D f) + gaugeEnd hA.1 (c.gap f) - c.velU f) ∧
        restrict (formFields e) V ((CutData.coneData h).Φ₁ f) =
          restrict (formFields e) V (-c.velV f)) ∧
      (∀ z, restrict (formFields e) U ((CutData.coneData h).Φ₂ z) =
          restrict (formFields e) U (formHessian P π hA.1 (c.cut z) - c.punct (c.R z)) ∧
        restrict (formFields e) V ((CutData.coneData h).Φ₂ z) = restrict (formFields e) V 0) ∧
      ∀ w, restrict (functionFields e) U ((CutData.coneData h).Φ₃ w) =
          restrict (functionFields e) U (-gaugeAdjoint hA.1 (c.punct w)) ∧
        restrict (functionFields e) V ((CutData.coneData h).Φ₃ w) =
          restrict (functionFields e) V 0 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h.exists_maps.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨fun a => ⟨(h₀ a).1.trans ?_, (h₀ a).2.trans ?_⟩,
    fun f => ⟨(h₁ f).1.trans ?_, (h₁ f).2.trans ?_⟩,
    fun z => ⟨(h₂ z).1.trans ?_, (h₂ z).2.trans ?_⟩,
    fun w => ⟨(h₃ w).1.trans ?_, (h₃ w).2.trans ?_⟩⟩ <;>
  simp [cutData]

/-- **The chain maps of a continuous family of cut complexes move continuously.** -/
theorem CutFields.continuous_coneData {π : Q → P.Element} {A : Q → Form M}
    {hA : ∀ q, A q ∈ criticalSet P (π q)} (c : ∀ q, CutFields (hA q) U V val F₁ F₂ F₃)
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ)
    (hev : vanishing (functionFields e) (U ∩ V) ≤ LinearMap.ker val)
    (hPU : ∀ q, IsLocalOn (formHessian P (π q) (hA q).1) U)
    (hPV : ∀ q, IsLocalOn (formHessian P (π q) (hA q).1) V)
    (h : ∀ q, ((c q).cutData hU hV hcov hev (hPU q) (hPV q)).IsExact)
    (hJ : ∀ a, Continuous fun q => (c q).J a) (hD : ∀ f, Continuous fun q => (c q).D f)
    (hR : ∀ z, Continuous fun q => (c q).R z)
    (hparU : ∀ a, ContinuousOn (fun p : Q × M => ((c p.1).parU a).1 p.2) (univ ×ˢ U))
    (hparV : ∀ a, ContinuousOn (fun p : Q × M => ((c p.1).parV a).1 p.2) (univ ×ˢ V))
    (hvelU : ∀ f, ContinuousOn (fun p : Q × M => ((c p.1).velU f).1 p.2) (univ ×ˢ U))
    (hvelV : ∀ f, ContinuousOn (fun p : Q × M => ((c p.1).velV f).1 p.2) (univ ×ˢ V))
    (hgap : ∀ f, ContinuousOn (fun p : Q × M => ((c p.1).gap f).1 p.2) (univ ×ˢ U))
    (hdgap : ∀ f, ContinuousOn (fun p : Q × M => (gaugeEnd (hA p.1).1 ((c p.1).gap f)).1 p.2)
      (univ ×ˢ U))
    (hcut : ∀ z, ContinuousOn (fun p : Q × M => ((c p.1).cut z).1 p.2) (univ ×ˢ U))
    (hPcut : ∀ z, ContinuousOn
      (fun p : Q × M => (formHessian P (π p.1) (hA p.1).1 ((c p.1).cut z)).1 p.2) (univ ×ˢ U))
    (hpunct : ∀ w, ContinuousOn (fun p : Q × M => ((c p.1).punct w).1 p.2) (univ ×ˢ U))
    (hδpunct : ∀ w, ContinuousOn
      (fun p : Q × M => (gaugeAdjoint (hA p.1).1 ((c p.1).punct w)).1 p.2) (univ ×ˢ U)) :
    (∀ a, Continuous fun q => (CutData.coneData (h q)).Φ₀ a) ∧
      (∀ f, Continuous fun q => (CutData.coneData (h q)).Φ₁ f) ∧
      (∀ z, Continuous fun q => (CutData.coneData (h q)).Φ₂ z) ∧
      ∀ w, Continuous fun q => (CutData.coneData (h q)).Φ₃ w := by
  have spec := fun q => (c q).restrict_coneData hU hV hcov hev (hPU q) (hPV q) (h q)
  have hgJ := fun a => continuousOn_apply_vector (L := fun q => (c q).gap) (hJ a) hgap
  have hcD := fun f => continuousOn_apply_vector (L := fun q => (c q).cut) (hD f) hcut
  have hpR := fun z => continuousOn_apply_vector (L := fun q => (c q).punct) (hR z) hpunct
  refine ⟨fun a => ?_, fun f => ?_, fun z => ?_, fun w => ?_⟩
  · have hu := (continuousOn_value_add_sub_neg (u := fun q => (c q).gap ((c q).J a))
      (v := fun q => (c q).parU a) (hgJ a) (hparU a)).2.1
    have hw := (continuousOn_value_add_sub_neg (u := fun q => (c q).parV a)
      (v := fun q => (c q).parV a) (hparV a) (hparV a)).2.2
    exact continuous_fields_of_pieces hU hV hcov
      (u := fun q => (c q).gap ((c q).J a) - (c q).parU a) (w := fun q => -(c q).parV a)
      (fun q => ((spec q).1 a).1) (fun q => ((spec q).1 a).2) hu hw
  · have hu₀ := (continuousOn_value_add_sub_neg (u := fun q => (c q).cut ((c q).D f))
      (v := fun q => gaugeEnd (hA q).1 ((c q).gap f)) (hcD f) (hdgap f)).1
    have hu := (continuousOn_value_add_sub_neg
      (u := fun q => (c q).cut ((c q).D f) + gaugeEnd (hA q).1 ((c q).gap f))
      (v := fun q => (c q).velU f) hu₀ (hvelU f)).2.1
    have hw := (continuousOn_value_add_sub_neg (u := fun q => (c q).velV f)
      (v := fun q => (c q).velV f) (hvelV f) (hvelV f)).2.2
    exact continuous_fields_of_pieces hU hV hcov
      (u := fun q => (c q).cut ((c q).D f) + gaugeEnd (hA q).1 ((c q).gap f) - (c q).velU f)
      (w := fun q => -(c q).velV f) (fun q => ((spec q).2.1 f).1) (fun q => ((spec q).2.1 f).2)
      hu hw
  · have hu := (continuousOn_value_add_sub_neg
      (u := fun q => formHessian P (π q) (hA q).1 ((c q).cut z))
      (v := fun q => (c q).punct ((c q).R z)) (hPcut z) (hpR z)).2.1
    exact continuous_fields_of_pieces hU hV hcov (fun q => ((spec q).2.2.1 z).1)
      (fun q => ((spec q).2.2.1 z).2) hu continuousOn_const
  · have hu := (continuousOn_value_add_sub_neg
      (u := fun q => gaugeAdjoint (hA q).1 ((c q).punct w))
      (v := fun q => gaugeAdjoint (hA q).1 ((c q).punct w)) (hδpunct w) (hδpunct w)).2.2
    exact continuous_fields_of_pieces hU hV hcov (fun q => ((spec q).2.2.2 w).1)
      (fun q => ((spec q).2.2.2 w).2) hu continuousOn_const

end FarTopology.InstantonClosed.Casson

end
