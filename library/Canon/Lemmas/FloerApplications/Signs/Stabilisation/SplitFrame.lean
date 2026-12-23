/-
Framings of the tori of a stabilised diagram that are products with two framed curves.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockOrientation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularChart
import Canon.Lemmas.FloerAnalysis.Stab.SplitChart
import Canon.Lemmas.FloerAnalysis.Stab.SplitTorus
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.EndAngles

/-!
# Framed tori of a stabilisation

Let the tori of a stabilised diagram be glued from those of the diagram and two curves that meet
once, each with a field of directions along it that coordinates straighten to the real unit, the
second field being `i` times the first at the crossing.  Framings of the tori of the diagram,
completed by the two fields and carried by the derivative of gluing, frame the new tori, and at
the generators the new angle is `-π/2`
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
§10).

## Main definitions

* `FarFloer.Signs.glueDeriv`: the derivative of gluing, the added component last.
* `FarFloer.Signs.IsFlatCrossing`: the tori are glued from two curves with straightened fields.

## Main results

* `FarFloer.Signs.IsFlatCrossing.exists_framedTori`: the product framings.
-/

open scoped Manifold ContDiff Topology
open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Signs

/-- The block of one component that multiplies by a number. -/
def scalarBlock (z : ℂ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  (z • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

@[simp] theorem scalarBlock_apply (z : ℂ) (w : Fin 1 → ℂ) : scalarBlock z w = z • w := rfl

section Rotation

variable {d : ℕ}

/-- The rotation of the new crossing. -/
theorem endRotation_crossAngle (s : ℝ) : TR.endRotation crossAngle s =
    scalarBlock (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I * s)) := by
  ext w i
  simp [TR.endRotation_apply, crossAngle, Subsingleton.elim i 0]

/-- The factor of the added component is `i` times the rotation of the new crossing. -/
theorem I_mul_exp_crossAngle (s : ℝ) :
    Complex.I * Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I * s) = Stab.turn s := by
  calc Complex.I * Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I * s)
      = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) *
          Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I * s) := by
        rw [Complex.exp_pi_div_two_mul_I]
    _ = Stab.turn s := ?_
  rw [← Complex.exp_add, Stab.turn]
  push_cast
  ring_nf

/-- A block map with bijective blocks is bijective. -/
theorem bijective_blockMap {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} (hA : Function.Bijective A) (hB : Function.Bijective B) :
    Function.Bijective (blockMap (lastSplitting d) A B) := by
  refine ⟨fun v w h => ?_, fun z => ?_⟩
  · have h1 : A ((lastSplitting d).fst v) = A ((lastSplitting d).fst w) := by
      simpa using congrArg (lastSplitting d).fst h
    have h2 : B ((lastSplitting d).snd v) = B ((lastSplitting d).snd w) := by
      simpa using congrArg (lastSplitting d).snd h
    rw [← (lastSplitting d).inl_add_inr v, hA.1 h1, hB.1 h2, (lastSplitting d).inl_add_inr]
  · obtain ⟨a, ha⟩ := hA.2 ((lastSplitting d).fst z)
    obtain ⟨b, hb⟩ := hB.2 ((lastSplitting d).snd z)
    exact ⟨(lastSplitting d).inl a + (lastSplitting d).inr b, by simp [ha, hb]⟩

/-- The first component commutes with `i`. -/
theorem fst_lastSplitting_smul_I (v : Fin (d + 1) → ℂ) :
    (lastSplitting d).fst (Complex.I • v) = Complex.I • (lastSplitting d).fst v :=
  map_smul ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin 1 → ℂ)).comp
    (lastSplitting d).equiv.symm.toContinuousLinearMap) Complex.I v

/-- The second component commutes with `i`. -/
theorem snd_lastSplitting_smul_I (v : Fin (d + 1) → ℂ) :
    (lastSplitting d).snd (Complex.I • v) = Complex.I • (lastSplitting d).snd v :=
  map_smul ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin 1 → ℂ)).comp
    (lastSplitting d).equiv.symm.toContinuousLinearMap) Complex.I v

/-- Block maps with complex linear blocks commute with `i`. -/
theorem blockMap_smul_I {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hA : ∀ v, A (Complex.I • v) = Complex.I • A v) (hB : ∀ v, B (Complex.I • v) = Complex.I • B v)
    (v : Fin (d + 1) → ℂ) : blockMap (lastSplitting d) A B (Complex.I • v) =
      Complex.I • blockMap (lastSplitting d) A B v := by
  rw [← (lastSplitting d).inl_add_inr (Complex.I • blockMap (lastSplitting d) A B v),
    ← (lastSplitting d).inl_add_inr (blockMap (lastSplitting d) A B (Complex.I • v))]
  simp [fst_lastSplitting_smul_I, snd_lastSplitting_smul_I, hA, hB]

/-- `i` times a number times the rotation of the new crossing, at the time `1`, is the number. -/
theorem scalarBlock_endRotation (z : ℂ) (w : Fin 1 → ℂ) :
    scalarBlock (Complex.I * z) (TR.endRotation crossAngle 1 w) = scalarBlock z w := by
  rw [endRotation_crossAngle, scalarBlock_apply, scalarBlock_apply, scalarBlock_apply, smul_smul,
    mul_comm Complex.I z, mul_assoc, I_mul_exp_crossAngle, Stab.turn_one, mul_one]

end Rotation

/-- Frames that extend smoothly near each point of a set are smooth along smooth curves in it. -/
theorem contMDiffOn_frame_of_extendsLocallyAlong {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {T : Set X}
    {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hT : ExtendsLocallyAlong T frame) {γ : ℝ → X}
    {s : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ s) (hmem : MapsTo γ s T)
    (v : Fin d → ℂ) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun t => (⟨γ t, frame (γ t) v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) s := by
  intro t₀ ht₀
  obtain ⟨O, hO, hx₀O, hOs, f, hf, hfz⟩ := hT _ (hmem ht₀)
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨hγ t₀ ht₀, contMDiffWithinAt_iff_contDiffWithinAt.2 ?_⟩
  have hopen : IsOpen (extChartAt 𝓘(ℝ, Fin d → ℂ) (γ t₀) '' O) := by
    rw [extChartAt_source] at hOs
    simpa using (chartAt (Fin d → ℂ) (γ t₀)).isOpen_image_of_subset_source hO hOs
  have h1 : ContDiffWithinAt ℝ ∞ (fun t => extChartAt 𝓘(ℝ, Fin d → ℂ) (γ t₀) (γ t)) s t₀ :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      (contMDiffAt_extChartAt.comp_contMDiffWithinAt t₀ (hγ t₀ ht₀))
  refine (((hf.contDiffAt (hopen.mem_nhds ⟨γ t₀, hx₀O, rfl⟩)).comp_contDiffWithinAt t₀ h1).clm_apply
      (contDiffWithinAt_const (c := v))).congr_of_eventuallyEq_of_mem ?_ ht₀
  filter_upwards [(hγ.continuousOn t₀ ht₀).preimage_mem_nhdsWithin (hO.mem_nhds hx₀O),
    self_mem_nhdsWithin] with t htO hts
  show (trivializationAt _ _ _ _).2 = _
  rw [trivializationAt_snd_eq (hOs htO)]
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v) (hfz _ ⟨hmem hts, htO⟩)

section Surfaces

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- The derivative of gluing, the added component last. -/
def glueDeriv (e : OpenPartialHomeomorph S S') (q : SymmetricProductSpace S d × S') :
    (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q :
      ((Fin d → ℂ) × ℂ) →L[ℝ] (Fin (d + 1) → ℂ)).comp
    ((lastSplitting d).fst.prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).comp (lastSplitting d).snd))

/-- The derivative of gluing at a pair of vectors. -/
theorem glueDeriv_apply (e : OpenPartialHomeomorph S S') (q : SymmetricProductSpace S d × S')
    (v : Fin (d + 1) → ℂ) :
    glueDeriv e q v = (show Fin (d + 1) → ℂ from
      mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q
        (((lastSplitting d).fst v, (lastSplitting d).snd v 0) : (Fin d → ℂ) × ℂ)) :=
  rfl

/-- The tori are glued from those of the families and two curves that meet once, along which
`ξ` and `η` are directions: coordinates make the curve real and the direction the unit, and at
the crossing `η` is `i ξ`. -/
structure IsFlatCrossing (e : OpenPartialHomeomorph S S') (W A B : Set S') (c : S')
    (a b : Fin d → Set S) (Tα Tβ : Set (SymmetricProductSpace S' (d + 1))) (ξ η : S' → ℂ) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  isOpen : IsOpen W
  disjoint : Disjoint e.target W
  lower_new : A ⊆ W
  upper_new : B ⊆ W
  inter_eq : A ∩ B = {c}
  lower_source : ∀ i, a i ⊆ e.source
  upper_source : ∀ i, b i ⊆ e.source
  torus_lower : Tα = torus (Fin.cons A fun i => e '' a i)
  torus_upper : Tβ = torus (Fin.cons B fun i => e '' b i)
  cross : η c = Complex.I * ξ c
  flat_lower : ∀ p ∈ A, ∃ ψ : OpenPartialHomeomorph S' ℂ, p ∈ ψ.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
    (∀ q ∈ ψ.source ∩ A, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
    ∀ q ∈ ψ.source, q ∈ A ↔ (ψ q).im = 0
  flat_upper : ∀ p ∈ B, ∃ ψ : OpenPartialHomeomorph S' ℂ, p ∈ ψ.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
    (∀ q ∈ ψ.source ∩ B, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (η q * v : ℂ) = v) ∧
    ∀ q ∈ ψ.source, q ∈ B ↔ (ψ q).im = 0

section Glue

variable {e : OpenPartialHomeomorph S S'} {W : Set S'}
  (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
  (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)

include he hes

/-- The derivative of gluing commutes with `i`. -/
theorem glueDeriv_smul_I {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W)
    (v : Fin (d + 1) → ℂ) : glueDeriv e q (Complex.I • v) = Complex.I • glueDeriv e q v := by
  rw [glueDeriv_apply, glueDeriv_apply, fst_lastSplitting_smul_I, snd_lastSplitting_smul_I,
    Pi.smul_apply, smul_eq_mul]
  exact mfderiv_gluePoint_smul_I he hes hq _ _

/-- The derivative of gluing is bijective. -/
theorem bijective_glueDeriv (hd : Disjoint e.target W) {q : SymmetricProductSpace S d × S'}
    (hq : q ∈ piece d e W) : Function.Bijective (glueDeriv e q) := by
  refine (bijective_mfderiv_gluePoint he hes hd hq).comp (f := fun v =>
    (((lastSplitting d).fst v, (lastSplitting d).snd v 0) : (Fin d → ℂ) × ℂ))
    ⟨fun v w h => ?_, fun z => ⟨(lastSplitting d).inl z.1 +
      (lastSplitting d).inr (fun _ => z.2), by simp⟩⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [← (lastSplitting d).inl_add_inr v, h1,
    show (lastSplitting d).snd v = (lastSplitting d).snd w from
      funext fun i => by rw [Subsingleton.elim i 0]; exact h2,
    (lastSplitting d).inl_add_inr]

/-- **Gluing in coordinates.**  Near a point of the product piece gluing is, in coordinates, a
smooth map whose derivative is the derivative of gluing. -/
theorem exists_glueCoord (hW : IsOpen W) {q₀ : SymmetricProductSpace S d × S'}
    (hq₀ : q₀ ∈ piece d e W) {ψ : OpenPartialHomeomorph S' ℂ} (hψ₀ : q₀.2 ∈ ψ.source)
    (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target) :
    ∃ (U : Set ((Fin d → ℂ) × ℂ)) (G : (Fin d → ℂ) × ℂ → Fin (d + 1) → ℂ)
      (N : Set (SymmetricProductSpace S d × S')),
      IsOpen U ∧ ContDiffOn ℝ ∞ G U ∧ IsOpen N ∧ q₀ ∈ N ∧ N ⊆ piece d e W ∧
      ∀ q ∈ N, q.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) q₀.1).source ∧ q.2 ∈ ψ.source ∧
        (extChartAt 𝓘(ℝ, Fin d → ℂ) q₀.1 q.1, ψ q.2) ∈ U ∧
        gluePoint e q ∈ (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint e q₀)).source ∧
        G (extChartAt 𝓘(ℝ, Fin d → ℂ) q₀.1 q.1, ψ q.2) =
          extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint e q₀) (gluePoint e q) ∧
        ∀ (u : Fin d → ℂ) (v : ℂ),
          chartDeriv (gluePoint e q₀) (gluePoint e q)
            (show Fin (d + 1) → ℂ from mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
              𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q ((u, v) : (Fin d → ℂ) × ℂ)) =
          fderiv ℝ G (extChartAt 𝓘(ℝ, Fin d → ℂ) q₀.1 q.1, ψ q.2)
            (chartDeriv q₀.1 q.1 u, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q.2 v)) := by
  set χ := chartAt (Fin d → ℂ) q₀.1
  set χ' := chartAt (Fin (d + 1) → ℂ) (gluePoint e q₀)
  have hg : ContinuousOn (gluePoint (d := d) e) (piece d e W) := fun q hq =>
    (contMDiffAt_gluePoint he hes hq).continuousAt.continuousWithinAt
  set N := piece d e W ∩ gluePoint e ⁻¹' χ'.source ∩ χ.source ×ˢ ψ.source with hN
  have hNo : IsOpen N := (hg.isOpen_inter_preimage (isOpen_piece hW) χ'.open_source).inter
    (χ.open_source.prod ψ.open_source)
  set U := (χ.prod ψ) '' N with hUdef
  have hUo : IsOpen U := (χ.prod ψ).isOpen_image_of_subset_source hNo inter_subset_right
  set G : (Fin d → ℂ) × ℂ → Fin (d + 1) → ℂ := fun z =>
    extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint e q₀) (gluePoint e (χ.symm z.1, ψ.symm z.2))
    with hG
  have hmem : ∀ q ∈ N, gluePoint e q ∈ χ'.source := fun q hq => hq.1.2
  have hsymm : ∀ q ∈ N, (χ.symm (χ q.1), ψ.symm (ψ q.2)) = q := fun q hq =>
    Prod.ext (χ.left_inv hq.2.1) (ψ.left_inv hq.2.2)
  have hpair : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, (Fin d → ℂ) × ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : (Fin d → ℂ) × ℂ => (χ.symm z.1, ψ.symm z.2)) z := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : ContMDiffAt 𝓘(ℝ, (Fin d → ℂ) × ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
        (fun z : (Fin d → ℂ) × ℂ => χ.symm z.1) (χ q.1, ψ q.2) :=
      ContMDiffAt.comp (g := χ.symm) (f := fun z : (Fin d → ℂ) × ℂ => z.1) (χ q.1, ψ q.2)
        ((contMDiffOn_chart_symm (x := q₀.1)).contMDiffAt
          (χ.open_target.mem_nhds (χ.map_source hq.2.1)))
        contDiff_fst.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, (Fin d → ℂ) × ℂ) 𝓘(ℝ, ℂ) ∞
        (fun z : (Fin d → ℂ) × ℂ => ψ.symm z.2) (χ q.1, ψ q.2) :=
      ContMDiffAt.comp (g := ψ.symm) (f := fun z : (Fin d → ℂ) × ℂ => z.2) (χ q.1, ψ q.2)
        (hψ'.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hq.2.2)))
        contDiff_snd.contMDiff.contMDiffAt
    exact h1.prodMk h2
  have hGat : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, (Fin d → ℂ) × ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ G z := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := id hz
    have e1 : (χ.symm ((χ.prod ψ) q).1, ψ.symm ((χ.prod ψ) q).2) = q := hsymm q hq
    have hg₁ : ContMDiffAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
        (gluePoint (d := d) e) (χ.symm ((χ.prod ψ) q).1, ψ.symm ((χ.prod ψ) q).2) := by
      rw [e1]
      exact contMDiffAt_gluePoint he hes hq.1.1
    have hg₂ : ContMDiffAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
        (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint e q₀))
        (gluePoint e (χ.symm ((χ.prod ψ) q).1, ψ.symm ((χ.prod ψ) q).2)) := by
      rw [e1]
      exact contMDiffAt_extChartAt' (hmem q hq)
    exact hg₂.comp (g := extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint e q₀))
      (f := fun z : (Fin d → ℂ) × ℂ => gluePoint e (χ.symm z.1, ψ.symm z.2)) _
      (hg₁.comp (g := gluePoint (d := d) e)
        (f := fun z : (Fin d → ℂ) × ℂ => (χ.symm z.1, ψ.symm z.2)) _ (hpair _ hz))
  refine ⟨U, G, N, hUo, fun z hz => (contMDiffAt_iff_contDiffAt.1 (hGat z hz)).contDiffWithinAt,
    hNo, ⟨⟨hq₀, mem_chart_source (Fin (d + 1) → ℂ) (gluePoint e q₀)⟩,
      mem_chart_source (Fin d → ℂ) q₀.1, hψ₀⟩,
    fun q hq => hq.1.1, fun q hq => ?_⟩
  refine ⟨by rw [extChartAt_source]; exact hq.2.1, hq.2.2, ⟨q, hq, by simp [χ]⟩,
    by rw [extChartAt_source]; exact hmem q hq, ?_, fun u v => ?_⟩
  · show extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint e q₀) _ = _
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    rw [hsymm q hq]
  set z : (Fin d → ℂ) × ℂ := (χ q.1, ψ q.2)
  show chartDeriv _ _ _ = fderiv ℝ G z _
  have hχd : χ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) := mdifferentiable_chart q₀.1
  have hψd : ψ.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨hψ.mdifferentiableOn (by simp), hψ'.mdifferentiableOn (by simp)⟩
  set K₁ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ.symm z.1
  set K₂ : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm z.2
  have h1 : HasMFDerivAt 𝓘(ℝ, (Fin d → ℂ) × ℂ) 𝓘(ℝ, Fin d → ℂ)
      (fun z : (Fin d → ℂ) × ℂ => χ.symm z.1) z
      (K₁.comp (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ)) :=
    HasMFDerivAt.comp z (hχd.mdifferentiableAt_symm (χ.map_source hq.2.1)).hasMFDerivAt
      hasFDerivAt_fst.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, (Fin d → ℂ) × ℂ) 𝓘(ℝ, ℂ)
      (fun z : (Fin d → ℂ) × ℂ => ψ.symm z.2) z
      (K₂.comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ)) :=
    HasMFDerivAt.comp z (hψd.mdifferentiableAt_symm (ψ.map_source hq.2.2)).hasMFDerivAt
      hasFDerivAt_snd.hasMFDerivAt
  have hq' : (χ.symm z.1, ψ.symm z.2) = q := hsymm q hq
  have hg' : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (gluePoint (d := d) e) (χ.symm z.1, ψ.symm z.2)
      (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q) :=
    hq'.symm ▸ ((contMDiffAt_gluePoint he hes hq.1.1).mdifferentiableAt (by simp)).hasMFDerivAt
  have he' : HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint e q₀)) (gluePoint e (χ.symm z.1, ψ.symm z.2))
      (chartDeriv (gluePoint e q₀) (gluePoint e q)) :=
    hq'.symm ▸ (mdifferentiableAt_extChartAt (hmem q hq)).hasMFDerivAt
  let Dg : ((Fin d → ℂ) × ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
    mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q
  let L : ((Fin d → ℂ) × ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
    (chartDeriv (gluePoint e q₀) (gluePoint e q)).comp
      (Dg.comp ((K₁.comp (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ)).prod
        (K₂.comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ))))
  have hc := HasMFDerivAt.comp (f := fun y : (Fin d → ℂ) × ℂ => (χ.symm y.1, ψ.symm y.2)) z hg'
    (h1.prodMk h2)
  have hGd : HasFDerivAt G L z := hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp z he' hc)
  rw [hGd.fderiv]
  refine congrArg (fun w => chartDeriv (gluePoint e q₀) (gluePoint e q)
    (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q w))
    (Prod.ext (α := Fin d → ℂ) (β := ℂ) ?_ ?_)
  · have h := DFunLike.congr_fun (hχd.symm_comp_deriv hq.2.1) u
    exact h.symm
  · exact (DFunLike.congr_fun (hψd.symm_comp_deriv hq.2.2) v).symm

variable {A : Set S'} {ξ : S' → ℂ} {a : Fin d → Set S} {T : Set (SymmetricProductSpace S' (d + 1))}

/-- **The tangent vectors of a glued torus** are the images of those of the torus and of the
multiples of the direction along the curve. -/
theorem image_glueDeriv_blockMap (hW : IsOpen W) (hd : Disjoint e.target W) (hAW : A ⊆ W)
    (ha : ∀ i, a i ⊆ e.source) (hT : T = torus (Fin.cons A fun i => e '' a i))
    {x : SymmetricProductSpace S d} {G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : G '' realVectors d = tangentVectors (torus a) x) (hx : x ∈ torus a) {p : S'} (hp : p ∈ A)
    {ψ : OpenPartialHomeomorph S' ℂ} (hψ₀ : p ∈ ψ.source)
    (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target)
    (hψd : ∀ q ∈ ψ.source ∩ A, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v)
    (hψA : ∀ q ∈ ψ.source, q ∈ A ↔ (ψ q).im = 0) :
    ((glueDeriv e (x, p)).comp (blockMap (lastSplitting d) G (scalarBlock (ξ p)))) ''
      realVectors (d + 1) = tangentVectors T (gluePoint e (x, p)) := by
  have hpiece : ∀ {x' : SymmetricProductSpace S d} {p' : S'}, x' ∈ torus a → p' ∈ A →
      (x', p') ∈ piece d e W := fun hx' hp' => mem_piece_of_mem_torus ha hx' (hAW hp')
  have hψsd : ψ.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨hψ.mdifferentiableOn (by simp), hψ'.mdifferentiableOn (by simp)⟩
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv1, hv2⟩ := (lastSplitting d).fst_snd_mem_realVectors hv
    obtain ⟨c₁, hc₁, hc₁T, hc₁0, hc₁v⟩ : G ((lastSplitting d).fst v) ∈ tangentVectors (torus a) x :=
      hG ▸ mem_image_of_mem _ hv1
    set r : ℝ := ((lastSplitting d).snd v 0).re
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ψ.open_target _ (ψ.map_source hψ₀)
    set ε : ℝ := δ / (|r| + 1) with hε
    have hε0 : 0 < ε := div_pos hδ (by positivity)
    set l : ℝ → ℂ := fun t => ψ p + ((ε * Real.sin (t / ε) * r : ℝ) : ℂ) with hl
    have hlt : ∀ t, l t ∈ ψ.target := fun t => hball (by
      rw [mem_ball_iff_norm, hl, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hε0]
      calc ε * |Real.sin (t / ε)| * |r| ≤ ε * 1 * |r| := by
            gcongr
            exact Real.abs_sin_le_one _
        _ = δ * |r| / (|r| + 1) := by rw [hε]; ring
        _ < δ := by
            rw [div_lt_iff₀ (by positivity)]
            nlinarith)
    have hls : ContDiff ℝ ∞ l := contDiff_const.add (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const ε))).mul
        contDiff_const))
    have hld : HasDerivAt l (r : ℂ) 0 := by
      have hs : HasDerivAt (fun t : ℝ => ε * Real.sin (t / ε) * r) r 0 := by
        simpa [hε0.ne'] using
          ((((hasDerivAt_id (0 : ℝ)).div_const ε).sin).const_mul ε).mul_const r
      exact hs.ofReal_comp.const_add _
    have hl0 : l 0 = ψ p := by simp [hl]
    set c₂ : ℝ → S' := fun t => ψ.symm (l t)
    have hc₂A : ∀ t, c₂ t ∈ A := fun t => by
      refine (hψA _ (ψ.map_target (hlt t))).2 ?_
      have hp0 := (hψA p hψ₀).1 hp
      rw [ψ.right_inv (hlt t), hl, Complex.add_im, Complex.ofReal_im, hp0, add_zero]
    have hc₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ c₂ := fun t =>
      (hψ'.contMDiffAt (ψ.open_target.mem_nhds (hlt t))).comp t hls.contMDiff.contMDiffAt
    refine ⟨fun t => gluePoint e (c₁ t, c₂ t), fun t => ?_, ?_, ?_, ?_⟩
    · exact ContMDiffAt.comp (g := gluePoint (d := d) e) (f := fun t => (c₁ t, c₂ t)) t
        (contMDiffAt_gluePoint he hes (hpiece (hc₁T (mem_range_self t)) (hc₂A t)))
        ((hc₁ t).prodMk (hc₂ t))
    · rintro _ ⟨t, rfl⟩
      rw [hT, torus_cons]
      exact mem_image_of_mem _ ⟨hc₁T (mem_range_self t), hc₂A t⟩
    · simp [c₂, hc₁0, hl0, ψ.left_inv hψ₀]
    · have hgd := ((contMDiffAt_gluePoint he hes (W := W) (q := (x, p))
        (hpiece hx hp)).mdifferentiableAt (by simp)).hasMFDerivAt
      have hc₂0 : c₂ 0 = p := by simp [c₂, hl0, ψ.left_inv hψ₀]
      have hpair : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
          (fun t => (c₁ t, c₂ t)) 0
          ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c₁ 0).prod (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c₂ 0)) :=
        ((hc₁ 0).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
          ((hc₂ 0).mdifferentiableAt (by simp)).hasMFDerivAt
      have hgd' : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
          (gluePoint (d := d) e) ((fun t => (c₁ t, c₂ t)) 0)
          (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e)
            (x, p)) := by
        rw [show (fun t => (c₁ t, c₂ t)) 0 = (x, p) from Prod.ext hc₁0 hc₂0]
        exact hgd
      have hcomp := HasMFDerivAt.comp (0 : ℝ) hgd' hpair
      rw [show (fun t => gluePoint e (c₁ t, c₂ t)) = gluePoint (d := d) e ∘ fun t => (c₁ t, c₂ t)
        from rfl, hcomp.mfderiv]
      have hsymm : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ p) v = (ξ p * v : ℂ) := fun v => by
        have h := DFunLike.congr_fun (hψsd.symm_comp_deriv hψ₀) (ξ p * v : ℂ)
        refine Eq.trans ?_ h
        exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ p)) (hψd p ⟨hψ₀, hp⟩ v)).symm
      have hv₂ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c₂ 0 (1 : ℝ) = (ξ p * (r : ℂ) : ℂ) := by
        have h := HasMFDerivAt.comp (0 : ℝ) (show HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (l 0)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (l 0)) from
          (hψsd.mdifferentiableAt_symm (hlt 0)).hasMFDerivAt) hld.hasFDerivAt.hasMFDerivAt
        rw [show c₂ = ψ.symm ∘ l from rfl, h.mfderiv, hl0]
        refine Eq.trans ?_ (hsymm (r : ℂ))
        exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ p)) (one_smul ℝ (r : ℂ))
      simp only [ContinuousLinearMap.comp_apply, glueDeriv_apply, fst_blockMap, snd_blockMap]
      refine congrArg (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (gluePoint (d := d) e) (x, p)) (Prod.ext hc₁v (hv₂.trans ?_))
      show ξ p * (r : ℂ) = ξ p * (lastSplitting d).snd v 0
      rw [show (lastSplitting d).snd v 0 = (r : ℂ) from Complex.ext rfl (by simp [hv2 0])]
  · rintro ⟨γ, hγ, hγT, hγ0, rfl⟩
    set σ := splitChart (d := d) e hW hd
    have hmem : ∀ t, ∃ x' ∈ torus a, ∃ p' ∈ A, γ t = gluePoint e (x', p') ∧
        σ.symm (γ t) = (x', p') ∧ γ t ∈ σ.target := fun t => by
      obtain ⟨⟨x', p'⟩, ⟨hx', hp'⟩, he'⟩ :=
        (show γ t ∈ gluePoint e '' (torus a ×ˢ A) from torus_cons a A ▸ hT ▸ hγT (mem_range_self t))
      have hs : (x', p') ∈ σ.source := by
        rw [splitChart_source]
        exact hpiece hx' hp'
      exact ⟨x', hx', p', hp', he'.symm, by rw [← he']; exact σ.left_inv hs,
        he' ▸ σ.map_source hs⟩
    set δ : ℝ → SymmetricProductSpace S d × S' := fun t => σ.symm (γ t)
    have hδ : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ δ := fun t => by
      obtain ⟨-, -, -, -, -, -, htt⟩ := hmem t
      exact ((contMDiffOn_splitChart_symm e hW hd he hes).contMDiffAt
        (σ.open_target.mem_nhds htt)).comp t (hγ t)
    have hδ0 : δ 0 = (x, p) := by
      show σ.symm (γ 0) = _
      rw [hγ0, ← coe_splitChart e hW hd]
      exact σ.left_inv (by rw [splitChart_source]; exact hpiece hx hp)
    have hδT : ∀ t, (δ t).1 ∈ torus a ∧ (δ t).2 ∈ A := fun t => by
      obtain ⟨x', hx', p', hp', -, he', -⟩ := hmem t
      rw [show δ t = (x', p') from he']
      exact ⟨hx', hp'⟩
    have hγδ : γ = gluePoint (d := d) e ∘ δ := funext fun t => by
      obtain ⟨x', -, p', -, he', hs', -⟩ := hmem t
      rw [Function.comp_apply, show δ t = (x', p') from hs', he']
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t => (δ t).1) 0
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t => (δ t).1) 0) :=
      ((contMDiff_fst.comp hδ).mdifferentiable (by simp) 0).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => (δ t).2) 0
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => (δ t).2) 0) :=
      ((contMDiff_snd.comp hδ).mdifferentiable (by simp) 0).hasMFDerivAt
    set v₁ : Fin d → ℂ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t => (δ t).1) 0 (1 : ℝ)
    set v₂ : ℂ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => (δ t).2) 0 (1 : ℝ) with hv₂def
    obtain ⟨u, hu, hGu⟩ : v₁ ∈ G '' realVectors d :=
      hG.symm ▸ ⟨fun t => (δ t).1, contMDiff_fst.comp hδ, range_subset_iff.2 fun t => (hδT t).1,
        by simp [hδ0], rfl⟩
    have hξ : ξ p ≠ 0 := fun h => one_ne_zero (α := ℂ) ((hψd p ⟨hψ₀, hp⟩ (1 : ℂ)).symm.trans (by
      rw [h, zero_mul]
      exact map_zero _))
    have hv₂ : (v₂ / ξ p).im = 0 := by
      have hp' : (δ 0).2 = p := by rw [hδ0]
      set f : ℝ → ℂ := ψ ∘ fun t => (δ t).2
      have hf : HasDerivAt f (v₂ / ξ p) 0 := by
        have h := HasMFDerivAt.comp (0 : ℝ) (show HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ((δ 0).2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ((δ 0).2)) from
            (hψsd.mdifferentiableAt (hp'.symm ▸ hψ₀)).hasMFDerivAt) h2
        let L : ℝ →L[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ((δ 0).2)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => (δ t).2) 0)
        have h' : HasFDerivAt f L 0 := hasMFDerivAt_iff_hasFDerivAt.1 h
        refine h'.hasDerivAt.congr_deriv ?_
        show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ((δ 0).2) v₂ = v₂ / ξ p
        rw [hp']
        conv_lhs => rw [show v₂ = ξ p * (v₂ / ξ p) by field_simp]
        exact hψd p ⟨hψ₀, hp⟩ _
      have hz : (fun t => (f t).im) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        have hcont : ContinuousAt (fun t => (δ t).2) 0 :=
          (contMDiff_snd.comp hδ).continuous.continuousAt
        filter_upwards [hcont.preimage_mem_nhds
          (ψ.open_source.mem_nhds (hp'.symm ▸ hψ₀))] with t ht
        exact (hψA _ ht).1 (hδT t).2
      exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf).congr_of_eventuallyEq
        hz.symm).unique (hasDerivAt_const _ _)
    refine ⟨(lastSplitting d).inl u + (lastSplitting d).inr (fun _ => v₂ / ξ p), ?_, ?_⟩
    · intro k
      have h1' := (lastSplitting d).inl_mem_realVectors hu k
      have h2' := (lastSplitting d).inr_mem_realVectors (w := fun _ => v₂ / ξ p) (fun _ => hv₂) k
      simp [h1', h2']
    · have hgd : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
          (gluePoint (d := d) e) (δ 0)
          (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e)
            (x, p)) := by
        rw [hδ0]
        exact ((contMDiffAt_gluePoint he hes (W := W) (q := (x, p))
          (hpiece hx hp)).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [hγδ, (HasMFDerivAt.comp (0 : ℝ) hgd (h1.prodMk h2)).mfderiv]
      have hξv : ξ p * (v₂ / ξ p) = v₂ := by field_simp
      simp only [ContinuousLinearMap.comp_apply, glueDeriv_apply, fst_blockMap, snd_blockMap,
        (lastSplitting d).fst.map_add, (lastSplitting d).snd.map_add, FibreSplitting.fst_inl,
        FibreSplitting.fst_inr, FibreSplitting.snd_inl, FibreSplitting.snd_inr, add_zero, zero_add]
      refine congrArg (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (gluePoint (d := d) e) (x, p)) ?_
      exact Prod.ext (α := Fin d → ℂ) (β := ℂ) hGu hξv

/-- A frame completed by a field of directions and carried by the derivative of gluing. -/
def gluedFrame (e : OpenPartialHomeomorph S S') (W : Set S') (hW : IsOpen W)
    (hd : Disjoint e.target W) (ξ : S' → ℂ)
    (frame : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (y : SymmetricProductSpace S' (d + 1)) : (Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ) :=
  IndexBridge.toComplex ((glueDeriv e ((splitChart (d := d) e hW hd).symm y)).comp
    (blockMap (lastSplitting d)
      ((frame ((splitChart (d := d) e hW hd).symm y).1).restrictScalars ℝ)
      (scalarBlock (ξ ((splitChart (d := d) e hW hd).symm y).2))))

/-- The glued frame at a glued point. -/
theorem gluedFrame_gluePoint (hW : IsOpen W) (hd : Disjoint e.target W)
    (frame : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W) (v : Fin (d + 1) → ℂ) :
    gluedFrame e W hW hd ξ frame (gluePoint e q) v =
      glueDeriv e q (blockMap (lastSplitting d) ((frame q.1).restrictScalars ℝ)
        (scalarBlock (ξ q.2)) v) := by
  have hs : (splitChart (d := d) e hW hd).symm (gluePoint e q) = q := by
    rw [← coe_splitChart e hW hd]
    exact (splitChart (d := d) e hW hd).left_inv (by rw [splitChart_source]; exact hq)
  rw [gluedFrame, hs, IndexBridge.toComplex_apply fun w => ?_]
  · rfl
  · simp only [ContinuousLinearMap.comp_apply]
    rw [blockMap_smul_I (fun u => map_smul (frame q.1) Complex.I u) fun u => ?_,
      glueDeriv_smul_I he hes hq]
    simp [smul_comm Complex.I (ξ q.2) u]

/-- **Glued frames.**  A frame of a torus that extends locally gives, completed along a curve
with straightened directions, one of the glued torus. -/
theorem gluedFrame_spec (hW : IsOpen W) (hd : Disjoint e.target W) (hAW : A ⊆ W)
    (ha : ∀ i, a i ⊆ e.source) (hT : T = torus (Fin.cons A fun i => e '' a i))
    (hflat : ∀ p ∈ A, ∃ ψ : OpenPartialHomeomorph S' ℂ, p ∈ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source ∩ A, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
      ∀ q ∈ ψ.source, q ∈ A ↔ (ψ q).im = 0)
    {frame : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hbij : ∀ x ∈ torus a, Function.Bijective (frame x))
    (himg : ∀ x ∈ torus a, frame x '' realVectors d = tangentVectors (torus a) x)
    (hext : ExtendsLocallyAlong (torus a) frame) :
    (∀ y ∈ T, Function.Bijective (gluedFrame e W hW hd ξ frame y) ∧
      gluedFrame e W hW hd ξ frame y '' realVectors (d + 1) = tangentVectors T y) ∧
      ExtendsLocallyAlong T (gluedFrame e W hW hd ξ frame) := by
  set σ := splitChart (d := d) e hW hd
  have hmem : ∀ y ∈ T, ∃ x ∈ torus a, ∃ p ∈ A, (x, p) ∈ piece d e W ∧ gluePoint e (x, p) = y :=
    fun y hy => by
      rw [hT, torus_cons] at hy
      obtain ⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩ := hy
      exact ⟨x, hx, p, hp, mem_piece_of_mem_torus ha hx (hAW hp), rfl⟩
  refine ⟨fun y hy => ?_, fun y₀ hy₀ => ?_⟩
  · obtain ⟨x, hx, p, hp, hq, rfl⟩ := hmem y hy
    have hv := gluedFrame_gluePoint (ξ := ξ) he hes hW hd frame hq
    refine ⟨?_, ?_⟩
    · rw [funext hv]
      refine (bijective_glueDeriv he hes hd hq).comp (bijective_blockMap (hbij x hx) ?_)
      obtain ⟨ψ, hψ₀, -, -, hψd, -⟩ := hflat p hp
      have hξ : ξ p ≠ 0 := fun h => one_ne_zero (α := ℂ)
        ((hψd p ⟨hψ₀, hp⟩ (1 : ℂ)).symm.trans (by
        rw [h, zero_mul]
        exact map_zero _))
      exact ⟨fun u w h => smul_right_injective _ hξ h,
        fun w => ⟨(ξ p)⁻¹ • w, by simp [smul_smul, hξ]⟩⟩
    · obtain ⟨ψ, hψ₀, hψ, hψ', hψd, hψA⟩ := hflat p hp
      rw [funext hv]
      exact image_glueDeriv_blockMap he hes hW hd hAW ha hT (G := (frame x).restrictScalars ℝ)
        (himg x hx) hx hp hψ₀ hψ hψ' hψd hψA
  obtain ⟨x₀, hx₀, p₀, hp₀, hq₀, rfl⟩ := hmem y₀ hy₀
  obtain ⟨O, hO, hx₀O, hOs, f, hf, hfz⟩ := hext x₀ hx₀
  obtain ⟨ψ, hψ₀, hψ, hψ', hψd, hψA⟩ := hflat p₀ hp₀
  obtain ⟨U, G, N, hUo, hGc, hN, hqN, hNpiece, hNmem⟩ :=
    exists_glueCoord he hes hW hq₀ hψ₀ hψ hψ'
  set N' := N ∩ (O ×ˢ ψ.source) with hN'
  have hN's : N' ⊆ σ.source := fun q hq => by
    rw [splitChart_source]
    exact hNpiece hq.1
  have hO' : ∀ q ∈ N', σ.symm (gluePoint e q) = q := fun q hq => by
    rw [← coe_splitChart e hW hd]
    exact σ.left_inv (hN's hq)
  set E := extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint e (x₀, p₀))
  set P : (Fin (d + 1) → ℂ) → (Fin d → ℂ) × ℂ := fun ζ =>
    (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (σ.symm (E.symm ζ)).1, ψ (σ.symm (E.symm ζ)).2) with hP
  set R : (Fin (d + 1) → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).comp (lastSplitting d).snd
  have hsrc : ∀ q ∈ N', gluePoint e q ∈ E.source ∧ E.symm (E (gluePoint e q)) = gluePoint e q :=
    fun q hq => ⟨(hNmem q hq.1).2.2.2.1, E.left_inv (hNmem q hq.1).2.2.2.1⟩
  refine ⟨σ '' N', σ.isOpen_image_of_subset_source (hN.inter (hO.prod ψ.open_source)) hN's,
    ⟨(x₀, p₀), ⟨hqN, hx₀O, hψ₀⟩, rfl⟩, ?_,
    fun ζ => (fderiv ℝ G (P ζ)).comp (((f (P ζ).1).comp (lastSplitting d).fst).prod R), ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hsrc q hq).1
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨hq1, hq2, hqU, -, -, -⟩ := hNmem q hq.1
    have hEq : E.symm (E (σ q)) = gluePoint e q := (hsrc q hq).2
    have hPq : P (E (σ q)) = (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ q.1, ψ q.2) := by
      simp only [hP, hEq, hO' q hq]
    have hEs : ContMDiffAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ E.symm (E (σ q)) :=
      (contMDiffOn_extChartAt_symm (gluePoint e (x₀, p₀))).contMDiffAt
        ((isOpen_extChartAt_target _).mem_nhds (E.map_source (hsrc q hq).1))
    have hσs : ContMDiffAt 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ σ.symm
        (E.symm (E (σ q))) := by
      rw [hEq]
      exact (contMDiffOn_splitChart_symm e hW hd he hes).contMDiffAt
        (σ.open_target.mem_nhds (σ.map_source (hN's hq)))
    have hback := hσs.comp (g := σ.symm) (f := E.symm) _ hEs
    have h1 : ContMDiffAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun ζ => (P ζ).1)
        (E (σ q)) := by
      refine ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀)
        (f := fun ζ => (σ.symm (E.symm ζ)).1) _ ?_ (contMDiffAt_fst.comp _ hback)
      rw [hEq, hO' q hq]
      exact contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hq1)
    have h2 : ContMDiffAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) ∞ (fun ζ => (P ζ).2) (E (σ q)) := by
      refine ContMDiffAt.comp (g := ψ) (f := fun ζ => (σ.symm (E.symm ζ)).2) _ ?_
        (contMDiffAt_snd.comp _ hback)
      rw [hEq, hO' q hq]
      exact hψ.contMDiffAt (ψ.open_source.mem_nhds hq2)
    have hPc : ContDiffAt ℝ ∞ P (E (σ q)) :=
      (contMDiffAt_iff_contDiffAt.1 h1).prodMk (contMDiffAt_iff_contDiffAt.1 h2)
    have hG' : ContDiffAt ℝ ∞ (fderiv ℝ G) (P (E (σ q))) := by
      rw [hPq]
      exact (hGc.fderiv_of_isOpen hUo (by simp)).contDiffAt (hUo.mem_nhds hqU)
    have hf' : ContDiffAt ℝ ∞ f (P (E (σ q))).1 := by
      rw [hPq]
      refine hf.contDiffAt (IsOpen.mem_nhds ?_ (mem_image_of_mem _ hq.2.1))
      rw [extChartAt_source] at hOs
      simpa using (chartAt (Fin d → ℂ) x₀).isOpen_image_of_subset_source hO hOs
    exact ((hG'.comp _ hPc).clm_comp (((ContinuousLinearMap.prodₗᵢ ℝ).contDiff.contDiffAt).comp _
      (((hf'.comp (E (σ q)) hPc.fst).clm_comp contDiffAt_const).prodMk
        (contDiffAt_const (c := R))))).contDiffWithinAt
  · rintro _ ⟨hy, q, hq, rfl⟩
    obtain ⟨hq1, hq2, -, -, -, hD⟩ := hNmem q hq.1
    obtain ⟨x, hx, p, hp, hxp, hxpy⟩ := hmem _ hy
    obtain rfl : (x, p) = q := injOn_gluePoint hd hxp (hNpiece hq.1) hxpy
    have hPq : P (E (σ (x, p))) = (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x, ψ p) := by
      simp only [hP, show E.symm (E (σ (x, p))) = _ from (hsrc _ hq).2, hO' _ hq]
    ext1 v
    show chartDeriv _ (gluePoint e (x, p)) (gluedFrame e W hW hd ξ frame (gluePoint e (x, p)) v) = _
    rw [gluedFrame_gluePoint he hes hW hd frame hxp, glueDeriv_apply, hD]
    simp only [hPq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    refine congrArg (fderiv ℝ G _) (Prod.ext (α := Fin d → ℂ) (β := ℂ) ?_ ?_)
    · rw [fst_blockMap, ← hfz x ⟨hx, hq.2.1⟩]
      rfl
    · show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p _ = _
      rw [snd_blockMap]
      exact hψd p ⟨hq2, hp⟩ _

end Glue

/-- **The product framings.**  Framings of the tori of the diagram that extend locally give
framings of the glued tori that extend locally, with the new crossing's angle added. -/
theorem IsFlatCrossing.exists_framedTori {e : OpenPartialHomeomorph S S'} {W A B : Set S'}
    {c : S'} {a b : Fin d → Set S} {Tα Tβ : Set (SymmetricProductSpace S' (d + 1))} {ξ η : S' → ℂ}
    (h : IsFlatCrossing e W A B c a b Tα Tβ ξ η) {F : FramedTori (d := d) (torus a) (torus b)}
    (hF : F.ExtendsLocally) :
    ∃ F' : FramedTori (d := d + 1) Tα Tβ, F'.ExtendsLocally ∧
      (∀ x ∈ torus a, ∀ p ∈ A, ∀ v, F'.frameα (gluePoint e (x, p)) v = glueDeriv e (x, p)
        (blockMap (lastSplitting d) ((F.frameα x).restrictScalars ℝ) (scalarBlock (ξ p)) v)) ∧
      (∀ x ∈ torus b, ∀ p ∈ B, ∀ v, F'.frameβ (gluePoint e (x, p)) v = glueDeriv e (x, p)
        (blockMap (lastSplitting d) ((F.frameβ x).restrictScalars ℝ) (scalarBlock (η p)) v)) ∧
      ∀ x ∈ torus a ∩ torus b, F'.angle (gluePoint e (x, c)) = withCrossing (F.angle x) := by
  set σ := splitChart (d := d) e h.isOpen h.disjoint
  obtain ⟨hα, hαe⟩ := gluedFrame_spec h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
    h.lower_new h.lower_source h.torus_lower h.flat_lower F.bijective_α F.image_α hF.1
  obtain ⟨hβ, hβe⟩ := gluedFrame_spec h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
    h.upper_new h.upper_source h.torus_upper h.flat_upper F.bijective_β F.image_β hF.2
  have hsymm : ∀ q ∈ piece d e W, σ.symm (gluePoint e q) = q := fun q hq => by
    rw [← coe_splitChart e h.isOpen h.disjoint]
    exact σ.left_inv (by rw [splitChart_source]; exact hq)
  have hc : c ∈ A ∧ c ∈ B := Set.mem_inter_iff _ _ _ |>.1 (h.inter_eq ▸ mem_singleton c)
  have hgen : ∀ y ∈ Tα ∩ Tβ, ∃ x ∈ torus a ∩ torus b, (x, c) ∈ piece d e W ∧
      gluePoint e (x, c) = y := fun y hy => by
    rw [h.torus_lower, h.torus_upper, torus_cons_inter h.disjoint h.lower_source h.upper_source
      h.lower_new h.upper_new h.inter_eq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, mem_piece_of_mem_torus h.lower_source hx.1 (h.lower_new hc.1), rfl⟩
  have hval := fun (ξ : S' → ℂ) (frame : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (q : SymmetricProductSpace S d × S') (hq : q ∈ piece d e W) =>
      gluedFrame_gluePoint (ξ := ξ) h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint frame hq
  refine ⟨
    { frameα := gluedFrame e W h.isOpen h.disjoint ξ F.frameα
      frameβ := gluedFrame e W h.isOpen h.disjoint η F.frameβ
      angle := fun y => withCrossing (F.angle (σ.symm y).1)
      bijective_α := fun y hy => (hα y hy).1
      bijective_β := fun y hy => (hβ y hy).1
      image_α := fun y hy => (hα y hy).2
      image_β := fun y hy => (hβ y hy).2
      smooth_α := fun γ s hγ hm v => contMDiffOn_frame_of_extendsLocallyAlong hαe hγ hm v
      smooth_β := fun γ s hγ hm v => contMDiffOn_frame_of_extendsLocallyAlong hβe hγ hm v
      isGeneric := fun y hy => by
        obtain ⟨x, hx, hq, rfl⟩ := hgen y hy
        rw [hsymm _ hq]
        exact IsGeneric.withCrossing (F.isGeneric x hx)
      rotation := fun y hy v => by
        obtain ⟨x, hx, hq, rfl⟩ := hgen y hy
        rw [hsymm _ hq, hval ξ _ _ hq, hval η _ _ hq, endRotation_withCrossing]
        refine congrArg (glueDeriv e (x, c)) ?_
        rw [← (lastSplitting d).inl_add_inr (blockMap (lastSplitting d)
            ((F.frameα x).restrictScalars ℝ) (scalarBlock (ξ c)) v),
          ← (lastSplitting d).inl_add_inr (blockMap (lastSplitting d)
            ((F.frameβ x).restrictScalars ℝ) (scalarBlock (η c)) _)]
        simp only [fst_blockMap, snd_blockMap, h.cross, scalarBlock_endRotation]
        rw [show (F.frameα x).restrictScalars ℝ ((lastSplitting d).fst v) = _ from
          F.rotation x hx _]
        rfl },
    ⟨hαe, hβe⟩,
    fun x hx p hp v => hval ξ _ _ (mem_piece_of_mem_torus h.lower_source hx (h.lower_new hp)) v,
    fun x hx p hp v =>
      hval η _ _ (mem_piece_of_mem_torus h.upper_source hx (h.upper_new hp)) v,
    fun x hx => ?_⟩
  show withCrossing (F.angle (σ.symm _).1) = _
  rw [hsymm _ (mem_piece_of_mem_torus h.lower_source hx.1 (h.lower_new hc.1))]

end Surfaces

end FarFloer.Signs

end
