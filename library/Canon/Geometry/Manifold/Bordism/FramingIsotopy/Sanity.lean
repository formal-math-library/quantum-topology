import Canon.Geometry.Manifold.Bordism.FramingIsotopy
import Canon.Geometry.Manifold.Bordism.Halation
import Canon.Topology.VectorBundle.Framing.Sanity

/-!
# Tests for isotopy of framings of a manifold

* The constant family is an isotopy; being isotopic is symmetric and transitive.
* Two framings are isotopic exactly when their trivializations are homotopic, and exactly when
  there is an isotopy between them in the sense of `Manifold.DFraming.Isotopy`.
* A framing and its multiples by positive numbers are isotopic.
* The standard `1`-framing of the line: it is isotopic to itself by the constant isotopy and to
  its double, and it is not isotopic to its opposite.
-/

namespace Manifold.DFraming.IsotopicSanity

open Bundle Module Set Bundle.Framing.Sanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {D : ℕ}

/-- The constant isotopy: every framing is isotopic to itself through the family that does not
move. -/
theorem isotopic_refl (φ : DFraming I M D) : φ.Isotopic φ :=
  ⟨fun _ => φ, rfl, rfl, φ.toFraming.continuous_toTrivialization.comp continuous_snd⟩

/-- Two framings are isotopic exactly when their trivializations are homotopic. -/
theorem isotopic_iff_homotopic (φ ψ : DFraming I M D) :
    φ.Isotopic ψ ↔ (Bundle.Framing.Homotopic ℝ _ _).r φ.toFraming ψ.toFraming := by
  constructor
  · rintro ⟨K, h0, h1, hK⟩
    exact ⟨fun t => (K t).toFraming, congrArg DFraming.toFraming h0,
      congrArg DFraming.toFraming h1, hK⟩
  · rintro ⟨K, h0, h1, hK⟩
    refine ⟨fun t => ⟨φ.finrank_le, K t⟩, ?_, ?_, hK⟩
    · show DFraming.mk φ.finrank_le (K 0) = φ
      rw [h0]
    · show DFraming.mk φ.finrank_le (K 1) = ψ
      rw [h1]

/-- Two framings are isotopic exactly when there is an isotopy from the one to the other. -/
theorem isotopic_iff_nonempty_isotopy (φ ψ : DFraming I M D) :
    φ.Isotopic ψ ↔ Nonempty (DFraming.Isotopy φ ψ) :=
  ⟨fun ⟨K, h0, h1, hK⟩ => ⟨⟨K, hK, h0, h1⟩⟩,
    fun ⟨s⟩ => ⟨s.toFun, s.toFun_zero, s.toFun_one, s.continuous_toFun⟩⟩

/-- An isotopy run backwards is an isotopy. -/
theorem isotopic_symm {φ ψ : DFraming I M D} (h : φ.Isotopic ψ) : ψ.Isotopic φ :=
  (isotopic_iff_homotopic ψ φ).2
    ((Bundle.Framing.Homotopic ℝ _ _).symm ((isotopic_iff_homotopic φ ψ).1 h))

/-- Two isotopies, one after the other, give an isotopy. -/
theorem isotopic_trans {φ ψ χ : DFraming I M D} (h : φ.Isotopic ψ) (h' : ψ.Isotopic χ) :
    φ.Isotopic χ :=
  (isotopic_iff_homotopic φ χ).2
    ((Bundle.Framing.Homotopic ℝ _ _).trans ((isotopic_iff_homotopic φ ψ).1 h)
      ((isotopic_iff_homotopic ψ χ).1 h'))

/-- Along an isotopy the image of every vector of the bundle moves continuously. -/
theorem continuous_apply_of_isotopy {K : unitInterval → DFraming I M D}
    (hK : Continuous fun q : unitInterval ×
        TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
          (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
      (K q.1).toFraming.toTrivialization q.2)
    (p : TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I)) :
    Continuous fun t => (K t).toFraming.toTrivialization p :=
  hK.comp (Continuous.prodMk_left p)

/-- The framing `φ` multiplied by the number `c ≠ 0`: its frame is that of `φ` divided by
`c`. -/
noncomputable def scale (φ : DFraming I M D) (c : ℝ) (hc : c ≠ 0) : DFraming I M D where
  finrank_le := φ.finrank_le
  toFraming := Bundle.Framing.ofHomeomorph
    ((toHomeomorph φ.toFraming).trans
      ((Homeomorph.refl M).prodCongr (Homeomorph.smulOfNeZero c hc)))
    (fun p => toTrivialization_fst φ.toFraming p)
    fun b => ⟨fun v w => by
      show c • (φ.toFraming.toTrivialization ⟨b, v + w⟩).2 = _
      rw [toTrivialization_add, smul_add]
      rfl, fun a v => by
      show c • (φ.toFraming.toTrivialization ⟨b, a • v⟩).2 = _
      rw [toTrivialization_smul, smul_comm]
      rfl⟩

/-- The value of the multiple of a framing. -/
theorem scale_apply (φ : DFraming I M D) (c : ℝ) (hc : c ≠ 0)
    (p : TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I)) :
    (scale φ c hc).toFraming.toTrivialization p =
      ((φ.toFraming.toTrivialization p).1, c • (φ.toFraming.toTrivialization p).2) :=
  rfl

/-- A map to a product with a vector space, multiplied in the second factor by a number that
moves along the segment from `c` to `c'`, is continuous in the parameter and the point. -/
private theorem continuous_lineMap_smul {X B F : Type*} [TopologicalSpace X]
    [TopologicalSpace B] [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [ContinuousSMul ℝ F] {g : X → B × F} (hg : Continuous g) (c c' : ℝ) :
    Continuous fun q : unitInterval × X =>
      ((g q.2).1, ((1 - (q.1 : ℝ)) * c + q.1 * c') • (g q.2).2) := by
  have hp : Continuous fun q : unitInterval × X => g q.2 := hg.comp continuous_snd
  have h1 : Continuous fun q : unitInterval × X => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact (continuous_fst.comp hp).prodMk
    ((((continuous_const.sub h1).mul continuous_const).add (h1.mul continuous_const)).smul
      (continuous_snd.comp hp))

/-- The multiples of a framing by two numbers of the same sign are isotopic: the family of the
multiples by `(1 - t) c + t c'` joins them. -/
theorem isotopic_scale_of_mul_pos (φ : DFraming I M D) (c c' : ℝ) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h : 0 < c * c') : (scale φ c hc).Isotopic (scale φ c' hc') := by
  refine ⟨fun t => scale φ ((1 - (t : ℝ)) * c + t * c') (lineMap_ne_zero h t), ?_, ?_, ?_⟩
  · simp
  · simp
  · exact continuous_lineMap_smul φ.toFraming.continuous_toTrivialization c c'

/-- A framing is isotopic to its multiple by `1`, which is the same trivialization. -/
theorem isotopic_scale_one (φ : DFraming I M D) : φ.Isotopic (scale φ 1 one_ne_zero) := by
  classical
  have h10 : (1 : unitInterval) ≠ 0 := fun h => by
    have h' := congrArg Subtype.val h
    simp at h'
  refine ⟨fun t => if t = 0 then φ else scale φ 1 one_ne_zero, if_pos rfl, if_neg h10, ?_⟩
  have e : (fun q : unitInterval ×
        TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
          (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
      (if q.1 = 0 then φ else scale φ 1 one_ne_zero).toFraming.toTrivialization q.2) =
      fun q => φ.toFraming.toTrivialization q.2 := by
    funext q
    split_ifs
    · rfl
    · rw [scale_apply, one_smul]
  rw [e]
  exact φ.toFraming.continuous_toTrivialization.comp continuous_snd

/-- A framing is isotopic to its multiples by positive numbers. -/
theorem isotopic_scale_of_pos (φ : DFraming I M D) (c : ℝ) (hc : 0 < c) :
    φ.Isotopic (scale φ c hc.ne') :=
  isotopic_trans (isotopic_scale_one φ)
    (isotopic_scale_of_mul_pos φ 1 c one_ne_zero hc.ne' (by rwa [one_mul]))

end General

section Line

/-- The standard `1`-framing of the line `ℝ`: the trivialization of `ℝ⁰ ⊕ Tℝ` given by the
coordinate of the line. -/
noncomputable def stdLine : DFraming 𝓘(ℝ, ℝ) ℝ 1 :=
  let e₁ := Bundle.Trivial.trivialization ℝ (EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ ℝ)))
  let e₂ := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)
  ⟨by simp, ⟨e₁.prod e₂, by
    show e₁.baseSet ∩ e₂.baseSet = Set.univ
    simp [e₁, e₂, TangentBundle.trivializationAt_baseSet, chartAt_self_eq], inferInstance⟩⟩

/-- The standard framing of the line sends the tangent vector `v` at `x` to `v`: its frame is
the unit vector field of the line. -/
theorem stdLine_apply (x : ℝ) (u : EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ ℝ))) (v : ℝ) :
    stdLine.toFraming.toTrivialization ⟨x, (u, v)⟩ = (x, (u, v)) := by
  simp [stdLine, Bundle.Trivialization.prod, Bundle.Trivialization.Prod.toFun']

/-- The example of the source: the constant isotopy of the standard `1`-framing of the line. -/
theorem isotopic_stdLine : stdLine.Isotopic stdLine :=
  isotopic_refl stdLine

/-- The standard framing of the line is isotopic to its double, whose frame is half the unit
vector field. -/
theorem isotopic_stdLine_scale_two : stdLine.Isotopic (scale stdLine 2 two_ne_zero) :=
  isotopic_scale_of_pos stdLine 2 two_pos

/-- The unit tangent vector of the line at the origin, as a vector of `ℝ⁰ ⊕ Tℝ`. -/
private def unitVec :
    (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin (1 - finrank ℝ ℝ))) ×ᵇ TangentSpace 𝓘(ℝ, ℝ))
      (0 : ℝ) :=
  ((0 : EuclideanSpace ℝ (Fin (1 - finrank ℝ ℝ))), (1 : ℝ))

private theorem stdLine_unitVec :
    stdLine.toFraming.toTrivialization ⟨0, unitVec⟩ = (0, (0, 1)) :=
  stdLine_apply 0 0 1

/-- The standard framing of the line is not isotopic to its opposite: along an isotopy the
coordinate of the unit tangent vector at the origin would pass through zero. -/
theorem not_isotopic_stdLine_neg :
    ¬ stdLine.Isotopic (scale stdLine (-1) (neg_ne_zero.2 one_ne_zero)) := by
  rintro ⟨K, h0, h1, hK⟩
  let f : unitInterval → ℝ := fun t => ((K t).toFraming.toTrivialization ⟨0, unitVec⟩).2.2
  have hf : Continuous f :=
    continuous_snd.comp (continuous_snd.comp (hK.comp (Continuous.prodMk_left _)))
  have f0 : f 0 = 1 := by
    show ((K 0).toFraming.toTrivialization ⟨0, unitVec⟩).2.2 = 1
    rw [h0, stdLine_unitVec]
  have f1 : f 1 = -1 := by
    show ((K 1).toFraming.toTrivialization ⟨0, unitVec⟩).2.2 = -1
    rw [h1, scale_apply, stdLine_unitVec]
    simp
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hf (show (0 : ℝ) ∈ Icc (f 1) (f 0) by
    rw [f0, f1]
    constructor <;> norm_num)
  have hι : IsEmpty (Fin (1 - finrank ℝ ℝ)) := by
    rw [finrank_self]
    exact Fin.isEmpty
  have h2 : fiberEquiv (K t).toFraming (0 : ℝ) unitVec = 0 := by
    refine Prod.ext ?_ ht
    exact (WithLp.equiv 2 _).injective (funext fun i => isEmptyElim i)
  have h3 : unitVec = 0 := (LinearEquiv.map_eq_zero_iff _).1 h2
  have h4 : (1 : ℝ) = 0 := congrArg Prod.snd h3
  exact one_ne_zero h4

/-- Not all `1`-framings of the line are isotopic. -/
theorem exists_not_isotopic : ∃ φ ψ : DFraming 𝓘(ℝ, ℝ) ℝ 1, ¬ φ.Isotopic ψ :=
  ⟨_, _, not_isotopic_stdLine_neg⟩

end Line

end Manifold.DFraming.IsotopicSanity
