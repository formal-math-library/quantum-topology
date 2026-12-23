/-
The orientation of a representative glued at the middle corner of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Transported
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Base
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Degree
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerVector
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.SideFields
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Scaling
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Fredholm

/-!
# The law of gluing at the middle corner

Scaling joins a disk, a triangle and the triangle glued from them to their pairs at the complex
family, where the system of signs multiplies.  A patching of the scaled operators transports the
appended borders by the product of the two transported signs, so the transported signs multiply,
with the sign of passing the first corner.

## Main definitions

* `FarFloer.Signs.triangleScalingMap`: the map of a scaled pair.

## Main results

* `FarFloer.Signs.exists_triangleOrientationSign_glueCorner`: the law.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Filter HeegaardFloer SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (orientationSign orientationSign_eq IsTamedPath IsSignSystem lead
  exists_transportSign_scaling scalingOperator scalingOperator_zero scaledPath_zero complexPath
  isSupContinuous_lead continuousOn_coefficients_scaled isContinuousFamily_const
  operator_eq_fieldOperator two_lt_four four_ne_top zero_mem_stripForms)
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleStatic triangleOperator cornerRep
  triangleSections triangleTargets triangleForms triangleStrip cornerPoint cornerCoordinate
  cornerDerivative scaleBy triangleWeight)
open FarFloer.ContactIndependence.TriangleOrientation (glueCorner cornerBorder stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- In dimension zero a framing on the triangle has as many equations as unknowns. -/
theorem even_of_isFraming_triangle_dim_zero (hd : d = 0)
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hD : IsLinearMap ℝ fun u : triangleSectionSubmodule d => D u) {b : StripBorder d}
    (hb : b.IsFraming D (triangleSections d) (triangleTargets d) (triangleForms d)) :
    Even (b.m + b.n) := by
  subst hd
  let e : StripBorder 0 := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have he : e.IsFraming D (triangleSections 0) (triangleTargets 0) (triangleForms 0) :=
    ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _,
      fun _ _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _, fun f _ y =>
        ⟨(0, Fin.elim0), ⟨(triangleSectionSubmodule 0).zero_mem, Subsingleton.elim _ _⟩,
          fun _ _ => Subsingleton.elim _ _⟩⟩
  have h := Border.IsFraming.index_eq (U0 := triangleSectionSubmodule 0)
    (T0 := triangleTargetSubmodule 0) hD hb he
  exact ⟨b.m, by simp only [e, Border.n, Border.m] at h ⊢; omega⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The map of the fields of a pair scaled by `τ`. -/
abbrev triangleScalingMap (q : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (τ : ℝ) :
    TriangleW d →L[ℝ] TriangleE d :=
  triangleFieldMap d
    (ContactIndependence.frameStructure (scaledTriangleRep q K τ) (scaledFamily τ K))
    (scaledTriangleRep q K τ).potential

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y' y v : X} {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {φ : WhitneyClass Tβ Tγ y' y}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {R : ℝ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {b b' : StripBorder d}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The path scaled by one reads the borders at the corner as the path does. -/
theorem cornerBorder_scaledPath_one (hJ : IsTamedPath Tβ Tγ Jbc) (r' : StripRep d X)
    (b : StripBorder d) (T : ℝ) :
    cornerBorder r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => (1 : ℝ)) Jbc) b T =
      cornerBorder r' Jbc b T := by
  refine congrArg (fun F => b.transport F (cornerPull T)) (funext fun f => funext fun p => ?_)
  by_cases hp : p ∈ triangleStrip
  · rw [indicator_of_mem hp, indicator_of_mem hp]
    by_cases h : (cornerCoordinate p).2 < -1
    · obtain ⟨β, hβ, -⟩ := hJ.exists_form (r'.map (stripPointAtCorner T p))
      have hm := hβ (stripPointAtCorner T p).1
        (cornerCoordinate_mem hp
          (fst_lt_half_of_snd_cornerCoordinate_neg hp (by linarith))).1.1
      have e : FloerAnalysis.Scaling.scaledPath (fun _ _ => (1 : ℝ)) Jbc
            (stripPointAtCorner T p).1 (r'.map (stripPointAtCorner T p)) =
          Jbc (stripPointAtCorner T p).1 (r'.map (stripPointAtCorner T p)) :=
        FloerAnalysis.Scaling.scaleToI_one hm.sq (hm.isUnit (right_mem_Icc.2 zero_le_one)).1
      simp only [e]
    · simp [Real.smoothTransition.zero_of_nonpos (show -1 - (cornerCoordinate p).2 ≤ 0 by linarith)]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **The law of gluing at the middle corner**, from a patching of the scaled operators. -/
theorem exists_triangleOrientationSign_glueCorner [T2Space X] (hJ : IsTamedPath Tβ Tγ Jbc)
    (hF : F.ExtendsLocally) (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R))
    {P : ℝ → ℝ → Patching (StripW d) (TriangleW d) (TriangleW d) (StripE d) (TriangleE d)
      (TriangleE d)} {c₀ : ℝ}
    (hP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ χ : TriangleClass Tα Tβ Tγ x y' v,
      IsOverTriangle (glueCorner r r' Jbc T) K χ → ∀ τ ∈ Icc (0 : ℝ) 1,
        (P T τ).IsPatched (triangleScalingMap (glueCorner r r' Jbc T) K τ)
          (spacedFieldMap (lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc))
            r'.potential)
          (triangleScalingMap r K τ) c₀ ε)
    (hl₁ : Patching.IsLifting P (stripSpaces d) (triangleSpaces d)
      (fun T τ => cornerVector (lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc)) T)
      cornerPull)
    (hl₂ : Patching.IsLifting (fun T τ => (P T τ).swap) (triangleSpaces d) (triangleSpaces d)
      (fun _ _ => id) fun _ => id)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (r'.operator Jbc) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ x y' v,
      IsOverTriangle (glueCorner r r' Jbc T) K χ →
        triangleOrientationSign sgn F x y' v K (glueCorner r r' Jbc T)
            ((cornerBorder r' Jbc b' T).append b) =
          StripRep.gluingSign b' b ((-1) ^ ((endParity (F.ab.angle x)).val * (b'.m + b'.n)) *
            (orientationSign s F.bc y' y Jbc r' b' *
              triangleOrientationSign sgn F x y v K r b)) := by
  -- late times without a glued triangle ask nothing: replace them by later ones with one
  by_cases hgood : ∀ T : ℝ, ∃ T' ≥ T, ∃ χ : TriangleClass Tα Tβ Tγ x y' v,
      IsOverTriangle (glueCorner r r' Jbc T') K χ
  swap
  · push Not at hgood
    obtain ⟨T₀, hT₀⟩ := hgood
    exact ⟨T₀, fun T hT χ hχ => absurd hχ (hT₀ T hT χ)⟩
  obtain ⟨φT, hφT, hφ⟩ : ∃ φT : ℝ → ℝ, (∀ T, T ≤ φT T ∧
      ∃ χ : TriangleClass Tα Tβ Tγ x y' v, IsOverTriangle (glueCorner r r' Jbc (φT T)) K χ) ∧
      ∀ T, (∃ χ : TriangleClass Tα Tβ Tγ x y' v,
        IsOverTriangle (glueCorner r r' Jbc T) K χ) → φT T = T := by
    classical
    choose g hg₁ hg₂ using hgood
    refine ⟨fun T => if ∃ χ : TriangleClass Tα Tβ Tγ x y' v,
      IsOverTriangle (glueCorner r r' Jbc T) K χ then T else g T,
      fun T => ?_, fun T hT => if_pos hT⟩
    dsimp only
    split_ifs with h
    exacts [⟨le_rfl, h⟩, ⟨hg₁ T, hg₂ T⟩]
  have hlim : Tendsto φT atTop atTop := tendsto_atTop_mono (fun T => (hφT T).1) tendsto_id
  set S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun τ =>
    FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc with hS
  have hfield : ∀ ⦃z : X⦄ (χ : TriangleClass Tα Tβ Tγ x z v) (q : StripRep d X),
      IsOverTriangle q K χ → ∀ τ ∈ Icc (0 : ℝ) 1,
        (triangleSpaces d).Realises (triangleScalingOperator q K τ) (triangleScalingMap q K τ) ∧
          (triangleScalingMap q K τ).IsFredholm := by
    intro z χ q hq τ hτ
    have ho := hK.isOverTriangle_scaled hq hτ
    have hf := (hK.scaled hτ).isFredholm hF ho
    exact ⟨((hK.scaled hτ).isTriangleField hF ho).realises_triangleFieldMap hf, hf⟩
  have hfam : ∀ ⦃z : X⦄ (χ : TriangleClass Tα Tβ Tγ x z v) (q : StripRep d X),
      IsOverTriangle q K χ → IsTriangleFredholmFamily (triangleScalingOperator q K) (Icc 0 1) :=
    fun z χ q hq => ⟨_, hK.continuousOn_triangleFieldMap_scaled hF hq, hfield χ q hq⟩
  -- the strip
  have hadm : ∀ τ ∈ Icc (0 : ℝ) 1, FloerAnalysis.Orientation.IsFredholmField 4 two_lt_four
      four_ne_top (lead r' (S τ)) r'.potential := fun τ hτ =>
    (hJ.scaled hτ).isFredholmField hF.2.1 hr'
  have hcA : FloerAnalysis.Orientation.IsSupContinuous (fun τ => lead r' (S τ)) (Icc 0 1) :=
    isSupContinuous_lead (r := fun _ => r') (g := fun _ : ℝ => (0 : ℝ)) continuousOn_const
      (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr') (isContinuousFamily_const hr')
      (fun w => continuousOn_coefficients_scaled (J := fun _ : ℝ => Jbc) (c := fun t => t)
        continuousOn_const (fun _ _ => hJ) continuousOn_id (mapsTo_id _) w) isCompact_Icc
  have hcB : FloerAnalysis.Orientation.IsSupContinuous (fun _ : ℝ => r'.potential) (Icc 0 1) :=
    fun τ₀ _ ε hε => Eventually.of_forall fun τ p _ => by simpa using hε.le
  have hstrip : ∀ τ ∈ Icc (0 : ℝ) 1, (stripSpaces d).Realises (scalingOperator r' Jbc τ)
      (spacedFieldMap (lead r' (S τ)) r'.potential) ∧
      (spacedFieldMap (lead r' (S τ)) r'.potential).IsFredholm := fun τ hτ => by
    obtain ⟨h₁, h₂, -⟩ := realises_spacedFieldMap (hadm τ hτ)
    rw [← operator_eq_fieldOperator] at h₁
    exact ⟨h₁, h₂⟩
  -- the base at the complex family
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0 := hK.isOverTriangle_scaled hr m0
  obtain ⟨k, k', G, G', f, f', ρ, hG, hG', hf, hf', -, -, T₁, hT₁⟩ := exists_base_corner
    hJ.complex hF hs hsgn h0 hr' hst hst'
    (fun u hu q w => by
      obtain ⟨β, hβ, -⟩ := hJ.exists_form q
      exact DFunLike.congr_fun (hβ u hu).sq w) hseam
  obtain ⟨σ, hσ⟩ := (hfam ψ r hr).exists_transportSign f b
  obtain ⟨σ', hσ'⟩ := exists_transportSign_scaling hJ hF.2.1 hr' f' b'
  have h1 : ∀ ⦃z : X⦄ (χ : TriangleClass Tα Tβ Tγ x z v) (q : StripRep d X),
      IsOverTriangle q K χ → triangleScalingOperator q K 1 = triangleOperator q K :=
    fun z χ q hq => hK.triangleOperator_scaled_one hq
  have hmain := Patching.exists_transportSign_append (R := triangleSpaces d)
    (R₁ := stripSpaces d) (R₂ := triangleSpaces d)
    (P := fun T τ => P (φT T) τ) (c := c₀)
    (D := fun T => triangleScalingOperator (glueCorner r r' Jbc (φT T)) K)
    (L := fun T => triangleScalingMap (glueCorner r r' Jbc (φT T)) K)
    (D₁ := scalingOperator r' Jbc) (D₂ := triangleScalingOperator r K)
    (F₁ := fun T τ => cornerVector (lead r' (S τ)) (φT T)) (G₁ := fun T => cornerPull (φT T))
    (F₂ := fun _ _ => id) (G₂ := fun _ => id)
    zero_mem_triangleForms zero_mem_stripForms zero_mem_triangleForms hstrip
    (continuousOn_spacedFieldMap hadm hcA hcB) (hfield ψ r hr)
    (hK.continuousOn_triangleFieldMap_scaled hF hr)
    (Eventually.of_forall fun T => by
      obtain ⟨χ, hχ⟩ := (hφT T).2
      exact ⟨hfield χ _ hχ, hK.continuousOn_triangleFieldMap_scaled hF hχ⟩)
    (fun ε hε => (hlim.eventually (hP ε hε)).mono fun T hT τ hτ => by
      obtain ⟨χ, hχ⟩ := (hφT T).2
      exact hT χ hχ τ hτ)
    (fun m n ψ Q hψ hQ => by
      obtain ⟨ℓ, hℓ, h⟩ := hl₁ m n ψ Q hψ hQ
      exact ⟨ℓ, hℓ, fun δ hδ => hlim.eventually (h δ hδ)⟩)
    (fun m n ψ Q hψ hQ => by
      obtain ⟨ℓ, hℓ, h⟩ := hl₂ m n ψ Q hψ hQ
      exact ⟨ℓ, hℓ, fun δ hδ => hlim.eventually (h δ hδ)⟩)
    (by rw [scalingOperator_zero]; exact hf')
    (by show b'.IsFraming (scalingOperator r' Jbc 1) _ _ _; rw [hJ.scalingOperator_one]; exact hb')
    hf
    (by show b.IsFraming (triangleScalingOperator r K 1) _ _ _; rw [h1 ψ r hr]; exact hb)
    hσ' hσ
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hmain
  refine ⟨max T₁ T₂, fun T hT χ hχ => ?_⟩
  obtain ⟨hσg, hfg, -⟩ := hT₂ T ((le_max_right _ _).trans hT)
  simp only [hφ T ⟨χ, hχ⟩, transport_id_id, hS] at hσg hfg
  have hfg' : ((cornerBorder r' (complexPath d X) f' T).append f).IsFraming
      (triangleScalingOperator (glueCorner r r' Jbc T) K 0) (triangleSections d) (triangleTargets d)
      (triangleForms d) := by
    rw [← scaledPath_zero (d := d) Jbc]
    exact hfg
  have hσg' : TransportSign (triangleScalingOperator (glueCorner r r' Jbc T) K) (triangleSections d)
      (triangleTargets d) (triangleForms d) ((cornerBorder r' (complexPath d X) f' T).append f)
      ((cornerBorder r' Jbc b' T).append b)
      ((-1) ^ (f'.m * (f.m + f.n) + b'.m * (b.m + b.n)) * σ' * σ) := by
    rw [← cornerBorder_scaledPath_one hJ, ← scaledPath_zero (d := d) Jbc]
    exact hσg
  have h0χ := hK.isOverTriangle_scaled hχ m0
  obtain ⟨G'', hG'', hv⟩ := hT₁ T ((le_max_left _ _).trans hT) χ h0χ
  have hms := hsgn.isModelSign
  rw [triangleOrientationSign_eq h0χ (hfam χ _ hχ) hms hG'' hfg' hσg', hv,
    triangleOrientationSign_eq h0 (hfam ψ r hr) hms hG hf hσ,
    orientationSign_eq hJ hF.2.1 hr' hs.isModelSign hG' hf' hσ',
    FloerAnalysis.Orientation.gluingSign_eq_pow fun hd => even_of_isFraming_triangle_dim_zero hd
      ((hfam ψ r hr).isLinearMap (right_mem_Icc.2 zero_le_one)) (by rw [h1 ψ r hr]; exact hb),
    pow_add]
  -- the index of the disk does not change along the scaling
  have hpar : ((f'.m + f'.n : ℕ) : ZMod 2) = ((b'.m + b'.n : ℕ) : ZMod 2) :=
    add_left_cancel ((endParity_eq_add hJ.complex hF.2.1 hr' hf').symm.trans
      (endParity_eq_add hJ hF.2.1 hr' hb'))
  rw [ZMod.natCast_eq_natCast_iff'] at hpar
  rw [show ((-1 : ℤ) ^ ((endParity (F.ab.angle x)).val * (f'.m + f'.n))) =
      (-1) ^ ((endParity (F.ab.angle x)).val * (b'.m + b'.n)) by
    rw [neg_one_pow_eq_pow_mod_two, Nat.mul_mod, hpar, ← Nat.mul_mod,
      ← neg_one_pow_eq_pow_mod_two]]
  rcases neg_one_pow_eq_or ℤ (f'.m * (f.m + f.n)) with h | h <;> rw [h] <;> ring

end FarFloer.Signs
