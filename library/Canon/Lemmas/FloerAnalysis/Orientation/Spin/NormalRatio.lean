/-
Ratios of a system of orientations to signs of normal forms, at strips with complex frames.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Multiplicative

/-!
# Strips with complex frames

In a complex frame with constant speeds at the ends the operator of a strip for the complex
structure `i` is a normal form.  So a system of orientations and a system of signs of the normal
forms have a ratio there, which does not depend on the framing.  The ratio is multiplied when two
strips are glued.

## Main definitions

* `FloerAnalysis.Orientation.IsNormalStrip φ a b r`: the strips with a normal form.
* `FloerAnalysis.Orientation.HasNormalRatio`: the ratio there.

## Main results

* `FloerAnalysis.Orientation.IsNormalStrip.exists_hasNormalRatio`: the ratio exists.
* `FloerAnalysis.Orientation.HasNormalRatio.glue`: ratios multiply.
-/

open scoped Manifold ContDiff
open Set Filter HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- The representative `r` over the class `φ` has complex linear frames and a potential with the
generic ends `a` and `b`, so that its operator for the structure `i` is a normal form. -/
structure IsNormalStrip {x y : X} (φ : WhitneyClass Tα Tβ x y) (a b : Fin d → ℝ)
    (r : StripRep d X) : Prop where
  isOver : r.IsOver φ
  map_smul_I : ∀ p ∈ strip, ∀ u, r.frame p (Complex.I • u) = Complex.I • r.frame p u
  isPotential : IsPotential a b r.potential
  isGeneric_left : IsGeneric a
  isGeneric_right : IsGeneric b

/-- At the normal form of `r` the system `o` is `ε` times the signs `sgn`. -/
def HasNormalRatio (o : CoherentOrientation 𝒥 Tα Tβ)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (r : StripRep d X) (ε : ℤˣ) : Prop :=
  ∀ f : StripBorder d, IsModelFraming f r.potential → o.sign φ J r f = ε * sgn r.potential f

variable {o : CoherentOrientation 𝒥 Tα Tβ}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {x y z : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα Tβ (y : X) z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {a b c : Fin d → ℝ} {ε ε' : ℤˣ}

namespace IsNormalStrip

/-- The operator for the complex structure is the normal form. -/
theorem operator_eq (hr : IsNormalStrip φ a b r)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ)) :
    r.operator J = modelOperator r.potential :=
  operator_eq_modelOperator (fun p hp => (hr.isOver.2.1 p hp).2) hr.map_smul_I hi

/-- It has a framing. -/
theorem exists_isModelFraming (hr : IsNormalStrip φ a b r) :
    ∃ f : StripBorder d, IsModelFraming f r.potential :=
  (realisation d).exists_framing
    ((stripModel d).realises _ _ _ hr.isGeneric_left hr.isGeneric_right hr.isPotential)
    ((stripModel d).isFredholm _ _ _ hr.isGeneric_left hr.isGeneric_right hr.isPotential)

/-- The framings of the normal form frame the operator. -/
theorem isFraming (hr : IsNormalStrip φ a b r)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ))
    {f : StripBorder d} (hf : IsModelFraming f r.potential) :
    f.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) := by
  rw [hr.operator_eq hi]
  exact hf

variable (hJ : J ∈ 𝒥)
  (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ))
  (hs : IsModelSign a b sgn) (hr : IsNormalStrip φ a b r)
include hJ hi hs hr

/-- The ratio at one framing is the ratio at all. -/
theorem hasNormalRatio_of_framing {f : StripBorder d} (hf : IsModelFraming f r.potential)
    (h : o.sign φ J r f = ε * sgn r.potential f) : HasNormalRatio o sgn φ J r ε := fun g hg => by
  rw [o.sign_mul_relSign φ J r f g hJ hr.isOver (hr.isFraming hi hf) (hr.isFraming hi hg), h,
    hs.mul_relSign _ f g hr.isPotential hf hg, hr.operator_eq hi, mul_assoc]

/-- **The ratio exists.** -/
theorem exists_hasNormalRatio : ∃ ε : ℤˣ, HasNormalRatio o sgn φ J r ε := by
  obtain ⟨f, hf⟩ := hr.exists_isModelFraming
  have h : o.sign φ J r f = (1 : ℤˣ) * sgn r.potential f ∨
      o.sign φ J r f = (-1 : ℤˣ) * sgn r.potential f := by
    rcases o.sign_eq_one_or φ J r f hJ hr.isOver (hr.isFraming hi hf) with h1 | h1 <;>
      rcases hs.eq_one_or _ f hr.isPotential hf with h2 | h2 <;> simp [h1, h2]
  exact h.elim (fun h => ⟨1, hr.hasNormalRatio_of_framing hJ hi hs hf h⟩)
    fun h => ⟨-1, hr.hasNormalRatio_of_framing hJ hi hs hf h⟩

end IsNormalStrip

section Glue

variable [T2Space X]

/-- **Ratios multiply.**  Two strips that stand still beyond some time, with one frame and one end
where they meet, glue to a strip whose ratio is the product. -/
theorem HasNormalRatio.glue (hJ : J ∈ 𝒥)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ))
    (hs : IsSignSystem fun _ _ => sgn) (hr : IsNormalStrip φ a b r) (hr' : IsNormalStrip φ' b c r')
    {R : ℝ} (hR : r.IsStaticBeyond R) (hR' : r'.IsStaticBeyond R) (hS : IsStatic a b R r.potential)
    (hS' : IsStatic b c R r'.potential)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (h : HasNormalRatio o sgn φ J r ε) (h' : HasNormalRatio o sgn φ' J r' ε') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, IsNormalStrip (juxtapose φ φ') a c (r.glue r' T) ∧
      HasNormalRatio o sgn (juxtapose φ φ') J (r.glue r' T) (ε * ε') := by
  obtain ⟨f, hf⟩ := hr.exists_isModelFraming
  obtain ⟨f', hf'⟩ := hr'.exists_isModelFraming
  obtain ⟨T₁, hT₁⟩ := o.sign_glue φ φ' J r r' f f' R hJ hr.isOver hr'.isOver hR hR' hm
    (hr.isFraming hi hf) (hr'.isFraming hi hf')
  obtain ⟨T₂, hT₂⟩ := hs.glue a b c hr.isGeneric_left hr.isGeneric_right hr'.isGeneric_right R
    r.potential r'.potential f f' hr.isPotential hS hr'.isPotential hS' hf hf'
  refine ⟨max (max T₁ T₂) (|R| + 1), fun T hT => ?_⟩
  have h1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have h2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have h3 : |R| < T := (lt_add_one _).trans_le ((le_max_right _ _).trans hT)
  have hover : (r.glue r' T).IsOver (juxtapose φ φ') :=
    isOver_glue_juxtapose x.2 y.2 z.2 hr.isOver hr'.isOver hR hR' h3 fun s hs =>
      ⟨hm s hs, ((hS s |R|).2 (le_abs_self R)).trans
        ((hS' s (-|R|)).1 (neg_le_neg (le_abs_self R))).symm⟩
  have hg : IsNormalStrip (juxtapose φ φ') a c (r.glue r' T) := by
    refine ⟨hover, fun p hp => ?_, hr.isPotential.glue hS hr'.isPotential hS' h3,
      hr.isGeneric_left, hr'.isGeneric_right⟩
    simp only [StripRep.glue, StripRep.frame]
    split_ifs
    exacts [hr.map_smul_I _ ⟨hp.1, mem_univ _⟩, hr'.map_smul_I _ ⟨hp.1, mem_univ _⟩]
  obtain ⟨hframe, hval⟩ := hT₂ T h2
  refine ⟨hg, hg.hasNormalRatio_of_framing hJ hi (hs.isModelSign a c hr.isGeneric_left
    hr'.isGeneric_right) hframe ((hT₁ T h1 _ hover).trans ?_)⟩
  have hlin := ((stripModel d).realises _ _ _ hr'.isGeneric_left hr'.isGeneric_right
    hr'.isPotential).isLinearMap
  rw [gluingSign_eq_pow fun hd => IsFraming.even_of_dim_zero hd hlin hf', h f hf, h' f' hf']
  refine Eq.trans ?_ (congrArg _ hval.symm)
  push_cast
  ring

end Glue

end FloerAnalysis.Orientation
