/-
Signs of the framings of the operators on the triangle, transported from the complex family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledRep
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Sign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported

/-!
# Orientations of the operators on the triangle

Scaling a family to the family `i`, and the representative with it, joins an operator on the
triangle to one that is oriented in a gauge.  So it orients the operator whenever the joining is
by realised Fredholm operators: the orientation changes by relative signs and, given that it does
so at the family `i`, by transported signs along deformations.

## Main definitions

* `FarFloer.Signs.triangleScalingOperator`: the operators of the scaled pairs.
* `FarFloer.Signs.IsTriangleFredholmFamily`: continuous families of realised Fredholm operators.
* `FarFloer.Signs.triangleOrientationSign`: the transported sign of a border.

## Main results

* `FarFloer.Signs.triangleOrientationSign_eq`: every gauge and border computes it.
* `FarFloer.Signs.triangleOrientationSign_transport`: it is transported along deformations.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (transportSign_congr transportSign_change_left
  transportSign_change_right)
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator triangleSections triangleTargets
  triangleForms triangleStrip)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The maps `D z`, `z ∈ P`, of the sections on the triangle are realised by Fredholm operators
that depend norm continuously on `z`. -/
def IsTriangleFredholmFamily {Z : Type*} [TopologicalSpace Z]
    (D : Z → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ) (P : Set Z) : Prop :=
  ∃ L : Z → TriangleW d →L[ℝ] TriangleE d, ContinuousOn L P ∧
    ∀ z ∈ P, (triangleSpaces d).Realises (D z) (L z) ∧ IsFredholm (L z)

section Family

variable {Z : Type*} [TopologicalSpace Z] {D : Z → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
  {P : Set Z} {f g : StripBorder d}

/-- The members are linear on the admitted unknowns. -/
theorem IsTriangleFredholmFamily.isLinearMap (h : IsTriangleFredholmFamily D P) {z : Z}
    (hz : z ∈ P) : IsLinearMap ℝ fun u : triangleSectionSubmodule d => D z u := by
  obtain ⟨L, -, hL⟩ := h
  exact (hL z hz).1.isLinearMap

/-- Each member has a framing. -/
theorem IsTriangleFredholmFamily.exists_framing (h : IsTriangleFredholmFamily D P) {z : Z}
    (hz : z ∈ P) : ∃ f : StripBorder d,
      f.IsFraming (D z) (triangleSections d) (triangleTargets d) (triangleForms d) := by
  obtain ⟨L, -, hL⟩ := h
  exact (triangleSpaces d).exists_framing (hL z hz).1 (hL z hz).2

/-- A path of parameters gives a family. -/
theorem IsTriangleFredholmFamily.comp (h : IsTriangleFredholmFamily D P) {Z' : Type*}
    [TopologicalSpace Z'] {P' : Set Z'} {γ : Z' → Z} (hγ : ContinuousOn γ P')
    (hm : MapsTo γ P' P) : IsTriangleFredholmFamily (fun z => D (γ z)) P' := by
  obtain ⟨L, hc, hL⟩ := h
  exact ⟨fun z => L (γ z), hc.comp hγ hm, fun z hz => hL _ (hm hz)⟩

/-- A path transports every border to every other by some sign. -/
theorem IsTriangleFredholmFamily.exists_transportSign
    {D : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (h : IsTriangleFredholmFamily D (Icc 0 1)) (f g : StripBorder d) :
    ∃ σ : ℤ, TransportSign D (triangleSections d) (triangleTargets d) (triangleForms d) f g σ := by
  obtain ⟨L, hc, hL⟩ := h
  exact (triangleSpaces d).exists_transportSign (fun t ht => (hL t ht).1) (fun t ht => (hL t ht).2)
    hc f g

/-- **The two ways around a square** transport with the same sign. -/
theorem IsTriangleFredholmFamily.transportSign_square
    {D : ℝ × ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (h : IsTriangleFredholmFamily D (Icc 0 1 ×ˢ Icc 0 1)) {f g b b' : StripBorder d}
    (hf : f.IsFraming (D (0, 0)) (triangleSections d) (triangleTargets d) (triangleForms d))
    (hg : g.IsFraming (D (1, 0)) (triangleSections d) (triangleTargets d) (triangleForms d))
    (hb : b.IsFraming (D (0, 1)) (triangleSections d) (triangleTargets d) (triangleForms d))
    (hb' : b'.IsFraming (D (1, 1)) (triangleSections d) (triangleTargets d) (triangleForms d))
    {σ₀ σ₁ σ τi : ℤ}
    (h₀ : TransportSign (fun t => D (0, t)) (triangleSections d) (triangleTargets d)
      (triangleForms d) f b σ₀)
    (hσ : TransportSign (fun τ => D (τ, 1)) (triangleSections d) (triangleTargets d)
      (triangleForms d) b b' σ)
    (hi : TransportSign (fun τ => D (τ, 0)) (triangleSections d) (triangleTargets d)
      (triangleForms d) f g τi)
    (h₁ : TransportSign (fun t => D (1, t)) (triangleSections d) (triangleTargets d)
      (triangleForms d) g b' σ₁) : σ₀ * σ = τi * σ₁ := by
  have hlin := fun z hz => h.isLinearMap (z := z) hz
  obtain ⟨L, hLc, hL⟩ := h
  set K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hm : ∀ {γ γ' : ℝ → ℝ × ℝ}, MapsTo γ (Icc 0 1) K → MapsTo γ' (Icc 0 1) K →
      MapsTo (fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)) (Icc 0 1) K :=
    fun hγ hγ' t ht => by
      dsimp only
      split
      · exact hγ ⟨by linarith [ht.1], by linarith⟩
      · exact hγ' ⟨by linarith, by linarith [ht.2]⟩
  have hp : ∀ {γ γ' : ℝ → ℝ × ℝ}, Continuous γ → Continuous γ' → γ 1 = γ' 0 →
      ContinuousOn (fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)) (Icc 0 1) :=
    fun hγ hγ' e => (Continuous.if_le (hγ.comp (by fun_prop)) (hγ'.comp (by fun_prop))
      continuous_id continuous_const fun t ht => by
        subst ht
        norm_num [e]).continuousOn
  have t₁ := TransportSign.trans (U0 := triangleSectionSubmodule d)
    (T0 := triangleTargetSubmodule d) (D := fun t => D (0, t)) (D' := fun τ => D (τ, 1))
    (hlin (0, 1) (by simp [K])) rfl hb h₀ hσ
  have t₂ := TransportSign.trans (U0 := triangleSectionSubmodule d)
    (T0 := triangleTargetSubmodule d) (D := fun τ => D (τ, 0)) (D' := fun t => D (1, t))
    (hlin (1, 0) (by simp [K])) rfl hg hi h₁
  exact (triangleSpaces d).transportSign_eq_of_convex ((convex_Icc _ _).prod (convex_Icc _ _))
    (D := D) (fun z hz => (hL z hz).1) (fun z hz => (hL z hz).2) hLc
    (γ₀ := fun t => if t ≤ 1 / 2 then ((0 : ℝ), 2 * t) else (2 * t - 1, 1))
    (γ₁ := fun t => if t ≤ 1 / 2 then (2 * t, (0 : ℝ)) else (1, 2 * t - 1))
    (hp (γ := fun t => ((0 : ℝ), t)) (γ' := fun t => (t, 1)) (by fun_prop) (by fun_prop) rfl)
    (hp (γ := fun t => (t, (0 : ℝ))) (γ' := fun t => ((1 : ℝ), t)) (by fun_prop) (by fun_prop) rfl)
    (hm (γ := fun t => ((0 : ℝ), t)) (γ' := fun t => (t, 1))
      (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩) fun t ht => ⟨ht, ⟨zero_le_one, le_rfl⟩⟩)
    (hm (γ := fun t => (t, (0 : ℝ))) (γ' := fun t => ((1 : ℝ), t))
      (fun t ht => ⟨ht, ⟨le_rfl, zero_le_one⟩⟩) fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩)
    (by norm_num) (by norm_num) (f0 := f) (f1 := b') (by norm_num; exact hf)
    (by norm_num; exact hb')
    (transportSign_congr (fun t _ u _ => by split <;> rfl) t₁)
    (transportSign_congr (fun t _ u _ => by split <;> rfl) t₂)

end Family

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The operators of a pair scaled towards the family `i`. -/
abbrev triangleScalingOperator (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ :=
  fun t => triangleOperator (scaledTriangleRep r K t) (scaledFamily t K)

/-- Where scaling by `t` leaves the structure alone it leaves the operator alone. -/
theorem triangleScalingOperator_of_eq {r : StripRep d X}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {t : ℝ}
    (he : ∀ p ∈ triangleStrip, ContactIndependence.frameStructure r (scaledFamily t K) p =
      ContactIndependence.frameStructure r K p)
    (hA : ∀ p ∈ triangleStrip, ContactIndependence.frameStructure r K p *
      ContactIndependence.frameStructure r K p = -1) :
    triangleScalingOperator r K t = triangleOperator r K := by
  funext ξ p
  simp only [triangleScalingOperator, triangleOperator]
  by_cases hp : p ∈ triangleStrip
  · rw [if_pos hp, if_pos hp,
      show ContactIndependence.frameStructure (scaledTriangleRep r K t) (scaledFamily t K) p =
        ContactIndependence.frameStructure r K p from he p hp,
      scaledTriangleRep_potential_of_eq (he p hp) (hA p hp)]
  · rw [if_neg hp, if_neg hp]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b b' f : StripBorder d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- The sign of the border `b`: that of a framing at the family `i`, transported along the scaled
pairs. -/
def HasTriangleOrientationSign (sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (F : FramedTriple (d := d) Tα Tβ Tγ) (x y v : X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (r : StripRep d X) (b : StripBorder d) (ε : ℤ) : Prop :=
  ∃ k G f σ, IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G ∧
    f.IsFraming (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
      (triangleForms d) ∧
    TransportSign (triangleScalingOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) f b σ ∧
    ε = σ * triangleGaugeSign sgn F (scaledTriangleRep r K 0) x y v k G f

open Classical in
/-- The transported sign, zero where there is none. -/
def triangleOrientationSign (sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (F : FramedTriple (d := d) Tα Tβ Tγ) (x y v : X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (r : StripRep d X) (b : StripBorder d) : ℤ :=
  if h : ∃ ε, HasTriangleOrientationSign sgn F x y v K r b ε then h.choose else 0

section One

variable (h0 : IsOverTriangle (scaledTriangleRep r K 0) (scaledFamily 0 K) ψ)
  (hL : IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1))
  (hsgn : IsTriangleModelSigns sgn)
include h0 hL hsgn

/-- **Every gauge and every framing at the family `i` computes the sign.** -/
theorem triangleOrientationSign_eq (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G)
    (hf : f.IsFraming (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
      (triangleForms d)) {σ : ℤ}
    (hσ : TransportSign (triangleScalingOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) f b σ) :
    triangleOrientationSign sgn F x y v K r b =
      σ * triangleGaugeSign sgn F (scaledTriangleRep r K 0) x y v k G f := by
  have h : ∃ ε, HasTriangleOrientationSign sgn F x y v K r b ε := ⟨_, k, G, f, σ, hG, hf, hσ, rfl⟩
  rw [triangleOrientationSign, dif_pos h]
  obtain ⟨k', G', f', σ', hG', hf', hσ', e⟩ := h.choose_spec
  rw [e]
  have hK := isComplexFamily_scaledFamily_zero K
  have hlin := hL.isLinearMap (left_mem_Icc.2 (zero_le_one (α := ℝ)))
  rw [triangleGaugeSign_eq_triangleGaugeSign h0 hK hsgn hG hG' hf',
    triangleGaugeSign_mul_relSign h0 hK hsgn hG hf hf']
  have key := transportSign_change_left (U0 := triangleSectionSubmodule d)
    (T0 := triangleTargetSubmodule d) hlin (g := f') hf' hf hσ
  have hs' : σ' = relSign (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
      (triangleForms d) f f' * σ :=
    (hσ'.eq_sign key).trans (congrArg (· * σ) (relSign_comm (U0 := triangleSectionSubmodule d)
      (T0 := triangleTargetSubmodule d) hlin (f := f') (g := f)))
  have e1 := Int.isUnit_iff.1 (isUnit_relSign (U0 := triangleSectionSubmodule d)
    (T0 := triangleTargetSubmodule d) hlin hf hf')
  change relSign (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
      (triangleForms d) f f' = 1 ∨ relSign (triangleScalingOperator r K 0) (triangleSections d)
        (triangleTargets d) (triangleForms d) f f' = -1 at e1
  rw [hs']
  rcases e1 with e1 | e1 <;> simp [e1]

variable (hF : F.ExtendsLocally) (h1 : triangleScalingOperator r K 1 = triangleOperator r K)
include hF h1

/-- The sign of a framing is `1` or `-1`. -/
theorem triangleOrientationSign_eq_one_or
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleOrientationSign sgn F x y v K r b = 1 ∨
      triangleOrientationSign sgn F x y v K r b = -1 := by
  have hK := isComplexFamily_scaledFamily_zero K
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hF h0 hK
  obtain ⟨f, hf⟩ := hL.exists_framing (left_mem_Icc.2 (zero_le_one (α := ℝ)))
  obtain ⟨σ, hσ⟩ := hL.exists_transportSign f b
  rw [triangleOrientationSign_eq h0 hL hsgn hG hf hσ]
  have hu := TransportSign.isUnit (U0 := triangleSectionSubmodule d)
    (T0 := triangleTargetSubmodule d) (fun t ht => hL.isLinearMap ht) hσ hf
    (by rw [h1]; exact hb)
  rcases Int.isUnit_iff.1 hu with e | e <;>
    rcases triangleGaugeSign_eq_one_or h0 hK hsgn hG hf with e' | e' <;> simp [e, e']

/-- **Two framings differ by their relative sign.** -/
theorem triangleOrientationSign_mul_relSign
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleOrientationSign sgn F x y v K r b' = triangleOrientationSign sgn F x y v K r b *
      relSign (triangleOperator r K) (triangleSections d) (triangleTargets d) (triangleForms d)
        b b' := by
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hF h0 (isComplexFamily_scaledFamily_zero K)
  obtain ⟨f, hf⟩ := hL.exists_framing (left_mem_Icc.2 (zero_le_one (α := ℝ)))
  obtain ⟨σ, hσ⟩ := hL.exists_transportSign f b
  have key := transportSign_change_right (U0 := triangleSectionSubmodule d)
    (T0 := triangleTargetSubmodule d) (hL.isLinearMap (right_mem_Icc.2 (zero_le_one (α := ℝ))))
    (f₁ := b) (g := b') (by rw [h1]; exact hb) (by rw [h1]; exact hb') hσ
  rw [triangleOrientationSign_eq h0 hL hsgn hG hf key,
    triangleOrientationSign_eq h0 hL hsgn hG hf hσ, h1]
  exact mul_right_comm σ _ _

end One

/-- **The sign is transported along deformations**, if it is at the family `i`. -/
theorem triangleOrientationSign_transport {r : ℝ → StripRep d X}
    {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hF : F.ExtendsLocally)
    (hsgn : IsTriangleModelSigns sgn)
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsOverTriangle (scaledTriangleRep (r τ) (K τ) 0) (scaledFamily 0 (K τ)) ψ)
    (h1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      triangleScalingOperator (r τ) (K τ) 1 = triangleOperator (r τ) (K τ))
    (hL : IsTriangleFredholmFamily (fun z : ℝ × ℝ => triangleScalingOperator (r z.1) (K z.1) z.2)
      (Icc 0 1 ×ˢ Icc 0 1))
    (hbase : ∀ k₀ k₁ G₀ G₁ (f g : StripBorder d) σ,
      IsTriangleGauge F (scaledTriangleRep (r 0) (K 0) 0) x y v k₀ G₀ →
      IsTriangleGauge F (scaledTriangleRep (r 1) (K 1) 0) x y v k₁ G₁ →
      f.IsFraming (triangleScalingOperator (r 0) (K 0) 0) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
      g.IsFraming (triangleScalingOperator (r 1) (K 1) 0) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
      TransportSign (fun τ => triangleScalingOperator (r τ) (K τ) 0) (triangleSections d)
          (triangleTargets d) (triangleForms d) f g σ →
        triangleGaugeSign sgn F (scaledTriangleRep (r 1) (K 1) 0) x y v k₁ G₁ g =
          σ * triangleGaugeSign sgn F (scaledTriangleRep (r 0) (K 0) 0) x y v k₀ G₀ f)
    (hb : b.IsFraming (triangleOperator (r 0) (K 0)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (triangleOperator (r 1) (K 1)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    {σ : ℤ} (hσ : TransportSign (fun τ => triangleOperator (r τ) (K τ)) (triangleSections d)
      (triangleTargets d) (triangleForms d) b b' σ) :
    triangleOrientationSign sgn F x y v (K 1) (r 1) b' =
      σ * triangleOrientationSign sgn F x y v (K 0) (r 0) b := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hside : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTriangleFredholmFamily (triangleScalingOperator (r τ) (K τ)) (Icc 0 1) := fun τ hτ =>
    hL.comp (γ := fun t => (τ, t)) (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨hτ, ht⟩
  have hbot : IsTriangleFredholmFamily (fun τ => triangleScalingOperator (r τ) (K τ) 0)
      (Icc 0 1) :=
    hL.comp (γ := fun τ => (τ, (0 : ℝ))) (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, m0⟩
  obtain ⟨k₀, G₀, hG₀, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0 0) (Jbc := fun _ => K 0 0)
    (Jac := fun _ => K 0 0) hF (h0 0 m0) (isComplexFamily_scaledFamily_zero _)
  obtain ⟨k₁, G₁, hG₁, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0 0) (Jbc := fun _ => K 0 0)
    (Jac := fun _ => K 0 0) hF (h0 1 m1) (isComplexFamily_scaledFamily_zero _)
  obtain ⟨f, hf⟩ := (hside 0 m0).exists_framing m0
  obtain ⟨g, hg⟩ := (hside 1 m1).exists_framing m0
  obtain ⟨σ₀, h₀⟩ := (hside 0 m0).exists_transportSign f b
  obtain ⟨σ₁, h₁⟩ := (hside 1 m1).exists_transportSign g b'
  obtain ⟨τi, hi⟩ := hbot.exists_transportSign f g
  rw [triangleOrientationSign_eq (h0 0 m0) (hside 0 m0) hsgn hG₀ hf h₀,
    triangleOrientationSign_eq (h0 1 m1) (hside 1 m1) hsgn hG₁ hg h₁,
    hbase k₀ k₁ G₀ G₁ f g τi hG₀ hG₁ hf hg hi]
  have hσ' : TransportSign (fun τ => triangleScalingOperator (r τ) (K τ) 1) (triangleSections d)
      (triangleTargets d) (triangleForms d) b b' σ :=
    transportSign_congr (fun τ hτ u _ => by rw [h1 τ hτ]) hσ
  have key := hL.transportSign_square hf hg (by rw [← h1 0 m0] at hb; exact hb)
    (by rw [← h1 1 m1] at hb'; exact hb') h₀ hσ' hi h₁
  have hu := TransportSign.isUnit (U0 := triangleSectionSubmodule d)
    (T0 := triangleTargetSubmodule d) (fun t ht => (hside 1 m1).isLinearMap ht) h₁ hg
    (by rw [h1 1 m1]; exact hb')
  rcases Int.isUnit_iff.1 hu with e | e <;> rw [e] at key ⊢ <;> linear_combination
    -(triangleGaugeSign sgn F (scaledTriangleRep (r 0) (K 0) 0) x y v k₀ G₀ f) * key

end FarFloer.Signs

end
