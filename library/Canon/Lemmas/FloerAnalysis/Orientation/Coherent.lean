/-
Consequences of the laws of a coherent system of orientations, in every dimension.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming

/-!
# Consequences of coherence

Signs may be changed at the generators; a system is determined on one operator by one framing, on
glued operators by the factors, and an invertible operator that does not depend on time is
oriented positively.

## Main definitions

* `FloerAnalysis.Orientation.changeAtGenerators o f`: the sign at a class from `x` to `y`
  multiplied by `f x` and `f y`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- The system with the sign at a class from `x` to `y` multiplied by `f x` and `f y`: the change
of the orientations of the generators. -/
def changeAtGenerators (o : CoherentOrientation 𝒥 Tα Tβ) (f : ↥(Tα ∩ Tβ) → ℤˣ) :
    CoherentOrientation 𝒥 Tα Tβ where
  sign x y φ J r b := (f x * f y : ℤˣ) * o.sign φ J r b
  sign_eq_one_or x y φ J r b hJ hr hb := by
    rcases o.sign_eq_one_or φ J r b hJ hr hb with h | h <;>
      rcases Int.units_eq_one_or (f x * f y) with h' | h' <;> simp [h, h']
  sign_mul_relSign x y φ J r b b' hJ hr hb hb' := by
    rw [o.sign_mul_relSign φ J r b b' hJ hr hb hb', mul_assoc]
  sign_transport := by
    intros
    rw [mul_left_comm]
    refine congrArg (_ * ·) ?_
    apply o.sign_transport <;> assumption
  sign_reframe := by
    intros
    refine congrArg (_ * ·) ?_
    apply o.sign_reframe <;> assumption
  sign_glue x y z φ φ' J r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 := by
    obtain ⟨T₀, h⟩ := o.sign_glue φ φ' J r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨T₀, fun T hT ψ hψ => ?_⟩
    rw [h T hT ψ hψ]
    rcases Int.units_eq_one_or (f x) with hx | hx <;>
      rcases Int.units_eq_one_or (f y) with hy | hy <;>
        rcases Int.units_eq_one_or (f z) with hz | hz <;> simp [hx, hy, hz]
  sign_sphereSum := by
    intros
    refine congrArg (_ * ·) ?_
    apply o.sign_sphereSum <;> assumption

/-- The changed system orients every class from a generator to itself as the first one does. -/
theorem changeAtGenerators_sign_self (o : CoherentOrientation 𝒥 Tα Tβ) (f : ↥(Tα ∩ Tβ) → ℤˣ)
    {x : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) x)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d) :
    (changeAtGenerators o f).sign φ J r b = o.sign φ J r b := by
  show ((f x * f x : ℤˣ) : ℤ) * _ = _
  rw [Int.units_mul_self, Units.val_one, one_mul]

variable (o o' : CoherentOrientation 𝒥 Tα Tβ)

/-- Two systems that agree on one framing of an operator agree on all of them. -/
theorem sign_eq_of_framing {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} {b b' : StripBorder d}
    (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (h : o.sign φ J r b = o'.sign φ J r b) : o.sign φ J r b' = o'.sign φ J r b' := by
  rw [o.sign_mul_relSign φ J r b b' hJ hr hb hb', o'.sign_mul_relSign φ J r b b' hJ hr hb hb', h]

/-- A complete set of paths determines a system by splicing: two systems that agree on the two
factors agree on every framing of the glued operator. -/
theorem sign_eq_of_glue {x y z : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {φ' : WhitneyClass Tα Tβ (y : X) z} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r r' : StripRep d X} {b b' : StripBorder d} {R : ℝ} (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (hR : r.IsStaticBeyond R) (hR' : r'.IsStaticBeyond R)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (h : o.sign φ J r b = o'.sign φ J r b) (h' : o.sign φ' J r' b' = o'.sign φ' J r' b') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ ψ : WhitneyClass Tα Tβ (x : X) z, (r.glue r' T).IsOver ψ →
      ∀ c : StripBorder d, c.IsFraming ((r.glue r' T).operator J) (stripSections d)
          (stripTargets d) (stripForms d) →
        ((b.transport (stripShift (-T)) (stripShift T)).append
            (b'.transport (stripShift T) (stripShift (-T)))).IsFraming
          ((r.glue r' T).operator J) (stripSections d) (stripTargets d) (stripForms d) →
        o.sign ψ J (r.glue r' T) c = o'.sign ψ J (r.glue r' T) c := by
  obtain ⟨T₁, h1⟩ := o.sign_glue φ φ' J r r' b b' R hJ hr hr' hR hR' hm hb hb'
  obtain ⟨T₂, h2⟩ := o'.sign_glue φ φ' J r r' b b' R hJ hr hr' hR hR' hm hb hb'
  refine ⟨max T₁ T₂, fun T hT ψ hψ c hc hg => sign_eq_of_framing o o' hJ hψ hg hc ?_⟩
  rw [h1 T ((le_max_left _ _).trans hT) ψ hψ, h2 T ((le_max_right _ _).trans hT) ψ hψ, h, h']

/-- Splicing can be undone: two systems that agree on the glued operator and on one factor agree
on the other. -/
theorem sign_eq_of_glue_factor {x y z : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {φ' : WhitneyClass Tα Tβ (y : X) z} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r r' : StripRep d X} {b b' : StripBorder d} {R : ℝ} (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (hR : r.IsStaticBeyond R) (hR' : r'.IsStaticBeyond R)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (h : o.sign φ J r b = o'.sign φ J r b) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ ψ : WhitneyClass Tα Tβ (x : X) z, (r.glue r' T).IsOver ψ →
      o.sign ψ J (r.glue r' T) ((b.transport (stripShift (-T)) (stripShift T)).append
          (b'.transport (stripShift T) (stripShift (-T)))) =
        o'.sign ψ J (r.glue r' T) ((b.transport (stripShift (-T)) (stripShift T)).append
          (b'.transport (stripShift T) (stripShift (-T)))) →
      o.sign φ' J r' b' = o'.sign φ' J r' b' := by
  obtain ⟨T₁, h1⟩ := o.sign_glue φ φ' J r r' b b' R hJ hr hr' hR hR' hm hb hb'
  obtain ⟨T₂, h2⟩ := o'.sign_glue φ φ' J r r' b b' R hJ hr hr' hR hR' hm hb hb'
  refine ⟨max T₁ T₂, fun T hT ψ hψ hg => ?_⟩
  rw [h1 T ((le_max_left _ _).trans hT) ψ hψ, h2 T ((le_max_right _ _).trans hT) ψ hψ, h] at hg
  have e : ∀ a : ℤ, StripRep.gluingSign b b' a = StripRep.gluingSign b b' 1 * a := fun a => by
    unfold StripRep.gluingSign
    split_ifs <;> simp
  rw [e, e (o'.sign φ J r b * o'.sign φ' J r' b'), ← mul_assoc, ← mul_assoc] at hg
  refine mul_left_cancel₀ (mul_ne_zero (fun h0 => ?_) ?_) hg
  · rw [StripRep.gluingSign] at h0
    split_ifs at h0 <;> simp at h0
  · rcases o'.sign_eq_one_or φ J r b hJ hr hb with e' | e' <;> simp [e']

/-- Deformation carries agreement: two systems that agree on one end of a deformation agree on
the other. -/
theorem sign_eq_of_transport {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : ℝ → StripRep d X} {b b' : StripBorder d}
    {σ : ℤ} (hJ : ∀ τ ∈ Icc (0 : ℝ) 1, J τ ∈ 𝒥 ∧ (r τ).IsOver φ)
    (hJc : ContinuousOn J (Icc 0 1)) (hr : StripRep.IsContinuousFamily r (x : X) y)
    (hb : b.IsFraming ((r 0).operator (J 0)) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming ((r 1).operator (J 1)) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun τ => (r τ).operator (J τ)) (stripSections d) (stripTargets d)
      (stripForms d) b b' σ)
    (h : o.sign φ (J 0) (r 0) b = o'.sign φ (J 0) (r 0) b) :
    o.sign φ (J 1) (r 1) b' = o'.sign φ (J 1) (r 1) b' := by
  rw [o.sign_transport φ J r b b' σ hJ hJc hr hb hb' hσ,
    o'.sign_transport φ J r b b' σ hJ hJc hr hb hb' hσ, h]

/-- The border with no unknown and no equation. -/
def noBorder (d : ℕ) : StripBorder d :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- There is only one border with no unknown and no equation. -/
theorem eq_noBorder {b : StripBorder d} (hm : b.m = 0) (hn : b.n = 0) : b = noBorder d := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  obtain rfl : m = 0 := hm
  obtain rfl : n = 0 := hn
  rw [show ψ = Fin.elim0 from Subsingleton.elim _ _,
    show Q = fun _ => Fin.elim0 from Subsingleton.elim _ _,
    show A = 0 from Subsingleton.elim _ _]
  rfl

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A representative that does not depend on time is its gluing with itself. -/
theorem glue_self {r : StripRep d X} (h : ∀ p : ℝ × ℝ, ∀ t : ℝ, r.map p = r.map (p.1, t) ∧
      r.frame p = r.frame (p.1, t) ∧ r.coframe p = r.coframe (p.1, t) ∧
      r.potential p = r.potential (p.1, t)) (T : ℝ) : r.glue r T = r := by
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
    (Prod.ext (funext fun p => ?_) (funext fun p => ?_)))
  · show (if p.2 ≤ 0 then _ else _) = r.map p
    split_ifs <;> exact (h p _).1.symm
  · show (if p.2 ≤ 0 then _ else _) = r.frame p
    split_ifs <;> exact (h p _).2.1.symm
  · show (if p.2 ≤ 0 then _ else _) = r.coframe p
    split_ifs <;> exact (h p _).2.2.1.symm
  · show (if p.2 ≤ 0 then _ else _) = r.potential p
    split_ifs <;> exact (h p _).2.2.2.symm

/-- In every system the invertible operator of a constant disk is oriented positively. -/
theorem sign_noBorder {x : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) x}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (h : ∀ p : ℝ × ℝ, ∀ t : ℝ, r.map p = r.map (p.1, t) ∧
      r.frame p = r.frame (p.1, t) ∧ r.coframe p = r.coframe (p.1, t) ∧
      r.potential p = r.potential (p.1, t))
    (hb : (noBorder d).IsFraming (r.operator J) (stripSections d) (stripTargets d)
      (stripForms d)) : o.sign φ J r (noBorder d) = 1 := by
  have hst : r.IsStaticBeyond 0 := fun s t t' _ _ _ =>
    ⟨(h (s, t) t').1, (h (s, t) t').2.1, (h (s, t) t').2.2.2⟩
  obtain ⟨T₀, hT⟩ := o.sign_glue φ φ J r r (noBorder d) (noBorder d) 0 hJ hr hr hst hst
    (fun s _ => by simp) hb hb
  have h' := hT T₀ le_rfl φ (by rw [glue_self h]; exact hr)
  rw [glue_self h, eq_noBorder (b := ((noBorder d).transport _ _).append _) rfl rfl] at h'
  rcases o.sign_eq_one_or φ J r (noBorder d) hJ hr hb with e | e
  · exact e
  · rw [e] at h'
    norm_num [show (noBorder d).m = 0 from rfl] at h'

end FloerAnalysis.Orientation
