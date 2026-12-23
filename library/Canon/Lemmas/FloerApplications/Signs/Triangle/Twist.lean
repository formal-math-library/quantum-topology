/-
Systems of orientations of triangles twisted by signs of the classes.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedRepresentatives
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FloerAnalysis.Orientation.Twist

/-!
# Twists of systems for triangles

Let signs of the three kinds of classes of disks and of the classes of triangles be given, such
that splicing a disk at a corner multiplies the sign of a triangle by that of the disk.  They act
on a coherent system for triangles: it stays coherent for the three systems of disks multiplied by
their signs.

## Main definitions

* `FarFloer.Signs.twistTriangle`: the twisted system.

## Main results

* `FarFloer.Signs.hasIncomingLaw_twist`, `hasOutgoingLaw_twist`, `hasCornerLaw_twist`: the laws of
  splicing for twisted signs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton
  FarFloer.ContactIndependence FarFloer.ContactIndependence.TriangleOrientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Ta Tb Tc : Set X}
  {oab oab' : CoherentOrientation 𝒥ab Ta Tb} {obc obc' : CoherentOrientation 𝒥bc Tb Tc}
  {oac oac' : CoherentOrientation 𝒥ac Ta Tc}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Ta ∩ Tb)}

variable {o : TriangleDeterminantOrientation Ta Tb Tc 𝒦}
  {ε : ∀ ⦃x : ↥(Ta ∩ Tb)⦄ ⦃y : ↥(Tb ∩ Tc)⦄ ⦃v : ↥(Ta ∩ Tc)⦄,
    TriangleClass Ta Tb Tc (x : X) y v → ℤˣ}
  {χab : ∀ ⦃x' x : ↥(Ta ∩ Tb)⦄, WhitneyClass Ta Tb (x' : X) x → ℤˣ}
  {χbc : ∀ ⦃y' y : ↥(Tb ∩ Tc)⦄, WhitneyClass Tb Tc (y' : X) y → ℤˣ}
  {χac : ∀ ⦃v v' : ↥(Ta ∩ Tc)⦄, WhitneyClass Ta Tc (v : X) v' → ℤˣ}

/-- The law at the first corner after a twist of the signs. -/
theorem hasIncomingLaw_twist (h : o.HasIncomingLaw oab Jab Jbc Jac)
    (hab : ∀ ⦃x' x : ↥(Ta ∩ Tb)⦄ (φ : WhitneyClass Ta Tb (x' : X) x),
      HasSignRatio oab oab' φ (χab φ))
    (h₁ : ∀ ⦃x' x : ↥(Ta ∩ Tb)⦄ ⦃y : ↥(Tb ∩ Tc)⦄ ⦃v : ↥(Ta ∩ Tc)⦄
      (φ : WhitneyClass Ta Tb (x' : X) x) (ψ : TriangleClass Ta Tb Tc (x : X) y v),
      ε (x := x') (y := y) (v := v) (spliceFirst φ ψ) = χab φ * ε ψ) :
    (o.twist ε).HasIncomingLaw oab' Jab Jbc Jac := by
  intro x' x y v φ ψ K r' r b' b R hJ hK hr' hr hst' hst hfr hb' hb
  obtain ⟨T₀, h⟩ := h φ ψ K r' r b' b R hJ hK hr' hr hst' hst hfr hb' hb
  refine ⟨max T₀ (R + 1), fun T hT χ hχ => ?_⟩
  show (ε χ : ℤ) * o.sign χ K _ _ = StripRep.gluingSign b' b (_ * (ε ψ * o.sign ψ K r b))
  rw [h T ((le_max_left _ _).trans hT) χ hχ,
    eq_spliceFirst_of_glueIncoming hr' hr hst' hst ((le_max_right _ _).trans hT) hχ,
    h₁, hab φ Jab r' hJ hr' b' hb', Units.val_mul, ← gluingSign_mul]
  exact congrArg _ (by ring)

/-- The law at the last corner after a twist of the signs. -/
theorem hasOutgoingLaw_twist (h : o.HasOutgoingLaw oac Jab Jbc Jac)
    (hac : ∀ ⦃v v' : ↥(Ta ∩ Tc)⦄ (φ : WhitneyClass Ta Tc (v : X) v'),
      HasSignRatio oac oac' φ (χac φ))
    (h₃ : ∀ ⦃x : ↥(Ta ∩ Tb)⦄ ⦃y : ↥(Tb ∩ Tc)⦄ ⦃v v' : ↥(Ta ∩ Tc)⦄
      (ψ : TriangleClass Ta Tb Tc (x : X) y v) (φ : WhitneyClass Ta Tc (v : X) v'),
      ε (x := x) (y := y) (v := v') (spliceThird ψ φ) = ε ψ * χac φ) :
    (o.twist ε).HasOutgoingLaw oac' Jab Jbc Jac := by
  intro x y v v' ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb'
  obtain ⟨T₀, h⟩ := h ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb'
  refine ⟨max T₀ (R + 1), fun T hT χ hχ => ?_⟩
  show (ε χ : ℤ) * o.sign χ K _ _ = StripRep.gluingSign b b' (ε ψ * o.sign ψ K r b * _)
  rw [h T ((le_max_left _ _).trans hT) χ hχ,
    eq_spliceThird_of_glueOutgoing hr hr' hst hst' ((le_max_right _ _).trans hT) hχ,
    h₃, hac φ Jac r' hJ hr' b' hb', Units.val_mul, ← gluingSign_mul]
  exact congrArg _ (by ring)

/-- The law at the middle corner after a twist of the signs. -/
theorem hasCornerLaw_twist {x : ↥(Ta ∩ Tb)} {a : ZMod 2} (h : o.HasCornerLaw obc Jab Jbc Jac x a)
    (hbc : ∀ ⦃y' y : ↥(Tb ∩ Tc)⦄ (φ : WhitneyClass Tb Tc (y' : X) y),
      HasSignRatio obc obc' φ (χbc φ))
    (h₂ : ∀ ⦃x : ↥(Ta ∩ Tb)⦄ ⦃y' y : ↥(Tb ∩ Tc)⦄ ⦃v : ↥(Ta ∩ Tc)⦄
      (φ : WhitneyClass Tb Tc (y' : X) y) (ψ : TriangleClass Ta Tb Tc (x : X) y v),
      ε (x := x) (y := y') (v := v) (spliceSecond φ ψ) = χbc φ * ε ψ) :
    (o.twist ε).HasCornerLaw obc' Jab Jbc Jac x a := by
  intro y' y v ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb'
  obtain ⟨T₀, h⟩ := h ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb'
  refine ⟨max T₀ (R + 1), fun T hT χ hχ => ?_⟩
  show (ε χ : ℤ) * o.sign χ K _ _ = StripRep.gluingSign b' b (_ * (_ * (ε ψ * o.sign ψ K r b)))
  rw [h T ((le_max_left _ _).trans hT) χ hχ,
    eq_spliceSecond_of_glueCorner hr hr' hst hst' ((le_max_right _ _).trans hT) hχ,
    h₂, hbc φ Jbc r' hJ hr' b' hb', Units.val_mul, ← gluingSign_mul]
  exact congrArg _ (by ring)

/-- The system `o` multiplied by the signs `ε` of the classes of triangles: a system for `oab'`,
`obc'`, `oac'`, whose ratios to the systems of `o` are the factors of `ε` under splicing. -/
def twistTriangle (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (ε : ∀ ⦃x : ↥(Ta ∩ Tb)⦄ ⦃y : ↥(Tb ∩ Tc)⦄ ⦃v : ↥(Ta ∩ Tc)⦄,
      TriangleClass Ta Tb Tc (x : X) y v → ℤˣ)
    {χab : ∀ ⦃x' x : ↥(Ta ∩ Tb)⦄, WhitneyClass Ta Tb (x' : X) x → ℤˣ}
    {χbc : ∀ ⦃y' y : ↥(Tb ∩ Tc)⦄, WhitneyClass Tb Tc (y' : X) y → ℤˣ}
    {χac : ∀ ⦃v v' : ↥(Ta ∩ Tc)⦄, WhitneyClass Ta Tc (v : X) v' → ℤˣ}
    (hab : ∀ ⦃x' x : ↥(Ta ∩ Tb)⦄ (φ : WhitneyClass Ta Tb (x' : X) x),
      HasSignRatio oab oab' φ (χab φ))
    (hbc : ∀ ⦃y' y : ↥(Tb ∩ Tc)⦄ (φ : WhitneyClass Tb Tc (y' : X) y),
      HasSignRatio obc obc' φ (χbc φ))
    (hac : ∀ ⦃v v' : ↥(Ta ∩ Tc)⦄ (φ : WhitneyClass Ta Tc (v : X) v'),
      HasSignRatio oac oac' φ (χac φ))
    (h₁ : ∀ ⦃x' x : ↥(Ta ∩ Tb)⦄ ⦃y : ↥(Tb ∩ Tc)⦄ ⦃v : ↥(Ta ∩ Tc)⦄
      (φ : WhitneyClass Ta Tb (x' : X) x) (ψ : TriangleClass Ta Tb Tc (x : X) y v),
      ε (x := x') (y := y) (v := v) (spliceFirst φ ψ) = χab φ * ε ψ)
    (h₂ : ∀ ⦃x : ↥(Ta ∩ Tb)⦄ ⦃y' y : ↥(Tb ∩ Tc)⦄ ⦃v : ↥(Ta ∩ Tc)⦄
      (φ : WhitneyClass Tb Tc (y' : X) y) (ψ : TriangleClass Ta Tb Tc (x : X) y v),
      ε (x := x) (y := y') (v := v) (spliceSecond φ ψ) = χbc φ * ε ψ)
    (h₃ : ∀ ⦃x : ↥(Ta ∩ Tb)⦄ ⦃y : ↥(Tb ∩ Tc)⦄ ⦃v v' : ↥(Ta ∩ Tc)⦄
      (ψ : TriangleClass Ta Tb Tc (x : X) y v) (φ : WhitneyClass Ta Tc (v : X) v'),
      ε (x := x) (y := y) (v := v') (spliceThird ψ φ) = ε ψ * χac φ) :
    TriangleOrientation oab' obc' oac' Jab Jbc Jac 𝒦 G :=
  have h := o.exists_isTriangleDegree.choose_spec
  .ofDegree (o.toTriangleDeterminantOrientation.twist ε)
    ⟨h.of_framing, hasIncomingLaw_twist h.incoming hab h₁, hasOutgoingLaw_twist h.outgoing hac h₃,
      fun x => hasCornerLaw_twist (h.corner x) hbc h₂⟩
    fun _ hx => hasCornerLaw_twist (o.hasCornerLaw_zero hx) hbc h₂

end FarFloer.Signs
