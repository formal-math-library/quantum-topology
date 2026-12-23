/-
Systems of orientations extend to all tamed paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.ConstantBoundary
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Multiplicative
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Representatives
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep
import Canon.Lemmas.FloerAnalysis.Orientation.Twist

/-!
# Extension to all tamed paths

Let the tori be framed and let a set of tamed paths contain the complex structure, any two of its
members being joined in it.  Every system of orientations for the set is then the restriction of
one for all tamed paths: a system for all of them differs from it by a sign of the classes, which
multiplies under juxtaposition and is one on disks that are constant on the circle, hence is kept
by sums with spheres, and the twist by this sign extends it.  The signed counts for the paths of
the set are unchanged.

## Main definitions and results

* `FarFloer.Signs.restrictPaths`: the restriction to fewer paths.
* `FarFloer.Signs.exists_extension_of_base`: a base system on more paths is enough.
* `FarFloer.Signs.exists_extension`: the extension.
* `FarFloer.Signs.diskSign_eq_of_sign_eq`: disks keep their signs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- A system for more paths, read on fewer. -/
def restrictPaths (o : CoherentOrientation 𝒥' Tα Tβ) (h : 𝒥 ⊆ 𝒥') :
    CoherentOrientation 𝒥 Tα Tβ where
  sign := o.sign
  sign_eq_one_or _ _ φ J r b hJ := o.sign_eq_one_or φ J r b (h hJ)
  sign_mul_relSign _ _ φ J r b b' hJ := o.sign_mul_relSign φ J r b b' (h hJ)
  sign_transport _ _ φ J r b b' σ hJ :=
    o.sign_transport φ J r b b' σ fun τ hτ => ⟨h (hJ τ hτ).1, (hJ τ hτ).2⟩
  sign_reframe _ _ φ J r q b hJ := o.sign_reframe φ J r q b (h hJ)
  sign_glue _ _ _ φ φ' J r r' b b' R hJ := o.sign_glue φ φ' J r r' b b' R (h hJ)
  sign_sphereSum _ _ φ φ' J r r' b n M p v Q hJ :=
    o.sign_sphereSum φ φ' J r r' b n M p v Q (h hJ)

/-- Systems whose signs agree at the paths of both give every orbit of disks one sign. -/
theorem diskSign_eq_of_sign_eq {o : CoherentOrientation 𝒥 Tα Tβ}
    {o' : CoherentOrientation 𝒥' Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ 𝒥)
    (hJ' : J ∈ 𝒥') {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    (h : ∀ (r : StripRep d X) (b : StripBorder d), r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        o'.sign φ J r b = o.sign φ J r b)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    o'.diskSign J φ O = o.diskSign J φ O := by
  have hiff : ∀ ε, o'.HasDiskSign J φ O ε ↔ o.HasDiskSign J φ O ε := fun ε => by
    constructor <;> rintro ⟨-, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, he⟩
    · exact ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, (h r b hr.1 hb).symm.trans he⟩
    · exact ⟨hJ', hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, (h r b hr.1 hb).trans he⟩
  classical
  exact if_congr (hiff 1) rfl (if_congr (hiff (-1)) rfl rfl)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]
  {F : FramedTori (d := d) Tα Tβ}

/-- **Extension from a base system.**  A system of orientations for a set of tamed paths as in
`exists_extension` is, at the framings of its paths, a twist of any system for more paths; so it is
the restriction of one for those. -/
theorem exists_extension_of_base (hfl : HasFlatCharts (d := d) Tα Tβ) (hF : F.ExtendsLocally)
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J)
    (hjoin : ∀ J₀ ∈ 𝒥, ∀ J₁ ∈ 𝒥, ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    {Ji : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJi : Ji ∈ 𝒥)
    (hi : ∀ (s : ℝ) (q : X) (v : Fin d → ℂ), Ji s q v = (Complex.I • v : Fin d → ℂ))
    (hconst : ∀ (o o' : CoherentOrientation 𝒥 Tα Tβ) (x : ↥(Tα ∩ Tβ))
      (w : C(Metric.closedBall (0 : ℂ) 1, X)) (hw : IsWhitneyDisk Tα Tβ (x : X) x w),
      (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) →
      (∃ ε : ℤˣ, HasSignRatio (x := x) (y := x) o o' (Quot.mk _ ⟨w, hw⟩) ε) →
        HasSignRatio (x := x) (y := x) o o' (Quot.mk _ ⟨w, hw⟩) 1)
    (O : CoherentOrientation 𝒥' Tα Tβ) (h : 𝒥 ⊆ 𝒥') (o : CoherentOrientation 𝒥 Tα Tβ) :
    ∃ o' : CoherentOrientation 𝒥' Tα Tβ,
      ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
        (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d),
        J ∈ 𝒥 → r.IsOver φ →
        b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
          o'.sign φ J r b = o.sign φ J r b := by
  have hT : HasTransports 𝒥 Tα Tβ := hasTransports_of_tamed hF h𝒥
  set o₁ := restrictPaths O h
  have hratio : ∀ {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y),
      ∃ ε : ℤˣ, HasSignRatio o₁ o φ ε := fun φ =>
    exists_hasSignRatio hfl hT (fun _ hJ => (h𝒥 _ hJ).1) hjoin o₁ o φ
  choose χ hχ using fun (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) => hratio φ
  have huniq : ∀ {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y) (ε : ℤˣ),
      HasSignRatio o₁ o φ ε → χ x y φ = ε := fun {x y} φ ε hε => by
    obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static hfl hF x.2 y.2 φ 0
    obtain ⟨b, hb⟩ := (h𝒥 Ji hJi).exists_framing hF hr
    exact (hχ x y φ Ji r hJi hr).unique (hε Ji r hJi hr) hJi hr hb
  have hmul : ∀ {x y z : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
      (φ' : WhitneyClass Tα Tβ (y : X) z),
      χ x z (juxtapose φ φ') = χ x y φ * χ y z φ' := fun φ φ' =>
    huniq _ _ (hasSignRatio_juxtapose hfl hF hJi (fun s _ => hi s) (hratio _) (hχ _ _ φ)
      (hχ _ _ φ'))
  refine ⟨twist O (fun x y φ => χ x y φ) (fun x y z φ φ' ψ r r' R T hr hr' hst hst' _ hT hψ => ?_)
    (fun x y φ φ' J r r' n M p v hr hr' hs => ?_), fun x y φ J r b hJ hr hb => ?_⟩
  · rw [eq_juxtapose_of_isOver_glue x.2 y.2 z.2 hr hr' hst hst' hT hψ]
    exact hmul φ φ'
  · obtain ⟨w, hw, hwx, he⟩ := exists_juxtapose_of_isSphereSum x.2 y.2 hr hr' hs
    refine ((congrArg (χ x y) he).symm.trans (hmul _ φ)).trans ?_
    rw [huniq _ 1 (hconst _ _ x w hw hwx (hratio _)), one_mul]
  · exact (hχ x y φ J r hJ hr b hb).symm

/-- **Extension.**  A system of orientations for a set of tamed paths that contains the complex
structure and in which any two paths are joined is the restriction of one for all tamed paths,
when any two systems for the set agree over the classes of disks that are constant on the circle;
they do on compact targets. -/
theorem exists_extension (hfl : HasFlatCharts (d := d) Tα Tβ) (hF : F.ExtendsLocally)
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J)
    (hjoin : ∀ J₀ ∈ 𝒥, ∀ J₁ ∈ 𝒥, ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    {Ji : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJi : Ji ∈ 𝒥)
    (hi : ∀ (s : ℝ) (q : X) (v : Fin d → ℂ), Ji s q v = (Complex.I • v : Fin d → ℂ))
    (hconst : ∀ (o o' : CoherentOrientation 𝒥 Tα Tβ) (x : ↥(Tα ∩ Tβ))
      (w : C(Metric.closedBall (0 : ℂ) 1, X)) (hw : IsWhitneyDisk Tα Tβ (x : X) x w),
      (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) →
      (∃ ε : ℤˣ, HasSignRatio (x := x) (y := x) o o' (Quot.mk _ ⟨w, hw⟩) ε) →
        HasSignRatio (x := x) (y := x) o o' (Quot.mk _ ⟨w, hw⟩) 1)
    (o : CoherentOrientation 𝒥 Tα Tβ) :
    ∃ o' : CoherentOrientation {J | IsTamedPath Tα Tβ J} Tα Tβ,
      ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
        (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d),
        J ∈ 𝒥 → r.IsOver φ →
        b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
          o'.sign φ J r b = o.sign φ J r b := by
  obtain ⟨O⟩ := nonempty_coherentOrientation hF
    (P := {J | IsTamedPath Tα Tβ J}) fun _ hJ => hJ
  exact exists_extension_of_base hfl hF h𝒥 hjoin hJi hi hconst O (fun _ hJ => h𝒥 _ hJ) o

end FarFloer.Signs

end
