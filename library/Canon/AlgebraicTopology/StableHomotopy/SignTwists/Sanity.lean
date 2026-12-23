import Canon.AlgebraicTopology.StableHomotopy.SignTwists
import Canon.AlgebraicTopology.StableHomotopy.SignTwist.Sanity

/-!
# Tests for the pair of twists `(X^δ, X^γ)`

The components of `GSpectrum.signTwists X` are the twists `X^δ` and `X^γ`, in this order. The
order is seen in the actions: on the first component `ℤ/2` acts on a loop in `X ∧ S^σ` point by
point, on the second it acts on a loop in `X ∧ S¹` through `X` and through the reflection of the
loop parameter. It is also seen in the relations `δ + 1 = σ` and `γ + σ = 1`: the evaluation maps
`X^δ ∧ S¹ → X ∧ S^σ` and `X^γ ∧ S^σ → X ∧ S¹` are Borel weak equivalences. Both components have
the underlying spectrum `Ω (X ∧ S¹)`, and on the twists of the sphere spectrum with the trivial
action the generator of `ℤ/2` acts non-trivially. A value tells the components apart: the image
under the generator of the loop that runs around once in the first half of the time and then
rests is, at the time `1/8`, off the base point in the first twist and at it in the second.
-/

namespace GSpectrum

open CategoryTheory
open scoped unitInterval

variable (X : GSpectrum.{0} ℤˣ)

/-- The first component of the pair of twists is `X^δ`. -/
theorem signTwists_fst : (signTwists X).1 = deltaTwist X := rfl

/-- The second component of the pair of twists is `X^γ`. -/
theorem signTwists_snd : (signTwists X).2 = gammaTwist X := rfl

/-- The action on the first twist `X^δ`, the loops in `X ∧ S^σ`: the group acts on a loop point
by point, `(g • p) t = g • p t`, and does not act on the loop parameter. -/
theorem signTwists_fst_act_apply (n : ℕ) (g : ℤˣ)
    (p : Path (X.smashSign.base n) (X.smashSign.base n)) (t : I) :
    (show Path (X.smashSign.base n) (X.smashSign.base n) from (signTwists X).1.act n g p) t =
      X.smashSign.act n g (p t) := rfl

/-- The action on the second twist `X^γ`, the loops in `X ∧ S¹`: the group acts through `X` and
reflects the loop parameter, `(g • p) t = g • p (g • t)`. -/
theorem signTwists_snd_act_apply (n : ℕ) (g : ℤˣ)
    (p : Path (X.suspension.base n) (X.suspension.base n)) (t : I) :
    (show Path (X.suspension.base n) (X.suspension.base n) from (signTwists X).2.act n g p) t =
      X.suspension.act n g (p (signReflection g t)) := rfl

/-- Both twists have the underlying spectrum `Ω (X ∧ S¹)`, which is weakly equivalent to the
underlying spectrum of `X`: the twists change the action only. -/
theorem signTwists_toSequentialSpectrum :
    (signTwists X).1.toSequentialSpectrum = X.toSequentialSpectrum.suspension.loop ∧
      (signTwists X).2.toSequentialSpectrum = X.toSequentialSpectrum.suspension.loop :=
  ⟨rfl, rfl⟩

/-- The relation `δ + 1 = σ` for the first twist: the evaluation map `X^δ ∧ S¹ → X ∧ S^σ`,
`[p, t] ↦ p t`, is a Borel weak equivalence, so `S¹ ∧ X^δ` and `S^σ ∧ X` are isomorphic in
`ho Sh_{ℤ/2}`. -/
theorem borelWeakEquivalences_circleLoopCounit_signTwists_fst :
    borelWeakEquivalences ℤˣ
      (show (signTwists X).1.suspension ⟶ X.smashSign from circleLoopCounit X.smashSign) :=
  borelWeakEquivalences_circleLoopCounit X.smashSign

/-- The relation `γ + σ = 1` for the second twist: the evaluation map `X^γ ∧ S^σ → X ∧ S¹`,
`[p, t] ↦ p t`, is a Borel weak equivalence, so `S^σ ∧ X^γ` and `S¹ ∧ X` are isomorphic in
`ho Sh_{ℤ/2}`. -/
theorem borelWeakEquivalences_signLoopCounit_signTwists_snd :
    borelWeakEquivalences ℤˣ
      (show (signTwists X).2.smashSign ⟶ X.suspension from signLoopCounit X.suspension) :=
  borelWeakEquivalences_signLoopCounit X.suspension

/-- Twisting by `δ` after twisting the suspension by `γ`, and conversely, gives back `X` up to
Borel weak equivalence of suspensions: the maps `X ∧ S¹ → (X ∧ S^σ)^γ` and
`X ∧ S^σ → (X ∧ S¹)^δ` are Borel weak equivalences. -/
theorem borelWeakEquivalences_to_signTwists :
    borelWeakEquivalences ℤˣ
        (show X.suspension ⟶ (signTwists X.smashSign).2 from toGammaTwistSmashSign X) ∧
      borelWeakEquivalences ℤˣ
        (show X.smashSign ⟶ (signTwists X.suspension).1 from toDeltaTwistSuspension X) :=
  ⟨borelWeakEquivalences_toGammaTwistSmashSign X, borelWeakEquivalences_toDeltaTwistSuspension X⟩

/-- On the homotopy groups of both twists of a spectrum `J` with the trivial action, the generator
`-1` of `ℤ/2` acts by the inversion `z ↦ z⁻¹`: the spheres `S^δ` and `S^γ` are spheres `S⁰` on
which the generator acts by a map of degree `-1`. -/
theorem homotopyGroupMap_actHom_signTwists_trivial (J : SequentialSpectrum.{0}) (k : ℤ) :
    (∀ z : (signTwists ((trivial ℤˣ).obj J)).1.toSequentialSpectrum.homotopyGroup k,
        SequentialSpectrum.Hom.homotopyGroupMap ((signTwists ((trivial ℤˣ).obj J)).1.actHom (-1))
          k z = z⁻¹) ∧
      ∀ z : (signTwists ((trivial ℤˣ).obj J)).2.toSequentialSpectrum.homotopyGroup k,
        SequentialSpectrum.Hom.homotopyGroupMap ((signTwists ((trivial ℤˣ).obj J)).2.actHom (-1))
          k z = z⁻¹ :=
  ⟨homotopyGroupMap_actHom_deltaTwist_trivial J k, homotopyGroupMap_actHom_gammaTwist_trivial J k⟩

/-- On neither twist of the sphere spectrum with the trivial action does the generator of `ℤ/2`
act trivially. -/
theorem signTwists_trivial_sphereSpectrum_act_ne :
    (∃ p : (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).1.space 0,
        (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).1.act 0 (-1) p ≠ p) ∧
      ∃ p : (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).2.space 0,
        (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).2.act 0 (-1) p ≠ p :=
  ⟨deltaTwist_trivial_sphereSpectrum_act_ne, gammaTwist_trivial_sphereSpectrum_act_ne⟩

/-- The two twists are not interchangeable: on the sphere spectrum with the trivial action, the
loop that runs once around `S⁰ ∧ S¹` in the first half of the time and then rests is moved by the
generator of `ℤ/2` to different loops in the two twists. In `S^δ` the image runs around backwards
in the first half of the time; in `S^γ` the image rests first. -/
theorem signTwists_trivial_sphereSpectrum_act_ne_act :
    ∃ p : Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
        (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0),
      (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).1.act 0 (-1) p ≠
        (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).2.act 0 (-1) p := by
  have h8 : ((1 / 8 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h4 : ((1 / 4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h34 : ((3 / 4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨(SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0
    spherePoint).trans (Path.refl _), fun h => ?_⟩
  have key := congrArg (fun q : Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
    (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0) => q ⟨1 / 8, h8⟩) h
  have e1 : ((SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0
      spherePoint).trans (Path.refl _)) ⟨1 / 8, h8⟩ =
      SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0 (spherePoint, ⟨1 / 4, h4⟩) := by
    rw [Path.trans_apply, dif_pos (by norm_num : ((1 / 8 : ℝ)) ≤ 1 / 2)]
    exact congrArg (fun u : I => SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0
      (spherePoint, u)) (Subtype.ext (by norm_num))
  have e2 : ((SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0
      spherePoint).trans (Path.refl _)) (signReflection (-1) ⟨1 / 8, h8⟩) =
      SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0 := by
    rw [Path.trans_apply, dif_neg (by
      show ¬ ((1 : ℝ) - 1 / 8) ≤ 1 / 2
      norm_num)]
    rfl
  have hne : ¬ SequentialSpectrum.sphereSpectrum.{0}.IsCollapsed I {0, 1} 0
      (spherePoint, (⟨3 / 4, h34⟩ : I)) := by
    rintro (h' | h' | h')
    · exact spherePoint_ne_base h'
    · exact absurd (congrArg Subtype.val h') (by norm_num)
    · exact absurd (congrArg Subtype.val (Set.mem_singleton_iff.1 h')) (by norm_num)
  have key' : SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0 (spherePoint, ⟨3 / 4, h34⟩) =
      SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0 := by
    have l : (show Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
          (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0) from
          (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).1.act 0 (-1)
            ((SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0
              spherePoint).trans (Path.refl _))) ⟨1 / 8, h8⟩ =
        SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0 (spherePoint, ⟨3 / 4, h34⟩) := by
      refine (congrArg (((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).smashSign.act 0
        (-1)) e1).trans ?_
      exact congrArg (fun u : I => SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0
        (spherePoint, u)) (Subtype.ext (by
          show (1 : ℝ) - 1 / 4 = 3 / 4
          norm_num))
    have r : (show Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
          (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0) from
          (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).2.act 0 (-1)
            ((SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0
              spherePoint).trans (Path.refl _))) ⟨1 / 8, h8⟩ =
        SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0 :=
      congrArg (((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).suspension.act 0 (-1)) e2
    exact l.symm.trans (key.trans r)
  have h2 := SequentialSpectrum.smashSpace_mk_injective_of_not_isCollapsed _ I {0, 1} 0 hne
    (key'.trans (show SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0 =
      SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0
        (SequentialSpectrum.sphereSpectrum.{0}.base 0, 0) from rfl))
  exact spherePoint_ne_base (congrArg Prod.fst h2)

/-- The first twist is `S^δ` and the second is `S^γ`, told apart by a value: on the sphere
spectrum with the trivial action, take a point `x` of the zeroth space other than the base point
and the loop that runs once around `S⁰ ∧ S¹` through `x` in the first half of the time and then
rests. At the time `1/8` its image under the generator of `ℤ/2` is not the base point in the
first twist, where the image runs around backwards in the first half of the time, and it is the
base point in the second twist, where the image rests first. -/
theorem signTwists_trivial_sphereSpectrum_act_eighth
    (x : SequentialSpectrum.sphereSpectrum.{0}.space 0)
    (hx : x ≠ SequentialSpectrum.sphereSpectrum.{0}.base 0) :
    (show Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
          (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0) from
        (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).1.act 0 (-1)
          ((SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0 x).trans
            (Path.refl _))) ⟨1 / 8, ⟨by norm_num, by norm_num⟩⟩ ≠
        SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0 ∧
      (show Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
          (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0) from
        (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).2.act 0 (-1)
          ((SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0 x).trans
            (Path.refl _))) ⟨1 / 8, ⟨by norm_num, by norm_num⟩⟩ =
        SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0 := by
  have h8 : ((1 / 8 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h4 : ((1 / 4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h34 : ((3 / 4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e1 : ((SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0
      x).trans (Path.refl _)) ⟨1 / 8, h8⟩ =
      SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0 (x, ⟨1 / 4, h4⟩) := by
    rw [Path.trans_apply, dif_pos (by norm_num : ((1 / 8 : ℝ)) ≤ 1 / 2)]
    exact congrArg (fun u : I => SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0
      (x, u)) (Subtype.ext (by norm_num))
  have e2 : ((SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0
      x).trans (Path.refl _)) (signReflection (-1) ⟨1 / 8, h8⟩) =
      SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0 := by
    rw [Path.trans_apply, dif_neg (by
      show ¬ ((1 : ℝ) - 1 / 8) ≤ 1 / 2
      norm_num)]
    rfl
  have hne : ¬ SequentialSpectrum.sphereSpectrum.{0}.IsCollapsed I {0, 1} 0
      (x, (⟨3 / 4, h34⟩ : I)) := by
    rintro (h' | h' | h')
    · exact hx h'
    · exact absurd (congrArg Subtype.val h') (by norm_num)
    · exact absurd (congrArg Subtype.val (Set.mem_singleton_iff.1 h')) (by norm_num)
  refine ⟨fun h => ?_, ?_⟩
  · have l : (show Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
          (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0) from
          (signTwists ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).1.act 0 (-1)
            ((SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0
              x).trans (Path.refl _))) ⟨1 / 8, h8⟩ =
        SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0 (x, ⟨3 / 4, h34⟩) := by
      refine (congrArg (((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).smashSign.act 0
        (-1)) e1).trans ?_
      exact congrArg (fun u : I => SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0
        (x, u)) (Subtype.ext (by
          show (1 : ℝ) - 1 / 4 = 3 / 4
          norm_num))
    have h2 := SequentialSpectrum.smashSpace_mk_injective_of_not_isCollapsed _ I {0, 1} 0 hne
      ((l.symm.trans h).trans (show SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0 =
        SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0
          (SequentialSpectrum.sphereSpectrum.{0}.base 0, 0) from rfl))
    exact hx (congrArg Prod.fst h2)
  · exact congrArg (((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).suspension.act 0
      (-1)) e2

end GSpectrum
