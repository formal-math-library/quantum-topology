/-
Lemmas only: coordinate systems of orientations near a parameter of a deformation.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateUnique
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.PushedSigns
import Canon.Lemmas.FloerApplications.Signs.Moving.NearbySigns
import Canon.Lemmas.FloerApplications.Signs.MovingFrames
import Canon.Lemmas.FloerApplications.Signs.Proofs.FiniteLoops
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.LocalStep

/-!
# Coordinate systems near a parameter

Diffeomorphisms of symmetric products that move with a parameter carry the tori of a diagram to
those of its images, and systems of orientations with them.  Near a parameter where they are
biholomorphic they carry coordinate systems to coordinate systems: over finitely many loops the
signs of moving coordinate frames are the carried ones, and these loops decide.

## Main results

* `FarFloer.Signs.eventually_isCoordinateSystem`: coordinate systems are carried to such.
-/

open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.PathCoefficients
open HeegaardFloer.SignedStages FarFloer.Sutured FloerTheory.TwistedInfinity
open FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.SymFamily FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {T : ℝ → Type} [∀ a, TopologicalSpace (T a)]
  [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)] [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a} {hh : ∀ a, IsOrientationPreservingOn (h a) univ}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}

/-- **Coordinate systems near a parameter**: those carried from coordinate systems are coordinate
systems, if the diffeomorphisms are homotopic to the maps of the surfaces on Whitney discs. -/
theorem eventually_isCoordinateSystem {t₀ : ℝ}
    (hΦ : ∀ a, ∀ s ∈ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper),
      Φ a s = symmetricHomeomorph (h a) s)
    (h₀ : pullbackPath (Φ t₀) (complexPath _ _) = complexPath _ _)
    (hs : ∀ z, ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin D.d → ℂ)) =>
        coefficients (pullbackPath (Φ b.1) (complexPath _ _)) z b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) z).target)))
    (ht : ∀ᶠ a in 𝓝 t₀, IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (pullbackPath (Φ a) (complexPath _ _))) :
    ∀ᶠ a in 𝓝 t₀, (∀ (x y : D.Generator)
        (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : SymmetricProductSpace D.Surface D.d) y u →
          (((Φ a).toHomeomorph : C(_, _)).comp u).HomotopicWith
            ((symmetricMap (h a)).comp u)
            (IsWhitneyDisk (torus (range ∘ (D.pushforward (h a) (hh a)).lower))
              (torus (range ∘ (D.pushforward (h a) (hh a)).upper))
              (symmetricHomeomorph (h a) x.1) (symmetricHomeomorph (h a) y.1))) →
      ∀ μ : TamedOrientations D → TamedOrientations (D.pushforward (h a) (hh a)),
        (∀ o o₂ (x y : D.Generator) (φ : Cls D.lower D.upper x y) ε, HasSignRatio o o₂ φ ε →
          HasSignRatio (x := D.pushGenerator (h a) (hh a) x) (y := D.pushGenerator (h a) (hh a) y)
            (μ o) (μ o₂) (D.pushClass (h a) (hh a) x.1 y.1 φ) ε) →
        (∀ o, IsCarried (Φ a) o (μ o)) →
          ∀ o, IsCoordinateSystem o → IsCoordinateSystem (μ o) := by
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion D.d
  obtain ⟨F, θ, c, hF, hFα, hFβ, hθ, hc, hc₀, hF'⟩ := exists_movingFrames (hh := hh) hΦ h₀
    fun q _ => by
      simp only [← coefficients_self (pullbackPath (Φ _) (complexPath _ _)) 0 q]
      exact (hs q).continuousOn.comp_continuous (f := fun a : ℝ =>
        (a, ((0 : ℝ), extChartAt 𝓘(ℝ, Fin D.d → ℂ) q q))) (by fun_prop)
        fun a => ⟨mem_univ _, left_mem_Icc.2 zero_le_one, mem_extChartAt_target q⟩
  choose F' hF' hα' hβ' hangle hfα hfβ using hF'
  have hM : AreMovingFrames Φ F F' (fun a q => Matrix.diagonal (c a q)) (fun _ _ => 1) t₀ :=
    { image_α := fun a => image_torus_of_entrywise fun s hs => hΦ a s (Or.inl hs)
      image_β := fun a => image_torus_of_entrywise fun s hs => hΦ a s (Or.inr hs)
      extendsLocally := hF
      extendsLocally' := hF'
      frameα :=
        { apply_eq := fun a q hq v => by simpa only [Matrix.mulVec_diagonal] using hfα a q hq v
          continuousOn := continuous_id.matrix_diagonal.comp_continuousOn hc
          eq_one := fun q hq => by rw [hc₀ q hq, ← Matrix.diagonal_one]; rfl }
      frameβ :=
        { apply_eq := fun a q hq v => by simpa only [Matrix.one_mulVec] using hfβ a q hq v
          continuousOn := continuousOn_const
          eq_one := fun _ _ => rfl }
      continuous_angle := fun q hq => by simpa only [hangle _ q hq] using (hθ q hq).1
      angle_eq := fun q hq => (hangle _ q hq).trans (hθ q hq).2 }
  obtain ⟨Λ, hΛ, hloop⟩ := exists_finite_loops D
  have := D.finite_generator
  have hev : ∀ᶠ a in 𝓝 t₀, ∀ x : D.Generator, ∀ φ ∈ Λ x, ∃ (q : StripRep D.d _)
      (b : StripBorder D.d), q.IsOver φ ∧
      b.IsFraming (q.operator (pullbackPath (Φ a) (complexPath _ _))) (stripSections D.d)
        (stripTargets D.d) (stripForms D.d) ∧
      orientationSign sgn (F' a) (Φ a x) (Φ a x) (complexPath D.d _) (pushRep (Φ a) q) b =
        orientationSign sgn F x x (pullbackPath (Φ a) (complexPath _ _)) q b :=
    eventually_all.2 fun x => (hΛ x).eventually_all.2 fun φ _ =>
      hM.eventually_orientationSign_eq hsys hins (hasFlatCharts_pointed D)
        (fun a => intertwines_pullbackPath (Φ a) _) h₀ hs ht
        (fun a => isTamedPath_complexPath (D.pushforward (h a) (hh a))) x.2 φ
  filter_upwards [hev, ht] with a ha hta hhom μ hμ hC o ho
  let O : TamedSystem D := orientationOfSigns hsys hins hF fun _ h => h
  let O' : TamedSystem (D.pushforward (h a) (hh a)) :=
    orientationOfSigns hsys hins (hF' a) fun _ h => h
  obtain ⟨ν, -, hν⟩ := exists_backward_of_hasSignRatio hμ
  -- over the loops the system of the image frames is the carried one
  have hone : ∀ x, ∀ φ ∈ Λ x, HasSignRatio (x := x) (y := x) O (ν O') φ 1 := by
    intro x φ hφ
    obtain ⟨q, b, hq, hb, e⟩ := ha x φ hφ
    obtain ⟨ε, hε⟩ := exists_hasSignRatio_tamed O (ν O') (x := x) (y := x) φ
    have hx : Φ a x = symmetricHomeomorph (h a) x.1 := hΦ a x (Or.inl x.2.1)
    have hr : (pushRep (Φ a) q).IsOver (D.pushClass (h a) (hh a) x.1 x.1 φ) :=
      Degeneration.classImage_eq_pushClass (fun s hs => hΦ a s (Or.inl hs))
        (fun s hs => hΦ a s (Or.inr hs)) hhom φ ▸
          isOver_pushRep (hM.image_α a) (hM.image_β a) hx hx hq
    have h1 := hasSignRatio_mul (x := D.pushGenerator (h a) (hh a) x)
      (y := D.pushGenerator (h a) (hh a) x) (hμ _ _ x x φ ε hε).symm
      (hν O' (D.pushGenerator (h a) (hh a) x) (D.pushGenerator (h a) (hh a) x)
        (D.pushClass (h a) (hh a) x.1 x.1 φ))
    have h2 := h1 (complexPath _ _) (pushRep (Φ a) q)
      (isTamedPath_complexPath (D.pushforward (h a) (hh a))) hr b
      (by rwa [operator_pushRep (intertwines_pullbackPath (Φ a) (complexPath _ _))])
    rw [hC O x x φ q b hq hb] at h2
    rw [hx] at e
    have h3 : O.sign (x := x) (y := x) φ (pullbackPath (Φ a) (complexPath _ _)) q b =
      (ε * 1 : ℤˣ) * O.sign (x := x) (y := x) φ _ q b := e.symm.trans h2
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact hε
    · rcases O.sign_eq_one_or (x := x) (y := x) φ _ q b hta hq hb with e' | e' <;>
        simp [e'] at h3
  obtain ⟨m, hm⟩ := hloop O (ν O') hone
  obtain ⟨n, hn⟩ := (isCoordinateSystem_orientationOfSigns hsys hins hF hFα
    hFβ).exists_hasSignRatio (P := D) ho
  let g := (D.pushGenerator (h a) (hh a)).symm
  refine ⟨sgn, hsys, hins, F' a, hF' a, fun x => m (g x) * n (g x), hα' a, hβ' a, fun x' y' ψ => ?_⟩
  obtain ⟨x, rfl⟩ := (D.pushGenerator (h a) (hh a)).surjective x'
  obtain ⟨y, rfl⟩ := (D.pushGenerator (h a) (hh a)).surjective y'
  obtain ⟨φ, rfl⟩ := (D.pushClass (h a) (hh a) x.1 y.1).surjective ψ
  have h1 := hasSignRatio_mul (x := D.pushGenerator (h a) (hh a) x)
    (y := D.pushGenerator (h a) (hh a) y) (hν O' _ _ (D.pushClass (h a) (hh a) x.1 y.1 φ))
    (hμ _ _ x y φ _ (hasSignRatio_mul (hm x y φ) (hn x y φ)))
  rw [one_mul, mul_mul_mul_comm] at h1
  simp only [g, Equiv.symm_apply_apply]
  exact h1

end FarFloer.Signs
