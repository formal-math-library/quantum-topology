/-
Framings of the tori of a stabilised diagram whose new circles cross at any angle.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AngledSigns
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.SplitFrame

/-!
# Framed tori of a stabilisation with a crossing at any angle

Let the tori of a stabilised diagram be glued from those of the diagram and two curves that meet
once, each with a field of directions along it that coordinates straighten to the real unit.  Let
the fields differ at the crossing by the rotation with the angle `θ`.  Framings of the tori of the
diagram, completed by the two fields, frame the new tori, and at the generators the angle `θ` is
added.

## Main definitions

* `Supplements.ContactIndependence.IsGluedCrossing`: the tori are glued from two curves.

## Main results

* `Supplements.ContactIndependence.IsGluedCrossing.exists_framedTori`: the product framings.
* `Supplements.ContactIndependence.isGluedCrossing_of_isFlatCrossing`: a right angle.
-/

open scoped Manifold ContDiff Topology
open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Stab FarFloer.Signs

noncomputable section

namespace Supplements.ContactIndependence

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- The tori are glued from those of the families and two curves that meet once, along which
`ξ` and `η` are directions: coordinates make the curve real and the direction the unit, and at
the crossing `ξ` is `η` turned by the angle `θ`. -/
structure IsGluedCrossing (θ : ℝ) (e : OpenPartialHomeomorph S S') (W A B : Set S') (c : S')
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
  cross : ξ c = Complex.exp (θ * Complex.I) * η c
  isGeneric : IsGeneric fun _ : Fin 1 => θ
  flat_lower : ∀ p ∈ A, ∃ ψ : OpenPartialHomeomorph S' ℂ, p ∈ ψ.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
    (∀ q ∈ ψ.source ∩ A, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
    ∀ q ∈ ψ.source, q ∈ A ↔ (ψ q).im = 0
  flat_upper : ∀ p ∈ B, ∃ ψ : OpenPartialHomeomorph S' ℂ, p ∈ ψ.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
    (∀ q ∈ ψ.source ∩ B, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (η q * v : ℂ) = v) ∧
    ∀ q ∈ ψ.source, q ∈ B ↔ (ψ q).im = 0

variable {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'} {a b : Fin d → Set S}
  {Tα Tβ : Set (SymmetricProductSpace S' (d + 1))} {ξ η : S' → ℂ} {θ : ℝ}

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- A crossing at a right angle. -/
theorem isGluedCrossing_of_isFlatCrossing (h : IsFlatCrossing e W A B c a b Tα Tβ ξ η) :
    IsGluedCrossing (-(Real.pi / 2)) e W A B c a b Tα Tβ ξ η where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  isOpen := h.isOpen
  disjoint := h.disjoint
  lower_new := h.lower_new
  upper_new := h.upper_new
  inter_eq := h.inter_eq
  lower_source := h.lower_source
  upper_source := h.upper_source
  torus_lower := h.torus_lower
  torus_upper := h.torus_upper
  cross := by
    have h1 := I_mul_exp_crossAngle 1
    rw [Stab.turn_one, Complex.ofReal_one, mul_one] at h1
    rw [h.cross, ← mul_assoc, mul_comm (Complex.exp _), h1, one_mul]
  isGeneric := isGeneric_crossAngle
  flat_lower := h.flat_lower
  flat_upper := h.flat_upper

/-- A number turned by the angle is the number times the rotation. -/
theorem scalarBlock_turned (z : ℂ) (w : Fin 1 → ℂ) :
    scalarBlock z (TR.endRotation (fun _ => θ) 1 w) =
      scalarBlock (Complex.exp (θ * Complex.I) * z) w := by
  ext i
  simp [TR.endRotation_apply]
  ring

/-- **The product framings.**  Framings of the tori of the diagram that extend locally give
framings of the glued tori that extend locally, with the new crossing's angle added. -/
theorem IsGluedCrossing.exists_framedTori (h : IsGluedCrossing θ e W A B c a b Tα Tβ ξ η)
    {F : FramedTori (d := d) (torus a) (torus b)} (hF : F.ExtendsLocally) :
    ∃ F' : FramedTori (d := d + 1) Tα Tβ, F'.ExtendsLocally ∧
      (∀ x ∈ torus a, ∀ p ∈ A, ∀ v, F'.frameα (gluePoint e (x, p)) v = glueDeriv e (x, p)
        (blockMap (lastSplitting d) ((F.frameα x).restrictScalars ℝ) (scalarBlock (ξ p)) v)) ∧
      (∀ x ∈ torus b, ∀ p ∈ B, ∀ v, F'.frameβ (gluePoint e (x, p)) v = glueDeriv e (x, p)
        (blockMap (lastSplitting d) ((F.frameβ x).restrictScalars ℝ) (scalarBlock (η p)) v)) ∧
      ∀ x ∈ torus a ∩ torus b, F'.angle (gluePoint e (x, c)) = withAngle θ (F.angle x) := by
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
      angle := fun y => withAngle θ (F.angle (σ.symm y).1)
      bijective_α := fun y hy => (hα y hy).1
      bijective_β := fun y hy => (hβ y hy).1
      image_α := fun y hy => (hα y hy).2
      image_β := fun y hy => (hβ y hy).2
      smooth_α := fun γ s hγ hm v => contMDiffOn_frame_of_extendsLocallyAlong hαe hγ hm v
      smooth_β := fun γ s hγ hm v => contMDiffOn_frame_of_extendsLocallyAlong hβe hγ hm v
      isGeneric := fun y hy => by
        obtain ⟨x, hx, hq, rfl⟩ := hgen y hy
        rw [hsymm _ hq]
        exact isGeneric_withAngle h.isGeneric (F.isGeneric x hx)
      rotation := fun y hy v => by
        obtain ⟨x, hx, hq, rfl⟩ := hgen y hy
        rw [hsymm _ hq, hval ξ _ _ hq, hval η _ _ hq, endRotation_withAngle]
        refine congrArg (glueDeriv e (x, c)) ?_
        rw [← (lastSplitting d).inl_add_inr (blockMap (lastSplitting d)
            ((F.frameα x).restrictScalars ℝ) (scalarBlock (ξ c)) v),
          ← (lastSplitting d).inl_add_inr (blockMap (lastSplitting d)
            ((F.frameβ x).restrictScalars ℝ) (scalarBlock (η c)) _)]
        simp only [fst_blockMap, snd_blockMap, h.cross, scalarBlock_turned]
        rw [show (F.frameα x).restrictScalars ℝ ((lastSplitting d).fst v) = _ from
          F.rotation x hx _]
        rfl },
    ⟨hαe, hβe⟩,
    fun x hx p hp v => hval ξ _ _ (mem_piece_of_mem_torus h.lower_source hx (h.lower_new hp)) v,
    fun x hx p hp v =>
      hval η _ _ (mem_piece_of_mem_torus h.upper_source hx (h.upper_new hp)) v,
    fun x hx => ?_⟩
  show withAngle θ (F.angle (σ.symm _).1) = _
  rw [hsymm _ (mem_piece_of_mem_torus h.lower_source hx.1 (h.lower_new hc.1))]

end Supplements.ContactIndependence

end
