/-
Systems of orientations of a diagram and of its stabilisation that orient images alike.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AngledFrames
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.CarriedFrames

/-!
# Systems of a diagram and of its stabilisation

Let the tori of a stabilised diagram be glued from those of the diagram and two curves that meet
once, in `c`.  Then the diagram and the stabilised one have systems of orientations that give equal
signs to a disc and to one whose boundary is the first boundary with `c` added.

## Main results

* `Supplements.ContactIndependence.contMDiffAt_gluePoint_left`: gluing a fixed point is smooth.
* `Supplements.ContactIndependence.IsGluedCrossing.exists_orientsImages`: the systems.
-/

open scoped Manifold ContDiff Topology
open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Stab FarFloer.Signs FarFloer.ContactIndependence

noncomputable section

namespace Supplements.ContactIndependence

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'}

/-- Gluing a fixed point is smooth, with the derivative of gluing along the first factor. -/
theorem contMDiffAt_gluePoint_left (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) {x : SymmetricProductSpace S d} {p : S'}
    (hx : (x, p) ∈ piece d e W) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (fun y => gluePoint e (y, p)) x ∧
      ∀ v : Fin d → ℂ, (show Fin (d + 1) → ℂ from
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun y => gluePoint e (y, p)) x v) =
        glueDeriv e (x, p) ((lastSplitting d).inl v) := by
  have h1 := contMDiffAt_gluePoint he hes hx
  have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
      (fun y : SymmetricProductSpace S d => (y, p)) x :=
    contMDiffAt_id.prodMk contMDiffAt_const
  refine ⟨ContMDiffAt.comp (g := gluePoint (d := d) e) x h1 h2, fun v => ?_⟩
  have h3 := mfderiv_comp (g := gluePoint (d := d) e) x
    (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
  rw [mfderiv_prod_left] at h3
  rw [glueDeriv_apply, FibreSplitting.fst_inl, FibreSplitting.snd_inl]
  exact congrArg (fun L => L v) h3

variable [T2Space (SymmetricProductSpace S d)] [T2Space (SymmetricProductSpace S' (d + 1))]
  {a b : Fin d → Circle → S}
  {Tα Tβ : Set (SymmetricProductSpace S' (d + 1))} {ξ η : S' → ℂ} {θ : ℝ}
  {P : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {P' : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)))}

/-- **Systems of a diagram and of its stabilisation** that orient alike what adding the crossing
carries. -/
theorem IsGluedCrossing.exists_orientsImages (hd : 0 < d)
    (h : IsGluedCrossing θ e W A B c (range ∘ a) (range ∘ b) Tα Tβ ξ η)
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a k (Circle.exp t))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => b k (Circle.exp t))
    (hP : ∀ J ∈ P, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (hP' : ∀ J ∈ P', IsTamedPath Tα Tβ J) (hi : complexStructurePath _ ∈ P)
    (hi' : complexStructurePath _ ∈ P') :
    ∃ (o : CoherentOrientation P (torus (range ∘ a)) (torus (range ∘ b)))
      (o' : CoherentOrientation P' Tα Tβ), OrientsImages (fun x => gluePoint e (x, c))
        (complexStructurePath _) (complexStructurePath _) o o' := by
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion (d + 1)
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori ha hb hab has hbs
  obtain ⟨F', hF', hFα, hFβ, hangle⟩ := h.exists_framedTori hF
  have hc : c ∈ A ∧ c ∈ B := Set.mem_inter_iff _ _ _ |>.1 (h.inter_eq ▸ mem_singleton c)
  have hlow : ∀ x ∈ torus (range ∘ a), (x, c) ∈ piece d e W := fun x hx =>
    mem_piece_of_mem_torus h.lower_source hx (h.lower_new hc.1)
  have hupp : ∀ x ∈ torus (range ∘ b), (x, c) ∈ piece d e W := fun x hx =>
    mem_piece_of_mem_torus h.upper_source hx (h.upper_new hc.2)
  have hgl := fun {x : SymmetricProductSpace S d} (hx : (x, c) ∈ piece d e W) =>
    contMDiffAt_gluePoint_left h.contMDiffOn h.contMDiffOn_symm hx
  refine ⟨orientationOfSigns (isSignSystem_angleSigns h.isGeneric hd hsys)
    (isNormalised_angleSigns h.isGeneric hd hins) hF hP, orientationOfSigns hsys hins hF' hP',
    FurtherProofs.ContactClass.orientsImages_of_frames hd h.isGeneric hsys hins hF hF' hP hP' hi
      hi' (fun x hx => (hgl (hlow x hx.1)).1) hangle (fun x hx v => ?_) fun x hx v => ?_⟩
  · rw [hFα x hx c hc.1, blockMap_inl]
    exact ((hgl (hlow x hx)).2 (F.frameα x v)).symm
  · rw [hFβ x hx c hc.2, blockMap_inl]
    exact ((hgl (hupp x hx)).2 (F.frameβ x v)).symm

end Supplements.ContactIndependence

end
