/-
A smooth loop bounding a topological disc in a surface is a round circle in plane coordinates.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# Plane coordinates round a disc with a smooth rim

A smooth simple loop of a surface without boundary which bounds an embedded closed disc is the
unit circle in smooth plane coordinates, in which the disc is the closed unit disc.  The surface
need not be compact or oriented: a neighbourhood of the disc is a plane, which is put into the
round sphere, where the statement is known.

## Main statements

* `Skein.RogerYang.Disc.exists_symm_of_isOpenEmbedding`: an open embedding of the plane with
  injective differential is a chart, smooth both ways.
* `Skein.RogerYang.Disc.exists_planeChart`: the coordinates.
-/

open scoped Manifold ContDiff
open Set Metric Function Topology Filter

noncomputable section

namespace Skein.RogerYang.Disc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- A map with a differentiable left inverse near a point has injective differential there. -/
theorem injective_mfderiv_of_leftInverse {f : ℂ → M} {g : M → ℂ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) f z) (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g (f z))
    (h : g ∘ f =ᶠ[𝓝 z] id) : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f z) := by
  have h1 := mfderiv_comp z hg hf
  rw [h.mfderiv_eq, mfderiv_id] at h1
  intro x y hxy
  have e : ∀ x, mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g (f z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f z x) = x :=
    fun x => (DFunLike.congr_fun h1 x).symm
  rw [← e x, ← e y, hxy]

omit [IsManifold (𝓡 2) ∞ M] in
/-- An open embedding of the plane with injective differential is a chart, smooth both ways. -/
theorem exists_symm_of_isOpenEmbedding {e : ℂ → M} (he : IsOpenEmbedding e)
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e) (hi : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) :
    ∃ E : OpenPartialHomeomorph ℂ M, ⇑E = e ∧ E.source = univ ∧ E.target = range e ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E.symm E.target := by
  have hb : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z) := fun z =>
    ⟨hi z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z).toLinearMap)
      (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm)).1 (hi z)⟩
  have hl := Canon.isLocalDiffeomorph_of_bijective_mfderiv hs hb
  set E := he.toOpenPartialHomeomorph e
  have hE : ⇑E = e := IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
  refine ⟨E, hE, IsOpenEmbedding.toOpenPartialHomeomorph_source _ _,
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _, ?_⟩
  intro y hy
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨P, hzP, hPe⟩ := hl z
  have hmem : e z ∈ P.target := hPe hzP ▸ P.map_source hzP
  have heq : E.symm =ᶠ[𝓝 (e z)] P.symm := eventually_of_mem (P.open_target.mem_nhds hmem)
    fun x hx => he.injective (by
      have h1 : x ∈ range e := ⟨P.symm x, (hPe (P.map_target hx)).trans (P.right_inv hx)⟩
      have h2 : e (E.symm x) = x := by
        obtain ⟨w, rfl⟩ := h1
        conv_lhs => rw [← congrFun hE w, E.left_inv (by simp [E])]
      rw [h2]
      exact ((hPe (P.map_target hx)).trans (P.right_inv hx)).symm)
  exact ((P.symm.contMDiffOn.contMDiffAt (P.open_target.mem_nhds hmem)).congr_of_eventuallyEq
    heq).contMDiffWithinAt

/-- The plane put into the round sphere, as a chart smooth both ways. -/
theorem exists_plane_sphere : ∃ σ : OpenPartialHomeomorph ℂ Canon.TwoSphere,
    σ.source = univ ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ σ ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ σ.symm σ.target := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨x⟩ : Nonempty Canon.TwoSphere :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  set L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) x with hc
  have hct : c.target = univ := stereographic'_target _
  refine ⟨L.toHomeomorph.toOpenPartialHomeomorph.trans c.symm, ?_, ?_, ?_⟩
  · simp [hct]
  · rw [← contMDiffOn_univ]
    exact (contMDiffOn_chart_symm (x := x)).comp L.contDiff.contMDiff.contMDiffOn
      fun z _ => by simp [← hc, hct]
  · exact L.symm.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_chart (x := x)).mono fun y hy => hy.1)

variable [T2Space M] [SecondCountableTopology M]

/-- **A smooth loop bounding a disc is a round circle** in plane coordinates defined beyond the
closed unit disc, which is sent onto the disc. -/
theorem exists_planeChart {d : C(closedBall (0 : ℂ) 1, M)} (hd : IsEmbedding d) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hper : Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) ≠ 0)
    (hrim : d '' {z | ‖(z : ℂ)‖ = 1} = range γ) :
    ∃ Ψ : OpenPartialHomeomorph ℂ M, closedBall 0 1 ⊆ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ Ψ Ψ.source ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ Ψ.symm Ψ.target ∧
      Ψ '' closedBall 0 1 = range d ∧ Ψ '' sphere 0 1 = range γ ∧
      Ψ '' ball 0 1 = d '' {z | ‖(z : ℂ)‖ < 1} := by
  classical
  -- the disc as a map of the plane, and a plane round it
  set G : ℂ → M := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then d ⟨z, hz⟩ else d ⟨0, by simp⟩
  have hG : ∀ z : closedBall (0 : ℂ) 1, G z = d z := fun z => dif_pos z.2
  have hGd : Canon.IsDiscMap G := by
    refine ⟨continuousOn_iff_continuous_domRestrict.2 ?_, fun a ha b hb e => ?_⟩
    · exact d.continuous.congr fun z => (hG z).symm
    · exact congrArg Subtype.val (hd.injective ((hG ⟨a, ha⟩).symm.trans (e.trans (hG ⟨b, hb⟩))))
  have hGimg : ∀ P : ℂ → Prop, G '' {z | z ∈ closedBall (0 : ℂ) 1 ∧ P z} =
      d '' {z | P (z : ℂ)} := fun P => by
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hP⟩, rfl⟩
      exact ⟨⟨z, hz⟩, hP, (hG ⟨z, hz⟩).symm⟩
    · rintro ⟨z, hP, rfl⟩
      exact ⟨z, ⟨z.2, hP⟩, hG z⟩
  have hGc : G '' closedBall 0 1 = range d := by
    rw [← image_univ]
    simpa only [and_true, Set.ofPred_mem_eq, Set.ofPred_true] using hGimg fun _ => True
  have hGs : G '' sphere 0 1 = range γ := by
    rw [← hrim, ← hGimg fun z => ‖z‖ = 1]
    exact congrArg _ (by ext z; simpa using fun h : ‖z‖ = 1 => h.le)
  obtain ⟨e, he, hes, hei, heG, -⟩ := hGd.exists_smooth_plane isOpen_univ (subset_univ _)
  obtain ⟨E, hEe, hEs, hEt, hEsm⟩ := exists_symm_of_isOpenEmbedding he hes hei
  obtain ⟨σ, hσs, hσc, hσsm⟩ := exists_plane_sphere
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace Canon.TwoSphere := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  -- the loop and the disc in the sphere
  have hγE : ∀ t, γ t ∈ E.target := fun t => hEt ▸ heG ((image_mono sphere_subset_closedBall)
    (hGs ▸ mem_range_self t : γ t ∈ G '' sphere 0 1))
  have hκ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t => E.symm (γ t) := by
    rw [← contMDiffOn_univ]
    exact hEsm.comp hγ.contMDiffOn fun t _ => hγE t
  have hσu : ∀ z, z ∈ σ.source := fun z => hσs ▸ mem_univ z
  have hEu : ∀ z, z ∈ E.source := fun z => hEs ▸ mem_univ z
  let C : Canon.SimpleClosedCurve (𝓡 2) Canon.TwoSphere :=
    { toFun := fun t => σ (E.symm (γ t))
      contMDiff_toFun := hσc.comp hκ
      periodic := fun t => by simp only [hper t]
      injective_mod := fun s t h => hinj s t
        (E.symm.injOn (hγE s) (hγE t) (σ.injOn (hσu _) (hσu _) h))
      immersion := fun t h => himm t (by
        have hinjσ : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) σ (E.symm (γ t))) :=
          injective_mfderiv_of_leftInverse (hσc.mdifferentiableAt (by simp))
            ((hσsm.contMDiffAt (σ.open_target.mem_nhds
              (σ.map_source (hσu _)))).mdifferentiableAt (by simp))
            (Eventually.of_forall fun z => σ.left_inv (hσu z))
        have hκt := mfderiv_comp t (hσc.mdifferentiableAt (by simp) (x := E.symm (γ t)))
          (hκ.mdifferentiableAt (by simp))
        rw [show (σ ∘ fun t => E.symm (γ t)) = fun t => σ (E.symm (γ t)) from rfl] at hκt
        rw [hκt] at h
        have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => E.symm (γ t)) t (1 : ℝ) = 0 :=
          hinjσ (h.trans (map_zero _).symm)
        have hfun : γ = e ∘ fun t => E.symm (γ t) := funext fun s => by
          rw [comp_apply, ← hEe, E.right_inv (hγE s)]
        rw [hfun, mfderiv_comp t (hes.mdifferentiableAt (by simp))
          (hκ.mdifferentiableAt (by simp))]
        exact (congrArg (fun x => mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e (E.symm (γ t)) x) h0).trans
          (map_zero _)) }
  set f : ℂ → Canon.TwoSphere := fun z => σ (E.symm (G z))
  have hGE : MapsTo G (closedBall 0 1) E.target := fun z hz => hEt ▸ heG (mem_image_of_mem G hz)
  have hf : Canon.IsDiscMap f :=
    ⟨hσc.continuous.comp_continuousOn (E.symm.continuousOn.comp hGd.continuousOn hGE),
      fun a ha b hb h => hGd.injOn ha hb
        (E.symm.injOn (hGE ha) (hGE hb) (σ.injOn (hσu _) (hσu _) h))⟩
  have hfC : f '' sphere 0 1 = C.range := by
    rw [show f = (fun y => σ (E.symm y)) ∘ G from rfl, image_comp, hGs, ← range_comp]
    rfl
  obtain ⟨g, hg, hgs, hgi, hgd, hgc⟩ := C.exists_planeChart_of_isDiscMap
    (S := { carrier := Canon.TwoSphere, orientation := Canon.ManifoldOrientation.sphere 2 })
    hf hfC
  obtain ⟨Φ, hΦg, hΦs, hΦt, hΦsm⟩ := exists_symm_of_isOpenEmbedding hg hgs hgi
  -- back in the surface
  set Ψ := (Φ.trans σ.symm).trans E with hΨ
  have hsub : closedBall (0 : ℂ) 1 ⊆ Ψ.source := fun z hz => by
    obtain ⟨w, hw, hwz⟩ : g z ∈ f '' closedBall 0 1 := hgd ▸ mem_image_of_mem g hz
    exact ⟨⟨show z ∈ Φ.source by rw [hΦs]; trivial, show Φ z ∈ σ.target by
      rw [hΦg, ← hwz]; exact σ.map_source (hσu _)⟩, hEu _⟩
  have hval : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ z ∈ closedBall (0 : ℂ) 1, g z = f w → Ψ z = G w :=
    fun w hw z _ h => by
      simp only [hΨ, OpenPartialHomeomorph.coe_trans, comp_apply, hΦg, h, f,
        σ.left_inv (hσu _)]
      exact E.right_inv (hGE hw)
  have himg : ∀ A B : Set ℂ, A ⊆ closedBall 0 1 → B ⊆ closedBall 0 1 → g '' A = f '' B →
      Ψ '' A = G '' B := fun A B hA hB h => by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, e⟩ := h ▸ mem_image_of_mem g hz
      exact ⟨w, hw, (hval w (hB hw) z (hA hz) e.symm).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, e⟩ := h.symm ▸ mem_image_of_mem f hw
      exact ⟨z, hz, hval w (hB hw) z (hA hz) e⟩
  have hc' := himg _ _ subset_rfl subset_rfl hgd
  have hs' := himg _ _ sphere_subset_closedBall sphere_subset_closedBall (hgc.trans hfC.symm)
  refine ⟨Ψ, hsub, ?_, ?_, hc'.trans hGc, hs'.trans hGs, ?_⟩
  · refine (hes.congr fun z => congrFun hEe z).comp_contMDiffOn (hσsm.comp ?_ fun z hz => hz.1.2)
    exact (hgs.congr fun z => congrFun hΦg z).contMDiffOn
  · exact hΦsm.comp ((hσc.comp_contMDiffOn (hEsm.mono fun y hy => hy.1))) fun y hy => hy.2.2
  · have hball : ∀ F : ℂ → M, InjOn F (closedBall 0 1) →
        F '' ball 0 1 = F '' closedBall 0 1 \ F '' sphere 0 1 := fun F hF => by
      rw [← hF.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]
    rw [hball Ψ (Ψ.injOn.mono hsub), hc', hs', ← hball G hGd.injOn,
      ← hGimg fun z => ‖z‖ < 1]
    exact congrArg _ (by ext z; simpa using fun h : ‖z‖ < 1 => h.le)

end Skein.RogerYang.Disc
