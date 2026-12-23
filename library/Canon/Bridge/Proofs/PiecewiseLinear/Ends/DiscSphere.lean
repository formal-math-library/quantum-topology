import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleSphere

/-!
# Two discs along their rims make a sphere

Two cells of dimension two which meet exactly in their common rim are the piecewise-affine image
of the surface of the cube, so a cone over them is a ball.

* `Canon.Ends.exists_bijOn_plSphere_two`: the parametrisation.
-/

open Set

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two discs meeting in their common rim are a sphere. -/
theorem exists_bijOn_plSphere_two [FiniteDimensional ℝ E] {D D' c : Set E}
    (hD : IsPLCell 1 D c) (hD' : IsPLCell 1 D' c) (hinter : D ∩ D' ⊆ c) :
    ∃ ψ, IsPiecewiseAffineBijOn ψ (plSphere 2) (D ∪ D') := by
  obtain ⟨j, hj, hjc⟩ := hD
  obtain ⟨j', hj', hjc'⟩ := hD'
  have hsquare : IsPLCell 1 (plBall 2) (plSphere 1) :=
    ⟨ContinuousAffineMap.id ℝ _, .of_affine _ (bijOn_id _), image_id _⟩
  have hφ : IsPiecewiseAffineBijOn j (plSphere 1) c :=
    ⟨hj.isPiecewiseAffineOn.mono (plSphere_subset_plBall 1),
      hjc ▸ (hj.bijOn.injOn.mono (plSphere_subset_plBall 1)).bijOn_image⟩
  have h0 := zero_mem_plBall_sdiff 1
  have hout : j' 0 ∉ c := fun h ↦ by
    rw [← hjc'] at h
    obtain ⟨z, hz, he⟩ := h
    exact h0.2 (hj'.bijOn.injOn (plSphere_subset_plBall 1 hz) h0.1 he ▸ hz)
  obtain ⟨g, hg, hgj, -⟩ := hsquare.exists_extend ⟨j', hj', hjc'⟩ hφ h0.1 h0.2
    (hj'.bijOn.mapsTo h0.1) hout
  let π : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i.castSucc).toContinuousAffineMap
  have hlift : ∀ w ∈ plBall 2, (Fin.snoc w 1 : Fin 3 → ℝ) ∈ cubeTop ∧ π (Fin.snoc w 1) = w := by
    intro w hw
    refine ⟨⟨⟨fun k ↦ ?_, 2, ?_⟩, Fin.snoc_last _ _⟩, funext fun i ↦
      show (Fin.snoc w 1 : Fin 3 → ℝ) i.castSucc = w i from Fin.snoc_castSucc ..⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [Fin.snoc_last, abs_one]
      · rw [Fin.snoc_castSucc]; exact hw i
    · show |(Fin.snoc w 1 : Fin 3 → ℝ) (Fin.last 2)| = 1
      rw [Fin.snoc_last, abs_one]
  have htop : IsPiecewiseAffineBijOn π cubeTop (plBall 2) := by
    refine .of_affine π ⟨fun x hx i ↦ hx.1.1 _, fun x hx y hy he ↦ funext fun k ↦ ?_,
      fun w hw ↦ ⟨_, hlift w hw⟩⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    exacts [hx.2.trans hy.2.symm, congrFun he i]
  obtain ⟨hflat, hflat1⟩ := flattenCube_spec
  obtain ⟨k, hk, -, -⟩ := IsPiecewiseAffineBijOn.exists_union isClosed_cubeTop_cubeCup.1
    isClosed_cubeTop_cubeCup.2 (hj.comp htop) (hg.comp hflat)
    (fun x hx' ↦ by
      obtain ⟨⟨hx, h2⟩, -, hc⟩ := hx'
      have he : flattenCube x = π x := hflat1 x hx.1 h2
      have hrim : π x ∈ plSphere 1 := by
        refine ⟨fun i ↦ hx.1 _, ?_⟩
        rcases hc with hc | ⟨i, hi⟩
        · simp only [mem_ofPred_eq] at h2
          linarith
        · exact ⟨i, hi⟩
      rw [Function.comp_apply, Function.comp_apply, he, hgj hrim])
    (by
      rintro y hy
      obtain ⟨w, hw, rfl⟩ := hjc.ge (hinter hy)
      obtain ⟨htopw, hπw⟩ := hlift w hw.1
      obtain ⟨i, hi⟩ := hw.2
      refine ⟨_, ⟨htopw, htopw.1, .inr ⟨i, by rw [Fin.snoc_castSucc]; exact hi⟩⟩, ?_⟩
      rw [Function.comp_apply, hπw])
  rw [cubeTop_union_cubeCup] at hk
  exact ⟨k, hk⟩

end Canon.Ends
