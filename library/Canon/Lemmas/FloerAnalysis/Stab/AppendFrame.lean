/-
The frame along a disc with a constant crossing added.
-/
import Canon.Lemmas.FloerAnalysis.Stab.SplitChart
import Canon.Lemmas.FloerAnalysis.Stab.GlueDisk
import Canon.Lemmas.FloerAnalysis.Stab.TangentLines

/-!
# The frame along a glued disc

On the product piece the old part and the new part of a tuple are holomorphic.  A frame along an
old disc and the coordinate of the new surface at the constant point give, through their
derivatives, a frame along the glued disc, whose values on the lines of ordered tuples are those
of the old frame on the old entries and the new entry itself.

## Main results

* `FloerAnalysis.Stab.isTrivialization_gluedFrame`: the glued frame.
* `FloerAnalysis.Stab.mfderiv_parts_mk`: its values on the lines of ordered tuples.
-/

open Set Metric SymmetricProductSpace Filter Topology HeegaardFloer

open scoped Manifold ContDiff

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {e : OpenPartialHomeomorph S S'} {W : Set S'}

/-- The tuple of the old points of a tuple in the product piece, read through the splitting. -/
noncomputable def oldPart (hW : IsOpen W) (h : Disjoint e.target W)
    (y : SymmetricProductSpace S' (d + 1)) : SymmetricProductSpace S d :=
  ((splitChart e hW h).symm y).1

/-- The new point of a tuple in the product piece, read through the splitting. -/
noncomputable def newPart (hW : IsOpen W) (h : Disjoint e.target W)
    (y : SymmetricProductSpace S' (d + 1)) : S' :=
  ((splitChart (d := d) e hW h).symm y).2

variable {hW : IsOpen W} {h : Disjoint e.target W}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S'] in
/-- The parts of a glued tuple are its two components. -/
theorem parts_gluePoint {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W) :
    oldPart hW h (gluePoint e q) = q.1 ∧ newPart (d := d) hW h (gluePoint e q) = q.2 := by
  have hl := (splitChart (d := d) e hW h).left_inv ((mem_splitChart_source e hW h).2 hq)
  exact ⟨congrArg Prod.fst hl, congrArg Prod.snd hl⟩

variable (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)

include he hes

/-- Gluing is holomorphic on the product piece. -/
theorem contMDiffAt_gluePoint_complex {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W) :
    ContMDiffAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) ω
      (gluePoint (d := d) e) q :=
  (contMDiffAt_appendPoint (mapPoints d e q.1, q.2)).comp q
    ((((contMDiffOn_mapPoints he hes).contMDiffAt
      ((mapPoints d e).open_source.mem_nhds hq.1))).prodMap' contMDiffAt_id)

/-- The two parts are holomorphic at a glued tuple. -/
theorem contMDiffAt_parts {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W) :
    ContMDiffAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (oldPart hW h) (gluePoint e q) ∧
      ContMDiffAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) ω (newPart (d := d) hW h) (gluePoint e q) := by
  obtain ⟨h1, h2⟩ := parts_gluePoint (hW := hW) (h := h) hq
  have hq' : q ∈ (splitChart (d := d) e hW h).source := (mem_splitChart_source e hW h).2 hq
  have hy : gluePoint e q ∈ (splitChart (d := d) e hW h).target :=
    (splitChart (d := d) e hW h).map_source hq'
  have hG := (splitChart (d := d) e hW h).continuousAt_symm hy
  have hm : q.1 ∈ (mapPoints d e).source := hq.1
  set f := fun y => (mapPoints d e (oldPart hW h y), newPart (d := d) hW h y) with hf
  have hfc : ContinuousAt f (gluePoint e q) :=
    (ContinuousAt.comp_of_eq (g := mapPoints d e) ((mapPoints d e).continuousAt hm) hG.fst
      h1).prodMk hG.snd
  have hfh : ContMDiffAt 𝓘(ℂ, Fin (d + 1) → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) ω f
      (gluePoint e q) := by
    refine contMDiffAt_complex_of_appendPoint_comp hfc ?_ (contMDiffAt_id.congr_of_eventuallyEq ?_)
    · simp only [hf, h1, h2]
      exact notMem_points_mapPoints h hq
    · filter_upwards [(splitChart (d := d) e hW h).open_target.mem_nhds hy] with y hy
      exact (splitChart (d := d) e hW h).right_inv hy
  rw [contMDiffAt_prod_iff] at hfh
  refine ⟨(ContMDiffAt.comp_of_eq (g := (mapPoints d e).symm)
    ((contMDiffOn_mapPoints_symm he hes).contMDiffAt
      ((mapPoints d e).open_target.mem_nhds ((mapPoints d e).map_source hm))) hfh.1
    (congrArg (mapPoints d e) h1)).congr_of_eventuallyEq ?_, hfh.2⟩
  filter_upwards [(splitChart (d := d) e hW h).open_target.mem_nhds hy] with y hy
  exact ((mapPoints d e).left_inv
    ((mem_splitChart_source e hW h).1 ((splitChart (d := d) e hW h).map_target hy)).1).symm

/-- The derivatives of the two parts have no common zero but zero. -/
theorem eq_zero_of_mfderiv_parts {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W)
    {v : Fin (d + 1) → ℂ}
    (h1 : (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (oldPart hW h) (gluePoint e q) v :
      Fin d → ℂ) = 0)
    (h2 : (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (newPart (d := d) hW h) (gluePoint e q) v :
      ℂ) = 0) : v = 0 := by
  have hq' := (mem_splitChart_source e hW h).2 hq
  obtain ⟨ho, hn⟩ := contMDiffAt_parts (hW := hW) (h := h) he hes hq
  have hΦ : MDifferentiableAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
      (splitChart (d := d) e hW h)
      ((oldPart hW h (gluePoint e q), newPart (d := d) hW h (gluePoint e q))) := by
    rw [(parts_gluePoint hq).1, (parts_gluePoint hq).2]
    rw [coe_splitChart]
    exact (contMDiffAt_gluePoint_complex he hes hq).mdifferentiableAt (by simp)
  have hcomp := HasMFDerivAt.comp (gluePoint e q) (g := splitChart (d := d) e hW h)
    (f := fun y => (oldPart hW h y, newPart (d := d) hW h y)) hΦ.hasMFDerivAt
    (((ho.mdifferentiableAt (by simp)).hasMFDerivAt).prodMk
      (hn.mdifferentiableAt (by simp)).hasMFDerivAt)
  have hid : id =ᶠ[𝓝 (gluePoint e q)]
      (splitChart (d := d) e hW h) ∘ fun y => (oldPart hW h y, newPart (d := d) hW h y) := by
    filter_upwards [(splitChart (d := d) e hW h).open_target.mem_nhds
      ((splitChart (d := d) e hW h).map_source hq')] with y hy
    exact ((splitChart (d := d) e hW h).right_inv hy).symm
  have heq := (hasMFDerivAt_id (I := 𝓘(ℂ, Fin (d + 1) → ℂ)) (gluePoint e q)).mfderiv.symm.trans
    ((hcomp.congr_of_eventuallyEq hid).mfderiv)
  refine (DFunLike.congr_fun heq v).trans ?_
  exact (congrArg _ (Prod.ext (y := ((0 : Fin d → ℂ), (0 : ℂ))) h1 h2)).trans
    (mfderiv ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) (splitChart (d := d) e hW h)
      (oldPart hW h (gluePoint e q), newPart (d := d) hW h (gluePoint e q))).map_zero

variable {c : S'} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The frame along a glued disc made of a frame along the old disc and the coordinate of the new
surface. -/
noncomputable def gluedFrame (hW : IsOpen W) (h : Disjoint e.target W)
    (f : ℂ → SymmetricProductSpace S' (d + 1)) (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (z : ℂ) :
    (Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ) :=
  ((Fin.consEquivL ℂ fun _ : Fin (d + 1) => ℂ) :
      (ℂ × (Fin d → ℂ)) →L[ℂ] (Fin (d + 1) → ℂ)).comp
    ((show (Fin (d + 1) → ℂ) →L[ℂ] ℂ from
        mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (newPart (d := d) hW h) (f z)).prod
      ((Ψ z).comp (show (Fin (d + 1) → ℂ) →L[ℂ] (Fin d → ℂ) from
        mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (oldPart hW h) (f z))))

/-- The glued frame is a trivialisation. -/
theorem isTrivialization_gluedFrame (hc : c ∈ W) (hs : ∀ z, ∀ x ∈ points (u z), x ∈ e.source)
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hΨ : IsTrivialization u Ψ) :
    IsTrivialization (glueDisk e c u)
      (gluedFrame hW h (diskExtension (glueDisk e c u)) Ψ) := by
  intro z₀ hz₀
  set f := diskExtension (glueDisk e c u) with hf
  have hmem : ∀ z, (diskExtension u z, c) ∈ piece d e W := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact ⟨hs _, hc⟩
  have hfu : ∀ z, f z = gluePoint e (diskExtension u z, c) := fun z => by
    simp only [hf, diskExtension]
    split_ifs <;> exact glueDisk_apply hs _
  have hparts : ∀ z, oldPart hW h (f z) = diskExtension u z ∧ newPart (d := d) hW h (f z) = c :=
    fun z => by rw [hfu]; exact parts_gluePoint (hmem z)
  obtain ⟨⟨Ψ₀, hΨ₀⟩, hcont⟩ := hΨ z₀ hz₀
  obtain ⟨ho, hn⟩ := contMDiffAt_parts (hW := hW) (h := h) he hes (hmem z₀)
  rw [← hfu] at ho hn
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (gluedFrame hW h f Ψ z₀) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv' := (Fin.consEquivL ℂ fun _ : Fin (d + 1) => ℂ).injective
        (hv.trans (map_zero (Fin.consEquivL ℂ fun _ : Fin (d + 1) => ℂ)).symm)
      rw [hfu] at hv'
      refine eq_zero_of_mfderiv_parts (hW := hW) (h := h) he hes (hmem z₀) ?_
        (congrArg Prod.fst hv')
      have h2 := congrArg (fun w => Ψ₀ w) (congrArg Prod.snd hv')
      exact ((DFunLike.congr_fun hΨ₀ _).symm.trans h2).trans (map_zero Ψ₀)
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
      (gluedFrame hW h f Ψ z₀).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
    exact ⟨g.toContinuousLinearMap, ContinuousLinearMap.ext fun v => LinearMap.congr_fun hg v⟩
  · have hcf : ContinuousWithinAt f (closedBall 0 1) z₀ :=
      MultiplicityUnique.continuousOn_diskExtension _ z₀ hz₀
    have hold := fun z => congrArg₂ (fun p q => (Ψ z).comp (show (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)
      from mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) p).symm
        (chartAt (Fin d → ℂ) p q))) (hparts z₀).1 (hparts z).1
    have hnew := fun z => congrArg₂ (fun p q => (ContinuousLinearMap.id ℂ ℂ).comp
      (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p).symm (chartAt ℂ p q)))
        (hparts z₀).2 (hparts z).2
    have h1 := continuousWithinAt_comp_mfderiv hz₀ hcf (ho.of_le le_top) (A := Ψ)
      (hcont.congr (fun z _ => hold z) (hold z₀))
    have h2 := continuousWithinAt_comp_mfderiv hz₀ hcf (hn.of_le le_top)
      (A := fun _ => ContinuousLinearMap.id ℂ ℂ)
      ((continuousWithinAt_const (b := (ContinuousLinearMap.id ℂ ℂ).comp (show ℂ →L[ℂ] ℂ from
        mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ c).symm (chartAt ℂ c c)))).congr
          (fun z _ => hnew z) (hnew z₀))
    let E : (ℂ × (Fin d → ℂ)) →L[ℂ] (Fin (d + 1) → ℂ) :=
      (Fin.consEquivL ℂ fun _ : Fin (d + 1) => ℂ)
    refine (((continuousWithinAt_const (b := E.comp (ContinuousLinearMap.inl ℂ ℂ _))).clm_comp
      h2).add ((continuousWithinAt_const (b := E.comp (ContinuousLinearMap.inr ℂ ℂ _))).clm_comp
        h1)).congr (fun z _ => ?_) ?_
    all_goals
      refine ContinuousLinearMap.ext fun v => ?_
      exact (congrArg E (Prod.ext (add_zero _).symm (zero_add _).symm)).trans (map_add E _ _)

/-- At an ordered tuple in the piece, the derivatives of the parts after that of the quotient map
are the derivative of the old quotient map on the old entries and the new entry. -/
theorem mfderiv_parts_mk {P : Fin (d + 1) → S'} (h0 : P 0 ∈ W)
    (hP : ∀ k : Fin d, P k.succ ∈ e.target) (v : Fin (d + 1) → ℂ) :
    (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (oldPart hW h) (mk P)
        (mfderiv (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
          (mk : (Fin (d + 1) → S') → SymmetricProductSpace S' (d + 1)) P v) : Fin d → ℂ) =
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (mk : (Fin d → S) → SymmetricProductSpace S d) (fun k => e.symm (P k.succ))
        (fun k => (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (P k.succ) (v k.succ) : ℂ)) ∧
    (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (newPart (d := d) hW h) (mk P)
        (mfderiv (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
          (mk : (Fin (d + 1) → S') → SymmetricProductSpace S' (d + 1)) P v) : ℂ) = v 0 := by
  have hsplit : ∀ p : Fin (d + 1) → S', p 0 ∈ W → (∀ k : Fin d, p k.succ ∈ e.target) →
      (mk (fun k => e.symm (p k.succ)), p 0) ∈ piece d e W ∧
      gluePoint e (mk (fun k => e.symm (p k.succ)), p 0) = mk p := by
    intro p hp0 hp
    refine ⟨⟨fun x hx => ?_, hp0⟩, ?_⟩
    · obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
      exact e.map_target (hp k)
    · rw [gluePoint_mk]
      congr 1
      funext i
      refine i.cases rfl fun k => ?_
      simp [e.right_inv (hp k)]
  obtain ⟨hpc, hglue⟩ := hsplit P h0 hP
  obtain ⟨ho, hn⟩ := contMDiffAt_parts (hW := hW) (h := h) he hes hpc
  rw [hglue] at ho hn
  have hmk := (mdifferentiable_mk P).hasMFDerivAt
  have hev : ∀ᶠ p : Fin (d + 1) → S' in 𝓝 P, p 0 ∈ W ∧ ∀ k : Fin d, p k.succ ∈ e.target :=
    ((continuous_apply 0).continuousAt.eventually_mem (hW.mem_nhds h0)).and
      (eventually_all.2 fun k => (continuous_apply k.succ).continuousAt.eventually_mem
        (e.open_target.mem_nhds (hP k)))
  have hd : ∀ k : Fin d, HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) e.symm (P k.succ)
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (P k.succ)) := fun k =>
    ((hes.contMDiffAt (e.open_target.mem_nhds (hP k))).mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨?_, ?_⟩
  · have h1 := (ho.mdifferentiableAt (by simp)).hasMFDerivAt.comp P hmk
    have h2 := HasMFDerivAt.comp P
      (mdifferentiable_mk (fun k => e.symm (P k.succ))).hasMFDerivAt
      (hasMFDerivAt_pi (g := fun (p : Fin (d + 1) → S') (k : Fin d) => e.symm (p k.succ))
        fun k => hasMFDerivAt_comp_apply k.succ (hd k))
    have hEq : oldPart hW h ∘ (mk : (Fin (d + 1) → S') → SymmetricProductSpace S' (d + 1)) =ᶠ[𝓝 P]
        ((mk : (Fin d → S) → SymmetricProductSpace S d) ∘
          fun p (k : Fin d) => e.symm (p k.succ)) := by
      filter_upwards [hev] with p hp
      obtain ⟨hq, hgl⟩ := hsplit p hp.1 hp.2
      rw [Function.comp_apply, ← hgl]
      exact (parts_gluePoint hq).1
    exact DFunLike.congr_fun ((h1.mfderiv.symm.trans hEq.mfderiv_eq).trans h2.mfderiv) v
  · have h1 := (hn.mdifferentiableAt (by simp)).hasMFDerivAt.comp P hmk
    have h2 := hasMFDerivAt_comp_apply (h := id) (P := P) 0
      (hasMFDerivAt_id (I := 𝓘(ℂ)) (P 0))
    have hEq : newPart (d := d) hW h ∘
        (mk : (Fin (d + 1) → S') → SymmetricProductSpace S' (d + 1)) =ᶠ[𝓝 P]
        fun p => id (p 0) := by
      filter_upwards [hev] with p hp
      obtain ⟨hq, hgl⟩ := hsplit p hp.1 hp.2
      rw [Function.comp_apply, ← hgl]
      exact (parts_gluePoint hq).2
    exact DFunLike.congr_fun ((h1.mfderiv.symm.trans hEq.mfderiv_eq).trans h2.mfderiv) v

end FloerAnalysis.Stab
