/-
Axes of good parametrised links and their isotopies in families.
-/
import Canon.Bridge.Proofs.Skein.Marked.AxisFields

/-!
# Axes

Every good parametrised link has an axis.  In a smooth family of such links the axes of the two
ends are isotopic: along an annulus every transversal field moves straight to the velocity across
the annulus, which moves smoothly in the family; along a rectangle two normals interpolate
straight, and a normal of the first member extends to the family.

## Main results

* `Skein.MarkedBridge.exists_isAxis`: good parametrised links have axes.
* `Skein.MarkedBridge.isIsotopic_axis_of_family`: axes along a family are isotopic.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}

/-- **Good parametrised links have axes.** -/
theorem exists_isAxis [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡∂ 2) F) (h :
    IsGoodParam B c a) :
    ∃ loop arc, IsAxis B c a loop arc := by
  choose w hw hper hli using exists_periodicNormal o h.1.1.1
  choose v hv using fun j => exists_isNormal o (isBandSystem_single_iff.2
      (isRectBand_of_param h.1 j) :
      IsBandSystem thickeningModel (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) ![a j])
    (h.1.2.1 j) (h.2 j) (h.1.2.2.2 j) (endLevel_spec (uniqueEnd_of_param h.1 j false)).1
    (endLevel_spec (uniqueEnd_of_param h.1 j true)).1
  refine ⟨fun i t => ⟨c i (t, 0), w i t⟩, fun j t => ⟨a j (t, coreLevel B (a j) t), v j t⟩,
    isMarkedCurves_of_fields h hw (fun i t => rfl) hper (fun i t => ?_) (fun j t _ => rfl) hv,
    fun i t => rfl, hli, fun j t _ => rfl, hv⟩
  exact linearIndependent_pair_of_triple (hli i t)

/-- Fields along the cores of a family of good parametrised links give a step. -/
theorem isStep_of_fields {C : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsGoodParam B (C u) (A u))
    {U : Fin n → ℝ → ℝ → Vec3} {W : Fin m → ℝ → ℝ → Vec3}
    (hU : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => (⟨C z.1 i (z.2, 0), U i z.1 z.2⟩ : FramedPoint F)) (Icc 0 1 ×ˢ univ))
    (hU1 : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, Periodic (U i u) 1)
    (hUi : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      LinearIndependent ℝ ![loopVel (C u i) (t, 0), U i u t])
    (hW : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => (⟨A z.1 j (z.2, coreLevel B (A z.1 j) z.2), W j z.1 z.2⟩ : FramedPoint F))
      (Icc 0 1 ×ˢ Icc 0 1))
    (hWn : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, IsNormal (A u j) (coreLevel B (A u j)) (W j u))
    {L L' : Fin n → ℝ → FramedPoint F} {R R' : Fin m → ℝ → FramedPoint F}
    (hT : IsMarkedCurves B L R) (hT' : IsMarkedCurves B L' R')
    (hL : ∀ i t, (L i t).proj = C 0 i (t, 0) ∧ (L i t).vector = U i 0 t)
    (hL' : ∀ i t, (L' i t).proj = C 1 i (t, 0) ∧ (L' i t).vector = U i 1 t)
    (hR : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (R j t).proj = A 0 j (t, coreLevel B (A 0 j) t) ∧ (R j t).vector = W j 0 t)
    (hR' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (R' j t).proj = A 1 j (t, coreLevel B (A 1 j) t) ∧ (R' j t).vector = W j 1 t) :
    (⟨n, m, L, R, hT⟩ : MarkedCurves F B).IsStep ⟨n, m, L', R', hT'⟩ := by
  refine MarkedCurves.IsStep.of_Icc (Equiv.refl _) (fun _ => false) (Equiv.refl _)
    (fun _ => false) (Φ := fun i z => ⟨C z.1 i (z.2, 0), U i z.1 z.2⟩)
    (Ψ := fun j z => ⟨A z.1 j (z.2, coreLevel B (A z.1 j) z.2), W j z.1 z.2⟩) hU hW
    (fun u hu => ?_) (fun i t => (framedPoint_ext (hL i t).1 (hL i t).2).symm)
    (fun j t ht => (framedPoint_ext (hR j t ht).1 (hR j t ht).2).symm) (fun i t => ?_)
    fun j t ht => ?_
  · refine isMarkedCurves_of_fields (h u hu) (fun i => ?_) (fun i t => rfl)
      (fun i t => hU1 i u hu t) (fun i t => hUi i u hu t) (fun j t _ => rfl)
      (fun j => hWn j u hu)
    rw [← contMDiffOn_univ]
    exact (hU i).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun t _ => ⟨hu, mem_univ _⟩
  · simpa using (framedPoint_ext (hL' i t).1 (hL' i t).2).symm
  · simpa using (framedPoint_ext (hR' j t ht).1 (hR' j t ht).2).symm

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity across an annulus has period one along the core. -/
theorem loopAcross_periodic (h : IsBandFamily thickeningModel c) (i : Fin n) :
    Periodic (fun t => loopAcross (c i) (t, 0)) 1 :=
  fun t => mfderiv_band_add_one (h.1 i) (h.2.1 i) (t, 0) _

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity along a core and the velocity across are independent. -/
theorem linearIndependent_loopAcross (h : IsBandFamily thickeningModel c) (i : Fin n) (t : ℝ) :
    LinearIndependent ℝ ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0)] :=
  linearIndependent_pair_of_injective (h.2.2.1 i t 0 (by simp))
    (v := ((1 : ℝ), (0 : ℝ))) (w := ((0 : ℝ), (1 : ℝ))) (by simp)

/-- An axis is joined by one step to the frames across annuli and any other normals. -/
theorem isStep_axis_across (o : ManifoldOrientation (𝓡∂ 2) F)
    (h : IsGoodParam B c a) (hT : IsAxis B c a loop arc) {W : Fin m → ℝ → Vec3}
    (hW : ∀ j, IsNormal (a j) (coreLevel B (a j)) (W j))
    {L : Fin n → ℝ → FramedPoint F} {R : Fin m → ℝ → FramedPoint F}
    (hT' : IsMarkedCurves B L R)
    (hL : ∀ i t, (L i t).proj = c i (t, 0) ∧ (L i t).vector = loopAcross (c i) (t, 0))
    (hR : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (R j t).proj = a j (t, coreLevel B (a j) t) ∧ (R j t).vector = W j t) :
    (⟨n, m, loop, arc, hT.1⟩ : MarkedCurves F B).IsStep ⟨n, m, L, R, hT'⟩ := by
  obtain ⟨hmc, hlp, hli, hap, han⟩ := hT
  have hc := h.1.1.1
  have hI : ∀ j, _ := fun j => isNormal_interpolate o (isRectBand_of_param h.1 j) (h.1.2.1 j)
    (h.2 j) (contDiff_coreLevel (B := B) (a j)).contDiffOn (fun t ht => coreLevel_mem h.1 j ht)
    (han j) (hW j)
  refine isStep_of_fields (C := fun _ => c) (A := fun _ => a) (fun _ _ => h)
    (U := fun i u t => (1 - u) • (loop i t).vector + u • loopAcross (c i) (t, 0))
    (W := fun j u t => (1 - u) • (arc j t).vector + u • W j t) (fun i => ?_) (fun i u _ t => ?_)
    (fun i u _ t => ?_) (fun j => (hI j).1.mono fun z hz => ⟨trivial, hz.2⟩)
    (fun j u hu => (hI j).2 u hu) hmc hT' (fun i t => ⟨hlp i t, by simp⟩)
    (fun i t => ⟨(hL i t).1, by simp [(hL i t).2]⟩) (fun j t ht => ⟨hap j t ht, by simp⟩)
    (fun j t ht => ⟨(hR j t ht).1, by simp [(hR j t ht).2]⟩)
  · refine contMDiffOn_combination (y := fun z : ℝ × ℝ => c i (z.2, 0)) ?_ ?_
      (contDiffOn_const.sub contDiffOn_fst) contDiffOn_fst
    · exact ((hmc.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn.congr fun z _ =>
        framedPoint_ext (hlp i z.2).symm rfl
    · exact (contMDiff_loopDir (C := fun _ => c i) ((hc.1 i).comp contDiff_snd.contMDiff)
        (q := fun z : ℝ × ℝ => (z.1, z.2, 0))
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)) (0, 1)).contMDiffOn
  · show (1 - u) • (loop i (t + 1)).vector + u • loopAcross (c i) (t + 1, 0) = _
    rw [show loop i (t + 1) = loop i t from hmc.loops.periodic i t,
      show loopAcross (c i) (t + 1, 0) = loopAcross (c i) (t, 0) from loopAcross_periodic hc i t]
  · rw [LinearIndependent.pair_iff]
    intro x y hxy
    have := Fintype.linearIndependent_iff.1 (hli i t) ![x, y * u, y * (1 - u)] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hxy]
      module)
    have h1 : y * u = 0 := this 1
    have h2 : y * (1 - u) = 0 := this 2
    exact ⟨this 0, by linarith⟩

/-- **Axes along a family of good parametrised links are isotopic.** -/
theorem isIsotopic_axis_of_family [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (hB : B.Finite)
    {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hd : IsSmoothBandDeformation thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsGoodParam B (C u) (A u))
    {loop₁ : Fin n → ℝ → FramedPoint F} {arc₁ : Fin m → ℝ → FramedPoint F}
    (hT : IsAxis B (C 0) (A 0) loop arc) (hT₁ : IsAxis B (C 1) (A 1) loop₁ arc₁) :
    (⟨n, m, loop, arc, hT.1⟩ : MarkedCurves F B).IsIsotopic ⟨n, m, loop₁, arc₁, hT₁.1⟩ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  choose W hW hWn using fun j => exists_isNormal_family o (A := fun u => A u j) (hd.2 j)
    (fun u hu => isRectBand_of_param (h u hu).1 j) (fun u hu => (h u hu).1.2.1 j)
    (fun u hu => (h u hu).2 j) (σ := fun u => coreLevel B (A u j))
    (contDiffOn_coreLevel hB hd (fun u hu => (h u hu).1) j)
    (fun u hu t ht => coreLevel_mem (h u hu).1 j ht) (hT.2.2.2.2 j)
  let L : ℝ → Fin n → ℝ → FramedPoint F := fun u i t =>
    ⟨C u i (t, 0), loopAcross (C u i) (t, 0)⟩
  let R : ℝ → Fin m → ℝ → FramedPoint F := fun u j t =>
    ⟨A u j (t, coreLevel B (A u j) t), W j u t⟩
  have hLs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => L z.1 i z.2) := fun i =>
    contMDiff_loopDir (C := fun u => C u i) (hd.1 i) (q := fun z : ℝ × ℝ => (z.1, z.2, 0))
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)) (0, 1)
  have hmc : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedCurves B (L u) (R u) := fun u hu =>
    isMarkedCurves_of_fields (h u hu)
      (fun i => (hLs i).comp (contDiff_const.prodMk contDiff_id).contMDiff) (fun i t => rfl)
      (fun i t => loopAcross_periodic (h u hu).1.1.1 i t)
      (fun i t => linearIndependent_loopAcross (h u hu).1.1.1 i t) (fun j t _ => rfl)
      (fun j => hWn j u hu)
  refine .trans _ ⟨n, m, L 0, R 0, hmc 0 h0⟩ _ (.rel _ _ (isStep_axis_across o (h 0 h0) hT
    (fun j => hWn j 0 h0) _ (fun i t => ⟨rfl, rfl⟩) fun j t _ => ⟨rfl, rfl⟩)) ?_
  refine .trans _ ⟨n, m, L 1, R 1, hmc 1 h1⟩ _ (.rel _ _ ?_) (.symm _ _ (.rel _ _
    (isStep_axis_across o (h 1 h1) hT₁ (fun j => hWn j 1 h1) _ (fun i t => ⟨rfl, rfl⟩)
      fun j t _ => ⟨rfl, rfl⟩)))
  exact isStep_of_fields h (U := fun i u t => loopAcross (C u i) (t, 0)) (W := W)
    (fun i => (hLs i).contMDiffOn) (fun i u hu => loopAcross_periodic (h u hu).1.1.1 i)
    (fun i u hu => linearIndependent_loopAcross (h u hu).1.1.1 i) hW hWn _ _
    (fun i t => ⟨rfl, rfl⟩) (fun i t => ⟨rfl, rfl⟩) (fun j t _ => ⟨rfl, rfl⟩)
    fun j t _ => ⟨rfl, rfl⟩

end Skein.MarkedBridge
