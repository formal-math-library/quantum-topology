import Canon.Lemmas.NormalSurfaces.SeifertBase.BaseCurves
import Canon.Lemmas.FiniteTypeFoundations.Regluing.LoopCircle
import Canon.Other.Proofs.CharacterVariety.AssociatedSurface

/-!
# The group over a half disc is cyclic

A loop over a half disc based over its centre shrinks into a fibred solid torus round the centre
without moving its base point.  So the loops over a half disc give a cyclic subgroup.

## Main results

* `NormalSurfaces.SeifertBase.exists_zpowers_ge_inner`
-/

open Set Topology Manifold3
open Path.Homotopic.Quotient renaming mk → qmk
open scoped unitInterval Real CategoryTheory
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

noncomputable section

namespace NormalSurfaces.SeifertBase

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}
  {j : HalfPlane → Quotient S.fibres}

/-- The group of a solid torus of a disc chart is cyclic. -/
theorem exists_zpowers_discChart_eq_top (D : DiscChart S) (y : range D.torus) :
    ∃ z : FundamentalGroup (range D.torus) y, Subgroup.zpowers z = ⊤ := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let T := FundamentalGroup.homeoCircleProdEquiv
    (D.isClosedEmbedding_torus.isEmbedding.toHomeomorph.symm.trans (Homeomorph.prodComm _ _)) y
  refine ⟨T.symm (Multiplicative.ofAdd 1), eq_top_iff.2 fun g _ =>
    Subgroup.mem_zpowers_iff.2 ⟨(T g).toAdd, T.injective ?_⟩⟩
  rw [map_zpow, T.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- A loop over a half disc at a point over the centre is homotopic to one inside any solid torus
of a disc chart at the centre. -/
theorem exists_homotopic_loop_discChart {r : ℕ} (hj : IsOpenEmbedding j)
    (hE : exceptional S = range (j ∘ cone (r := r))) {k : Fin r} {y : M}
    (hy : S.fibreMk y = j (cone k)) (D : DiscChart S)
    (hD : j (cone k) ∈ interior (range D.disc)) (hy' : y ∈ range D.torus) (l : Path y y)
    (hl : ∀ t, S.fibreMk (l t) ∈ j '' inner k) :
    ∃ l' : Path (⟨y, hy'⟩ : range D.torus) ⟨y, hy'⟩,
      l.Homotopic (l'.map continuous_subtype_val) := by
  obtain ⟨γ, hγ1, hγ⟩ := FiniteTypeFoundations.Regluing.exists_circleLoop_eq l
  have hγt : ∀ t : I, γ (Circle.exp (2 * π * t)) = l t := hγ
  have hγk : ∀ s, S.fibreMk (γ s) ∈ j '' inner k := fun s => by
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq s
    rw [hγt]
    exact hl t
  obtain ⟨χ, H, h0, hχ, hU, h1, hc⟩ := exists_shrink_into_discChart hj hE γ hγk D hD
  obtain ⟨γ', ⟨F⟩, hγ'⟩ := exists_homotopic_lift γ H h0 χ hχ hU
  have hF : ∀ u, F (u, 1) = y := fun u =>
    (F.eq_fst u (hc 1 (by rw [hγ1, hy]))).trans hγ1
  have hmem : ∀ s, γ' s ∈ range D.torus := fun s => by
    rw [← D.preimage_range, mem_preimage, hγ']
    exact interior_subset (h1 s)
  have hend : γ' 1 = y := by rw [← F.apply_one 1, hF]
  refine ⟨{ toFun := fun t => ⟨γ' (Circle.exp (2 * π * (t : ℝ))), hmem _⟩
            continuous_toFun := by fun_prop
            source' := Subtype.ext (by simp [hend])
            target' := Subtype.ext (by simp [hend]) }, ⟨?_⟩⟩
  exact
    { toFun := fun q => F (q.1, Circle.exp (2 * π * (q.2 : ℝ)))
      continuous_toFun := by fun_prop
      map_zero_left := fun t => (F.apply_zero _).trans (hγt t)
      map_one_left := fun t => F.apply_one _
      prop' := fun u t ht => by
        have he : Circle.exp (2 * π * (t : ℝ)) = 1 := by
          rcases ht with rfl | rfl <;> simp
        show F (u, Circle.exp (2 * π * (t : ℝ))) = l t
        rw [← hγt, he, hF, hγ1] }

/-- **The loops over a half disc at a point over its centre give a cyclic group.** -/
theorem exists_zpowers_ge_inner {r : ℕ} (hj : IsOpenEmbedding j)
    (hE : exceptional S = range (j ∘ cone (r := r))) {k : Fin r} {y : M}
    (hy : S.fibreMk y = j (cone k)) (hmem : S.fibreMk y ∈ j '' inner k) :
    ∃ z : FundamentalGroup M y,
      Canon.CharacterVariety.pi1Image (S.fibreMk ⁻¹' (j '' inner k)) ⟨y, hmem⟩ (Path.refl y) ≤
        Subgroup.zpowers z := by
  obtain ⟨D, hD⟩ := exists_discChart S (j (cone k))
  have hy' : y ∈ range D.torus := by
    rw [← D.preimage_range, mem_preimage, hy]
    exact interior_subset hD
  obtain ⟨z, hz⟩ := exists_zpowers_discChart_eq_top D ⟨y, hy'⟩
  set ι : C(range D.torus, M) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨FundamentalGroup.map ι _ z, ?_⟩
  rintro _ ⟨g, rfl⟩
  induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨l', hl'⟩ := exists_homotopic_loop_discChart hj hE hy D hD hy'
    (l.map continuous_subtype_val) fun t => (l t).2
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
    (hz ▸ Subgroup.mem_top (fromPath (qmk l')) : fromPath (qmk l') ∈ Subgroup.zpowers z)
  refine Subgroup.mem_zpowers_iff.2 ⟨n, ((map_zpow _ _ _).symm.trans (congrArg _ hn)).trans ?_⟩
  refine (fundamentalGroupMulEquivOfPath (Path.refl y)).injective ?_
  refine Eq.trans ?_ ((fundamentalGroupMulEquivOfPath (Path.refl y)).apply_symm_apply _).symm
  have hid : ∀ g, fundamentalGroupMulEquivOfPath (Path.refl y) g = g := fun g => by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_comp]
    show CategoryTheory.Groupoid.inv (CategoryTheory.CategoryStruct.id _) ≫
      FundamentalGroup.toArrow g ≫ CategoryTheory.CategoryStruct.id _ = g
    simp
  exact (hid _).trans (Quotient.sound hl'.symm)

end NormalSurfaces.SeifertBase

end
