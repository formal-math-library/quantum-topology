/-
Parts of negligible unions.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.ThinSurfaces
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered
import Canon.Lemmas.DiscEmbedding.Grope.Negligible

/-!
# Parts of negligible unions

If two sets are negligible together, either is negligible off the other, and the second alone is
negligible when the first is covered by surfaces: in dimension above three a loop off the second
is pushed off the first. So of two storeys, each built off the other, either may be taken first.

## Main results

* `DiscEmbedding.IsNegligible.diff_of_union`: a part off the other.
* `DiscEmbedding.IsNegligible.of_union`: a part alone.
-/

open Set Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] {Y A B : Set M}

/-- Of two sets negligible together the first is negligible off the second. -/
theorem IsNegligible.diff_of_union (h : IsNegligible Y (A ∪ B)) : IsNegligible (Y \ B) A :=
  fun γ hγ => by
    have hsub : (Y \ B) \ A ⊆ Y \ (A ∪ B) := fun y hy => ⟨hy.1.1, fun hc => hc.elim hy.2 hy.1.2⟩
    have h1 := hγ.comp_right (ContinuousMap.inclusion (sdiff_subset : Y \ B ⊆ Y))
    have h2 := (h ((ContinuousMap.inclusion hsub).comp γ) h1).comp_right (ContinuousMap.inclusion
      (show Y \ (A ∪ B) ⊆ (Y \ B) \ A from fun y hy =>
        ⟨⟨hy.1, fun hb => hy.2 (Or.inr hb)⟩, fun ha => hy.2 (Or.inl ha)⟩))
    exact h2

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ EM H}
  [ChartedSpace H M] [IsManifold J ∞ M]

/-- **Of two sets negligible together** in an open set of interior points the second alone is
negligible, when both are closed and the first is covered by surfaces. -/
theorem IsNegligible.of_union (h : IsNegligible Y (A ∪ B)) (hdim : 3 < finrank ℝ EM)
    (hY : IsOpen Y) (hint : Y ⊆ J.interior M) (hA : IsClosed A) (hAs : IsSurfaceCovered J A)
    (hB : IsClosed B) : IsNegligible Y B := by
  obtain ⟨S, _, hO, hu, hsub⟩ := hAs.exists_family
  have hopen : IsOpen (Y \ B) := hY.sdiff hB
  refine .of_injective fun y => (injective_iff_map_eq_one _).2 fun g hg => ?_
  induction g using Quotient.inductionOn with
  | h P =>
  set ι : C(↥(Y \ B), ↥Y) := ContinuousMap.inclusion sdiff_subset with hι
  have hP : (P.map ι.continuous).Homotopic (Path.refl (ι y)) :=
    Quotient.exact (s := Path.Homotopic.setoid _ _) hg
  -- a nearby base point off the first set
  obtain ⟨V, hVY, -, hyV, hsc, hpc⟩ := exists_simplyConnected_nhd_diff_surfaces hdim hO hu hsub
    (hint y.2.1) (hopen.mem_nhds y.2)
  obtain ⟨z, hzV, hzA⟩ := hpc.nonempty
  obtain ⟨ρ₀, hρ₀⟩ := hsc.isPathConnected.joinedIn (y : M) hyV z hzV
  let y' : ↥(Y \ B) := ⟨z, hVY hzV⟩
  let ρ : Path y y' :=
    { toFun := fun t => ⟨ρ₀ t, hVY (hρ₀ t)⟩
      continuous_toFun := ρ₀.continuous.subtype_mk _
      source' := Subtype.ext ρ₀.source
      target' := Subtype.ext ρ₀.target }
  obtain ⟨Q, hQ, hPQ⟩ := exists_homotopic_off_surfaces hdim hO hu hA hsub hopen
    (fun x hx => hint hx.1) (a := y') (b := y') hzA hzA (ρ.symm.trans (P.trans ρ))
  -- this loop dies off both sets
  let z' : ↥(Y \ (A ∪ B)) := ⟨z, (hVY hzV).1, fun hc => hc.elim hzA (hVY hzV).2⟩
  let Q' : Path z' z' :=
    { toFun := fun t => ⟨(Q t : M), (Q t).2.1, fun hc => hc.elim (hQ t) (Q t).2.2⟩
      continuous_toFun := (continuous_subtype_val.comp Q.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val Q.source :)
      target' := Subtype.ext (congrArg Subtype.val Q.target :) }
  have hQY : (Q'.map (ContinuousMap.inclusion
      (sdiff_subset : Y \ (A ∪ B) ⊆ Y)).continuous).Homotopic (Path.refl _) := by
    have h1 : (Q.map ι.continuous).Homotopic ((ρ.symm.trans (P.trans ρ)).map ι.continuous) :=
      hPQ.symm.map ι
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at h1
    have h2 : (Q.map ι.continuous).Homotopic (Path.refl (ι y')) := by
      rw [← Path.Homotopic.Quotient.eq] at h1 hP ⊢
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl] at h1 hP ⊢
      rw [h1, hP, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]
    exact h2
  have hQ0 : Q'.Homotopic (Path.refl z') :=
    Quotient.exact (s := Path.Homotopic.setoid _ _) (h.injective_map z'
      (a₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Q'))
      (a₂ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl z')))
      (Quotient.sound (s := Path.Homotopic.setoid _ _) hQY))
  have hQB : Q.Homotopic (Path.refl y') := by
    have h3 := hQ0.map ⟨_, (ContinuousMap.inclusion
      (show Y \ (A ∪ B) ⊆ Y \ B from fun x hx => ⟨hx.1, fun hb => hx.2 (Or.inr hb)⟩)).continuous⟩
    exact h3
  have h4 := hPQ.trans hQB
  refine Quotient.sound (s := Path.Homotopic.setoid _ _) ?_
  show P.Homotopic (Path.refl y)
  rw [← Path.Homotopic.Quotient.eq] at h4 ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h4 ⊢
  set p := Path.Homotopic.Quotient.mk P
  set r := Path.Homotopic.Quotient.mk ρ
  calc p = (r.trans (r.symm.trans (p.trans r))).trans r.symm := by
        rw [← Path.Homotopic.Quotient.trans_assoc r, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    _ = _ := by
      rw [h4, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]

end DiscEmbedding
