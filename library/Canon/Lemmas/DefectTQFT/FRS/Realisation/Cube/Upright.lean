/-
All squares of a family made upright by one isotopy of the plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.StraightenLine

/-!
# Disjoint squares made upright

One isotopy of the plane, supported in a given open set, carries finitely many disjoint positively
embedded squares to upright rectangles; it keeps a vertical and its sides when the squares are left
of it or cross it along their verticals.

## Main results

* `DefectTQFT.FRS.exists_isotopy_upright_sides`: the isotopy along a vertical.
* `DefectTQFT.FRS.exists_isotopy_upright_family`: the isotopy.
-/

open Set Filter RibbonGraphB Function
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

/-- A linear map multiplies areas by that of the images of the unit vectors. -/
theorem planeArea_map (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) :
    planeArea (L u) (L v) = planeArea (L (1, 0)) (L (0, 1)) * planeArea u v := by
  have hd : ∀ w : ℝ × ℝ, w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := fun w => by simp
  conv_lhs => rw [hd u, hd v]
  simp only [planeArea, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-- The maps of an isotopy of the plane keep areas positive. -/
theorem planeArea_isotopy_pos (ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (t : ℝ)
    (x : ℝ × ℝ) :
    0 < planeArea (fderiv ℝ (ψ.toFun t) x (1, 0)) (fderiv ℝ (ψ.toFun t) x (0, 1)) := by
  have hsm : ∀ s, ContDiff ℝ ∞ (ψ.toFun s) := fun s => (ψ.contMDiff s).contDiff
  have hjoint : ContDiff ℝ ∞ (uncurry ψ.toFun) :=
    (ψ.contMDiff_toFun.comp ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.prodMk
      contDiff_snd.contMDiff)).contDiff
  set P : ℝ → ℝ := fun s =>
    planeArea (fderiv ℝ (ψ.toFun s) x (1, 0)) (fderiv ℝ (ψ.toFun s) x (0, 1)) with hP
  have hfd : ∀ v : ℝ × ℝ, Continuous fun s => fderiv ℝ (ψ.toFun s) x v := fun v =>
    ((ContDiff.fderiv (m := ∞) (n := 0) (f := ψ.toFun) hjoint
      (contDiff_const (c := x)) (by simp)).continuous).clm_apply continuous_const
  have hPc : Continuous P := by
    simp only [hP, planeArea]
    exact ((hfd _).fst.mul (hfd _).snd).sub ((hfd _).snd.mul (hfd _).fst)
  have hP0 : P 0 = 1 := by
    simp [hP, planeArea, show ψ.toFun 0 = id from funext ψ.map_zero]
  have hne : ∀ s, P s ≠ 0 := fun s e => by
    have hcomp : (fderiv ℝ (ψ.invFun s) (ψ.toFun s x)).comp (fderiv ℝ (ψ.toFun s) x) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [← fderiv_comp x (((ψ.contMDiff_inv s).contDiff).differentiable (by simp) _)
        ((hsm s).differentiable (by simp) x), show ψ.invFun s ∘ ψ.toFun s = id from
        funext (ψ.left_inv s), fderiv_id]
    have h1 := planeArea_map (fderiv ℝ (ψ.invFun s) (ψ.toFun s x))
      (fderiv ℝ (ψ.toFun s) x (1, 0)) (fderiv ℝ (ψ.toFun s) x (0, 1))
    have e1 : ∀ v, fderiv ℝ (ψ.invFun s) (ψ.toFun s x) (fderiv ℝ (ψ.toFun s) x v) = v := fun v =>
      congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) hcomp
    rw [e1, e1, show planeArea (fderiv ℝ (ψ.toFun s) x (1, 0))
      (fderiv ℝ (ψ.toFun s) x (0, 1)) = 0 from e, mul_zero] at h1
    simp [planeArea] at h1
  by_contra hle
  have hmem : (0 : ℝ) ∈ uIcc (P t) (P 0) := by
    rw [hP0, uIcc_of_le (by linarith [not_lt.1 hle] : P t ≤ 1)]
    exact ⟨not_lt.1 hle, zero_le_one⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hPc.continuousOn hmem
  exact hne s hs

/-- Lying alike is transitive. -/
theorem SameSide.trans {ℓ : ℝ} {x y z : ℝ × ℝ} (h : SameSide ℓ x y) (h' : SameSide ℓ y z) :
    SameSide ℓ x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- **The squares made upright along a vertical.**  Disjoint squares, each left of a vertical or
crossing it along one of its own verticals, are carried onto upright rectangles by an isotopy
supported in a given open set, which fixes a closed set off them and keeps the vertical and its
sides; those on the vertical become as narrow as desired. -/
theorem exists_isotopy_upright_sides {ι : Type*} [Finite ι] {g : ι → ℝ × ℝ → ℝ × ℝ}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) unitSquare)
    (hinj : ∀ i j, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, g i q = g j q' → i = j ∧ q = q')
    (hdet : ∀ i, ∀ q ∈ unitSquare, 0 < planeArea (fderivWithin ℝ (g i) unitSquare q (1, 0))
      (fderivWithin ℝ (g i) unitSquare q (0, 1)))
    {ℓ : ℝ} (hside : ∀ i, (∀ q ∈ unitSquare, (g i q).1 < ℓ) ∨
      ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesLine (g i) ℓ x₀)
    {B : Set (ℝ × ℝ)} (hB : IsClosed B) (hgB : ∀ i, Disjoint (g i '' unitSquare) B)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hgV : ∀ i, g i '' unitSquare ⊆ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support ⊆ V ∧
      (∀ u, ∀ x ∈ B, ψ.toFun u x = x) ∧ (∀ u x, SameSide ℓ (ψ.toFun u x) x) ∧
      ∀ i, ∃ l r b t : ℝ, l < r ∧ b < t ∧ (r < ℓ ∨ (l < ℓ ∧ ℓ < r ∧ r ≤ ℓ + δ)) ∧
        ∀ q ∈ unitSquare, ψ.toFun 1 (g i q) = (l + (r - l) * q.1, b + (t - b) * q.2) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support ⊆ V ∧
      (∀ u, ∀ x ∈ B, ψ.toFun u x = x) ∧ (∀ u x, SameSide ℓ (ψ.toFun u x) x) ∧
      ∀ i ∈ s, ∃ l r b t : ℝ, l < r ∧ b < t ∧ (r < ℓ ∨ (l < ℓ ∧ ℓ < r ∧ r ≤ ℓ + δ)) ∧
        ∀ q ∈ unitSquare, ψ.toFun 1 (g i q) = (l + (r - l) * q.1, b + (t - b) * q.2) by
    obtain ⟨ψ, h1, h2, h3, h4⟩ := this Finset.univ
    exact ⟨ψ, h1, h2, h3, fun i => h4 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨Clasper.SupportedIsotopy.refl, empty_subset _, fun _ _ _ => rfl,
      fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, by simp⟩
  | insert i₀ s hi₀ ih =>
    obtain ⟨ψ, hψ, hψB, hψℓ, hs⟩ := ih
    have hψV : MapsTo (ψ.toFun 1) V V := fun x hx => by
      by_cases h : x ∈ ψ.support
      · exact hψ (ψ.mapsTo_support 1 h)
      · rwa [ψ.fixed 1 x h]
    have hψd := (ψ.contMDiff 1).contDiff
    have hS := (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (zero_lt_one (α := ℝ)))
    have hψinj : Injective (ψ.toFun 1) := LeftInverse.injective (ψ.left_inv 1)
    set B' : Set (ℝ × ℝ) := B ∪ ⋃ i ∈ s, (ψ.toFun 1 ∘ g i) '' unitSquare with hB'
    have hB'c : IsClosed B' := hB.union (s.finite_toSet.isClosed_biUnion fun i _ =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hψd.continuous.comp_continuousOn (hg i).continuousOn)).isClosed)
    set g₀ := ψ.toFun 1 ∘ g i₀ with hg₀
    have hg₀s : ContDiffOn ℝ ∞ g₀ unitSquare := hψd.comp_contDiffOn (hg i₀)
    have hg₀i : InjOn g₀ unitSquare := fun q hq q' hq' e =>
      (hinj i₀ i₀ q hq q' hq' (hψinj e)).2
    have hg₀d : ∀ q ∈ unitSquare, 0 < planeArea (fderivWithin ℝ g₀ unitSquare q (1, 0))
        (fderivWithin ℝ g₀ unitSquare q (0, 1)) := fun q hq => by
      rw [hg₀, fderiv_comp_fderivWithin q (hψd.differentiable (by simp) _)
        ((hg i₀).differentiableOn (by simp) q hq) (hS q hq), ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, planeArea_map]
      exact mul_pos (planeArea_isotopy_pos ψ 1 _) (hdet i₀ q hq)
    have hg₀B : Disjoint (g₀ '' unitSquare) B' := disjoint_left.2 fun x hx hxB => by
      obtain ⟨q, hq, rfl⟩ := hx
      rcases hxB with hxB | hxB
      · exact (hgB i₀).notMem_of_mem_left (mem_image_of_mem _ hq)
          (hψinj ((hψB 1 _ hxB).trans rfl) ▸ hxB)
      · obtain ⟨i, hi, q', hq', e⟩ := mem_iUnion₂.1 hxB
        exact hi₀ ((hinj i i₀ q' hq' q hq (hψinj e)).1 ▸ hi)
    have hg₀V : g₀ '' unitSquare ⊆ V := by
      rintro _ ⟨q, hq, rfl⟩
      exact hψV (hgV i₀ (mem_image_of_mem _ hq))
    obtain ⟨φ, hφV, hφB, hφℓ, l, r, b, t, hlr, hbt, hsd, hφg⟩ : ∃ φ : Clasper.SupportedIsotopy
        𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), φ.support ⊆ V ∧ (∀ u, ∀ x ∈ B', φ.toFun u x = x) ∧
        (∀ u x, SameSide ℓ (φ.toFun u x) x) ∧ ∃ l r b t : ℝ, l < r ∧ b < t ∧
        (r < ℓ ∨ (l < ℓ ∧ ℓ < r ∧ r ≤ ℓ + δ)) ∧
        ∀ q ∈ unitSquare, φ.toFun 1 (g₀ q) = (l + (r - l) * q.1, b + (t - b) * q.2) := by
      rcases hside i₀ with hleft | ⟨x₀, hx₀, hcr⟩
      · obtain ⟨φ, l, r, b, t, hφV, hφB, hlr, hbt, hsub, hφg⟩ := exists_isotopy_upright
          hg₀s hg₀i hg₀d hB'c (hV.inter (isOpen_lt continuous_fst continuous_const))
          (V := V ∩ {x | x.1 < ℓ}) (subset_inter hg₀V (by
            rintro _ ⟨q, hq, rfl⟩
            exact (hψℓ 1 _).1.2 (hleft q hq))) hg₀B
        refine ⟨φ, hφV.trans inter_subset_left, hφB, fun u x => ?_, l, r, b, t, hlr, hbt,
          Or.inl ?_, hφg⟩
        · by_cases hx : x ∈ φ.support
          · have h := (hφV hx).2
            have h' := (hφV (φ.mapsTo_support u hx)).2
            exact ⟨iff_of_true h' h, iff_of_false (ne_of_lt h') (ne_of_lt h)⟩
          · rw [φ.fixed u x hx]
            exact ⟨Iff.rfl, Iff.rfl⟩
        · obtain ⟨q, hq, e⟩ := hsub (a := (r, b)) ⟨⟨hlr.le, le_rfl⟩, le_rfl, hbt.le⟩
          have h : (g₀ q).1 < ℓ := (hψℓ 1 _).1.2 (hleft q hq)
          rwa [e] at h
      · obtain ⟨φ, l, r, b, t, hφV, hφB, hφℓ, hl, hr, hrδ, hbt, -, hφg⟩ :=
          exists_isotopy_upright_line hg₀s hg₀i hg₀d hx₀
            (fun q hq => ⟨(hψℓ 1 _).1.trans (hcr q hq).1, (hψℓ 1 _).2.trans (hcr q hq).2⟩)
            hB'c hV hg₀V hg₀B hδ
        exact ⟨φ, hφV, hφB, hφℓ, l, r, b, t, hl.trans hr, hbt, Or.inr ⟨hl, hr, hrδ⟩, hφg⟩
    refine ⟨ψ.trans φ, union_subset hψ hφV, fun u x hx => ?_, fun u x => ?_, fun i hi => ?_⟩
    · rw [Clasper.SupportedIsotopy.trans_toFun, hψB u x hx]
      exact hφB u x (Or.inl hx)
    · rw [Clasper.SupportedIsotopy.trans_toFun]
      exact (hφℓ u _).trans (hψℓ u x)
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨l, r, b, t, hlr, hbt, hsd, fun q hq => hφg q hq⟩
    · obtain ⟨l', r', b', t', h1, h2, h2', h3⟩ := hs i hi
      refine ⟨l', r', b', t', h1, h2, h2', fun q hq => ?_⟩
      rw [Clasper.SupportedIsotopy.trans_toFun]
      exact (hφB 1 _ (Or.inr (mem_biUnion hi
        (mem_image_of_mem (ψ.toFun 1 ∘ g i) hq)))).trans (h3 q hq)

/-- **The squares made upright.** -/
theorem exists_isotopy_upright_family {ι : Type*} [Finite ι] {g : ι → ℝ × ℝ → ℝ × ℝ}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) unitSquare)
    (hinj : ∀ i j, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, g i q = g j q' → i = j ∧ q = q')
    (hdet : ∀ i, ∀ q ∈ unitSquare, 0 < planeArea (fderivWithin ℝ (g i) unitSquare q (1, 0))
      (fderivWithin ℝ (g i) unitSquare q (0, 1)))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hgV : ∀ i, g i '' unitSquare ⊆ V) :
    ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support ⊆ V ∧
      ∀ i, ∃ l r b t : ℝ, l < r ∧ b < t ∧
        ∀ q ∈ unitSquare, ψ.toFun 1 (g i q) = (l + (r - l) * q.1, b + (t - b) * q.2) := by
  obtain ⟨ℓ, hℓ⟩ := (isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc
    ).image_of_continuousOn (continuous_fst.comp_continuousOn (hg i).continuousOn)).bddAbove
  obtain ⟨ψ, h1, -, -, h2⟩ := exists_isotopy_upright_sides hg hinj hdet (ℓ := ℓ + 1)
    (fun i => Or.inl fun q hq => (hℓ (mem_iUnion.2 ⟨i, mem_image_of_mem _ hq⟩)).trans_lt
      (lt_add_one ℓ)) isClosed_empty (fun i => disjoint_empty _) hV hgV zero_lt_one
  refine ⟨ψ, h1, fun i => ?_⟩
  obtain ⟨l, r, b, t, hlr, hbt, -, h⟩ := h2 i
  exact ⟨l, r, b, t, hlr, hbt, h⟩

end DefectTQFT.FRS

end
