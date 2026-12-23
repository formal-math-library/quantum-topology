import Canon.Bridge.Proofs.Hyperbolic.Filling.Loop
import Canon.Bridge.Proofs.Hyperbolic.Filling.Push
import Canon.Bridge.Proofs.Hyperbolic.Filling.Pieces
import Canon.Bridge.Proofs.Hyperbolic.FillingTubes
import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Hyperbolic.CurveClass
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Manifold3.BoundaryTori
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Raise
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationCuspData

/-!
# Fillings of a manifold and fillings of a truncation

Let the interior of a compact manifold with boundary tori have a complete structure, and let a
horoball truncation of its orbit space have the meridians and the longitudes for its translations.
Then a filling along curves that represent the coprime combinations of these has for interior the
interior of the filling of the truncation with the same coefficients.

## Main results

* `Hyperbolic.CompleteStructure.exists_coordinates_of_represents`: the cusp of a collared curve.
* `Hyperbolic.CompleteStructure.exists_filling_homeomorph`
-/

noncomputable section

open Set Topology Function
open scoped Manifold unitInterval MatrixGroups

namespace Canon

variable {ι M : Type*} [TopologicalSpace M]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h h' : ι → ℝ}
  {a b : ι → ℂ} {j j' : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  {η η' : ι → ℝ} {E E' : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

omit [TopologicalSpace M] in
/-- The coordinates of the ends do not depend on the height of truncation. -/
theorem IsCuspEnds.apply_eq_apply (hE : IsCuspEnds g h a b j e η E)
    (hE' : IsCuspEnds g h' a b j' e η' E') {i : ι} {p : Torus × ℝ} (hp : η i < p.2)
    (hp' : η' i < p.2) : E i p = E' i p := by
  obtain ⟨⟨z, w⟩, t⟩ := p
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨u, rfl⟩ := Circle.exp_surjective w
  let q : UpperHalfSpace3 :=
    ⟨(s / (2 * Real.pi) : ℝ) * a i + (u / (2 * Real.pi) : ℝ) * b i, t, (hE.eta_pos i).trans hp⟩
  have h1 := (hE.apply_eq i _ _ q hp rfl).trans (hE'.apply_eq i _ _ q hp' rfl).symm
  rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1

/-- Truncations at different heights have the same translations. -/
theorem IsHoroballTruncationBy.translation_eq_translation
    (H : IsHoroballTruncationBy Γ g h a b j e) (H' : IsHoroballTruncationBy Γ g h' a b j' e) (i : ι)
    (m n : ℤ) : H'.translation i m n = H.translation i m n :=
  H.isUniformizingGroup.eq_of_smul_eq (p := (default : UpperHalfSpace3))
    (by rw [H'.translation_smul, H.translation_smul])

end Canon

namespace Hyperbolic.CompleteStructure

open Canon

/-- A parametrised boundary torus is open in the boundary. -/
theorem isOpenEmbedding_torus {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {k : ℕ} (T : Manifold3.BoundaryTori N k)
    (hb : manifoldBoundary 3 N = ⋃ i, range (T.torus i)) (i : Fin k)
    (hmem : ∀ z, T.torus i z ∈ manifoldBoundary 3 N) :
    IsOpenEmbedding fun z : Circle × Circle => (⟨T.torus i z, hmem z⟩ : manifoldBoundary 3 N) := by
  refine ⟨(T.isEmbedding i).codRestrict _ hmem, ?_⟩
  have hr : range (fun z : Circle × Circle => (⟨T.torus i z, hmem z⟩ : manifoldBoundary 3 N)) =
      (Subtype.val ⁻¹' ⋃ l ∈ {l | l ≠ i}, range (T.torus l))ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩ hx
      obtain ⟨l, hli, hx⟩ := mem_iUnion₂.1 hx
      exact Set.disjoint_left.1 (T.disjoint hli) hx (mem_range_self z)
    · intro hx
      obtain ⟨l, hl⟩ := mem_iUnion.1
        (show (x : N) ∈ ⋃ l, range (T.torus l) from hb.subset x.2)
      obtain rfl : l = i := by_contra fun hli => hx (mem_biUnion (show l ≠ i from hli) hl)
      obtain ⟨z, hz⟩ := hl
      exact ⟨z, Subtype.ext hz⟩
  rw [hr]
  exact (((toFinite _).isClosed_biUnion fun l _ =>
    (isCompact_range (T.isEmbedding l).continuous).isClosed).preimage
      continuous_subtype_val).isOpen_compl

section

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {M : Type}
  [TopologicalSpace M] {ι₀ : Type} {g : ι₀ → SL(2, ℂ)} {h : ι₀ → ℝ} {a b : ι₀ → ℂ}
  {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3} {e : ι₀ → Torus → M}
  {η : ι₀ → ℝ}
  {E : ι₀ → Torus × ℝ → MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3}
  {N : Type*} [TopologicalSpace N]

/-- A curve on a collared torus that represents a translation with coprime coefficients at the
cusp `k`, and whose copy in the collar is in an end, has that end at `k`, with these coefficients
there. -/
theorem exists_coordinates_of_represents (H : IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (hE : IsCuspEnds g h a b j e η E) {ι : X → N}
    {f : C(MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3, N)} (hf : IsEmbedding f)
    (hfι : ∀ x, f x = ι (S.otherHomeomorph.symm x)) (P : C(I × N, N)) (hP0 : ∀ x, P (0, x) = x)
    (hPin : ∀ (s : I) x, s ≠ 0 ∨ x ∈ range f → P (s, x) ∈ range f)
    {col : Torus × Ico (0 : ℝ) 1 → N} (hcol : Continuous col) {tc : C(Circle, Torus)}
    {curve : Circle → N} (htc : ∀ w, col (tc w, ⟨0, left_mem_Ico.2 one_pos⟩) = curve w)
    {t₀ : Ico (0 : ℝ) 1} {i k : ι₀}
    (hu0 : ∀ w, col (tc w, t₀) ∈ f '' (E i '' {y | h i < y.2})) {γ : S.Γ} {p q : ℤ}
    (hpq : IsCoprime p q) (hγ : otherGroupEquiv S.Γ γ = H.translation k q p)
    (hrep : S.Represents ι curve γ) :
    i = k ∧ ∃ c : C(Circle, Torus), c.Homotopic (torusCurve p q) ∧
      ∃ t : C(Circle, ℝ), ∀ w, h k < t w ∧ f (E k (c w, t w)) = col (tc w, t₀) := by
  obtain ⟨A, G, hA, hG0, hG1⟩ := hrep
  let back : C(range f, MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3) :=
    ⟨hf.toHomeomorph.symm, hf.toHomeomorph.symm.continuous⟩
  have hback : ∀ y, f (back y) = y := fun y =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply y)
  let u : C(Circle, MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3) := back.comp
    ⟨fun w => ⟨col (tc w, t₀), image_subset_range _ _ (hu0 w)⟩,
      (hcol.comp (tc.continuous.prodMk continuous_const)).subtype_mk _⟩
  have hu : ∀ w, u w ∈ E i '' {y | h i < y.2} := fun w => by
    obtain ⟨y, hy, hyw⟩ := hu0 w
    rwa [show u w = y from hf.injective ((hback _).trans hyw.symm)]
  obtain ⟨y, hy⟩ := hE.exists_coordinates_of_mem_end u (hE.eta_lt _).le hu
  let c : C(Circle, Torus) := ⟨fun w => (y w).1, continuous_fst.comp y.continuous⟩
  have hGs : ∀ w, ∃ s : I, G (w, 1) = ι (S.proj (A s)) ∧
      Circle.exp (2 * Real.pi * s) = w := fun w => by
    obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
    exact ⟨s, hG1 s, rfl⟩
  have hGf : ∀ w, G (w, 1) ∈ range f := fun w => by
    obtain ⟨s, hs, -⟩ := hGs w
    exact ⟨S.otherHomeomorph (S.proj (A s)), (hfι _).trans
      ((congrArg ι (S.otherHomeomorph.symm_apply_apply _)).trans hs.symm)⟩
  let v : C(Circle, MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3) := back.comp
    ⟨fun w => ⟨G (w, 1), hGf w⟩, by fun_prop⟩
  have hv : ∀ s : I, v (Circle.exp (2 * Real.pi * s)) =
      Quotient.mk (MulAction.orbitRel (otherGroup S.Γ) UpperHalfSpace3)
        (UpperHalfSpace.toOther (A s)) := fun s => by
    rw [← otherHomeomorph_proj]
    refine hf.injective ((hback _).trans ?_)
    show G (_, 1) = f (S.otherHomeomorph (S.proj (A s)))
    rw [hfι, S.otherHomeomorph.symm_apply_apply, hG1]
  -- the free homotopy, first in the manifold
  have huv : (f.comp u).Homotopic (f.comp v) := by
    let mid : C(Circle, N) := ⟨fun w => G (w, 0), by fun_prop⟩
    have h1 : (f.comp u).Homotopic mid := ⟨{
      toFun := fun z => col (tc z.2, ⟨(1 - (z.1 : ℝ)) * t₀,
        mul_nonneg (sub_nonneg.2 z.1.2.2) t₀.2.1,
        (mul_le_of_le_one_left t₀.2.1 (by linarith [z.1.2.1])).trans_lt t₀.2.2⟩)
      continuous_toFun := hcol.comp (by fun_prop)
      map_zero_left := fun w => by simp [u, hback]
      map_one_left := fun w => by
        simp only [Icc.coe_one, sub_self, zero_mul]
        exact (htc w).trans (hG0 w).symm }⟩
    exact h1.trans ⟨{
      toFun := fun z => G (z.2, z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun w => rfl
      map_one_left := fun w => (hback ⟨G (w, 1), hGf w⟩).symm }⟩
  have huv' : u.Homotopic v :=
    exists_homotopic_of_push hf P hP0 hPin huv
  let u' : C(Circle, MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3) :=
    ⟨fun w => j (e i (c w)), (H.isEmbedding.continuous.comp
      (H.isEmbedding_torus.comp IsEmbedding.sigmaMk).continuous).comp c.continuous⟩
  have hu' : u'.Homotopic u := ⟨{
    toFun := fun z => E i
      (c z.2, (1 - (z.1 : ℝ)) * h i + (z.1 : ℝ) * (y z.2).2)
    continuous_toFun := (hE.continuousOn_end _).comp_continuous (by fun_prop) fun z => by
      refine (hE.eta_lt _).trans_le ?_
      have := mul_nonneg z.1.2.1 (sub_nonneg.2 (hy z.2).1.le)
      show h _ ≤ (1 - (z.1 : ℝ)) * h _ + _
      linarith
    map_zero_left := fun w => by simp [u', hE.apply_torus]
    map_one_left := fun w => by simpa [c] using (hy w).2 }⟩
  let A' : C(I, UpperHalfSpace3) :=
    ⟨fun s => UpperHalfSpace.toOther (A s), UpperHalfSpace.toOther.continuous.comp A.continuous⟩
  have hA' : A' 1 = otherGroupEquiv S.Γ γ • A' 0 := by
    show UpperHalfSpace.toOther (A 1) = _ • UpperHalfSpace.toOther (A 0)
    rw [otherGroupEquiv_smul, hA]
  obtain ⟨ρ, hρ, hρv⟩ := S.isUniformizingGroup.exists_periodic_lift A' hA' hv
  obtain ⟨hik, hhom⟩ := H.homotopic_torusCurve_of_freeHomotopy hpq c
    (fun s => hγ ▸ hρ s) hρv (fun _ => rfl) (hu'.trans huv')
  refine ⟨hik, c, hhom, ⟨fun w => (y w).2, continuous_snd.comp y.continuous⟩, fun w => ?_⟩
  obtain ⟨h1, h2⟩ := hy w
  rw [hik] at h1 h2
  exact ⟨h1, (congrArg f h2).trans (hback _)⟩

end

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] {k : ℕ} (T : Manifold3.BoundaryTori N k)
  {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {M : Type} [TopologicalSpace M]
  {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {a b : Fin k → ℂ}
  {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3} {e : Fin k → Torus → M}

/-- A filling of a manifold with interior `X` along curves that represent coprime combinations of
the meridians and longitudes of a truncation of `X` has the interior of the filling of the
truncation with these coefficients. -/
theorem exists_filling_homeomorph (H : IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    {ι : X → N} (hι : IsEmbedding ι) (hιr : range ι = (𝓡∂ 3).interior N)
    {m l : Fin k → S.Γ} (hm : ∀ i, otherGroupEquiv S.Γ (m i) = H.translation i 0 1)
    (hl : ∀ i, otherGroupEquiv S.Γ (l i) = H.translation i 1 0)
    {κ : Type*} [Finite κ] (ν : κ → Fin k) (p q : κ → ℤ)
    {curve : κ → Circle → N}
    (hrep : ∀ x, S.Represents ι (curve x) (m (ν x) ^ p x * l (ν x) ^ q x))
    {Y : Type*} [TopologicalSpace Y]
    (hY : Manifold3.IsDehnFilling N (fun x => range (T.torus (ν x))) curve Y)
    (d : Fin k → PrimitiveSurgeryCoefficient)
    (hd : ∀ x, ∃ hc, d (ν x) = some ⟨(p x, q x), hc⟩) (hd' : ∀ i ∉ range ν, d i = none) :
    ∃ (N' : Type) (_ : TopologicalSpace N'),
      IsDehnFillingWithPrimitiveCoefficients e d N' ∧
      Nonempty (↥(TopManifold.boundary 3 Y)ᶜ ≃ₜ manifoldInterior 3 N') := by
  classical
  have hNm := hY.isTopologicalManifold
  have hYm := hY.isTopologicalManifold_filling
  have hTb := hY.subset_boundary
  have := hYm.t2Space
  have hYc := hY.compactSpace_filling
  obtain ⟨jY, gY, hg⟩ := hY.exists_gluing
  have hYb := hg.boundary_eq hNm hTb
  have hbd : TopManifold.boundary 3 N = ⋃ i, range (T.torus i) := by
    rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
  have hbeq := hNm.boundary_eq_other
  -- the collar of each torus
  obtain ⟨col₀, hcol₀, hcol₀0, hcol₀b⟩ := hNm.toOther.exists_boundaryCollar
  have hmem : ∀ i z, T.torus i z ∈ manifoldBoundary 3 N := fun i z => by
    rw [← hbeq, hbd]
    exact mem_iUnion.2 ⟨i, z, rfl⟩
  let incl : Fin k → Torus → manifoldBoundary 3 N := fun i z => ⟨T.torus i z, hmem i z⟩
  have hincl : ∀ i, IsOpenEmbedding (incl i) := fun i =>
    isOpenEmbedding_torus T (hbeq.symm.trans hbd) i (hmem i)
  let col : Fin k → Torus × Ico (0 : ℝ) 1 → N := fun i x => col₀ (incl i x.1, x.2)
  have hcol : ∀ i, IsOpenEmbedding (col i) := fun i =>
    hcol₀.comp ((hincl i).prodMap IsOpenEmbedding.id)
  have hdisj : Pairwise fun i i' => Disjoint (range (col i)) (range (col i')) := fun i i' hii' =>
    Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨x', hx'⟩ => by
      have h1 := congrArg (fun y => (y.1 : N)) (hcol₀.injective (hx.trans hx'.symm))
      exact Set.disjoint_left.1 (T.disjoint hii') (mem_range_self x.1) ⟨x'.1, h1.symm⟩
  have hcol0 : ∀ i z, col i (z, ⟨0, left_mem_Ico.2 one_pos⟩) = T.torus i z := fun i z => hcol₀0 _
  have hint : (𝓡∂ 3).interior N = (⋃ i, range (T.torus i))ᶜ := by
    rw [T.iUnion_range, ModelWithCorners.compl_boundary]
  -- the orbit space as the interior
  let f : C(MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3, N) :=
    ⟨fun x => ι (S.otherHomeomorph.symm x), hι.continuous.comp S.otherHomeomorph.symm.continuous⟩
  have hf : IsOpenEmbedding f := by
    refine (IsOpenEmbedding.mk (f := ι) hι ?_).comp S.otherHomeomorph.symm.isOpenEmbedding
    rw [hιr, hint]
    exact (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (T.isEmbedding i).continuous).isClosed).isOpen_compl
  have hrange : range f = (⋃ i, range fun z => col i (z, ⟨0, left_mem_Ico.2 one_pos⟩))ᶜ := by
    simp only [hcol0]
    rw [← hint]
    exact (S.otherHomeomorph.symm.surjective.range_comp _).trans hιr
  -- the collars and the cusps, and a truncation deep in the collars
  have := H.compactSpace
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨cusp, R, hR, hdeep, hthin⟩ :=
    hE.exists_equiv_collars hf hcol hdisj hrange H.isEmbedding.continuous
  obtain ⟨δ, hδ, hsub⟩ := hthin R hR
  obtain ⟨j', H', -⟩ := H.exists_raise hR
  obtain ⟨η', E', hE'⟩ := H'.exists_cuspEnds
  have hEE : ∀ (i : Fin k) (x : Torus × ℝ), R i ≤ x.2 → E i x = E' i x := fun i x hx =>
    hE.apply_eq_apply hE' ((hE.eta_lt i).trans_le ((hR i).trans hx))
      ((hE'.eta_lt i).trans_le hx)
  have hsub' : ∀ i (x : Torus × Ico (0 : ℝ) 1), 0 < (x.2 : ℝ) → (x.2 : ℝ) < δ →
      col i x ∈ f '' (E' (cusp i) '' {y | R (cusp i) < y.2}) := fun i x h0 hx => by
    obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := hsub i x h0 hx
    exact ⟨_, ⟨y, hy, (hEE _ y (le_of_lt hy)).symm⟩, hyx⟩
  have hdeep' : ∀ i (y : Torus × ℝ), R (cusp i) ≤ y.2 → f (E' (cusp i) y) ∈ range (col i) :=
    fun i y hy => hEE (cusp i) y hy ▸ hdeep i y hy
  -- the push into the interior
  obtain ⟨P, hPc, -, hP0, hPout⟩ := exists_pushOff_collar
    (show IsClosed (manifoldBoundary 3 N) from hbeq ▸ hNm.isClosed_boundary) hcol₀ hcol₀0 hcol₀b
  have hfA : range f = (manifoldBoundary 3 N)ᶜ := by
    rw [hrange, ← hbeq, hbd]
    simp only [hcol0]
  have hPin : ∀ (s : I) x, s ≠ 0 ∨ x ∈ range f → P s x ∈ range f := fun s x hsx => by
    by_cases hs : s = 0
    · rw [hs, hP0]
      exact hsx.resolve_left fun hn => hn hs
    · rw [hfA]
      exact hPout s hs x
  -- the loops of the filled tori
  let t₀ : Ico (0 : ℝ) 1 := ⟨δ / 2, (half_pos hδ.1).le, by linarith [hδ.2]⟩
  have hcurve : ∀ x, Continuous (curve x) ∧ ∀ w, curve x w ∈ range (T.torus (ν x)) := fun x => by
    refine ⟨hg.1.isEmbedding.continuous_iff.2 (((hg.2.1 x).continuous.comp
      ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)).congr
        (hg.2.2.2.2.2.2 x)), fun w => ?_⟩
    refine (hg.preimage_range x).subset ?_
    exact ⟨Manifold3.solidTorusMeridian w, hg.2.2.2.2.2.2 x w⟩
  let tc : κ → C(Circle, Torus) := fun x =>
    ⟨fun w => (T.isEmbedding (ν x)).toHomeomorph.symm ⟨curve x w, (hcurve x).2 w⟩,
      (T.isEmbedding (ν x)).toHomeomorph.symm.continuous.comp
        ((hcurve x).1.subtype_mk (hcurve x).2)⟩
  have htc : ∀ x w, T.torus (ν x) (tc x w) = curve x w := fun x w =>
    congrArg Subtype.val ((T.isEmbedding (ν x)).toHomeomorph.apply_symm_apply
      ⟨curve x w, (hcurve x).2 w⟩)
  have hclass : ∀ x, cusp (ν x) = ν x ∧ ∃ c : C(Circle, Torus),
      c.Homotopic (torusCurve (p x) (q x)) ∧ ∃ t : C(Circle, ℝ), ∀ w, R (ν x) < t w ∧
        f (E' (ν x) (c w, t w)) = col (ν x) (tc x w, t₀) := fun x =>
    exists_coordinates_of_represents H' hE' hf.isEmbedding (fun _ => rfl)
      ⟨fun z => P z.1 z.2, hPc⟩ hP0 hPin (hcol _).continuous
      (fun w => (hcol0 _ _).trans (htc x w))
      (fun w => hsub' _ _ (half_pos hδ.1) (half_lt_self hδ.1)) (hd x).1
      (by rw [map_mul, map_zpow, map_zpow, hm, hl, ← H.translation_eq_zpow,
        H.translation_eq_translation H'])
      (hrep x)
  obtain ⟨τ, hτ, -, hτb, hτin, hτcol⟩ :=
    hg.exists_openTubes_collar hNm hTb hcol₀ hcol₀0 hcol₀b
  have : Nonempty M := by
    rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i⟩⟩
    · obtain ⟨_, y, rfl⟩ : (range j).Nonempty := by
        rw [hE.range_eq, iUnion_of_empty, compl_empty]
        exact ⟨Quotient.mk _ default, trivial⟩
      exact ⟨y⟩
    · exact ⟨e i (1, 1)⟩
  refine hE'.exists_filling_homeomorph_of_collars H' hf hcol hdisj hcol0 hrange hbd cusp hδ hsub'
    hdeep' (fun x => (hclass x).1) hg hYb hYm.isClosed_boundary
    (fun x => ⟨τ x, hτ x, hτb x, union_subset ?_ ?_⟩) d hd hd' htc
    ⟨half_pos hδ.1, half_lt_self hδ.1⟩ fun x => (hclass x).2
  · rintro _ ⟨w, rfl⟩
    exact ⟨(w.2, (w.1 : ℂ)), hτin x _ (mem_closedBall_zero_iff.1 w.1.2)⟩
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact hτcol x (incl (ν x) w.1, w.2) (mem_range_self w.1)

end Hyperbolic.CompleteStructure

end
