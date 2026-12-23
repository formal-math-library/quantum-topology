/-
A `C_k`-move read through a rooted picture, towards Habiro's Theorem 5.12 on pure braid
commutators.
-/
import Canon.Bridge.Proofs.Clasper.ProperLink
import Canon.Bridge.Proofs.Clasper.PureBraid.PictureMove
import Canon.Bridge.Proofs.Clasper.RootedSlab.ChartExists
import Canon.Bridge.Proofs.Clasper.RootedSlab.LeafPlane
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.TreeSurgery.TreeMove
import Canon.Lemmas.Knot.TubeCone

/-!
# A move as a picture in a chart

If every branch at a free place of a tree has a picture, then so has the tree of a `C_k`-move.
The chart of the free place, moved by the isotopy of the picture and extended over the whole
model, is a slab chart that the link crosses in vertical segments, and the surgery of the picture
carried through it is surgery along the tree.  So the move is a `C_k`-equivalence of the other
part of the library.

## Main results

* `Clasper.Link.IsCMove.isCkEquivalent_toProperLink_of_branchPictures`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Clasper

namespace Link

open TreeSurgery RootedSlab
open Canon.BraidWord (strand geometricBraid)

/-- Three-space. -/
private abbrev ℰ := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ ℰ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation J M} {k : ℕ}

/-- **One `C_k`-move**, given pictures of the branches at the free places of trees: the two links
are `C_k`-equivalent in the sense of the other part of the library. -/
theorem IsCMove.isCkEquivalent_toProperLink_of_branchPictures
    (hR : ∀ (ι V : Type) [Finite ι] (S : PlaceSystem o ι V) (L : Set M) (F : ι → Finset ℂ),
      S.IsTreeSet univ k → (∀ x, ∀ ζ ∈ F x, ‖ζ‖ < 1 / 2) →
      (∀ x, S.IsFree univ x ∨ F x = ∅) →
      (∀ x, ∀ q ∈ diskLeafDomain, S.chart x q ∈ L ↔ q.2 ∈ F x) →
      ∀ x, S.IsFree univ x → S.HasBranchPicture L F x k)
    {γ γ' : Link J M P c} (h : γ.IsCMove o k γ') :
    γ.toProperLink.IsCkEquivalent o.toOther k γ'.toProperLink := by
  classical
  obtain ⟨T, γ₁, hT, hS, rfl, ⟨f, ⟨N, κ, ν, hκ, ⟨K, hK, hKN, hfK⟩, hreg⟩, ha, hc⟩, he⟩ := h
  refine .trans _ γ₁.toProperLink _ ?_ (.rel _ _ (Or.inr he.isIsotopic_toProperLink))
  obtain ⟨ι, Vc, _, S, ends, hC, htube, hN, hF⟩ := T.exists_placeSystem hT hS hκ
  choose F hF1 hF2 hF3 using hF
  obtain ⟨x, hx⟩ := hC.exists_isFree
  obtain ⟨τ, Z, f₀, Ψ, hpic, hΨ, htau, hline⟩ := hR ι Vc S γ.carrier F hC hF1 hF2 hF3 x hx
  obtain ⟨ν₀, S₀, hex, hS₀⟩ := id hpic.exchange
  -- the chart of the root, moved back by the isotopy
  set U := leafPlaneSection
  set W : Set (ℝ × ℂ) := Ioo (-(96 / 100)) (96 / 100) ×ˢ U
  have hW : ∀ q ∈ W, q ∈ diskLeafDomain ∧ |q.1| < 96 / 100 := fun q hq =>
    ⟨RootedSlab.mem_diskLeafDomain ((abs_lt.2 hq.1).trans (by norm_num)) hq.2, abs_lt.2 hq.1⟩
  set j : ℝ × ℂ → M := Ψ.invFun 1 ∘ S.chart x
  have hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) J ∞ j W :=
    (Ψ.contMDiff_inv 1).comp_contMDiffOn
      ((S.contMDiffOn_chart x).mono fun q hq => (hW q hq).1)
  have hjinj : InjOn j W := fun q hq q' hq' e =>
    S.injOn_chart x (hW q hq).1 (hW q' hq').1 ((Ψ.symm.diffeo 1).injective e)
  have hΨor : o.Preserves o (Ψ.symm.diffeo 1) :=
    o.preserves_of_diffeomorph_family (fun t => Ψ.symm.diffeo t) Ψ.symm.contMDiff_toFun
      Ψ.symm.diffeo_zero 1
  have hD : IsOpen diskLeafDomain :=
    isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))
  have hjor : ∀ q ∈ W, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o j q := fun q hq =>
    Manifold.Orientation.PreservesAt.comp (hΨor _) (S.preservesAt_chart x q (hW q hq).1)
      ((Ψ.symm.diffeo 1).mdifferentiable (by simp) _)
      (((S.contMDiffOn_chart x).contMDiffAt
        (hD.mem_nhds (hW q hq).1)).mdifferentiableAt (by simp))
  -- the points under the lines
  set P₀ : Finset ℂ := hpic.finite.toFinset ∪ F x
  have hP₀ : ∀ ζ, ζ ∈ P₀ ↔ ζ ∈ Z ∪ (F x : Set ℂ) := fun ζ => by simp [P₀]
  have hFhole : ∀ ζ ∈ F x, ζ ∈ hole := fun ζ hζ => by
    refine ⟨?_, ?_⟩
    · have := (norm_sub_le ζ 1).trans (add_le_add (hF1 x ζ hζ).le norm_one.le)
      linarith
    · linarith [(le_abs_self _).trans (Complex.abs_re_le_norm ζ), hF1 x ζ hζ]
  have hP₀U : ∀ ζ ∈ P₀, ζ ∈ U := fun ζ hζ => by
    rcases (hP₀ ζ).1 hζ with hζ | hζ
    · exact column_snd_mem (q := (0, ζ)) ⟨by norm_num, Or.inr (hpic.subset_band hζ)⟩
    · refine column_snd_mem (q := (0, ζ)) ⟨by norm_num, Or.inl ?_⟩
      linarith [(hFhole ζ hζ).1]
  -- the chart on the whole model
  obtain ⟨E, θ, R, hEs, hEi, hEo, hEq, hRi, hRA, hθ⟩ :=
    exists_ballChart_eqOn (a := 96 / 100) (h := 95 / 100) (by norm_num) (by norm_num)
      isOpen_leafPlaneSection starConvex_leafPlaneSection
      (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) hj hjinj hjor
      (A := Prod.snd '' S₀ ∪ (P₀ : Set ℂ))
      ((hex.isCompact.image continuous_snd).union P₀.finite_toSet.isCompact)
      (union_subset (image_subset_iff.2 fun q hq => column_snd_mem (hS₀ hq)) hP₀U)
  have hES₀ : ∀ q ∈ S₀, E q = j q := fun q hq => by
    rw [(hEq q).1, hθ (show q.1 ∈ Icc (-(95 / 100 : ℝ)) (95 / 100) from
        abs_le.1 (hS₀ hq).1.le), hRA (Or.inl (mem_image_of_mem _ hq))]
    rfl
  -- the slab chart
  set n := P₀.card
  set p : Fin n → ℂ := fun i => (P₀.equivFin.symm i : ℂ)
  have hp : Injective p := Subtype.val_injective.comp P₀.equivFin.symm.injective
  have hpr : range p = Z ∪ (F x : Set ℂ) := by
    ext ζ
    rw [← hP₀]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (P₀.equivFin.symm i).2,
      fun h => ⟨P₀.equivFin ⟨ζ, h⟩, by simp [p]⟩⟩
  obtain ⟨Θ, hΘ, hfeet⟩ := exists_productChart_affine false hp
  have hΘh : ∀ z, 0 < deriv Θ.height z := fun z => by
    rw [show (Θ.height : ℝ → ℝ) = fun z => 2 * z - 1 from funext fun z => by simpa using hΘ z]
    simp
  have hseg : ∀ (i : Fin n) z, Θ.map (strand ([] : Canon.BraidWord n) i z) = (2 * z - 1, p i) :=
    fun i z => by
      rw [Canon.BraidWord.strand_nil]
      simp [ProductChart.map, hfeet, hΘ]
  have hslab : Canon.IsSlabChart o.toOther n (E ∘ Θ.map) γ.toProperLink := by
    have hor : (Manifold.Orientation.euclidean 3).Preserves o (E ∘ Θ.map) := fun q =>
      Manifold.Orientation.PreservesAt.comp (hEo _) (Θ.preserves_map hΘh q)
        (hEs.mdifferentiable (by simp) _)
        (Θ.contDiff_map.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _)
    refine ⟨Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving
      (hEs.comp Θ.contDiff_map.contMDiff) (hEi.comp Θ.map_injective) ?_, ?_⟩
    · rw [← Manifold.Orientation.toOther_euclidean 3]
      exact ((Manifold.Orientation.euclidean 3).preserves_toOther_iff o _).2 hor
    rw [image_toProperLink]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hy, v, hv, rfl⟩
      obtain ⟨he, hm⟩ := hEq (Θ.map v)
      simp only [comp_apply] at hy
      rw [he] at hy
      have h1 := (hline _ (hW _ hm).1 (hW _ hm).2).1 hy
      obtain ⟨i, hi⟩ := hpr.symm.subset h1
      have h2 : R (Θ.map v).2 = R (p i) := by
        rw [hRA (Or.inr ((hP₀ _).2 (hpr.subset (mem_range_self i))))]
        exact hi.symm
      refine ⟨strand ([] : Canon.BraidWord n) i (v 2), mem_iUnion.2 ⟨i, v 2, hv, rfl⟩,
        congrArg E ?_⟩
      rw [hseg, ← hRi h2]
      refine Prod.ext ?_ rfl
      simp [ProductChart.map, hΘ]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
      refine ⟨?_, strand ([] : Canon.BraidWord n) i z,
        by simpa [Canon.BraidWord.strand_two] using hz, rfl⟩
      obtain ⟨he, hm⟩ := hEq (2 * z - 1, p i)
      rw [comp_apply, hseg, he]
      refine (hline _ (hW _ hm).1 (hW _ hm).2).2 ?_
      show R (p i) ∈ Z ∪ (F x : Set ℂ)
      rw [hRA (Or.inr ((hP₀ _).2 (hpr.subset (mem_range_self i))))]
      exact hpr.subset (mem_range_self i)
  -- the surgery of the picture, carried through the chart, is surgery along the tree
  set g : M → M := extend E (E ∘ f₀) id
  have hbr := PlaceSystem.branch_eq_univ hC hx
  let e : Fin T.numEdges × Bool ≃ S.branch x :=
    ends.symm.trans ((Equiv.Set.univ ι).symm.trans (Equiv.setCongr hbr.symm))
  have he' : ∀ z, ((e z : S.branch x) : ι) = ends.symm z := fun _ => rfl
  have hg : IsTubeExchange o κ (fun z => E ∘ ν₀ (e z)) g := by
    have h1 := hex.exchange.map hex.isClosed_cores hex.isCompact hex.apply_of_notMem hEs hEi
      fun q => hEo q
    refine (IsTubeExchange.reindex e h1).congr_tube fun z t w hw => ?_
    obtain ⟨-, hτ⟩ := htau (e z) t w hw.le
    show κ z (t, w) = E (τ (e z) (t, w))
    rw [hES₀ _ (hex.tube_mem _ t w hw)]
    show κ z (t, w) = Ψ.invFun 1 (S.chart x (τ (e z) (t, w)))
    rw [← hτ, Ψ.left_inv, he']
    conv_lhs => rw [← ends.apply_symm_apply z]
    exact htube _ t w hw.le
  have hgout : ∀ y, y ∉ E '' S₀ → g y = y := fun y hy => by
    by_cases hr : ∃ q, E q = y
    · obtain ⟨q, rfl⟩ := hr
      show extend E (E ∘ f₀) id (E q) = E q
      rw [hEi.extend_apply, comp_apply, hex.apply_of_notMem q fun hq => hy ⟨q, hq, rfl⟩]
    · exact extend_apply' _ _ _ hr
  have hgK : IsCompact (E '' S₀) := hex.isCompact.image hEs.continuous
  have hside : S.sideRegion x ⊆ N := hN ▸ iUnion₂_subset fun y _ =>
    subset_iUnion (fun y => S.chart y '' diskLeafDomain) y
  have hgN : E '' S₀ ⊆ N := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hES₀ q hq]
    have hqD : q ∈ diskLeafDomain := RootedSlab.mem_diskLeafDomain
      ((hS₀ hq).1.trans (by norm_num)) (column_snd_mem (hS₀ hq))
    by_cases hs : S.chart x q ∈ Ψ.support
    · exact hside (hΨ (Ψ.mapsTo_support_inv 1 hs))
    · show Ψ.invFun 1 (S.chart x q) ∈ N
      rw [Ψ.inv_fixed 1 hs, hN]
      exact mem_iUnion.2 ⟨x, mem_image_of_mem _ hqD⟩
  have hint : ∀ y ∈ J.boundary M, y ∉ E '' S₀ := fun y hy hy' => by
    obtain ⟨z, q, hq, rfl⟩ := mem_iUnion.1 (hN ▸ hgN hy')
    exact (ModelWithCorners.disjoint_interior_boundary (I := J) (M := M)).le_bot
      ⟨S.chart_mem_interior z q hq, hy⟩
  have hcores : GraphClasper.tubeCores (fun z => E ∘ τ z) =
      E '' GraphClasper.tubeCores τ := GraphClasper.tubeCores_comp τ E
  have hcl : IsClosed (GraphClasper.tubeCores fun z => E ∘ τ z) := by
    rw [hcores]
    exact ((hex.isCompact.of_isClosed_subset hex.isClosed_cores hex.cores_subset).image
      hEs.continuous).isClosed
  have hgE : IsTubeExchange o (fun z => E ∘ τ z) (fun z => E ∘ ν₀ z) g :=
    hex.exchange.map hex.isClosed_cores hex.isCompact hex.apply_of_notMem hEs hEi fun q => hEo q
  have hoff : ∀ y, γ.curves y ∉ GraphClasper.tubeCores fun z => E ∘ τ z := fun y hy => by
    obtain ⟨z, t, ht⟩ := mem_iUnion.1 hy
    obtain ⟨-, hτ⟩ := htau z t 0 (by simp)
    refine S.notMem_forb (γ := γ.carrier)
      (fun w => ⟨F w, hF1 w, hF2 w, fun q hq => hF3 w q hq⟩) (p := γ.curves y) (by
        rcases y with ⟨i, t⟩ | ⟨i, s⟩
        · exact γ.arc_mem_carrier i t
        · exact γ.circle_mem_carrier i s) (S.tubeCores_subset_forb univ ?_)
    refine mem_iUnion.2 ⟨⟨z, mem_univ _⟩, t, ?_⟩
    show S.chart z (stdTube (t, 0)) = γ.curves y
    rw [← ht]
    show S.chart z (stdTube (t, 0)) = E (τ z (t, 0))
    rw [hES₀ _ (hex.tube_mem z t 0 (by simp))]
    show _ = Ψ.invFun 1 (S.chart x (τ z (t, 0)))
    rw [← hτ, Ψ.left_inv]
  obtain ⟨γ₂, hγ₂⟩ := exists_link_comp γ hcl.isOpen_compl hgE.1 hgE.2.1
    (fun y hy => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgE.2.2.1 y hy))
    (fun y _ hyb => Filter.eventually_of_mem
      (hgK.isClosed.isOpen_compl.mem_nhds (hint y hyb)) fun q hq => hgout q hq)
    hoff
  have heq : γ₁.Equivalent γ₂ :=
    equivalent_of_isTubeRegluing hκ hreg.2 hg hK hKN hfK hgK hgN hgout ha hc
      (fun i t => congrFun hγ₂ (Sum.inl (i, t))) fun i s => congrFun hγ₂ (Sum.inr (i, s))
  refine .trans _ γ₂.toProperLink _ (.symm _ _ ?_)
    (.symm _ _ (.rel _ _ (Or.inr heq.isIsotopic_toProperLink)))
  refine hpic.isCkEquivalent_of_slabChart Θ hEi hslab hfeet ?_ ?_ (fun i t => ?_)
    fun i t _ => ?_
  · rw [hpr]
    exact union_subset (fun ζ hζ => Or.inl (Or.inl hζ))
      fun ζ hζ => Or.inl (Or.inr (hFhole ζ hζ))
  · rw [hpr]
    exact subset_union_left
  · exact congrFun hγ₂ (Sum.inr (i, _))
  · exact congrFun hγ₂ (Sum.inl (i, _))

end Link

end Clasper
