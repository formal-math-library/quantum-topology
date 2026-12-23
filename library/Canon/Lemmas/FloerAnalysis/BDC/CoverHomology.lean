/-
The homology of the double branched cover of a link and its determinant.
-/
import Canon.Knot.Determinant
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.BranchedCover.Existence
import Canon.Lemmas.BranchedCover.Unique
import Canon.Lemmas.Burau.ColouringGroupCard
import Canon.Lemmas.Knot.BranchedCoverHomology
import Canon.Lemmas.LinkPoly.JonesNegOneClosure
import Canon.Lemmas.LinkPoly.JonesSeifertDeterminant

/-!
# The branched double cover and the determinant

A link of `ℝ³` with a diagram and at least one component has a determinant, the sphere has a
Hausdorff double cover branched along it, and a determinant different from zero is the order of
the abelianised fundamental group of every such cover.  These are the classical facts on which
the lower bound of Ozsváth and Szabó rests (*On the Heegaard Floer homology of branched
double-covers*, proof of Corollary 1.2).

## Main results

* `FloerAnalysis.BDC.exists_isDeterminant`;
* `FloerAnalysis.BDC.exists_t2Space_isDoubleBranchedCover`;
* `FloerAnalysis.BDC.natCard_abelianization_eq_of_isDeterminant`.
-/

open scoped Manifold
open Topology Set Manifold3 Metric Matrix

namespace FloerAnalysis.BDC

/-- A double branched covering is continuous. -/
theorem continuous_of_isDoubleBranchedCover {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {p : M → X} {B : Set X} (h : IsDoubleBranchedCover p B) : Continuous p :=
  continuous_iff_continuousAt.2 fun y => (em (p y ∈ B)).elim
    (BranchedCover.continuousAt_of_mem h) fun hy => (h.1 (p y) hy).continuousAt

/-- The covering space of a double branched covering of a Hausdorff space is Hausdorff. -/
theorem t2Space_of_isDoubleBranchedCover {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [T2Space X] {p : M → X} {B : Set X} (h : IsDoubleBranchedCover p B) : T2Space M := by
  refine ⟨fun y₁ y₂ hne => ?_⟩
  rcases eq_or_ne (p y₁) (p y₂) with hp | hp
  · have hx : p y₁ ∉ B := fun hb =>
      hne ((BranchedCover.existsUnique_of_mem h hb).unique rfl hp.symm)
    obtain ⟨_, U, hxU, hU, hfU, H, hH⟩ := h.1 (p y₁) hx
    have hopen : ∀ i : Fin 2, IsOpen (Subtype.val '' (H ⁻¹' (univ ×ˢ {i})) : Set M) := fun i =>
      hfU.isOpenMap_subtype_val _
        ((isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous)
    have hy₁ : y₁ ∈ p ⁻¹' U := hxU
    have hy₂ : y₂ ∈ p ⁻¹' U := by rwa [mem_preimage, ← hp]
    refine ⟨_, _, hopen (H ⟨y₁, hy₁⟩).2, hopen (H ⟨y₂, hy₂⟩).2, ⟨⟨y₁, hy₁⟩, by simp, rfl⟩,
      ⟨⟨y₂, hy₂⟩, by simp, rfl⟩, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl : b = a := Subtype.ext hab
    simp only [mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and] at ha hb
    refine hne (congrArg Subtype.val (H.injective (a₁ := ⟨y₁, hy₁⟩) (a₂ := ⟨y₂, hy₂⟩)
      (Prod.ext (Subtype.ext ?_) (ha.symm.trans hb))))
    rw [hH, hH]
    exact hp
  · obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hd⟩ := t2_separation hp
    have hc := continuous_of_isDoubleBranchedCover h
    exact ⟨p ⁻¹' U₁, p ⁻¹' U₂, hU₁.preimage hc, hU₂.preimage hc, h1, h2, hd.preimage p⟩

variable {k : ℕ}

/-- **The sphere has a Hausdorff double cover branched along every link.** -/
theorem exists_t2Space_isDoubleBranchedCover
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsDoubleBranchedCover π K.carrier := by
  obtain ⟨Y, _, π, hπ⟩ := Knot.Link.exists_isDoubleBranchedCover K
  exact ⟨Y, inferInstance, t2Space_of_isDoubleBranchedCover hπ, π, hπ⟩

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {D : Diagram.PD} {o : D.Orientation}

/-- **A link with a diagram has a determinant.**  It is isotopic to a closed braid, and every
closed braid has a Seifert matrix. -/
theorem exists_isDeterminant (hk : 1 ≤ k) (hD : D.IsDiagramOf o L) :
    ∃ n, Knot.IsDeterminant L n := by
  have hS : D.IsDiagramOfSphere o L.toSphere := ⟨L, Knot.Link.IsotopicB.refl _, hD⟩
  obtain ⟨N, w, L₀, -, hb, hK, -, -⟩ :=
    Knot.Link.exists_isClosedBraid_isDiagramOf_closureDiagram hk hS
  obtain ⟨r, A, F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ :=
    hb.exists_isSeifertMatrix_of_word N.succ_pos
  have hA : Knot.IsSeifertMatrix L A := Knot.exists_seifertSurface_of_isotopic
    (Knot.Link.isotopic_toSphere_iff.1 hK).symm hF hint hedge hν h1 ho hon
  exact ⟨_, r, A, hA, rfl⟩

/-- **A non-zero determinant is the order of the first homology of the double branched cover.** -/
theorem natCard_abelianization_eq_of_isDeterminant (hk : 1 ≤ k) (hD : D.IsDiagramOf o L)
    {M : Type*} [TopologicalSpace M] {π : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ : IsDoubleBranchedCover π L.toSphere.carrier) {n : ℕ} (hn : Knot.IsDeterminant L n)
    (h0 : n ≠ 0) :
    PathConnectedSpace M ∧ ∀ m₀ : M,
      Finite (Additive (Abelianization (FundamentalGroup M m₀))) ∧
        Nat.card (Additive (Abelianization (FundamentalGroup M m₀))) = n := by
  have hS : D.IsDiagramOfSphere o L.toSphere := ⟨L, Knot.Link.IsotopicB.refl _, hD⟩
  obtain ⟨N, w, L₀, hDL, hQ, hpc, hiso⟩ :=
    Knot.Link.exists_closureDiagram_addEquiv_abelianization hk hS hπ
  refine ⟨hpc, fun m₀ => ?_⟩
  obtain ⟨e⟩ := hiso m₀
  obtain ⟨r, A, hA, rfl⟩ := hn
  have hI : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := Complex.I_sq
  set x : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  set β : Braid.BraidGroup (N + 1) := Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w)
  have hV : ((A + Aᵀ).det.natAbs : ℝ) = ((Burau.alex (-1 : ℤˣ) 1 β).natAbs : ℝ) := by
    rw [← LinkPoly.norm_jonesAt_eq_natAbs_det_add_transpose hk hD hA x hI,
      ← LinkPoly.norm_jonesAt_closureDiagram_of_sq_eq_neg_one w x hI,
      ← LinkPoly.jonesAt_eq_of_isDiagramOf x hDL hQ]
  have hV' : Knot.IsDeterminant.seifertMatrixDeterminant A =
      (Burau.alex (-1 : ℤˣ) 1 β).natAbs := by exact_mod_cast hV
  rw [hV'] at h0
  obtain ⟨hfin, hcard⟩ :=
    (Burau.natCard_quotient_colouringRelations β).1 fun h => h0 (by rw [h, Int.natAbs_zero])
  exact ⟨Finite.of_equiv _ e.symm.toEquiv, by rw [Nat.card_congr e.toEquiv, hcard, hV']⟩

end FloerAnalysis.BDC
