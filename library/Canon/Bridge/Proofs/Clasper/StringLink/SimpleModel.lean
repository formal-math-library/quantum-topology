/-
Simple tree claspers of every positive A-degree for a straight line.
-/
import Canon.Bridge.Proofs.Clasper.StringLink.InsertionMove

/-!
# Simple claspers on a straight line

The tree of the Brunnian word on `l + 1` slots meets each of the slots once.  When all slots but one
are obstacles, whose disk-leaves become leaves, it is a simple graph clasper of `A`-degree `l` for
the last slot, a piece of a vertical line.  It is the model with which simple `A_k`-moves for large
`k` are made of simple `A_l`-moves.

## Main results

* `Clasper.GraphClasper.exists_simple_of_axis`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function TopologicalSpace

namespace Clasper

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Linear coordinates of three-space: the height, and the position in the horizontal plane. -/
private def heightCoords : V ≃L[ℝ] ℝ × ℂ :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv Manifold3.realComplexBasis
    (finRotate 3)).toContinuousLinearEquiv

/-- The coordinates permute the standard basis cyclically. -/
private theorem heightCoords_basis (i : Fin 3) :
    heightCoords ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) =
      Manifold3.realComplexBasis (finRotate 3 i) :=
  Module.Basis.equiv_apply _ i _ _

/-- The coordinates of a point. -/
private theorem heightCoords_apply (v : V) : heightCoords v = (v 2, ⟨v 0, v 1⟩) := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v
  rw [← h, map_sum, Fin.sum_univ_three]
  simp only [map_smul, heightCoords_basis]
  have h0 : finRotate 3 0 = 1 := rfl
  have h1 : finRotate 3 1 = 2 := rfl
  have h2 : finRotate 3 2 = 0 := rfl
  rw [h0, h1, h2, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, h]
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp

/-- The coordinates about a vertical line preserve orientation. -/
private theorem preserves_heightCoords (c : ℝ × ℂ) :
    (Manifold.Orientation.euclidean 3).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      fun v => heightCoords v - c := by
  intro x
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
    Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    Manifold3.realComplexBasis (Module.Basis.orientation_reindex _ _).symm
    Manifold3.stdOrientationRealComplex_eq ?_
  have h : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (fun v => heightCoords v - c) x
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      Manifold3.realComplexBasis ∘ finRotate 3 := by
    funext i
    rw [mfderiv_eq_fderiv, fderiv_sub_const, ContinuousLinearEquiv.fderiv]
    exact heightCoords_basis i
  have h0 : (0 : ℝ) < Manifold3.realComplexBasis.det
      (Manifold3.realComplexBasis ∘ finRotate 3) := by
    rw [AlternatingMap.map_perm, Module.Basis.det_self, sign_finRotate]
    norm_num
  exact h ▸ h0

namespace GraphClasper

open Canon.SlabTangle (slot slotBox slot_subset_slotBox slot_unique)

/-- **Simple graph claspers of every positive A-degree for a straight line**, given maps of the
models of the two parts of the library: there is a connected simple graph clasper in `ℝ × ℂ` for the vertical
axis with `l ≥ 1` disk-leaves and nodes, among them a disk-leaf, and a map which realises surgery on
it. -/
theorem exists_simple_of_axis (m : StarModel)
    {μ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (fm : ForthModel) {l : ℕ} (hl : 0 < l) :
    ∃ (T : GraphClasper
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
        {p : ℝ × ℂ | p.2 = 0}) (f : ℝ × ℂ → ℝ × ℂ),
      T.IsSurgeryMap f ∧ IsConnected T.carrier ∧ T.IsSimple ∧ 0 < T.numDiskLeaves ∧
        T.numDiskLeaves + T.numNodes = l := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  -- all slots but the first one are obstacles
  let obst : Finset (Fin (n + 2)) := Finset.univ.erase 0
  have hmem : ∀ p, p ∉ obst ↔ p = 0 := by simp [obst]
  obtain ⟨X, G, f, U, κ, ν, -, htree, hadm, hs, hdeg, hκ, hU, ⟨K, hK, hKU, hfK⟩, hex, -⟩ :=
    (Canon.SlabTangle.isRealised_brunnianWord n).exists_surgery_insertion m hm haxis fm
      (obst := obst) (Finset.erase_ne_self.2 (Finset.mem_univ _))
  rw [aDegree_of_isConnected G htree.1, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at hdeg
  obtain ⟨x, hx⟩ := htree.1.nonempty
  obtain ⟨d, -⟩ := hadm x hx
  -- the part of the box off the obstacles
  let W : Opens V := ⟨interior (slotBox (n + 2)) \ ⋃ p ∈ obst, slot p,
    isOpen_interior.sdiff (obst.finite_toSet.isClosed_biUnion fun p _ =>
      Canon.SlabTangle.isClosed_slot p)⟩
  have hGU := hκ.carrier_subset_tube.trans hU
  have : Nonempty W := ⟨⟨x, hGU hx⟩⟩
  have hres := IsSurgeryMap.restrictOpens (U := W) hκ hU hK hKU hfK hex fun z q hq =>
    hU (IsTubeExchange.nu_mem (o := Manifold.Orientation.euclidean 3) hex
      (fun p hp => hfK p fun hm => hp (hKU hm)) (fun z t w hw => hκ.apply_mem z t hw.le)
      (fun z t w hw hw0 => hκ.apply_notMem_tubeCores z t hw0 hw.le) z (mem_ball_zero_iff.1 hq.2))
  -- the coordinates about the first slot
  have hj : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ fun r : W => heightCoords r - (0, 1) :=
    (heightCoords.contDiff.sub contDiff_const).contMDiff.comp contMDiff_subtype_val
  have hinj : Injective fun r : W => heightCoords r - (0, 1) := fun r r' h =>
    Subtype.ext (heightCoords.injective (sub_left_injective h))
  have hor : ((Manifold.Orientation.euclidean 3).restrictOpens W).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      fun r : W => heightCoords r - (0, 1) := fun r =>
    (preserves_heightCoords (0, 1) r).comp
      ((Manifold.Orientation.euclidean 3).restrictOpens_preserves W r)
      ((heightCoords.contDiff.sub contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hint : ∀ r : W, heightCoords r - (0, 1) ∈ (𝓘(ℝ, ℝ × ℂ)).interior (ℝ × ℂ) := fun r => by
    rw [ModelWithCorners.interior_eq_univ]
    trivial
  have hline : ∀ r : W, heightCoords r - (0, 1) ∈ {p : ℝ × ℂ | p.2 = 0} ↔
      r ∈ Subtype.val ⁻¹' ⋃ p ∉ obst, slot p := by
    intro r
    have hslot : ⋃ p ∉ obst, slot p = slot (0 : Fin (n + 2)) := by simp [hmem]
    rw [hslot, mem_ofPred_eq, heightCoords_apply, mem_preimage]
    refine ⟨fun h => ⟨(r : V) 2, (interior_subset r.2.1).2.2, ?_⟩, ?_⟩
    · have h0 : (r : V) 0 = 1 := sub_eq_zero.1 (congrArg Complex.re h)
      have h1 : (r : V) 1 = 0 := (sub_zero _).symm.trans (congrArg Complex.im h)
      ext i
      fin_cases i <;> simp [Canon.BraidWord.strand, Canon.BraidWord.strandX,
        Canon.BraidWord.strandY, h0, h1]
    · rintro ⟨z, -, hz⟩
      rw [← hz]
      simp [Canon.BraidWord.strand, Canon.BraidWord.strandX, Canon.BraidWord.strandY,
        Complex.ext_iff]
  have hc : IsConnected (G.restrictOpens W (hκ.exists_isAtlas_of_subset hU)).carrier := by
    rw [carrier_restrictOpens]
    refine htree.1.preimage_of_isOpenMap Subtype.val_injective W.isOpen.isOpenMap_subtype_val ?_
    rwa [Subtype.range_coe]
  refine ⟨(G.restrictOpens W (hκ.exists_isAtlas_of_subset hU)).map _ _ _ hj hinj hor hint hline,
    _, hres.map hj hinj hor hint hline, ?_,
    ((G.aDegree_restrictOpens W (hκ.exists_isAtlas_of_subset hU) hGU).2.2 hs).map hj hinj hor hint
      hline, d.pos, ?_⟩
  · rw [carrier_map]
    exact hc.image _ hj.continuous.continuousOn
  · show G.numDiskLeaves + G.numNodes = n + 1
    omega

end GraphClasper

end Clasper
