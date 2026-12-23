/-
The capped surface of positive genus has infinite group.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.PairGenerators

/-!
# The capped surface has infinite group

When the surface of a split has positive genus, a homomorphism of its group that kills no more
than the circles has infinite image.

## Main results

* `CyclicSurgery.Split.infinite_range_of_ker_le`
-/

open Set Topology
open scoped commutatorElement

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [CompactSpace M] (S : Split M)

/-- **The capped surface has infinite group.** -/
theorem infinite_range_of_ker_le (hor : Canon.IsOrientableManifold 3 M)
    (hbd : range S.torus = TopManifold.boundary 3 M) (hsurf : IsPathConnected S.surface)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hgenus : ¬ Surface.IsOfType S.surface 0 (2 * S.num) 0) {x : S.surface} {G : Type*} [Group G]
    (f : FundamentalGroup S.surface x →* G) (hf : f.ker ≤ S.circleKernel x univ) :
    Infinite f.range := by
  obtain ⟨g, hg, hgen⟩ := S.exists_pairGenerators hor hbd hsurf hflat
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h => hgenus (h ▸ hg)
  obtain ⟨θ₀, -, -, -, hker, -⟩ := hgen 0 x
  set a : FreeGroup (Fin g × Fin 2) := FreeGroup.of (⟨0, hg0⟩, 0)
  let χ : FreeGroup (Fin g × Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun p => if p = (⟨0, hg0⟩, 0) then .ofAdd 1 else 1
  have hχ : Subgroup.normalClosure {Port.SurfaceWord.orientableWord g} ≤ χ.ker := by
    refine Subgroup.normalClosure_le_normal (singleton_subset_iff.2 (MonoidHom.mem_ker.2 ?_))
    simp [χ, Port.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def]
  let y := θ₀ (FreeGroup.map Sum.inl a)
  refine Infinite.of_injective (fun k : ℤ => (⟨f y ^ k, ⟨y ^ k, map_zpow f y k⟩⟩ : f.range))
    fun k l hkl => ?_
  have h : a ^ (k - l) ∈ Subgroup.normalClosure {Port.SurfaceWord.orientableWord g} := by
    rw [← hker, Subgroup.mem_comap]
    refine hf ?_
    rw [MonoidHom.mem_ker, map_zpow, map_zpow]
    show f y ^ (k - l) = 1
    rw [zpow_sub, show f y ^ k = f y ^ l from congrArg Subtype.val hkl, mul_inv_cancel]
  have h' := MonoidHom.mem_ker.1 (hχ h)
  rw [map_zpow, show χ a = Multiplicative.ofAdd 1 by simp [χ, a]] at h'
  have := congrArg Multiplicative.toAdd h'
  simpa [sub_eq_zero] using this

end CyclicSurgery.Split

end
