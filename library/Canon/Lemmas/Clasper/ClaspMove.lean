/-
Surgery on the standard edge from the link of two loops: a simple `C_1`-move whose result is not
equivalent to the two loops.
-/
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Clasper.LeafLoops
import Canon.Lemmas.Clasper.ClaspLinking
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.Link

/-!
# A `C_1`-move that clasps two loops

The link of two loops in `ℝ × ℂ` runs once through each of the two disk-leaves of the standard
edge, which is a simple strict tree clasper of degree `1` for it.  Surgery on it, realised by
the map `Clasper.claspSurgery`, clasps the two loops: their linking number becomes `1`, and the
result is not equivalent to the two loops.
-/

open scoped Manifold ContDiff

namespace Clasper

namespace Link

/-- There are two links of two circles in `ℝ × ℂ`, the second obtained from the first by a
simple `C_1`-move, which are not equivalent: the link of two loops through the disk-leaves of
the standard edge, and its image under the surgery map of the clasp. -/
theorem exists_isSimpleCMove_one_and_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      γ.IsSimpleCMove stdOr 1 γ' ∧ ¬ γ.Equivalent γ' := by
  set γ : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2 :=
    ofLink leafLoops with hγ
  have hc : γ.carrier = leafLoops.carrier := carrier_eq_toLink_carrier _
  have h0 : ∀ p ∈ diskLeafDomain, p ∈ γ.carrier ↔ p.2 = 0 := fun p hp => by
    rw [hc]
    exact mem_carrier_leafLoops_iff hp
  have h1 : ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ.carrier ↔ p.2 = 0 := fun p hp => by
    rw [hc]
    exact stdFlip_mem_carrier_leafLoops_iff hp
  have hmap : (edgeTree γ.carrier (exChart_mem_iff_of_segments h0 h1)).IsSurgeryMap
      claspSurgery :=
    .of_isTubeRegluing (isSurgeryTube_edgeTree _ _)
      ⟨claspSurgery_spec.1, isTubeRegluing_of_t2 claspSurgery_spec.2⟩
  obtain ⟨γ', h, -, hγ'⟩ := exists_isSurgery_of_isSurgeryMap (γ := γ) hmap
  exact ⟨γ, γ', ⟨edgeTree γ.carrier (exChart_mem_iff_of_segments h0 h1), γ',
      isTree_edgeTree _ _, isStrict_edgeTree _ _, isSimple_edgeTree h0 h1, rfl, h,
      Equivalent.refl γ'⟩,
    fun he => not_equivalent_of_eq_claspSurgery (fun _ _ => rfl) hγ' he.symm⟩

end Link

end Clasper
