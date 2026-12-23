import Canon.Lemmas.DerivedGeometry.DGModule.NegationEdge

/-!
# Modules on which the identity is negation

If the identity of a module over a semifree algebra is homotopic to negation then twice its class
is zero, so it is zero as `2` is invertible.  Such a module has no homology and one endomorphism in
the homotopy category.

## Main results

* `DerivedGeometry.homId_eq_zero_of_isNegationEdge`
* `DerivedGeometry.homologyVanishes_of_homId_eq_zero`
* `DerivedGeometry.subsingleton_end_of_homId_eq_zero`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat SSet DerivedGeometry.DGModule
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P : SemifreeModule R.1.obj}

/-- **If the identity of a module is homotopic to negation then its class is zero.** -/
theorem homId_eq_zero_of_isNegationEdge
    (h : Prestack.IsNegationEdge (algebraVertex R) (moduleObject R P).1.1
      ((moduleFamily k).σ 0 (moduleObject R P).1.1)) : homId P.toDGModule = 0 := by
  have := quasicategory_moduleCategory R
  obtain ⟨σ, hσ, h₂, h₁, h₀⟩ := h
  let x : (moduleCategory R) _⦋0⦌ := moduleObject R P
  let s : (Mod (algebraVertex R) : SSet.{u + 1}) _⦋2⦌ := ⟨σ, hσ⟩
  have e₂ : (Mod (algebraVertex R) : SSet.{u + 1}).δ 2 s = (Edge.id x).edge.1 := Subtype.ext h₂
  have e₀ : (Mod (algebraVertex R) : SSet.{u + 1}).δ 0 s = (Edge.id x).edge.1 := Subtype.ext h₀
  have hs : s ∈ (underlying (modProj (algebraVertex R))).obj _ :=
    mem_underlying_of_faces (e₂ ▸ (Edge.id x).edge.2) (e₀ ▸ (Edge.id x).edge.2)
  let c : Edge.CompStruct (Edge.id x) (Edge.id x) (chainMapEdge (R := R) (negIdCycle P)) :=
    Edge.CompStruct.mk (⟨s, hs⟩ : (moduleCategory R) _⦋2⦌) (Subtype.ext e₂) (Subtype.ext e₀)
      (Subtype.ext (Subtype.ext (h₁.trans (negEdge_eq_chainMapEdge R P))))
  have hc : (homMk (chainMapEdge (R := R) (negIdCycle P)).toTruncated) = 𝟙 _ :=
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c⟩).symm.trans
      ((congrArg₂ (· ≫ ·) (Truncated.HomotopyCategory.homMk_id _)
        (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _))
  have key : -homId P.toDGModule = homId P.toDGModule :=
    hoClass_bijective.1 (hc.trans hoClass_homId.symm)
  have h2 : (2 : CommDGAlgCat.zeroHomology R.1) • homId P.toDGModule = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero, key]
  have hu : IsUnit (2 : CommDGAlgCat.zeroHomology R.1) := by
    simpa only [map_ofNat] using ((isUnit_iff_ne_zero.2 (two_ne_zero (α := ℚ))).map
      (algebraMap ℚ k)).map (algebraMap k (CommDGAlgCat.zeroHomology R.1))
  exact hu.smul_eq_zero.1 h2

omit [Algebra ℚ k] in
/-- A module whose identity has class zero has no homology. -/
theorem homologyVanishes_of_homId_eq_zero (h : homId P.toDGModule = 0) (i : ℤ) :
    P.toDGModule.HomologyVanishes i := by
  obtain ⟨g, hg, hD⟩ := (homClass_eq_zero_iff _).1 h
  intro x hx
  have hx' := mem_cycles.1 hx
  refine mem_boundaries.2 ⟨g x, by simpa using hg.1 hx.1, ?_⟩
  have e := (homD_apply _ _ _ g x).symm.trans (DFunLike.congr_fun hD x)
  rw [hx'.2, map_zero, smul_zero, sub_zero] at e
  exact e

/-- A module whose identity has class zero has one endomorphism in the homotopy category. -/
theorem subsingleton_end_of_homId_eq_zero (h : homId P.toDGModule = 0) :
    Subsingleton (hoObj (moduleObject R P) ⟶ hoObj (moduleObject R P)) := by
  have h₀ : ∀ y : homHomology P.toDGModule P.toDGModule 0, y = 0 := fun y => by
    rw [← one_smul (CommDGAlgCat.zeroHomology R.1) y, ← homComp_smul_homId, h, smul_zero, map_zero]
  refine ⟨fun f g => ?_⟩
  obtain ⟨a, rfl⟩ := hoClass_bijective.2 f
  obtain ⟨b, rfl⟩ := hoClass_bijective.2 g
  rw [h₀ a, h₀ b]

end DerivedGeometry

end
