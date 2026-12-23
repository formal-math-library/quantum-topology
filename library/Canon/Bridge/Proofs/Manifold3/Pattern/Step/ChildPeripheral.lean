/-
The tori and the fixed faces of a child stage.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildCusp
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CuspFacts
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The tori and the fixed faces of a child

The group of a child is the stabiliser of a vertex.  A free abelian group of rank two in it
preserves an untouched lifted cusp component of the parent.  What this leaves in the closed region
of the vertex has no lifted side of the child, as what preserves a strip and its piece is cyclic.
A nontrivial element fixes a face of the child only if the place of the face is a lifted side,
which it preserves, and it preserves at most two of these.

## Main results

* `Manifold3.Pattern.Cut.child_peripheral`: tori of a child fix an untouched cusp of it.
* `Manifold3.Pattern.Cut.child_fixed_le_two`: a nontrivial element fixes at most two of its faces.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold MulAction
open scoped Pointwise

namespace Manifold3.Pattern.Cut

open Canon

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} [T2Space X] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W] (c : Cut m m')
  (hX : IsTopologicalManifold 3 X) (hp : IsUniversalCover p) (w₀ : W) (st : Stage m p G D)
  [MulAction G (Piece (p w₀) c.C.surfaceᶜ)]
  (hsmul : ∀ g (v : Piece (p w₀) c.C.surfaceᶜ), g • v = hp.deckLoop w₀ (st.deck g) • v)
  {v : Piece (p w₀) c.C.surfaceᶜ} {K : Set X'}
  {π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) → ↥K} (hπq : ∀ y, (π y : X') = y.1.1.1)
  (deck' : stabilizer G v ≃* deckTransformations π)
  (hdeck : ∀ (g : stabilizer G v) (y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})),
    (deck' g • y).1.1.2 = st.deck (g : G) • y.1.1.2)

include hX hsmul hπq hdeck in
/-- **Tori of a child fix an untouched cusp of it.** -/
theorem child_peripheral (H : Subgroup (stabilizer G v))
    (hH : Nonempty (H ≃* Multiplicative (ℤ × ℤ))) :
    ∃ y ∈ π ⁻¹' (m'.restrict K).cusp,
      Disjoint (connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y)
          (π ⁻¹' (m'.restrict K).sides) ∧
        ∀ g ∈ H, deck' g • connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y =
          connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y := by
  obtain ⟨φ⟩ := hH
  obtain ⟨w, hw, -, hwH⟩ := st.peripheral (H.map (stabilizer G v).subtype)
    ⟨(H.equivMapOfInjective _ Subtype.val_injective).symm.trans φ⟩
  have hpres : ∀ g ∈ H, st.deck (g : G) • connectedComponentIn (p ⁻¹' m.cusp) w =
      connectedComponentIn (p ⁻¹' m.cusp) w := fun g hg => hwH _ (Subgroup.mem_map_of_mem _ hg)
  have hloop : ∀ g : stabilizer G v, hp.deckLoop w₀ (st.deck (g : G)) • v = v :=
    fun g => hsmul g v ▸ g.2
  set g₀ : H := φ.symm (Multiplicative.ofAdd (1, 0))
  have hg₀ : ((g₀ : stabilizer G v) : G) ≠ 1 := fun h => by
    have h' : g₀ = 1 := Subtype.ext (Subtype.ext h)
    have h10 : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) = 1 := by
      rw [← φ.apply_symm_apply (Multiplicative.ofAdd _), show φ.symm _ = g₀ from rfl, h', map_one]
    simpa using congrArg Prod.fst (Multiplicative.ofAdd.injective (h10.trans ofAdd_zero.symm))
  have hδ₀ : st.deck (g₀ : stabilizer G v) ≠ 1 := fun e => hg₀ (st.deck.map_eq_one_iff.1 e)
  obtain ⟨y, hy, hcomp, hkeep⟩ := c.exists_child_cusp_of_fixed hp w₀ hX hπq _ hδ₀ hw
    (hloop g₀) (hpres g₀ g₀.2)
  refine ⟨y, hy, disjoint_left.2 fun u hu hus => ?_, fun g hg => ?_⟩
  · rw [hcomp, mem_ofPred_eq] at hu
    rw [c.preimage_restrict_sides hp w₀ hπq] at hus
    set a := u.1.1.2
    have hPa : connectedComponentIn (p ⁻¹' m.cusp) a = connectedComponentIn (p ⁻¹' m.cusp) w :=
      (connectedComponentIn_eq hu).symm
    obtain ⟨-, -, -, -, -, -, -, hcyc⟩ := c.strips_region hp w₀ hδ₀ (hloop g₀)
      (a := a) ⟨hus, c.mem_region hp w₀ hX u⟩ (by rw [hPa]; exact hpres g₀ g₀.2)
    obtain ⟨-, -, -, hmove⟩ := c.exists_component_eq_pieceSet hp w₀ v
    let f : H →* ↥(stabilizer (deckTransformations p) (hp.pieceSet w₀ v) ⊓
        stabilizer (deckTransformations p) (connectedComponentIn (p ⁻¹' m.cusp) a)) :=
      (st.deck.toMonoidHom.comp ((stabilizer G v).subtype.comp H.subtype)).codRestrict _ fun g =>
        ⟨mem_stabilizer_iff.2 (hmove _ (hloop g)),
          mem_stabilizer_iff.2 (by rw [hPa]; exact hpres g g.2)⟩
    have hf : Function.Injective f := fun g g' h =>
      Subtype.ext (Subtype.ext (st.deck.injective (congrArg Subtype.val h)))
    have := isCyclic_of_injective f hf
    have := isCyclic_of_surjective φ φ.surjective
    exact not_isAddCyclic_prod_of_infinite_nontrivial ℤ ℤ
      (isCyclic_multiplicative_iff.1 this)
  · rw [hcomp, c.smul_child_place hp w₀ _ _ (hdeck g), hpres g hg]

variable {F' : Type} [MulAction (stabilizer G v) F']
  (place' : F' → Set ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}))
  (hplace : ∀ (g : stabilizer G v) u, place' (g • u) = deck' g • place' u)
  (hcases : ∀ u, (∃ y, place' u = {y}) ∨ ∃ y ∈ π ⁻¹' (m'.restrict K).sides,
    place' u = connectedComponentIn (π ⁻¹' (m'.restrict K).sides) y)
  (hdisj : ∀ u u', u ≠ u' → Disjoint (place' u) (place' u'))

include hX hsmul hπq hdeck hplace hcases hdisj in
/-- **A nontrivial element fixes at most two faces of a child.** -/
theorem child_fixed_le_two {g : stabilizer G v} (hg : g ≠ 1) (u₀ u₁ u₂ : F') (h₀ : g • u₀ = u₀)
    (h₁ : g • u₁ = u₁) (h₂ : g • u₂ = u₂) : u₀ = u₁ ∨ u₀ = u₂ ∨ u₁ = u₂ := by
  have hgG : (g : G) ≠ 1 := fun h => hg (Subtype.ext h)
  have hside : ∀ u, g • u = u → ∃ y ∈ π ⁻¹' (m'.restrict K).sides,
      place' u = connectedComponentIn (π ⁻¹' (m'.restrict K).sides) y ∧
        st.deck (g : G) • y.1.1.2 ∈
          connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) y.1.1.2 := fun u hu => by
    have hfix : deck' g • place' u = place' u := by rw [← hplace, hu]
    rcases hcases u with ⟨y, hy⟩ | ⟨y, hy, hu'⟩
    · rw [hy, smul_set_singleton, singleton_eq_singleton_iff] at hfix
      have h := congrArg (fun y => y.1.1.2) hfix
      rw [hdeck] at h
      exact absurd (st.deck.injective
        ((TorusTheorem.eq_one_of_smul_eq hp h).trans (map_one _).symm)) hgG
    · refine ⟨y, hy, hu', ?_⟩
      have hmem := smul_mem_smul_set (a := deck' g) (mem_connectedComponentIn hy)
      rw [← hu', hfix, hu', c.connectedComponentIn_child_sides hX hp w₀ hπq hy, mem_ofPred_eq,
        hdeck] at hmem
      exact hmem
  obtain ⟨y₀, hy₀, hu₀, hg₀⟩ := hside u₀ h₀
  obtain ⟨y₁, hy₁, hu₁, hg₁⟩ := hside u₁ h₁
  obtain ⟨y₂, hy₂, hu₂, hg₂⟩ := hside u₂ h₂
  have hsame : ∀ {u u' y y'}, y ∈ π ⁻¹' (m'.restrict K).sides →
      y' ∈ π ⁻¹' (m'.restrict K).sides →
      place' u = connectedComponentIn (π ⁻¹' (m'.restrict K).sides) y →
      place' u' = connectedComponentIn (π ⁻¹' (m'.restrict K).sides) y' →
      connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) y.1.1.2 =
        connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) y'.1.1.2 → u = u' :=
    fun {u u' y y'} hy hy' hu hu' h => by
      by_contra hne
      refine disjoint_left.1 (hdisj u u' hne) (hu ▸ mem_connectedComponentIn hy) ?_
      rw [hu', c.connectedComponentIn_child_sides hX hp w₀ hπq hy', mem_ofPred_eq, ← h]
      rw [c.preimage_restrict_sides hp w₀ hπq] at hy
      exact mem_connectedComponentIn (F := p ⁻¹' (m.sides ∪ c.newSides)) hy
  have hreg : ∀ {y}, y ∈ π ⁻¹' (m'.restrict K).sides →
      y.1.1.2 ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v := fun {y} hy => by
    rw [c.preimage_restrict_sides hp w₀ hπq] at hy
    exact ⟨hy, c.mem_region hp w₀ hX y⟩
  obtain ⟨i, j, hij, h⟩ := c.eq_or_eq_of_preserved_sides hX hp w₀ st hsmul hgG
    (v := v) g.2 ![y₀.1.1.2, y₁.1.1.2, y₂.1.1.2]
    (Fin.forall_fin_succ.2 ⟨hreg hy₀, Fin.forall_fin_two.2 ⟨hreg hy₁, hreg hy₂⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hg₀, Fin.forall_fin_two.2 ⟨hg₁, hg₂⟩⟩)
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact .inl (hsame hy₀ hy₁ hu₀ hu₁ h)
    | exact .inl (hsame hy₀ hy₁ hu₀ hu₁ h.symm)
    | exact .inr (.inl (hsame hy₀ hy₂ hu₀ hu₂ h))
    | exact .inr (.inl (hsame hy₀ hy₂ hu₀ hu₂ h.symm))
    | exact .inr (.inr (hsame hy₁ hy₂ hu₁ hu₂ h))
    | exact .inr (.inr (hsame hy₁ hy₂ hu₁ hu₂ h.symm))

end Manifold3.Pattern.Cut

end
