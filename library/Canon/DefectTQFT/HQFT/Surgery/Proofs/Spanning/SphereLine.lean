/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RTTheory.Cobordisms
import Canon.DefectTQFT.Proofs.RT.Handlebody.MarkedSphere
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.HandleCount
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Spanning.Proofs.SphereNumber

/-!
# The space of a sphere is a line

A finger puts two marks of unit colour on a sphere without marks, and the invariants of their row
are the endomorphisms of the unit.  So in every theory of a modular category the space of a
connected surface without marks and without first cohomology is at most a line.  Each piece of the
three-sphere has a vector other than zero, as the number of the three-sphere is not zero.

## Main results

* `ShortProofs.SurgeryHQFT.fillingVector_ne_zero`: pieces of the three-sphere.
* `ShortProofs.SurgeryHQFT.finrank_obj_le_one`: at most a line.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning DGGPR.Universal DefectTQFT

noncomputable section

universe v

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)

include hθ hD in
/-- **A piece of the three-sphere has a vector other than zero.** -/
theorem fillingVector_ne_zero {S : DecoratedSurface C} (hS : S.marks = ∅)
    {V : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    {V' : BordismB S.surface (DecoratedSurface.empty : DecoratedSurface C).surface}
    {j : V.carrier → (BordismB.sphere 2).carrier} {j' : V'.carrier → (BordismB.sphere 2).carrier}
    (hg : V.IsGluing V' (BordismB.sphere 2) j j') :
    fillingVector Z.map Z.unit (DecoratedCobordism.plain rfl hS V 0) ≠ 0 := fun h => by
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  let M : DecoratedCobordism DecoratedSurface.empty S := DecoratedCobordism.plain rfl hS V 0
  let N : DecoratedCobordism S DecoratedSurface.empty := DecoratedCobordism.plain hS rfl V' 0
  let Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
    DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) (0 + 0 - β.maslovIndexB
      (V.pushLagrangian (DecoratedSurface.empty : DecoratedSurface C).lagrangian) S.lagrangian
      (V'.pullLagrangian (DecoratedSurface.empty : DecoratedSurface C).lagrangian))
  have hY : M.IsGluing N Y := isGluing_plain rfl hS hS rfl rfl rfl hg hβ rfl
  refine closedValue_sphere_ne_zero hθ hD Z Y.weight ?_
  show Z.unit.inv.hom ((Z.unit.hom ≫ Z.map Y).hom 1) = 0
  rw [show Z.map Y = Z.map M ≫ Z.map N from Z.isGraphTQFT.1.map_comp M N Y hY, ← Category.assoc]
  show Z.unit.inv.hom ((Z.map N).hom (fillingVector Z.map Z.unit M)) = 0
  rw [h, map_zero, map_zero]

include hθ hD in
/-- **The space of a sphere without marks is at most a line.** -/
theorem finrank_obj_le_one (S : DecoratedSurface C) (hS : S.marks = ∅)
    [ConnectedSpace S.surface.carrier]
    [Subsingleton (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1)] :
    Module.finrank k (Z.obj S) ≤ 1 := by
  have : TensorCat.IsFusion k C := hθ.1.1
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  obtain ⟨d⟩ := RT.nonempty_surgeryData (k := k) hθ
  obtain ⟨Z₀, hZ₀, obj, map, μ, u, hRT, -, hrank⟩ := RT.exists_isGraphTQFT_rank hθ d hD
  obtain ⟨Φ, -⟩ := RT.exists_monoidalIso hθ hD ⟨obj, map, μ, u, hRT⟩ Z
  -- two marks of unit colour
  obtain ⟨x⟩ := (inferInstance : Nonempty S.surface.carrier)
  obtain ⟨σ, -, hσ⟩ := Finger.exists_site S (x := x) (by simp [hS]) (𝟙_ C)
  have hcap := spansBeside_cap (L := cobordismLaws C) (τ := value hZ₀.congr)
    (exists_vector_eq_hasStrandAt θ hZ₀.congr
      (fun A _ => ⟨(ρ_ A).inv, (ρ_ A).hom, (ρ_ A).inv_hom_id⟩)
      (hZ₀.eq_of_eval_eq d.hC d.h1 d.hθ d.hu d.hm d.hε d.hΛi d.ht))
    (fun T σ W hW hs => Finger.exists_factor W hW σ hs) σ hσ
  have hmem : ∀ p : MarkedPoint C S.surface,
      p ∈ [σ.mark false, σ.mark true] ↔ (∃ b, p = σ.mark b) ∨ p ∈ S.marks := fun p => by
    simp [hS, or_comm, Bool.exists_bool]
  have hl : RT.HasMarksList σ.surface [(𝟙_ C, true), (𝟙_ C, false)] :=
    ⟨[σ.mark false, σ.mark true], List.nodup_cons.2 ⟨fun he => Bool.noConfusion
      (congrArg MarkedPoint.positive (List.mem_singleton.1 he)), List.nodup_singleton _⟩,
      fun p => (hmem p).trans σ.mem_marks_surface.symm, by
        show [(σ.spot.colour, true), (σ.spot.colour, false)] = _
        rw [hσ]⟩
  have : ConnectedSpace σ.surface.surface.carrier := ‹ConnectedSpace S.surface.carrier›
  obtain ⟨n, g, hg, hn⟩ := RT.exists_spansBeside_sphere d hD hZ₀ σ.surface
    (Module.finrank_zero_of_subsingleton (R := ℝ)
      (M := AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1)) _ hl
    (List.cons_ne_nil _ _)
  refine ((Φ S).toLinearEquiv.finrank_eq.symm.trans_le (hrank S n _
    ((hcap.comp (κ := fun _ => Fin n) fun _ => hg).reindex
      (Equiv.uniqueSigma (α := Unit) fun _ => Fin n).symm))).trans (hn.trans (le_of_eq ?_))
  -- the invariants of their row
  obtain ⟨e⟩ := RT.nonempty_rowObj_pair_iso_unit (Iso.refl (𝟙_ C))
  show Module.finrank k (𝟙_ C ⟶ rowObj [(𝟙_ C, true), (𝟙_ C, false)]) = 1
  rw [(Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq]
  exact (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
    TensorCat.IsFusion.unit_end).finrank_eq.symm.trans (Module.finrank_self k)

end ShortProofs.SurgeryHQFT

end
