/-
When the network of a flat graph on a closed sheet follows the prescription.
-/
import Canon.DefectTQFT.RTDefect.Proofs.DualDrawing.FlatGraph

/-!
# Flat graphs following the prescription

On a sheet without insertions a flat graph whose coupons are vertices and edges of the
prescription, whose ribbons run from vertices into edges and whose faces are discs gives a
network of the prescription, for every double.

## Main results

* `FieldTheoryResults.RTDefect.FlatGraph.isFRS_toNetwork`.
-/

open Set Filter Topology CategoryTheory MonoidalCategory DefectTQFT.RTDefect DefectTQFT.FRS
open RibbonGraphB (unitSquare)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  [IsEmpty X.Bulk] [IsEmpty X.Bdry] {F : BordismB.ClosedOrientedManifold 2}

/-- **A flat graph of vertices and edges with disc faces follows the prescription.** -/
theorem FlatGraph.isFRS_toNetwork (g : FlatGraph F C) (e : F.carrier ≃ₘ⟮𝓡 2, 𝓡∂ 2⟯ X.carrier)
    (he : ∀ x, F.orientation.PreservesAt X.orientation e x)
    (kind : Fin g.graph.coupons → CouponKind X)
    (hkind : ∀ c, kind c = .vertex ∨ kind c = .edge)
    (hshape : ∀ c, (g.toNetwork e he kind).HasShape c)
    (htop : ∀ c r, (r, false) ∈ g.graph.legs c true → ∃ c', kind c' = .edge ∧
      (r, true) ∈ g.graph.legs c' false)
    (hdisc : ∀ x ∉ (⋃ c, g.square c '' unitSquare) ∪ ⋃ r, g.curve r '' Icc 0 1,
      Nonempty (connectedComponentIn ((⋃ c, g.square c '' unitSquare) ∪
        ⋃ r, g.curve r '' Icc 0 1)ᶜ x ≃ₜ ℝ × ℝ))
    (D : Double X) : (g.toNetwork e he kind).IsFRS D := by
  set N := g.toNetwork e he kind
  have hbd : (𝓡∂ 2).boundary X.carrier = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (e.apply_symm_apply x ▸ FlatGraph.apply_mem_interior e (e.symm x)) hx
  have hsimple : ∀ c, ¬ ((∃ y, N.kind c = .boundaryVertex y) ∨
      ∃ b, N.kind c = .boundaryField b) := fun c h => by
    rcases h with ⟨y, hy⟩ | ⟨b, hb⟩
    · rcases hkind c with h' | h' <;> simp [N, FlatGraph.toNetwork, h'] at hy
    · exact isEmptyElim b
  refine ⟨⟨hshape, fun b => isEmptyElim b, fun b => isEmptyElim b, fun b => isEmptyElim b,
    fun c i r hr => ?_, fun r b => iff_of_false (fun hf => ?_) ?_⟩,
    ⟨fun r _ => ⟨fun _ _ => rfl, fun s _ => FlatGraph.apply_mem_interior e _⟩,
      fun _ _ _ _ _ => rfl, fun b => isEmptyElim b, ⟨fun p => isEmptyElim p,
        fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p⟩⟩, ?_⟩
  · obtain ⟨c', hc', hmem⟩ := htop c r (List.mem_of_getElem? hr)
    rcases hkind c with h | h <;>
      simp only [DefectTQFT.FRS.Network.HasTarget, N, FlatGraph.toNetwork, h] <;>
        exact ⟨c', hc', hmem⟩
  · obtain ⟨c, top, h⟩ := g.attached r b
    exact hf.2 c top h
  · rintro ⟨-, ⟨p, -⟩ | ⟨i, -⟩⟩
    exacts [isEmptyElim p, isEmptyElim i]
  refine ⟨fun _ => 2, id, ⟨⟨contMDiff_const, fun _ => zero_le_two, fun x => ?_, fun x hx => ?_⟩,
    fun _ _ => contMDiffAt_id, fun _ _ => rfl, fun _ h => absurd h (by norm_num), ?_⟩,
    ⟨fun _ h => absurd h (by norm_num), fun r ⟨c, hc, _⟩ => absurd hc (hsimple c),
      fun c hc => absurd hc (hsimple c), fun b => isEmptyElim b,
      fun _ h => absurd h.2 (by norm_num)⟩, fun x hx _ => ?_⟩
  · simp [hbd]
  · simp [hbd] at hx
  · simp [hbd]
  have hshadow : N.shadow =
      e '' ((⋃ c, g.square c '' unitSquare) ∪ ⋃ r, g.curve r '' Icc 0 1) := by
    simp only [DefectTQFT.FRS.Network.shadow, image_union, image_iUnion, image_image]
    refine congrArg₂ _ rfl (iUnion_congr fun r => ?_)
    have hr : N.IsPlanar r := fun p => isEmptyElim p
    have : Nonempty (N.IsPlanar r) := ⟨hr⟩
    exact iUnion_const _
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [hshadow] at hx ⊢
  have hy : y ∈ ((⋃ c, g.square c '' unitSquare) ∪ ⋃ r, g.curve r '' Icc 0 1)ᶜ :=
    fun h => hx (mem_image_of_mem _ h)
  obtain ⟨φ⟩ := hdisc y hy
  have hcompl : ∀ t : Set F.carrier, (e '' t)ᶜ = e '' tᶜ := fun t =>
    (image_compl_eq (f := (e : F.carrier → X.carrier)) e.bijective).symm
  rw [hcompl]
  have h := e.toHomeomorph.image_connectedComponentIn hy
  exact ⟨(Homeomorph.setCongr h.symm).trans ((e.toHomeomorph.image _).symm.trans φ)⟩

end FieldTheoryResults.RTDefect

end
