/-
Components of fibred submanifolds whose loops have the words of one element.
-/
import Canon.Bridge.Proofs.Manifold3.FibredPieceInjective
import Canon.Knot.StateSurfaceGuts.Proofs.Count.WordInjective
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Lemmas.TopManifold.EulerCyclic

/-!
# Components with cyclic words

A component of a fibred submanifold is injective on fundamental groups, and the word is
injective on the fundamental group of the manifold.  So if the words of the loops of a component
are powers of one element, its fundamental group is cyclic and its Euler characteristic is not
negative.

## Main results

* `SkeinStructure.Guts.DiscSystem.eulerCharacteristic_component_nonneg`.
-/

open Set Topology TopManifold Manifold3 AlgebraicTopology
open scoped unitInterval Manifold

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ}

/-- A component of a fibred submanifold is a compact connected manifold, whose boundary holds its
part of the boundary. -/
theorem isTopologicalManifold_component (hX : IsTopologicalManifold 3 X) [CompactSpace X]
    {C : Set X} (hC : IsFibredSubmanifold P C) {x : X} (hx : x ∈ C) :
    IsTopologicalManifold 3 ↥(connectedComponentIn C x) ∧
      ∀ w : ↥(connectedComponentIn C x), (w : X) ∈ boundary 3 X →
        w ∈ boundary 3 ↥(connectedComponentIn C x) := by
  obtain ⟨k, c, hc, -⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  have hK := isTopologicalManifold_fin_prod (isTopologicalManifold_circle.prod_one
    isTopologicalManifold_unitInterval) k
  have hY := hc.isTopologicalManifold (n := 2) hX hK
  have := hY.locallyPathConnectedSpace
  let Z : Set ↥C := connectedComponent ⟨x, hx⟩
  have hZ : IsOpen Z := isOpen_connectedComponent
  let ψ : ↥Z ≃ₜ ↥(connectedComponentIn C x) :=
    (IsEmbedding.subtypeVal.homeomorphImage Z).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm)
  refine ⟨(hY.of_isOpen hZ).of_homeomorph ψ, fun w hw => ?_⟩
  rw [← image_boundary (n := 3) ψ]
  refine ⟨ψ.symm w, ?_, ψ.apply_symm_apply w⟩
  rw [boundary_subtype_of_isOpen hZ, mem_preimage, hc.boundary_eq (n := 2) hK]
  have e : ((ψ.symm w).1 : X) = w := congrArg Subtype.val (ψ.apply_symm_apply w)
  exact Or.inl (show ((ψ.symm w).1 : X) ∈ boundary 3 X by rw [e]; exact hw)

/-- **A component all whose loops at a boundary point have the words of one element has Euler
characteristic at least zero.** -/
theorem eulerCharacteristic_component_nonneg (hX : IsPared P) (D : DiscSystem P m) {C : Set X}
    (hC : IsFibredSubmanifold P C) {x : X} (hx : x ∈ C) (hxb : x ∈ boundary 3 X)
    (g : FreeGroup (Fin m))
    (hword : ∀ γ : Path x x, (∀ t, γ t ∈ connectedComponentIn C x) →
      D.word γ ∈ Subgroup.zpowers g) :
    0 ≤ eulerCharacteristic ↥(connectedComponentIn C x) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isManifold.pathConnectedSpace
  obtain ⟨hW, hbd⟩ := isTopologicalManifold_component hX.isManifold hC hx
  set W := connectedComponentIn C x
  have : ConnectedSpace ↥W := isConnected_iff_connectedSpace.1
    (isConnected_connectedComponentIn_iff.2 hx)
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1
    (isClosed_of_closure_subset <| (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
        (hC.1.closure_subset_iff.2 (connectedComponentIn_subset C x)))).isCompact
  let w : ↥W := ⟨x, mem_connectedComponentIn hx⟩
  let val : C(↥W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let Φ : FundamentalGroup ↥W w → FreeGroup (Fin m) := fun a =>
    D.crossings.holHom x (MulOpposite.op (FundamentalGroup.map val w a))
  have hmem : ∀ a, Φ a ∈ Subgroup.zpowers g := fun a => by
    induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
    exact hword (γ.map continuous_subtype_val) fun t => (γ t).2
  let ψ : FundamentalGroup ↥W w →* Subgroup.zpowers g :=
    MonoidHom.mk' (fun a => ⟨Φ a, hmem a⟩) fun a b => Subtype.ext (by
      show Φ (a * b) = Φ a * Φ b
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hmem a)
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hmem b)
      simp only [Φ, map_mul, MulOpposite.op_mul] at hi hj ⊢
      rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm])
  have hψ : Function.Injective ψ := by
    intro a b hab
    refine isPi1Injective_component_of_isFibredSubmanifold hX.isManifold hC x w ?_
    have e : Φ a = Φ b := congrArg Subtype.val hab
    generalize hA : FundamentalGroup.map val w a = A
    generalize hB : FundamentalGroup.map val w b = B
    simp only [Φ, hA, hB] at e
    induction A using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction B using Path.Homotopic.Quotient.ind with | mk q => ?_
    exact Path.Homotopic.Quotient.eq.2 (D.homotopic_of_word_eq e)
  have hcyc : IsCyclic (FundamentalGroup ↥W w) := isCyclic_of_injective ψ hψ
  obtain ⟨a, ha⟩ := hcyc.exists_generator
  exact eulerCharacteristic_nonneg_of_cyclic hW ⟨w, hbd w hxb⟩ a ha

end SkeinStructure.Guts.DiscSystem

end
