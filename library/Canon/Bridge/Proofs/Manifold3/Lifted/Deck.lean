/-
The group of a lifted piece.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.SimplyConnected
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck

/-!
# The group of a lifted piece

The stabiliser of a vertex of the tree of a cut is the deck group of the lifted piece over its
component of the cut manifold, so it is the fundamental group of that component, and it moves the
lifted piece as the deck group of the whole cover does.

## Main definitions

* `Manifold3.IsSplitting.pieceMap`: a homeomorphism over the base on a lifted piece that it keeps.

## Main results

* `Manifold3.IsSplitting.exists_mulEquiv_deck`: the stabiliser is the deck group of the piece.
-/

noncomputable section

open Set Topology Filter TopManifold MulAction

universe u

namespace Manifold3.IsSplitting

variable {X X' : Type} {W : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {q : X' → X} {p : W → X} {A B : Set X'} {C : Canon.TwoSidedCut X}
  (hq : IsSplitting q C.surface A B) (hp : Canon.IsUniversalCover p) (w₀ : W)
  (hX' : IsTopologicalManifold 3 X') [LocallyPathConnectedSpace W] [T2Space X]

/-- A homeomorphism over the base whose loop keeps a vertex, on the lifted piece of the vertex. -/
def pieceMap {v : Canon.Piece (p w₀) C.surfaceᶜ} (δ : Canon.deckTransformations p)
    (hδ : hp.deckLoop w₀ δ • v = v) :
    ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) ≃ₜ ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) :=
  have hc : Continuous fun w : W => δ • w := δ.1.continuous
  have hc' : Continuous fun w : W => δ.1.symm w := δ.1.symm.continuous
  have hδ' : hp.deckLoop w₀ δ⁻¹ • v = v := by
    rw [← TorusTheorem.deckLoopEquiv_apply, map_inv, TorusTheorem.deckLoopEquiv_apply,
      inv_smul_eq_iff, hδ]
  have hmem : ∀ (ε : Canon.deckTransformations p), hp.deckLoop w₀ ε • v = v →
      ∀ y : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}),
      hq.vertex hp w₀ hX' ⟨(y.1.1.1, ε • y.1.1.2), y.1.2.trans (ε.2 _).symm⟩ = v :=
    fun ε hε y => by
      have h : hq.vertex hp w₀ hX' y.1 = v := y.2
      refine Eq.trans (hq.vertex_smul hp w₀ hX' ε (z := y.1) ?_ ?_) ?_
      · rfl
      · rfl
      · rw [h]
        exact hε
  { toFun := fun y => ⟨⟨(y.1.1.1, δ • y.1.1.2), y.1.2.trans (δ.2 _).symm⟩, hmem δ hδ y⟩
    invFun := fun y => ⟨⟨(y.1.1.1, δ⁻¹ • y.1.1.2), y.1.2.trans ((δ⁻¹).2 _).symm⟩, hmem δ⁻¹ hδ' y⟩
    left_inv := fun y => Subtype.ext (Subtype.ext (Prod.ext rfl (inv_smul_smul δ _)))
    right_inv := fun y => Subtype.ext (Subtype.ext (Prod.ext rfl (smul_inv_smul δ _)))
    continuous_toFun := by fun_prop
    continuous_invFun := by
      change Continuous fun y : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) => (⟨⟨(y.1.1.1, δ.1.symm y.1.1.2),
        y.1.2.trans ((δ⁻¹).2 _).symm⟩, hmem δ⁻¹ hδ' y⟩ : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}))
      fun_prop }

/-- **The stabiliser of a vertex is the deck group of its lifted piece** over the component of the
cut manifold, and moves it as the cover's. -/
theorem exists_mulEquiv_deck (z : LiftedCut q p)
    {π : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z}) → ↥(connectedComponent z.1.1)}
    (hπ : Canon.IsUniversalCover π) (hπq : ∀ y, (π y : X') = y.1.1.1) :
    ∃ f : stabilizer (FundamentalGroup X (p w₀)) (hq.vertex hp w₀ hX' z) ≃*
        Canon.deckTransformations π,
      ∀ (g : stabilizer (FundamentalGroup X (p w₀)) (hq.vertex hp w₀ hX' z))
        (y : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z})), (f g • y).1.1.1 = y.1.1.1 ∧
        (f g • y).1.1.2 = (TorusTheorem.deckLoopEquiv hp w₀).symm g.1 • y.1.1.2 := by
  let Φ := (TorusTheorem.deckLoopEquiv hp w₀).symm
  have hΦ : ∀ g : stabilizer (FundamentalGroup X (p w₀)) (hq.vertex hp w₀ hX' z),
      hp.deckLoop w₀ (Φ g) • hq.vertex hp w₀ hX' z = hq.vertex hp w₀ hX' z :=
    fun g => by
      rw [← TorusTheorem.deckLoopEquiv_apply, MulEquiv.apply_symm_apply]
      exact g.2
  let f : stabilizer (FundamentalGroup X (p w₀)) (hq.vertex hp w₀ hX' z) →*
      Canon.deckTransformations π :=
    MonoidHom.mk' (fun g => ⟨hq.pieceMap hp w₀ hX' (Φ g) (hΦ g),
        fun y => Subtype.ext
          ((hπq (hq.pieceMap hp w₀ hX' (Φ g) (hΦ g) y)).trans (hπq y).symm)⟩)
      fun g h => Subtype.ext <| Homeomorph.ext fun y =>
        Subtype.ext <| Subtype.ext <| Prod.ext rfl <| by
        show Φ (g * h : FundamentalGroup X (p w₀)) • y.1.1.2 = Φ g • Φ h • y.1.1.2
        rw [map_mul, mul_smul]
  have hinj : Function.Injective f := fun g h he => Subtype.ext <| Φ.injective <| by
    have h1 : Φ g • z.1.2 = Φ h • z.1.2 :=
      congrArg (fun t : Canon.deckTransformations π => (t • (⟨z, rfl⟩ :
        ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z}))).1.1.2) he
    refine inv_mul_eq_one.1 (TorusTheorem.eq_one_of_smul_eq hp (t := z.1.2) ?_)
    rw [mul_smul, ← h1, inv_smul_smul]
  have hsurj : Function.Surjective f := fun t => by
    let y₀ : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z}) := ⟨z, rfl⟩
    obtain ⟨δ, hδ, hδv⟩ := hq.exists_deck_of_fst_eq hp w₀ hX' (z := z) (z' := (t • y₀).1)
      (t • y₀).2 ((hπq (t • y₀)).symm.trans ((congrArg Subtype.val (t.2 y₀)).trans (hπq y₀)))
    refine ⟨⟨hp.deckLoop w₀ δ, hδv⟩, inv_mul_eq_one.1
      (TorusTheorem.eq_one_of_smul_eq hπ (t := y₀) ?_)⟩
    have hy : t • y₀ = f ⟨hp.deckLoop w₀ δ, hδv⟩ • y₀ := by
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · show (t • y₀).1.1.1 = z.1.1
        exact (hπq (t • y₀)).symm.trans ((congrArg Subtype.val (t.2 y₀)).trans (hπq y₀))
      · show (t • y₀).1.1.2 = Φ (hp.deckLoop w₀ δ) • z.1.2
        rw [show Φ (hp.deckLoop w₀ δ) = δ from
          (TorusTheorem.deckLoopEquiv hp w₀).symm_apply_apply δ, hδ]
    rw [mul_smul, hy, inv_smul_smul]
  exact ⟨MulEquiv.ofBijective f ⟨hinj, hsurj⟩, fun g y => ⟨rfl, rfl⟩⟩

end Manifold3.IsSplitting

end
