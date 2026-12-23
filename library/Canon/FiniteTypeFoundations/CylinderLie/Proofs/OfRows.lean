/-
The Lie algebra of homology cylinders from the open lemmas of its calculus.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Clauses
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Filtration
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FiltrationValues
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FormCalculus
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FormFiltration
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Mul
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.DoubledRings
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.FormRows
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.PairDoubling
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.GermUnique
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Leg
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Reversal
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCapTensor
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.SurgeryMap
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Values
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.SurgeriesFactor
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.LinkingCalculus
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Congruence
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CutIndependence

/-!
# The Lie algebra of homology cylinders from the lemmas of the calculus

The inputs of `CylinderLie.exists_rationalGr_equiv_connected_of_inputs` from lemmas on surgeries,
frames and slot caps: the filtration exists by the calculus of forms, and the values of cuts are
the surgery map.

## Main results

* `CylinderLie.exists_rationalGr_equiv_connected_of_rows`: the theorem.
-/

open Braid ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra Jacobi Jacobi.Diagram
open FiniteTypeFoundations.ChordRoot FiniteTypeFoundations.CutTree
open FiniteTypeFoundations.Slots Canon
open FiniteTypeFoundations.LinkedRings FiniteTypeFoundations.PureBraid
open TangleB.RibbonCat (cup cap')
open Canon (SlabTangle)
open StrandChord (CompletedChordAlgebra)

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g : ℕ}

/-- **Renamings of forms are maps of leaves.** -/
theorem hasLeafMap_rename_of_forms {T : CongruenceFiltration (Cylinder g)} (k : ℕ+) {n m : ℕ}
    {col : Fin m → LeafSite g m}
    (hforms : ∀ (f : Fin n → Fin m), Function.Injective f → ∀ (h : n ≤ m)
      (β : Braid.BraidGroup m), (∀ a, Braid.BraidGroup.toPerm m β (Fin.castLE h a) = f a) →
      ∀ c ∈ pureLCS n k, ∀ u v : Cylinder g,
        IsFrameForm (fun a => (col (f a)).restrict f) ↑c u →
        IsFrameForm col ↑(renameAlong h β c) v → T.rel ((k : ℕ) + 1) u v)
    {f : Fin n → Fin m} (hf : Function.Injective f)
    {θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m}
    (hθ : ∀ p q, θ (genFamily ℚ p q) = genFamily ℚ (f p) (f q)) :
    HasLeafMap T k θ (fun a => (col (f a)).restrict f) col := by
  have h : n ≤ m := by simpa using Fintype.card_le_of_injective f hf
  let e := (Equiv.ofInjective _ (Fin.castLE_injective h)).symm.trans (Equiv.ofInjective f hf)
  obtain ⟨β, hβ⟩ := Braid.BraidGroup.toPerm_surjective m e.extendSubtype
  have hβf : ∀ a, Braid.BraidGroup.toPerm m β (Fin.castLE h a) = f a := fun a => by
    rw [hβ, e.extendSubtype_apply_of_mem _ ⟨a, rfl⟩]
    simp [e, Equiv.ofInjective_symm_apply]
  refine ⟨renameAlong h β, fun s t hst => ?_, hforms f hf h β hβf⟩
  rw [infinitesimalClass_renameAlong hβf hst.ne, infinitesimalClass_pureA hst.ne,
    ← genFamily_of_ne ℚ hst.ne, hθ]

section Rows

variable
  -- DECOMP
  (hdecomp : ∀ {m : ℕ} {R : LagrangianClass g (g + m)} {X₁ : LagrangianClass m 0}
    (S : FramedTangleB (g + (g + m)) 0), IsPresentedClass S R.1 → IsSlotCap 1 X₁ →
    withCap R X₁ = idClass g →
    ∃ (n : ℕ) (col : Fin n → LeafSite g n) (π : Fin n → Fin m)
      (ψ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup n)),
      IsFramePlaces col ∧
      (∀ s t : Fin m, s < t → infinitesimalClass ℚ 0 (ψ (pureA s t)) =
        ∑ a ∈ strandsOver π s, ∑ b ∈ strandsOver π t, genFamily ℚ a b) ∧
      ∀ (k : ℕ+) (c : ↥(PureBraidGroup m)) (X : LagrangianClass m 0)
        (Rf : LagrangianClass g (g + n)) (X' : LagrangianClass n 0),
        c ∈ pureLCS m k → IsSlotCap ↑c X → IsFrame col Rf → IsSlotCap ↑(ψ c) X' →
        YkEquivalent ((k : ℕ) + 1) (withCap R X).1 (withCap Rf X').1)

include hdecomp in
/-- **The Lie algebra of homology cylinders from the rows of the calculus.** -/
theorem exists_rationalGr_equiv_connected_of_rows
    {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)} (hΦ : StrandChord.IsAssociator ℚ Φ)
    (hΦ' : StrandChord.IsGroupLike Φ)
    (hforms : ∀ (T : CongruenceFiltration (Cylinder g)), IsYFiltration T → ∀ (k : ℕ+) {n m : ℕ}
      (col : Fin m → LeafSite g m), IsFramePlaces col → ∀ (f : Fin n → Fin m),
      Function.Injective f → ∀ (h : n ≤ m) (β : Braid.BraidGroup m),
      (∀ a, Braid.BraidGroup.toPerm m β (Fin.castLE h a) = f a) →
      ∀ c ∈ pureLCS n k, ∀ u v : Cylinder g,
        IsFrameForm (fun a => (col (f a)).restrict f) ↑c u →
        IsFrameForm col ↑(renameAlong h β c) v → T.rel ((k : ℕ) + 1) u v)
    (hlinking : ∀ (k : ℕ+) (n : ℕ) (c : ↥(PureBraidGroup n))
      (x y : ↥(PureBraidGroup (2 * (g + g) + 2 * n))) t,
      c ∈ pureLCS n k → SameLinking (2 * (g + g)) x y →
      SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g))
        (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) frameBands_length
          (frameEnds g) (frameTops g) twistPowApp x t))
        (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) frameBands_length
          (frameEnds g) (frameTops g) twistPowApp y t)))
    (hexchange : ∀ (T : CongruenceFiltration (Cylinder g)), IsYFiltration T → ∀ (k : ℕ+)
      (φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) →
        DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ] RationalAssociatedGraded T),
      (∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col → ∀ c ∈ pureLCS n k,
        ∀ (u : Cylinder g) (hu : T.rel k u 1), IsFrameForm col ↑c u →
          φ col (infinitesimalClass ℚ k c) = rationalPieceClass T k u hu) →
      RestrictsTrees φ k → DoublesTrees φ k →
      ∀ (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2)), IsFramePlaces col →
        ∀ a b, col a = .pair b true → ∀ (S : Finset (Fin ((k : ℕ) + 2)))
          (X Y : FreeLieAlgebra ℚ (Fin ((k : ℕ) + 2))), a ∉ S → b ∉ S → Bracketing S X →
          Bracketing (insert b S)ᶜ Y →
          φ col ⁅fromRoot (genFamily ℚ) a X + fromRoot (genFamily ℚ) b X,
            fromRoot (genFamily ℚ) b Y⁆ = 0) :
    (∀ x : Cylinder g, x ∈ yTerm g 1) ∧
    ∃ (T : CongruenceFiltration (Cylinder g))
      (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)
      (Z : Cylinder g → SymplecticJacobi.Series (RationalHomology g)),
      ∃ hT : IsYFiltration T, IsIntersectionForm ω ∧ (∀ ω', IsIntersectionForm ω' → ω' = ω) ∧
      (∀ (x : Cylinder g) (s : SymplecticJacobi.Series (RationalHomology g)),
        (∃ u, IsYValue Φ x u ∧
          s = SymplecticJacobi.Series.chiInverseSPhi ω rationalMeridian rationalParallel u) ↔
          s = Z x) ∧
      (∀ (a m b m' : ℕ) (D : Jacobi.Diagram (Fin a) (Fin m)) (c : Fin m → RationalHomology g)
          (E : Jacobi.Diagram (Fin b) (Fin m')) (d : Fin m' → RationalHomology g),
        SymplecticJacobi.Space.bracket ω (SymplecticJacobi.Space.ofFin D c)
            (SymplecticJacobi.Space.ofFin E d) =
          ∑ n ∈ Finset.range (m + 1) with Odd n,
            ((2 : ℚ) / 2 ^ n) • SymplecticJacobi.Space.matchingSum ω n D c E d) ∧
      (∀ (a b : ℕ) (D : Jacobi.Diagram (Fin a) (Fin (a + 2)))
          (c : Fin (a + 2) → RationalHomology g) (E : Jacobi.Diagram (Fin b) (Fin (b + 2)))
          (d : Fin (b + 2) → RationalHomology g), D.Connected → E.Connected →
        SymplecticJacobi.Space.bracket ω (SymplecticJacobi.Space.ofFin D c)
              (SymplecticJacobi.Space.ofFin E d) -
            SymplecticJacobi.Space.matchingSum ω 1 D c E d ∈
          SymplecticJacobi.Space.loopPart (RationalHomology g) (a + b)) ∧
      (∀ (k : ℕ+) (x : Cylinder g), x ∈ yTerm g k →
        (((Z x).component 0 = SymplecticJacobi.Space.emptyDiagram (RationalHomology g)) ∧
          ∀ j : ℕ, 1 ≤ j → j < (k : ℕ) → (Z x).component j = 0) ∧
        (Z x).component k ∈ SymplecticJacobi.Space.connectedPart (RationalHomology g) k ∧
        ∀ y ∈ yTerm g k, YEquivalent ((k : ℕ) + 1) x y →
          (Z x).component k = (Z y).component k) ∧
      ∃ e : RationalGr hT ≃ₗ[ℚ] SymplecticJacobi.Space.connected (RationalHomology g),
        (∀ (k : ℕ+) (x : Cylinder g) (hx : x ∈ yTerm g k),
          (e (rationalClass hT k x hx) : SymplecticJacobi.Space (RationalHomology g)) =
            (Z x).component k) ∧
        ∀ a b : RationalGr hT,
          (e (rationalBracket hT a b) : SymplecticJacobi.Space (RationalHomology g)) =
            SymplecticJacobi.Space.bracket ω (e a : SymplecticJacobi.Space (RationalHomology g))
              (e b : SymplecticJacobi.Space (RationalHomology g)) := by
  obtain ⟨hex, huniq, hcomp, hid⟩ := lmoValueLaws hΦ hΦ'
  have hlink : ReadsLinking Φ := readsLinking hΦ hΦ'
  have hL : LinkingCalculus := linkingCalculus
  have hlin : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (z : TsA ℚ g f),
        c.HasLinking L → IsLMOValue Φ w v c.1 z →
        z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
          JacobiSeries.iFilter ℚ _ 1 :=
    fun _ _ c L z hc hz => sub_expStruts_mem_iFilter_of_isLMOValue hΦ hΦ' hlink c L z hc hz
  obtain ⟨hval, hid', hcomp', hshape⟩ := values_of_cylinders (g := g) hΦ hΦ' hlink hex huniq hcomp
  exact exists_rationalGr_equiv_connected_of_inputs Φ (mem_yTerm_one_of_calculus hL) hval hid'
    hcomp' hshape
    (fun k x u v hx hu hv => sub_mem_iFilter_of_calculus hL surgeriesFactor_pair hex huniq hid
      hcomp hlin k x u v hx hu hv)
    (exists_yFiltration_of_rows hdecomp hL)
    fun T hT ω hω Z hZ k => exists_surgeryMap_of_rows hT k hΦ hΦ' hω hZ
      (fun l _ _ h => reflTransGen_surgeryStep_of_isYkSurgery l.pos h)
      (fun hM h => exists_leg k hM h)
      (fun S hS hX₁ hR => by
        obtain ⟨n, col, π, ψ, h₁, h₂, h₃⟩ := hdecomp S hS hX₁ hR
        exact ⟨n, col, π, ψ, h₁, h₂, h₃ k⟩)
      exists_frameForm_mul frameForm_split_lcs
      (fun col hcol f hf θ hθ => hasLeafMap_rename_of_forms k (hforms T hT k col hcol) hf hθ)
      (fun col i u hcol hi hu θ hθ =>
        hasLeafMap_ring hT k frameBands_length (hlinking k) (hforms T hT k) hcol hθ hi hu)
      (fun col i t t' hcol hi θ hθ =>
        hasLeafMap_free hT k frameBands_length (hlinking k) (hforms T hT k) hcol hθ hi)
      ⟨2, two_ne_zero, fun col i hcol hi θ hθ =>
        hasLeafMap_doubleLeaf_pair hT k (hforms T hT k) frameBands_length
          (hlinking k) hcol hi hθ⟩
      (fun col a b hcol hab ha hb θ θ' hθ hθ' =>
        hasLeafMap_doublePair hT k (hforms T hT k) frameBands_length
          (hlinking k) hcol hab ha hb hθ hθ')
      fun φ hφ hres hdbl L _ G col _ _ => cutValue_eq φ hres (hexchange T hT k φ hφ hres hdbl) G col

end Rows

end FiniteTypeFoundations.CylinderLie

end
