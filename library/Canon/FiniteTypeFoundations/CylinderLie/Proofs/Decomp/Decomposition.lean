/-
A tangle class under a slot cap is a frame under a cabled one.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.CommonProduct
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.DeletedPlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.EndsPlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FrameEndsPlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FrameSlides
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FrameUnits
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Linking
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.FrameClass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Trivial

/-!
# The decomposition into frames

A class presented by a tangle without circles, which is the product under trivial caps, is with
the slot cap of a deep pure braid `Y`-equivalent to a frame with the slot cap of a cabling of that
braid: its leaves are split, their linking is carried to the ends and divided into units, and the
product part between counts only by its class.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_decomposition`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open Braid.BraidGroup (σNat)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

namespace CylinderLie

variable {g : ℕ}

/-- The plug of the hooked product part of a class which is the product under trivial caps
presents the product. -/
theorem presentsHom_hookedPart {m n ℓ : ℕ} {R : LagrangianClass g (g + m)}
    {X₁ : LagrangianClass m 0} {WR : List (Slab RibbonCat.sig)}
    (hR : PresentsWord (pairSigns (g + m)) (pairSigns g) WR R.1)
    (hX₁ : IsSlotCap ((1 : ↥(PureBraidGroup m)) : BraidGroup m) X₁)
    (hid : withCap R X₁ = idClass g)
    {L : List RibbonCat} (hℓ : L.length = ℓ) {ι : ofList (pairSigns g) ⟶ prodList L}
    {τ : prodList L ⟶ ofList (pairSigns g)} (x : ↥(PureBraidGroup (ℓ + 2 * n)))
    (t : Fin n → ℤ) (x₀ : ↥(PureBraidGroup ℓ))
    (h : SlotEq (fun φ : ofList (pairSigns g) ⟶ ofList (pairSigns g) =>
        {b : CobordismClass g g | PresentsHom φ b})
      (plug (cup true) (cap' true) 1 (capBody WR hR.isPath))
      (plug (cup true) (cap' true) 1 (framedPlat (s := pt true) (s' := pt false) (cap' true) L hℓ
        ι τ twistPowApp x t)))
    (hx : ∀ r : ↥(PureBraidGroup (ℓ + 2 * n)) →* ↥(PureBraidGroup (ℓ + 2 * n)),
      (∀ a b : Fin (ℓ + 2 * n), ∀ z : ↥(PureBraidGroup (ℓ + 2 * n)),
        (z : BraidGroup (ℓ + 2 * n)) = PureBraidGroup.A a b →
          r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) →
      r x = r (PureBraidGroup.inclLE (Nat.le_add_right _ _) x₀)) :
    PresentsHom (hookedPart (ι ≫ braidMap L hℓ x₀ ≫ τ)) (idClass g).1 := by
  let E : ofList (pairSigns g) ⟶ ofList (pairSigns g) :=
    (arcsIso g).inv ≫ tensorMany (bandGadget (cup true) (cap' true)) g ≫ (arcsIso g).hom
  have hE : PresentsHom E (idClass g).1 := by
    have h := (presentsMap_gadgets g).cast (arcsObj_eq_ofList g).symm (arcsObj_eq_ofList g)
    rw [← arcsIso_inv, ← arcsIso_hom] at h
    exact h
  have hplug := presentsHom_plug (c := (1 : ↥(PureBraidGroup m))) hR hX₁ hR.isPath hE
  rw [show (LagrangianClass.comp R (LagrangianClass.tensor (idClass g) X₁)).1 = (idClass g).1 from
    congrArg Subtype.val hid] at hplug
  have hs := (h.trans (LinkedRings.slotEq_plug_one_framedPlat (cup true) (cap' true)
    (fun σ B F => presentsHom_linkedPair' σ B F) L hℓ ι τ twistPowApp
    (fun e X => isEventFamily_twistPowApp e X) (fun e => twistPowApp_unit e) x t x₀ hx))
  have hset := slotEq_apply ((hs.comp_left (claspLine g)).comp_left E)
  have hmem : (idClass g).1 ∈ {b : CobordismClass g g | PresentsHom (E ≫ claspLine g ≫
      ι ≫ braidMap L hℓ x₀ ≫ τ) b} := hset ▸ hplug
  have e : hookedPart (ι ≫ braidMap L hℓ x₀ ≫ τ) =
      E ≫ claspLine g ≫ ι ≫ braidMap L hℓ x₀ ≫ τ := by
    simp only [hookedPart, E, claspMany_eq_claspLine, Category.assoc, Iso.inv_hom_id_assoc]
  exact e ▸ hmem

/-- The twists of the arcs of the product, among bands and legs. -/
theorem inclLE_productTwists (n : ℕ) :
    PureBraidGroup.inclLE (Nat.le_add_right _ (2 * n)) (PureBraid.twists (productTwists g)) =
      PureBraid.twists (PureBraid.bandTwists n (productTwists g)) := by
  simp only [PureBraid.twists, PureBraid.bandTwists, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun z _ => ?_
  have h := PureBraidGroup.inclLE_mk_A (Nat.le_add_right (2 * (g + g)) (2 * n)) z.1 z.2.1
  simp only [Function.comp_apply, apply_ite (PureBraidGroup.inclLE _), map_inv]
  erw [h]
  rfl

/-- A plat on the leaves with curls is one with framed caps. -/
theorem exists_framedPlat_eq {a n : ℕ} (hℓ : (endBands g a).length = 2 * (g + a))
    (y : ↥(PureBraidGroup (endBands g a ++ legsList (pt true) (pt false) n).length))
    (τ : prodList (endBands g a) ⟶ ofList (pairSigns g)) (t : Fin n → ℤ) :
    ∃ y' : ↥(PureBraidGroup (2 * (g + a) + 2 * n)),
      leafPlat rfl (platCups g a) y τ (fun i => framedCap (t i)) =
        framedPlat (s := pt true) (s' := pt false) (cap' true) (endBands g a) hℓ (platCups g a) τ
          twistPowApp y' t := by
  have key : ∀ (N : ℕ) (h : (endBands g a ++ legsList (pt true) (pt false) n).length = N)
      (κ : Fin n → (pt true ⊗ pt false ⟶ 𝟙_ RibbonCat)),
      ∃ y' : ↥(PureBraidGroup N), leafPlat rfl (platCups g a) y τ κ =
        leafPlat h (platCups g a) y' τ κ := by
    rintro N rfl κ
    exact ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := key _ (length_endBands_legs g a n) fun i => framedCap (t i)
  refine ⟨y', hy'.trans ?_⟩
  simp only [framedPlat, framedCap, twistPowApp_pt]

/-- **A tangle class under a slot cap is a frame under a cabled one**, modulo one degree more. -/
theorem exists_decomposition {m : ℕ} {R : LagrangianClass g (g + m)} {X₁ : LagrangianClass m 0}
    (S : FramedTangleB (g + (g + m)) 0) (hS : IsPresentedClass S R.1) (hX₁ : IsSlotCap 1 X₁)
    (hR : withCap R X₁ = idClass g) :
    ∃ (n : ℕ) (col : Fin n → LeafSite g n) (π : Fin n → Fin m)
      (ψ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup n)),
      IsFramePlaces col ∧
      (∀ s t : Fin m, s < t → infinitesimalClass ℚ 0 (ψ (pureA s t)) =
        ∑ a ∈ ChordRoot.strandsOver π s, ∑ b ∈ ChordRoot.strandsOver π t,
          ChordDiagram.DrinfeldKohnoLieAlgebra.genFamily ℚ a b) ∧
      ∀ (k : ℕ+) (c : ↥(PureBraidGroup m)) (X : LagrangianClass m 0)
        (Rf : LagrangianClass g (g + n)) (X' : LagrangianClass n 0),
        c ∈ pureLCS m k → IsSlotCap ↑c X → IsFrame col Rf → IsSlotCap ↑(ψ c) X' →
        YkEquivalent ((k : ℕ) + 1) (withCap R X).1 (withCap Rf X').1 := by
  obtain ⟨WR, hWR, a, n, t, j, wL, hb, y, hj, hwL, hconn, hbody⟩ := exists_normalPlat hS
  have hℓ : (endBands g a).length = 2 * (g + a) := by simp [endBands, length_legsList]; omega
  obtain ⟨y', hy'⟩ := exists_framedPlat_eq hℓ y (platTop g a wL hb) t
  -- split, then carry the linking to the ends
  obtain ⟨ψ₁, π₁, hψ₁, hhook⟩ := hj.exists_hooksAs (cup true) (cap' true) (cup false)
    (v₀ := ofList (pairSigns g)) (w₀ := ofList (pairSigns g)) (α := Set (CobordismClass g g))
    (snake_of_zigzag _ _ cup_false_cap'_true)
  obtain ⟨x₀, xB, xT, hxB, hxT, hends⟩ := exists_moves_endsPlat hwL hconn y' t
  -- the frame with the same twists at its ends
  obtain ⟨wF, hbF, hwF, -, htopF⟩ := exists_platTop_eq_frameTops g
  have hℓF : (frameBands g).length = 2 * (g + g) := by simp [frameBands, length_legsList]; omega
  let x₀₀ := PureBraid.twists (productTwists g)
  let xF := MulAut.conjNormal (wordProd (σNat _) (wF ++ pairsLast g g n))⁻¹
      (PureBraidGroup.inclLE (endsLegs_le g g n) xT) *
    PureBraidGroup.inclLE (Nat.le_add_right _ _) x₀₀ *
    MulAut.conjNormal (wordProd (σNat _) (pairsLast g g n))⁻¹
      (PureBraidGroup.inclLE (endsLegs_le g g n) xB)
  have hrF : ∀ r : ↥(PureBraidGroup (2 * (g + g) + 2 * n)) →*
      ↥(PureBraidGroup (2 * (g + g) + 2 * n)),
      (∀ c b : Fin (2 * (g + g) + 2 * n), ∀ z : ↥(PureBraidGroup (2 * (g + g) + 2 * n)),
        (z : BraidGroup (2 * (g + g) + 2 * n)) = PureBraidGroup.A c b →
          r z = if 2 * (g + g) ≤ c.val ∨ 2 * (g + g) ≤ b.val then 1 else z) →
      r xF = r (PureBraidGroup.inclLE (Nat.le_add_right _ _) x₀₀) := fun r hr => by
    have h₁ := forget_conj_ends hwF xT hxT r hr
    have h₂ := forget_conj_ends (w := []) (by simp) xB hxB r hr
    rw [List.nil_append] at h₂
    simp only [xF, map_mul, h₁, h₂, one_mul, mul_one]
  obtain ⟨n', col, ψ₂, π₂, hcol, hframe⟩ := exists_moves_frame xF t fun r hr => by
    rw [hrF r hr, inclLE_productTwists, forget_frameLegsBraid _ _ r hr]
  have hψ₂ := hframe.isDoublings
  refine ⟨n', col, π₁ ∘ π₂, ψ₂.comp ψ₁, hcol, fun s t hst =>
    (hψ₁.comp hψ₂).infinitesimalClass_pureA hst.ne, fun k c X Rf X' hc hX hRf hX' => ?_⟩
  have hWR' : IsPath (pairSigns (g + m)) WR (pairSigns g) := hWR.isPath
  obtain ⟨WF, hWF, hWFp, hbodyF⟩ := hRf.exists_leafPlat
  rw [leafPlat_frame_eq hℓF col] at hbodyF
  have hlcs : ∀ {p q : ℕ} (f : ↥(PureBraidGroup p) →* ↥(PureBraidGroup q)) {d}, d ∈ pureLCS p k →
      f d ∈ pureLCS q k := fun f d hd =>
    Subgroup.lowerCentralSeries_mono _ le_top
      ((Subgroup.map_lowerCentralSeries ⊤ f _).le (Subgroup.mem_map_of_mem f hd))
  -- replacing split arcs
  have hsplit : ∀ Ψ : (ofList (pairSigns g) ⟶ ofList (pairSigns g)) → Set (CobordismClass g g),
      (∀ σ B E, SlotEq Ψ (linkedPair (cup true) (cap' true) σ B E) (clasp σ B E)) →
      (∀ e X, IsEventFamily Ψ fun A => X ◁ twistPowApp e A) →
      ∀ d, SlotEq Ψ (plug (cup true) (cap' true) d (capBody WR hWR'))
        (plug (cup true) (cap' true) (ψ₁ d) (framedPlat (s := pt true) (s' := pt false)
          (cap' true) (endBands g a) hℓ (platCups g a) (platTop g a wL hb) twistPowApp y' t)) := by
    intro Ψ hp hf d
    have h := (hhook Ψ hp d).slotEq_plug (cup true) (cap' true)
      (slotEq_gadgets_framedPlat (cup true) (cap' true) (endBands g a) hℓ (platCups g a)
        (platTop g a wL hb) twistPowApp hp hf y' t)
    refine (SlotEq.of_eq ?_).trans h
    rw [hbody, hy', plug, ← MonoidalCategory.whiskerLeft_comp_assoc]
  -- replacement up to one degree more
  have hpair : ∀ σ B E, SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g)
      (u := pairSigns g)) (linkedPair (cup true) (cap' true) σ B E) (clasp σ B E) := fun σ B E =>
    slotEq_presentedUpTo_of_presentsHom _ (presentsHom_linkedPair' σ B E)
  have hlin : ∀ {ℓ : ℕ} (L : List RibbonCat) (hℓ : L.length = ℓ)
      (ι : ofList (pairSigns g) ⟶ prodList L) (τ : prodList L ⟶ ofList (pairSigns g))
      (p : ℕ) (d : ↥(PureBraidGroup p)) (x x' : ↥(PureBraidGroup (ℓ + 2 * p))) (t : Fin p → ℤ),
      d ∈ pureLCS p k → PureBraid.SameLinking ℓ x x' →
      SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g))
        (plug (cup true) (cap' true) d (framedPlat (s := pt true) (s' := pt false) (cap' true) L
          hℓ ι τ twistPowApp x t))
        (plug (cup true) (cap' true) d (framedPlat (s := pt true) (s' := pt false) (cap' true) L
          hℓ ι τ twistPowApp x' t)) := by
    intro ℓ L hℓ ι τ p d x x' t hd h
    subst hℓ
    exact plug_leafPlat_linking (cup true) (cap' true) hpair (k := (k : ℕ))
      (fun _ _ hφ => slotEq_presentedUpTo_of_isDeepMap (by omega) hφ) hd _ ι τ
      (fun i => twistPowApp (t i))
      (fun _ X => isEventFamily_presentedUpTo_twistPowApp _ X) h
  have hθ : twistPowApp 0 (pt true) = 𝟙 (pt true) := twistPowApp_zero _
  obtain ⟨-, hL⟩ := slotEq_plug_of_leafMoves (cup true) (cap' true) (cup false)
    (snake_of_zigzag _ _ cup_false_cap'_true) (endBands g a) hℓ (platCups g a)
    (platTop g a wL hb) twistPowApp hpair hθ
    (fun e X => isEventFamily_presentedUpTo_twistPowApp e X)
    (fun p d => d ∈ pureLCS p k) (fun p d i hd => hlcs (PureBraid.doubleAt i) hd) (hlin _ hℓ _ _)
    (fun p d x t u v w e hd huv hwu hwv hleg => slotEq_plug_slide_endPairs hwL hb hℓ twistPowApp
      d t (fun x x' h => hlin _ hℓ _ _ p d x x' t hd h) x e huv hwu hwv (by
        obtain ⟨h₁, h₂, -⟩ := endPairs_lt huv
        omega))
    hends (ψ₁ c) (hlcs ψ₁ hc)
  obtain ⟨-, hF⟩ := slotEq_plug_of_leafMoves (cup true) (cap' true) (cup false)
    (snake_of_zigzag _ _ cup_false_cap'_true) (frameBands g) hℓF (frameEnds g) (frameTops g)
    twistPowApp hpair hθ (fun e X => isEventFamily_presentedUpTo_twistPowApp e X)
    (fun p d => d ∈ pureLCS p k) (fun p d i hd => hlcs (PureBraid.doubleAt i) hd) (hlin _ hℓF _ _)
    (slotEq_plug_slide_frame twistPowApp hℓF (hlin _ hℓF _ _)) hframe (ψ₁ c) (hlcs ψ₁ hc)
  obtain ⟨Xu, hXu⟩ := exists_isSlotCap (ψ₁ c)
    (Subgroup.lowerCentralSeries_antitone (S := ⊤) k.pos (hlcs ψ₁ hc))
  have hcaps : ∀ (i : Fin n) (b : ArcIndex g (g + n)),
      ReadsMap (twistPowApp (t i) (pt true) ▷ pt false ≫ cap' true) [(b, true), (b, false)] [] :=
    fun i b => by rw [twistPowApp_pt]; exact readsMap_twistedCap (t i) b
  obtain ⟨X'₁, hX'₁⟩ := exists_isSlotCap (1 : ↥(PureBraidGroup n')) (one_mem _)
  refine ykEquivalent_withCap_of_product (x := idClass g) hWR hWFp hX hX' hXu
    (xB := xB) (xT := xT) hcaps (V := platCups g a ≫ braidMap (endBands g a) hℓ x₀ ≫
      platTop g a wL hb)
    (V' := frameEnds g ≫ braidMap (frameBands g) hℓF x₀₀ ≫ frameTops g) ?_ ?_ ?_ ?_
  · refine presentsHom_hookedPart hWR hX₁ hR hℓ y' t x₀ ?_ fun r hr => ?_
    · simpa using hsplit _ (fun σ B E => presentsHom_linkedPair' σ B E)
        (fun e X => isEventFamily_twistPowApp e X) 1
    · have h₁ := forget_conj_ends hwL xT hxT r hr
      have h₂ := forget_conj_ends (w := []) (by simp) xB hxB r hr
      rw [List.nil_append] at h₂
      rw [hends.forget_eq r hr]
      simp only [map_mul, h₁, h₂, one_mul, mul_one]
  · refine presentsHom_hookedPart (n := n') hWFp hX'₁ (hRf.withCap_trivial hX'₁) hℓF
      ((show 2 * (g + n' + g) = 2 * (g + g) + 2 * n' by omega) ▸ frameLegsBraid col)
      (fun a => frameTwists col (Fin.natAdd g a)) x₀₀ ?_ fun r hr => ?_
    · exact SlotEq.of_eq (congrArg (plug (cup true) (cap' true) 1) hbodyF)
    · rw [inclLE_productTwists, forget_frameLegsBraid _ _ r hr]
  · refine (hsplit _ hpair (fun e X => isEventFamily_presentedUpTo_twistPowApp e X) c).trans
      (hL.trans (SlotEq.of_eq (congrArg _ ?_)))
    exact leafPlat_endsPlat hwL hb x₀ xB xT _
  · rw [MonoidHom.comp_apply] at hX'
    refine ((SlotEq.of_eq (congrArg (plug (cup true) (cap' true) _) hbodyF)).trans hF.symm).trans
      (SlotEq.of_eq (congrArg _ ?_))
    have h := leafPlat_endsPlat hwF hbF x₀₀ xB xT
      fun i => twistPowApp (t i) (pt true) ▷ pt false ≫ cap' true
    rw [htopF] at h
    exact h

end CylinderLie

end FiniteTypeFoundations

end
