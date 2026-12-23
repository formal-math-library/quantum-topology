/-
Forms under a renaming of the leaves.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.ArcCrossing
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.DeletedLeaves
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.LeafDoubling
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.RenamedUnits

/-!
# Forms under a renaming of the leaves

A braid of the first strands conjugated by a braid of arcs is plugged like the braid itself with
the arcs crossed, up to one step more in depth; the crossed arcs go into the plat, where the last
leaves are deleted.  So the form of such a braid at a family of places is that of the first braid
at the restricted places, modulo the next step.

## Main results

* `FiniteTypeFoundations.LinkedRings.slotEq_plug_conjNormal`: a conjugate plugged.
* `FiniteTypeFoundations.CylinderLie.forms_rename`: forms of renamed braids.
* `FiniteTypeFoundations.CylinderLie.hasLeafMap_rename`: restriction comes from a map of braids.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations

namespace LinkedRings

open Braid.BraidGroup (toPerm)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {Z T : C} (L : List C) {ℓ : ℕ} (hℓ : L.length = ℓ) (ι : Z ⟶ prodList L)
variable (τ : prodList L ⟶ T) (θ : ℤ → ∀ a : C, a ⟶ a)
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- **A conjugate plugged**: the arcs cross in the plat, up to one step more in depth. -/
theorem slotEq_plug_conjNormal {k : ℕ}
    (hdeep : ∀ (M : List C) f, IsDeepMap (k + 1) M f → SlotEq Ψ f (𝟙 _)) {n : ℕ}
    {c : ↥(PureBraidGroup n)} (hc : c ∈ pureLCS n k) (q : List (Fin (n - 1) × Bool))
    (x : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ) :
    SlotEq Ψ
      (plug η ev (MulAut.conjNormal (BraidGroup.mk n (FreeGroup.mk q)) c)
        (framedPlat ev L hℓ ι τ θ x t))
      (plug η ev c (framedPlat ev L hℓ ι τ θ
        (MulAut.conjNormal
          (BraidGroup.shiftHom ℓ le_rfl (BraidGroup.mk _ (FreeGroup.mk (legsWord q))))⁻¹ x)
        fun a => t (toPerm n (BraidGroup.mk n (FreeGroup.mk q)) a))) := by
  subst hℓ
  refine ((((slotEq_clasped_conj η ev hdeep hc q).whiskerLeft Z).comp_right _).comp_left _).trans
    (.of_eq ?_)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, framedPlat,
    crossArcs_leafPlat _ le_rfl q]
  rfl

end LinkedRings

namespace CylinderLie

open TangleB TangleB.RibbonCat LinkedRings PureBraid ChordDiagram
open ChordDiagram.DrinfeldKohnoLieAlgebra

variable {g : ℕ}

/-- The framings of restricted places are those of the leaves. -/
theorem frameTwists_restrict {n m : ℕ} (col : Fin m → LeafSite g m) (f : Fin n → Fin m)
    (a : Fin n) : frameTwists (fun a => (col (f a)).restrict f) (Fin.natAdd g a) =
      frameTwists col (Fin.natAdd g (f a)) := by
  simp only [frameTwists, Fin.addCases_right]
  rcases col (f a) with ⟨i, s⟩ | ⟨i, s⟩ | ⟨b, s⟩ | t <;> simp only [LeafSite.restrict]
  split_ifs <;> rfl

section Moves

variable (k : ℕ+) (hℓ : (frameBands g).length = 2 * (g + g))
  (hlin : ∀ (n : ℕ) (c : ↥(PureBraidGroup n)) (x y : ↥(PureBraidGroup (2 * (g + g) + 2 * n))) t,
    c ∈ pureLCS n k → SameLinking (2 * (g + g)) x y →
      SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g))
        (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
          (frameTops g) twistPowApp x t))
        (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
          (frameTops g) twistPowApp y t)))

include hlin in
/-- **Forms of renamed braids**: the form at the restricted places is that of the renamed braid,
modulo the next step. -/
theorem forms_rename {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T) {n m : ℕ}
    (col : Fin m → LeafSite g m) (hcol : IsFramePlaces col) (f : Fin n → Fin m)
    (hf : Function.Injective f) (h : n ≤ m) (β : BraidGroup m)
    (hβ : ∀ a, BraidGroup.toPerm m β (Fin.castLE h a) = f a) (c : ↥(PureBraidGroup n))
    (hc : c ∈ pureLCS n k) (u v : Cylinder g)
    (hu : IsFrameForm (fun a => (col (f a)).restrict f) ↑c u)
    (hv : IsFrameForm col ↑(renameAlong h β c) v) : T.rel ((k : ℕ) + 1) u v := by
  obtain ⟨p, rfl⟩ := BraidGroup.mk_surjective m β
  obtain ⟨q, rfl⟩ : ∃ q, FreeGroup.mk q = p := ⟨p.toWord, FreeGroup.mk_toWord⟩
  refine (hT.2 ⟨_, Nat.succ_pos _⟩ u v).2 (yEquivalent_of_slotEq_plug hu hv hℓ ?_)
  obtain ⟨r, hr⟩ := PureBraid.exists_dropLast (N := 2 * (g + g) + 2 * n)
    (M := 2 * (g + g) + 2 * m) (by omega)
  have hdeep : ∀ (M : List RibbonCat) F, IsDeepMap ((k : ℕ) + 1) M F →
      SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g)) F (𝟙 _) :=
    fun M F hF => slotEq_presentedUpTo_of_isDeepMap (Nat.succ_pos _) hF
  have hcm : PureBraidGroup.inclLE h c ∈ pureLCS m k :=
    Subgroup.map_mem_lowerCentralSeries _ le_top hc
  -- the arcs cross, then the last leaves go
  have h₁ := slotEq_plug_conjNormal (cup true) (cap' true) (frameBands g) hℓ (frameEnds g)
    (frameTops g) twistPowApp hdeep hcm q (two_mul_frame g m ▸ frameLegsBraid col)
    fun a => frameTwists col (Fin.natAdd g a)
  have h₂ := slotEq_plug_inclLE
    (Ψ := presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g))
    (cup true) (cap' true) (frameBands g) hℓ (frameEnds g) (frameTops g) twistPowApp
    (fun σ B F => slotEq_presentedUpTo_of_presentsHom _ (presentsHom_linkedPair' σ B F))
    (fun e X => isEventFamily_presentedUpTo_twistPowApp e X) twistPowApp_unit h c
    (MulAut.conjNormal (BraidGroup.shiftHom (2 * (g + g)) le_rfl
      (BraidGroup.mk _ (FreeGroup.mk (legsWord q))))⁻¹ (two_mul_frame g m ▸ frameLegsBraid col))
    (fun a => frameTwists col
      (Fin.natAdd g (BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk q)) a))) hr
  -- what remains differs by slides and linking
  have ht : (fun a : Fin n => frameTwists col
      (Fin.natAdd g (BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk q)) (Fin.castLE h a)))) =
      fun a => frameTwists (fun a => (col (f a)).restrict f) (Fin.natAdd g a) :=
    funext fun a => by rw [hβ, frameTwists_restrict]
  have hmoves := leafMoves_rename hcol hf h _ hβ _ (toPerm_legsWord q) le_rfl r hr
    fun a => frameTwists (fun a => (col (f a)).restrict f) (Fin.natAdd g a)
  have h₃ := (slotEq_plug_of_leafMoves (cup true) (cap' true) (cup false)
    (snake_of_zigzag _ _ cup_false_cap'_true) (frameBands g) hℓ (frameEnds g) (frameTops g)
    twistPowApp
    (fun σ B F => slotEq_presentedUpTo_of_presentsHom _ (presentsHom_linkedPair' σ B F))
    (twistPowApp_zero _) isEventFamily_presentedUpTo_twistPowApp
    (fun n c => c ∈ pureLCS n k) (fun _ c i hc => Subgroup.map_mem_lowerCentralSeries _ le_top hc)
    hlin (fun n c x t u v w e hc huv hu hv hw =>
      slotEq_plug_slide_frame twistPowApp hℓ (adm := fun n c => c ∈ pureLCS n k) hlin n c x t u v
        w e hc huv hu hv hw) hmoves c hc).2
  rw [ht] at h₂
  rw [MonoidHom.id_apply] at h₃
  exact ((h₁.trans h₂).trans h₃).symm

include hlin in
/-- **Restriction comes from a map of braids.** -/
theorem hasLeafMap_rename {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T) {n m : ℕ}
    (col : Fin m → LeafSite g m) (hcol : IsFramePlaces col) (f : Fin n → Fin m)
    (hf : Function.Injective f)
    (θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m)
    (hθ : ∀ p q, θ (genFamily ℚ p q) = genFamily ℚ (f p) (f q)) :
    HasLeafMap T k θ (fun a => (col (f a)).restrict f) col := by
  obtain ⟨h, β, hβ⟩ := exists_toPerm_extend hf
  refine ⟨renameAlong h β, fun s t hst => ?_, forms_rename k hℓ hlin hT col hcol f hf h β hβ⟩
  rw [infinitesimalClass_renameAlong hβ hst.ne, infinitesimalClass_pureA hst.ne,
    ← genFamily_of_ne ℚ hst.ne, hθ]

end Moves

end CylinderLie

end FiniteTypeFoundations

end
