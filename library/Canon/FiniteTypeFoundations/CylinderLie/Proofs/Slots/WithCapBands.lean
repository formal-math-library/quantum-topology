/-
A class with a slot cap under it, the braid read on the bands that the cap hooks.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.CapArcs
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WithCapWord

/-!
# Slot caps inserted on bands

When the last bottom arcs of a class hook bands, the class with the slot cap of a braid under it
is presented by the word with the braid on these bands.

## Main results

* `FiniteTypeFoundations.IsPlatClass.withCap_eq_of_hookMany`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The empty word between equal sign words is the equality. -/
theorem ofWord_nil_eqToHom {v w : List Bool} (e : v = w) (h : IsPath v [] w) :
    ofWord [] h = eqToHom (congrArg ofList e) := by
  subst e; rfl

/-- **A braid in a cap goes to the bands which the arcs over the cap hook.**  If the word of `R`
with any arcs under its last bottom arcs is, between `a` and `b`, these arcs hooked on the bands
`P`, then `R` with the slot cap of the braid of `w` is what the braid on the bands presents. -/
theorem IsSlotCap.withCap_eq_of_hookMany {P : List RibbonCat}
    {R : LagrangianClass g (f + P.length)} {X : LagrangianClass P.length 0}
    {WR : List (Slab RibbonCat.sig)}
    (hR : PresentsWord (pairSigns (f + P.length)) (pairSigns g) WR R.1)
    {w : List (Fin (P.length - 1) × Bool)}
    (hw : BraidGroup.mk P.length (FreeGroup.mk w) ∈ PureBraidGroup P.length)
    (hX : IsSlotCap (BraidGroup.mk P.length (FreeGroup.mk w)) X)
    (hW : IsPath (pairSigns (f + P.length)) WR (pairSigns g)) {L Q : RibbonCat}
    {a : ofList (pairSigns f) ⟶ (L ⊗ prodList P) ⊗ Q}
    {b : (L ⊗ prodList P) ⊗ Q ⟶ ofList (pairSigns g)}
    (hfac : ∀ q : 𝟙_ RibbonCat ⟶ arcsObj (pt true) (pt false) P.length,
      ((ρ_ (ofList (pairSigns f))).inv ≫
          ofList (pairSigns f) ◁ (q ≫ (arcsIso P.length).hom) ≫
            eqToHom (congrArg ofList (pairSigns_add f P.length).symm)) ≫ ofWord WR hW =
        a ≫ (L ◁ ((λ_ (prodList P)).inv ≫ q ▷ prodList P ≫ hookMany (cap' true) P)) ▷ Q ≫ b)
    {y : LagrangianClass g f}
    (hy : PresentsHom (a ≫ (L ◁ wordMap (positions w) P) ▷ Q ≫ b) y.1) :
    withCap R X = y := by
  obtain ⟨u, hu, hX⟩ := hX
  rw [IsPlatClass, ← capWord, platSlabs_zero] at hX
  have hu' : BraidGroup.mk P.length (FreeGroup.mk u) ∈ PureBraidGroup P.length := hu ▸ hw
  have hXw := hX.congr (isPath_capWord hw) fun h => ofWord_capWord_congr hu' hu h _
  refine PresentsWord.withCap_eq hR hXw hy fun hU E z hz => ?_
  have pq : IsPath [] (cupSlabs P.length ++ crossingSlabs (capWord w) (pairSigns P.length) ++
      claspSlabs P.length) (pairSigns P.length) :=
    (isPath_capWord hw).append (isPath_claspSlabs P.length)
  have p := pq.addLeft (pairSigns f)
  have c₀ : IsPath (S := RibbonCat.sig) (pairSigns f) [] (pairSigns f ++ []) :=
    (List.append_nil _).symm
  have c₁ : IsPath (S := RibbonCat.sig) (pairSigns f ++ pairSigns P.length) []
      (pairSigns (f + P.length)) := (pairSigns_add f P.length).symm
  have hword : ofWord _ hU = ((ρ_ (ofList (pairSigns f))).inv ≫
      ofList (pairSigns f) ◁ ofWord _ pq ≫
        eqToHom (congrArg ofList (pairSigns_add f P.length).symm)) ≫ ofWord WR hW := by
    refine (ofWord_congr (by simp [capUnder]) hU (((c₀.append p).append c₁).append hW)).trans ?_
    rw [ofWord_append ((c₀.append p).append c₁) hW, ofWord_append (c₀.append p) c₁,
      ofWord_append c₀ p, ofWord_map_addLeft _ pq p,
      ofWord_nil_eqToHom (pairSigns_add f P.length).symm c₁,
      show ofWord [] c₀ = (ρ_ (ofList (pairSigns f))).inv from rfl]
    exact congrArg (· ≫ _) (Category.assoc _ _ _)
  rw [hword] at hz
  erw [ofWord_capWord_claspSlabs hw pq, hfac] at hz
  have hs := wordArcs_claspHookMany (cup true) (cap' true)
    (Ψ := fun φ : ofList (pairSigns f) ⟶ ofList (pairSigns g) =>
      {x : CobordismClass g f | PresentsHom φ x}) presentsHom_linkedPair'
    (ws := positions w) P (permuteBy_positions_of_mem hw List.length_range)
  have key := hs L Q (E ≫ a) b
  simp only [Category.assoc] at key
  exact (Set.ext_iff.1 key z).1 hz

end FiniteTypeFoundations

end
