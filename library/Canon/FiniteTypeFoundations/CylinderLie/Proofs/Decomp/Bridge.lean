/-
Classes with a slot cap under them as plugs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Plat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WithCapBands

/-!
# Plugs and classes with a cap under them

The word of a class `R` read on the last arcs, with the slot cap of a pure braid plugged in,
presents `R` with the cap under it, after one morphism of the bottom.  So plugs which present the
same classes up to `Y_k`-equivalence in every slot give equivalent classes.

## Main definitions

* `FiniteTypeFoundations.capBody`: a morphism of the word of `R` on the last arcs.

## Main results

* `FiniteTypeFoundations.exists_presentsHom_plug`, `FiniteTypeFoundations.withCap_plug_congr`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

variable {g f m : ℕ}

/-- The morphism of a word from the pairs `f + m`, on the bottom arcs and the last `m`. -/
def capBody (WR : List (Slab RibbonCat.sig))
    (hW : IsPath (pairSigns (f + m)) WR (pairSigns g)) :
    ofList (pairSigns f) ⊗ arcsObj (pt true) (pt false) m ⟶ ofList (pairSigns g) :=
  ofList (pairSigns f) ◁ (arcsIso m).hom ≫
    eqToHom (congrArg ofList (pairSigns_add f m).symm) ≫ ofWord WR hW

/-- **The plug is the class with the cap**, after one morphism of the bottom. -/
theorem exists_presentsHom_plug (f : ℕ) :
    ∃ E : ofList (pairSigns f) ⟶ ofList (pairSigns f),
      (∀ {g : ℕ} {y : LagrangianClass g f} {T : ofList (pairSigns f) ⟶ ofList (pairSigns g)},
        PresentsHom T y.1 → PresentsHom (E ≫ T) y.1) ∧
      ∀ {g m : ℕ} {R : LagrangianClass g (f + m)} {X : LagrangianClass m 0}
        {WR : List (Slab RibbonCat.sig)} {c : ↥(PureBraidGroup m)},
        PresentsWord (pairSigns (f + m)) (pairSigns g) WR R.1 → IsSlotCap ↑c X →
        ∀ hW : IsPath (pairSigns (f + m)) WR (pairSigns g),
          PresentsHom (E ≫ plug (cup true) (cap' true) c (capBody WR hW)) (withCap R X).1 := by
  obtain ⟨E, habs, hE⟩ := exists_presentsHom_capUnder f
  refine ⟨E, habs, fun {g m R X WR c} hR hX hW => ?_⟩
  obtain ⟨u, hu, hX⟩ := hX
  rw [IsPlatClass, ← capWord, platSlabs_zero] at hX
  have hu' : BraidGroup.mk m (FreeGroup.mk u) ∈ PureBraidGroup m := hu ▸ c.2
  have pq : IsPath [] (cupSlabs m ++ crossingSlabs (capWord u) (pairSigns m) ++ claspSlabs m)
      (pairSigns m) := (isPath_capWord hu').append (isPath_claspSlabs m)
  have p := pq.addLeft (pairSigns f)
  have c₀ : IsPath (S := RibbonCat.sig) (pairSigns f) [] (pairSigns f ++ []) :=
    (List.append_nil _).symm
  have c₁ : IsPath (S := RibbonCat.sig) (pairSigns f ++ pairSigns m) [] (pairSigns (f + m)) :=
    (pairSigns_add f m).symm
  have hU := isPath_capUnder (isPath_capWord hu') hW
  have h := hE hR hX hU
  have e : ofWord _ hU = plug (cup true) (cap' true) c (capBody WR hW) := by
    refine (ofWord_congr (by simp [capUnder]) hU (((c₀.append p).append c₁).append hW)).trans ?_
    rw [ofWord_append ((c₀.append p).append c₁) hW, ofWord_append (c₀.append p) c₁,
      ofWord_append c₀ p, ofWord_map_addLeft _ pq p,
      ofWord_nil_eqToHom (pairSigns_add f m).symm c₁,
      show ofWord [] c₀ = (ρ_ (ofList (pairSigns f))).inv from rfl]
    erw [ofWord_capWord_claspSlabs hu' pq]
    have hb : braidMap (List.replicate m (pt true)) List.length_replicate c =
        wordMap (positions u) (List.replicate m (pt true)) := by
      rw [show c = ⟨_, hu'⟩ from Subtype.ext hu.symm, braidMap, bandsHom_mk]
    have key : ∀ {Z A B T : RibbonCat} (r : Z ⟶ Z ⊗ 𝟙_ RibbonCat) (q : 𝟙_ RibbonCat ⟶ A)
        (I : A ⟶ B) {Y : RibbonCat} (d : Z ⊗ B ⟶ Y) (w : Y ⟶ T),
        ((r ≫ Z ◁ (q ≫ I)) ≫ d) ≫ w = r ≫ Z ◁ q ≫ Z ◁ I ≫ d ≫ w := by simp
    rw [plug, capBody, clasped, hb]
    exact key _ _ _ _ _
  exact e ▸ h

/-- **Equivalent plugs give equivalent classes.** -/
theorem withCap_plug_congr {k m' : ℕ} {R : LagrangianClass g (f + m)}
    {R' : LagrangianClass g (f + m')} {X : LagrangianClass m 0} {X' : LagrangianClass m' 0}
    {WR WR' : List (Slab RibbonCat.sig)} {c : ↥(PureBraidGroup m)} {c' : ↥(PureBraidGroup m')}
    (hR : PresentsWord (pairSigns (f + m)) (pairSigns g) WR R.1)
    (hR' : PresentsWord (pairSigns (f + m')) (pairSigns g) WR' R'.1)
    (hX : IsSlotCap ↑c X) (hX' : IsSlotCap ↑c' X')
    (h : ∀ (hW : IsPath (pairSigns (f + m)) WR (pairSigns g))
        (hW' : IsPath (pairSigns (f + m')) WR' (pairSigns g))
        (E : ofList (pairSigns f) ⟶ ofList (pairSigns f)),
      presentedUpTo g f k (E ≫ plug (cup true) (cap' true) c (capBody WR hW)) =
        presentedUpTo g f k (E ≫ plug (cup true) (cap' true) c' (capBody WR' hW'))) :
    YkEquivalent k (withCap R X).1 (withCap R' X').1 := by
  obtain ⟨E, -, hE⟩ := exists_presentsHom_plug f
  have hm : (withCap R X).1 ∈ presentedUpTo g f k
      (E ≫ plug (cup true) (cap' true) c (capBody WR hR.isPath)) :=
    ⟨_, hE hR hX hR.isPath, Relation.EqvGen.refl _⟩
  rw [h hR.isPath hR'.isPath E] at hm
  obtain ⟨b, ⟨W, hW, e, hb⟩, hk⟩ := hm
  obtain ⟨W', hW', e', hb'⟩ := hE hR' hX' hR'.isPath
  exact (hb.eq_of_ofWord_eq hb' fun _ _ => e.trans e'.symm) ▸ hk

end FiniteTypeFoundations

end
