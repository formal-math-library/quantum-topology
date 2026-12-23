/-
The word of a class with a slot cap under it.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCap
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.WordFields

/-!
# The word of a class with a cap under it

A class with a cap under it, beside the product, is the composite of the word of the cap, a row
of clasps, and the word of the class, once the product is absorbed.

## Main results

* `FiniteTypeFoundations.exists_presentsHom_capUnder`: one morphism absorbs the product.
* `FiniteTypeFoundations.PresentsWord.withCap_eq`: the class is what any morphism presents that
  may replace that word above every morphism.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {g f m : ℕ}

/-- The word of a cap under the last arcs of a word, with the clasps between them. -/
def capUnder (f : ℕ) (Wx WR : List (Slab RibbonCat.sig)) (m : ℕ) : List (Slab RibbonCat.sig) :=
  (Wx ++ claspSlabs m).map (Slab.addLeft (pairSigns f)) ++ WR

/-- The word of a cap under a word is a path. -/
theorem isPath_capUnder {Wx WR : List (Slab RibbonCat.sig)}
    (hx : IsPath [] Wx (pairSigns m)) (hR : IsPath (pairSigns (f + m)) WR (pairSigns g)) :
    IsPath (pairSigns f) (capUnder f Wx WR m) (pairSigns g) := by
  have h := (hx.append (isPath_claspSlabs m)).addLeft (pairSigns f)
  rw [List.append_nil, ← pairSigns_add] at h
  exact h.append hR

/-- A word without strands below passes a word beside it. -/
theorem ofWord_absorb {a b : List Bool} {A B : List (Slab RibbonCat.sig)} (hA : IsPath a A a)
    (hB : IsPath [] B b)
    (h : IsPath a (A.map (Slab.addRight []) ++ B.map (Slab.addLeft a)) (a ++ b))
    (h' : IsPath a (B.map (Slab.addLeft a) ++ A.map (Slab.addRight b)) (a ++ b)) :
    ofWord _ h = ofWord _ h' := by
  suffices key : ∀ c, c = a ++ [] →
      ∀ (h : IsPath c (A.map (Slab.addRight []) ++ B.map (Slab.addLeft a)) (a ++ b))
        (h' : IsPath c (B.map (Slab.addLeft a) ++ A.map (Slab.addRight b)) (a ++ b)),
        ofWord _ h = ofWord _ h' from key a (List.append_nil a).symm h h'
  rintro c rfl h h'
  exact ofWord_interchange hA hB h h'

/-- **The product absorbed.**  One morphism of the bottom, which the classes above do not see,
makes every word of a cap under a word present the class with the cap under it. -/
theorem exists_presentsHom_capUnder (f : ℕ) :
    ∃ E : ofList (pairSigns f) ⟶ ofList (pairSigns f),
      (∀ {g : ℕ} {y : LagrangianClass g f} {T : ofList (pairSigns f) ⟶ ofList (pairSigns g)},
        PresentsHom T y.1 → PresentsHom (E ≫ T) y.1) ∧
      ∀ {g m : ℕ} {R : LagrangianClass g (f + m)} {X : LagrangianClass m 0}
        {WR Wx : List (Slab RibbonCat.sig)},
        PresentsWord (pairSigns (f + m)) (pairSigns g) WR R.1 →
        PresentsWord (pairSigns 0) (pairSigns m) Wx X.1 →
        ∀ hU : IsPath (pairSigns f) (capUnder f Wx WR m) (pairSigns g),
          PresentsHom (E ≫ ofWord _ hU) (withCap R X).1 := by
  obtain ⟨Wi, hWi⟩ := exists_presentsWord (idClass f)
  have hi := hWi.isPath
  have pA : IsPath (pairSigns f) (Wi ++ claspSlabs f) (pairSigns f) :=
    hi.append (isPath_claspSlabs f)
  refine ⟨ofWord _ pA, fun {g y T} hy => ?_, fun {g m R X WR Wx} hR hX hU => ?_⟩
  · obtain ⟨Wy, hy', rfl, hTy⟩ := hy
    have e : (LagrangianClass.comp y (idClass f)).1 = y.1 := CobordismClass.comp_identity y.1
    exact ⟨_, pA.append hy', ofWord_append pA hy', e ▸ hTy.comp (x := y) hWi⟩
  · have hx : IsPath [] Wx (pairSigns m) := hX.isPath
    have hw := hR.comp (hWi.tensor (x := idClass f) hX)
    have pB : IsPath [] (Wx ++ claspSlabs m) (pairSigns m) := hx.append (isPath_claspSlabs m)
    have p := pA.append hU
    refine ⟨_, p, ofWord_append pA hU, hw.congr p fun hW => ?_⟩
    have hord : Wx.map (Slab.addLeft (pairSigns f)) ++ Wi.map (Slab.addRight (pairSigns m)) ++
        claspSlabs (f + m) ++ WR = Wx.map (Slab.addLeft (pairSigns f)) ++
          ((Wi.map (Slab.addRight (pairSigns m)) ++
            (claspSlabs m).map (Slab.addLeft (pairSigns f))) ++
              ((claspSlabs f).map (Slab.addRight (pairSigns m)) ++ WR)) := by
      rw [claspSlabs_add]; simp only [List.append_assoc]
    have hsw : (Wi ++ claspSlabs f) ++ capUnder f Wx WR m =
        ((Wi ++ claspSlabs f).map (Slab.addRight []) ++
          (Wx ++ claspSlabs m).map (Slab.addLeft (pairSigns f))) ++ WR := by
      rw [Slab.addRight_nil, List.map_id, capUnder]; simp only [List.append_assoc]
    have hR' : IsPath (pairSigns f ++ pairSigns m) WR (pairSigns g) :=
      pairSigns_add f m ▸ hR.isPath
    have q₁ : IsPath (pairSigns f) (Wx.map (Slab.addLeft (pairSigns f)))
        (pairSigns f ++ pairSigns m) := by simpa using hx.addLeft (pairSigns f)
    have q₂ := hi.addRight (pairSigns m)
    have q₃ := (isPath_claspSlabs m).addLeft (pairSigns f)
    have q₄ := (isPath_claspSlabs f).addRight (pairSigns m)
    have qA : IsPath (pairSigns f ++ []) ((Wi ++ claspSlabs f).map (Slab.addRight []))
        (pairSigns f ++ []) := pA.addRight []
    have qB := pB.addLeft (pairSigns f)
    have qA' := pA.addRight (pairSigns m)
    have heB : (Wx ++ claspSlabs m).map (Slab.addLeft (pairSigns f)) ++
        (Wi ++ claspSlabs f).map (Slab.addRight (pairSigns m)) =
          Wx.map (Slab.addLeft (pairSigns f)) ++
            (((claspSlabs m).map (Slab.addLeft (pairSigns f)) ++
            Wi.map (Slab.addRight (pairSigns m))) ++
              (claspSlabs f).map (Slab.addRight (pairSigns m))) := by
      simp only [List.map_append, List.append_assoc]
    have qB' : IsPath (pairSigns f) ((Wx ++ claspSlabs m).map (Slab.addLeft (pairSigns f)))
        (pairSigns f ++ pairSigns m) := by simpa using qB
    have qAB : IsPath (pairSigns f) ((Wi ++ claspSlabs f).map (Slab.addRight []) ++
        (Wx ++ claspSlabs m).map (Slab.addLeft (pairSigns f))) (pairSigns f ++ pairSigns m) := by
      simpa using qA.append qB
    have hflip : ofWord _ qAB = ofWord _ (qB'.append qA') := ofWord_absorb pA pB qAB _
    calc ofWord _ hW
        = ofWord _ (q₁.append ((q₂.append q₃).append (q₄.append hR'))) := ofWord_congr hord _ _
      _ = ofWord _ (q₁.append (((q₃.append q₂).append q₄).append hR')) := by
        rw [ofWord_append q₁ ((q₂.append q₃).append (q₄.append hR')),
          ofWord_append (q₂.append q₃) (q₄.append hR'), ofWord_append q₄ hR',
          ofWord_interchange hi (isPath_claspSlabs m) (q₂.append q₃) (q₃.append q₂),
          ofWord_append q₁ (((q₃.append q₂).append q₄).append hR'),
          ofWord_append ((q₃.append q₂).append q₄) hR', ofWord_append (q₃.append q₂) q₄]
        simp only [Category.assoc]
      _ = ofWord _ ((qB'.append qA').append hR') :=
        ofWord_congr (by rw [heB]; simp only [List.append_assoc]) _ _
      _ = ofWord _ (qAB.append hR') := by
        rw [ofWord_append qAB hR', hflip, ← ofWord_append (qB'.append qA') hR']
      _ = ofWord _ p := (ofWord_congr hsw _ _).symm

/-- **The class with a cap under it.**  If `y` is presented by a morphism `T` that may replace
the word of the cap under that of `R` above every morphism, it is the class `R` with the cap. -/
theorem PresentsWord.withCap_eq {R : LagrangianClass g (f + m)} {X : LagrangianClass m 0}
    {WR Wx : List (Slab RibbonCat.sig)}
    (hR : PresentsWord (pairSigns (f + m)) (pairSigns g) WR R.1)
    (hX : PresentsWord (pairSigns 0) (pairSigns m) Wx X.1)
    {y : LagrangianClass g f} {T : ofList (pairSigns f) ⟶ ofList (pairSigns g)}
    (hy : PresentsHom T y.1)
    (hT : ∀ (hU : IsPath (pairSigns f) (capUnder f Wx WR m) (pairSigns g))
      (E : ofList (pairSigns f) ⟶ ofList (pairSigns f)) (z : CobordismClass g f),
      PresentsHom (E ≫ ofWord _ hU) z → PresentsHom (E ≫ T) z) :
    withCap R X = y := by
  obtain ⟨E, habs, hz⟩ := exists_presentsHom_capUnder f
  have hU := isPath_capUnder (hX.isPath : IsPath [] Wx (pairSigns m)) hR.isPath
  obtain ⟨W, h, e, hW⟩ := hT hU _ _ (hz hR hX hU)
  obtain ⟨W', h', e', hW'⟩ := habs hy
  exact Subtype.ext (hW.eq_of_ofWord_eq hW' fun _ _ => e.trans e'.symm)

end FiniteTypeFoundations

end
