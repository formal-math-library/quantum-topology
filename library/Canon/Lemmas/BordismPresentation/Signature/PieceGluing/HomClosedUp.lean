/-
The closed-up surface of a composite of two 1-morphisms.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.GluingAssoc

/-!
# The closed-up surface of a composite

For 1-morphisms `f : A → B` and `g : B → C` and a gluing `S` of their surfaces, the closed-up
surfaces of `f`, of `g` and of `S` are three surfaces with boundary `B`, glued in pairs: the part
`U` of the closed-up surface of `f` off the bounding surface of `B`, that part `V` for `g`, and
the bounding surface of `B`.

## Main results

* `BordismB.CSig.exists_closedUp_composite`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)

/-- **The closed-up surface of a composite**: the closed-up surface of `f` is `U` and the bounding
surface of `B` reversed, that of `g` the bounding surface of `B` and `V`, and a closed-up surface
of the glued surface is `U` and `V`; the bounding surfaces of the outer ends and the two surfaces
lie in them alike. -/
theorem exists_closedUp_composite {A B C : Obj} (f : Hom A B) (g : Hom B C)
    {S : BordismB A.manifold C.manifold} {a₁ : f.bordism.carrier → S.carrier}
    {a₂ : g.bordism.carrier → S.carrier} (hS : IsGluing f.bordism g.bordism S a₁ a₂) :
    ∃ (K : BordismB (empty 1) (empty 1)) (iIn : A.bounding.carrier → K.carrier)
      (iS : S.carrier → K.carrier) (iOut : C.bounding.reverse.carrier → K.carrier)
      (U : BordismB (empty 1) B.manifold) (V : BordismB B.manifold (empty 1))
      (uA : U.carrier → f.closed.carrier) (vB : V.carrier → g.closed.carrier)
      (u : U.carrier → K.carrier) (v : V.carrier → K.carrier),
      IsClosedUpSurface A.bounding S C.bounding K iIn iS iOut ∧
      IsGluing U B.bounding.reverse f.closed uA f.inclOut ∧
      IsGluing B.bounding V g.closed g.inclIn vB ∧ IsGluing U V K u v ∧
      (∀ p, ∃ w, f.inclIn p = uA w ∧ iIn p = u w) ∧
      (∀ p, ∃ w, f.inclBordism p = uA w ∧ iS (a₁ p) = u w) ∧
      (∀ p, ∃ w, g.inclBordism p = vB w ∧ iS (a₂ p) = v w) ∧
      (∀ p, ∃ w, g.inclOut p = vB w ∧ iOut p = v w) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × B.manifold.carrier, p.1.1 0 < ε →
        uA (U.outCollar p) = f.inclBordism (f.bordism.outCollar p) ∧
        u (U.outCollar p) = iS (a₁ (f.bordism.outCollar p)) ∧
        vB (V.inCollar p) = g.inclBordism (g.bordism.inCollar p) ∧
        v (V.inCollar p) = iS (a₂ (g.bordism.inCollar p)) := by
  obtain ⟨Gf, af₁, af₂, cf, hGf, hCf, hfIn, hfS⟩ := f.isClosedUp
  obtain ⟨Gg, bg₁, bg₂, cg, hGg, hCg, hgIn, hgS⟩ := g.isClosedUp
  have hZ := isGluing_glue Gf g.bordism
  obtain ⟨K, c, iOut, hC⟩ := exists_isGluing (glue Gf g.bordism) C.bounding.reverse
  have hH := isGluing_glue g.bordism C.bounding.reverse
  obtain ⟨δ, hδ, hU⟩ := hGf.exists_outCollar
  obtain ⟨δ', hδ', hV⟩ := hH.exists_inCollar
  refine ⟨K, c ∘ glueInl Gf g.bordism ∘ af₁,
    c ∘ hS.desc (glueInl Gf g.bordism ∘ af₂) (glueInr Gf g.bordism), iOut, Gf,
    glue g.bordism C.bounding.reverse, cf, hH.desc (cg ∘ bg₂) g.inclOut,
    c ∘ glueInl Gf g.bordism, hH.desc (c ∘ glueInr Gf g.bordism) iOut,
    ⟨glue Gf g.bordism, _, _, c, hGf.assoc hS hZ, hC, rfl, rfl⟩, hCf,
    by rw [hgIn]; exact hGg.assoc hH hCg, hZ.assoc hH hC, fun p => ⟨af₁ p, ?_, rfl⟩,
    fun p => ⟨af₂ p, ?_, ?_⟩, fun p => ⟨glueInl _ _ p, ?_, ?_⟩,
    fun p => ⟨glueInr _ _ p, ?_, ?_⟩, min δ δ', lt_min hδ hδ', fun p hp => ?_⟩
  · rw [hfIn]; rfl
  · rw [hfS]; rfl
  · exact congrArg c (hS.desc_left _ _ p)
  · rw [hgS]; exact (hH.desc_left _ _ p).symm
  · exact (congrArg c (hS.desc_right (IsGluing.assoc_compat hGf hZ) p)).trans
      (hH.desc_left (c ∘ glueInr Gf g.bordism) iOut p).symm
  · exact (hH.desc_right (IsGluing.assoc_compat hGg hCg) p).symm
  · exact (hH.desc_right (IsGluing.assoc_compat hZ hC) p).symm
  · have hu := hU p (hp.trans_le (min_le_left _ _))
    have hv := hV p (hp.trans_le (min_le_right _ _))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfS, ← hu]; rfl
    · rw [← hu]
      exact (congrArg c (hS.desc_left (glueInl Gf g.bordism ∘ af₂) (glueInr Gf g.bordism)
        (f.bordism.outCollar p))).symm
    · rw [hgS, ← hv]; exact hH.desc_left _ _ _
    · rw [← hv]
      exact (hH.desc_left _ _ _).trans
        (congrArg c (hS.desc_right (IsGluing.assoc_compat hGf hZ) _)).symm

end BordismB.CSig

end
