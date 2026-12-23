import Canon.CobordismGeneral.Values.Proofs.Cap.Supplies
import Canon.CobordismGeneral.Values.Proofs.CapGood.Cells
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.MovedCap
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes

/-!
# Right sides of universal caps over lower halves

Let a theory on the lower half give the left sides of a universal cap.  A lower cap joined to the
carried cap of the dimension below is universal in every theory.  The right side of the cap, moved
back to the start of its path, is the cell of a reversed cap with the same top as the lower one.
Lower, universal and reversed cap then share their cells, so the reversed cap is universal: the
right side is in the components of the upper half.

## Main results

* `CobordismGeneral.Values.mk_mem_preimage_unitCorners_of_pairsForm`: lower caps are universal.
* `CobordismGeneral.Values.mk_mem_upperClasses_of_sides`: **the right sides of universal caps.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherCat.Bridge
  CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open CobordismGeneral.Slices (forgetLast)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **Lower caps are universal.**  When theories one dimension lower are pairs with a universal cap
`c`, every theory is universal on a cap joined by a path to the carried `c`. -/
theorem mk_mem_preimage_unitCorners_of_pairsForm (hC : IsSymmetricMonoidalComplete C)
    {O B N T : Local.Diagram (j + 2)} {v : O ⟶ N} {i : O ⟶ B} [Mono i] {a : N ⟶ T} {c : B ⟶ T}
    {hc : v ≫ a = i ≫ c} (q : cubePart j Local.pairCorner ⟶ B)
    (hP : IsPairsForm hc (Local.classesOver q
      (capClasses (Slices.isSymmetricMonoidalComplete_truncation hC))))
    {G : Local.Diagram (j + 3)} {φ : forgetLast (j + 2) ⋙ T ⟶ G}
    {lc : forgetLast (j + 2) ⋙ B ⟶ G}
    (H : (forgetLast (j + 2) ⋙ B) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ G)
    (h₀ : ∀ d, SSet.ι₀ ≫ H.app d = lc.app d)
    (h₁ : ∀ d, SSet.ι₁ ≫ H.app d = (Functor.whiskerLeft (forgetLast (j + 2)) c ≫ φ).app d)
    (f : G ⟶ Local.model C) :
    SSet.π₀.mk (mapSpace.ofHom ((Functor.whiskerLeft (forgetLast (j + 2)) q ≫ lc) ≫ f)) ∈
      SSet.mapπ₀ (readTruncated j Local.pairCorner (Local.model C)) ⁻¹'
        unitCorners (isSymmetricMonoidalComplete_truncatedTwo_model hC) := by
  have h := (hP.of_truncation_capClasses hC q).cap_mem (mapSpace.ofHom (φ ≫ f))
  rw [mapSpace.precomp_ofHom, Local.mk_mem_classesOver, mapSpace.precomp_ofHom] at h
  have e := mapSpace.π₀_mk_ofHom_comp_left (Functor.whiskerLeft (forgetLast (j + 2)) q)
    (mapSpace.π₀_mk_ofHom_comp_right (mapSpace.π₀_mk_ofHom_of_homotopy H h₀ h₁) f)
  rw [Category.assoc, e, Category.assoc]
  exact h

/-- **Right sides of universal caps over lower halves.**  Let `σL` and `σR` be the left sides and
the right side of the cap presented by `β`, let the theory `z` on the lower half give its left
sides along `l`, and let `lc` be a lower cap universal in every theory.  Let the first short edge
be the cell of `lc` along `l`, the second the cell `k` of the reversed cap, and let the start `v₀`
of the path of the boundary be `lc` on the top.  Then the right side is in the components of the
upper half. -/
theorem mk_mem_upperClasses_of_sides (hC : IsSymmetricMonoidalComplete C)
    (hthree : ∀ (fb : cubePart (j + 1) Local.pairCorner ⟶ Local.model C)
      (fl : forgetLast (j + 2) ⋙ cubePart j Local.pairCorner ⟶ Local.model C)
      (fu : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙ cubePart j Local.pairCorner ⟶
        Local.model C),
      SSet.π₀.mk (mapSpace.ofHom fb) ∈ capClasses hC →
      SSet.π₀.mk (mapSpace.ofHom fl) ∈
        SSet.mapπ₀ (readTruncated j Local.pairCorner (Local.model C)) ⁻¹'
          unitCorners (isSymmetricMonoidalComplete_truncatedTwo_model hC) →
      ((Local.model C).map (eqToHom (planarIndex j))).app (op ⦋0⦌) ((fb.app _).app (op ⦋0⦌)
          (((cubeUnit (j + 1) (Local.part Local.pairCorner).toDiagram).app _).app (op ⦋0⦌)
            firstEdgeElement)) =
        (fl.app _).app (op ⦋0⦌) (truncatedElement _ boxElement) →
      ((Local.model C).map (eqToHom (planarIndex j))).app (op ⦋0⦌) ((fb.app _).app (op ⦋0⦌)
          (((cubeUnit (j + 1) (Local.part Local.pairCorner).toDiagram).app _).app (op ⦋0⦌)
            secondEdgeElement)) =
        (fu.app _).app (op ⦋0⦌) (reversedElement _ boxElement) →
      (fu.app _).app (op ⦋0⦌) (reversedElement _ topElement) =
        (fl.app _).app (op ⦋0⦌) (truncatedElement _ topElement) →
      SSet.π₀.mk (mapSpace.ofHom fu) ∈
        SSet.mapπ₀ (Slices.truncationReading C
            (revIndex (Fin.last (j + 1)) ⋙ cubePart j Local.pairCorner)) ⁻¹'
          (SSet.mapπ₀ (revReading (Fin.last (j + 1))
              (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1) (cubePart j Local.pairCorner)) ⁻¹'
            capClasses (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
              (Slices.isSymmetricMonoidalComplete_truncation hC))))
    {O B E R : Local.Diagram (j + 2)} {i : O ⟶ B} {e : E ⟶ O} {ιE : E ⟶ R} {k : R ⟶ B} [Mono i]
    [Mono ιE] (sq : IsPushout e ιE i k)
    (q' : revIndex (Fin.last (j + 1)) ⋙ cubePart j Local.pairCorner ⟶ B)
    {U : Set (SSet.π₀ (mapSpace B
      (Local.model (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1))))}
    (hU : SSet.mapπ₀ (mapSpace.precomp q' _) ⁻¹'
      (SSet.mapπ₀ (revReading (Fin.last (j + 1))
          (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1) (cubePart j Local.pairCorner)) ⁻¹'
        capClasses (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
          (Slices.isSymmetricMonoidalComplete_truncation hC))) ⊆ U)
    {Hw : (forgetLast (j + 2) ⋙ E) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ overlapDiagram (j + 1)}
    {w : forgetLast (j + 2) ⋙ E ⟶ overlapDiagram (j + 1)}
    {Hv : (forgetLast (j + 2) ⋙ O) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ overlapDiagram (j + 1)}
    {v₀ vT : forgetLast (j + 2) ⋙ O ⟶ overlapDiagram (j + 1)}
    (hv₀ : ∀ d, SSet.ι₀ ≫ Hv.app d = v₀.app d) (hv₁ : ∀ d, SSet.ι₁ ≫ Hv.app d = vT.app d)
    (hHw : Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2)) e) _ ≫ Hv = Hw)
    (hw₀ : ∀ d, SSet.ι₀ ≫ Hw.app d = w.app d)
    (hev : Functor.whiskerLeft (forgetLast (j + 2)) e ≫ v₀ = w)
    {Bc L : Local.Diagram (j + 3)} (β : cubePart (j + 1) Local.pairCorner ⟶ Bc) {σL : L ⟶ Bc}
    {σR : forgetLast (j + 2) ⋙ R ⟶ Bc} {l : L ⟶ halfDiagram (j + 1) (-1)}
    {lc : forgetLast (j + 2) ⋙ cubePart j Local.pairCorner ⟶ halfDiagram (j + 1) (-1)}
    (hlow : ∀ f : halfDiagram (j + 1) (-1) ⟶ Local.model C,
      SSet.π₀.mk (mapSpace.ofHom (lc ≫ f)) ∈
        SSet.mapπ₀ (readTruncated j Local.pairCorner (Local.model C)) ⁻¹'
          unitCorners (isSymmetricMonoidalComplete_truncatedTwo_model hC))
    (hfirst : ∃ x, (σL.app _).app (op ⦋0⦌) x = (β.app _).app (op ⦋0⦌)
        (((cubeUnit (j + 1) (Local.part Local.pairCorner).toDiagram).app _).app (op ⦋0⦌)
          firstEdgeElement) ∧
      ((halfDiagram (j + 1) (-1)).map (eqToHom (planarIndex j))).app (op ⦋0⦌)
          ((l.app _).app (op ⦋0⦌) x) = (lc.app _).app (op ⦋0⦌) (truncatedElement _ boxElement))
    (hsecond : ∃ x, (σR.app _).app (op ⦋0⦌) x = (β.app _).app (op ⦋0⦌)
        (((cubeUnit (j + 1) (Local.part Local.pairCorner).toDiagram).app _).app (op ⦋0⦌)
          secondEdgeElement) ∧
      ((Functor.whiskerLeft (forgetLast (j + 2)) k).app _).app (op ⦋0⦌)
          (((forgetLast (j + 2) ⋙ R).map (eqToHom (planarIndex j))).app (op ⦋0⦌) x) =
        ((Functor.whiskerLeft (forgetLast (j + 2)) q').app _).app (op ⦋0⦌)
          (reversedElement _ boxElement))
    (htop : ∃ o, ((Functor.whiskerLeft (forgetLast (j + 2)) i).app _).app (op ⦋0⦌) o =
        ((Functor.whiskerLeft (forgetLast (j + 2)) q').app _).app (op ⦋0⦌)
          (reversedElement _ topElement) ∧
      (((v₀ ≫ Functor.whiskerLeft (forgetLast (j + 2))
          (Local.Sub.homOfLE (overlapSub_le (n := j + 1) (ε := -1)))).app _).app (op ⦋0⦌) o) =
        (lc.app _).app (op ⦋0⦌) (truncatedElement _ topElement))
    (z : (mapSpace (halfDiagram (j + 1) (-1)) (Local.model C)) _⦋0⦌)
    (b : (mapSpace Bc (Local.model C)) _⦋0⦌)
    (y : (pullback (mapSpace.precomp w (Local.model C))
      (sideRestriction C ιE) : SSet.{0}) _⦋0⦌)
    (hb : SSet.π₀.mk b ∈ presentedCaps hC β)
    (hbl : (mapSpace.precomp σL (Local.model C)).app (op ⦋0⦌) b =
      (mapSpace.precomp l (Local.model C)).app (op ⦋0⦌) z)
    (hfst : (pullback.fst (mapSpace.precomp w (Local.model C))
        (sideRestriction C ιE)).app (op ⦋0⦌) y =
      (restrictOverlap (j + 1) (-1) (Local.model C)).app (op ⦋0⦌) z)
    (hsnd : (pullback.snd (mapSpace.precomp w (Local.model C))
        (sideRestriction C ιE)).app (op ⦋0⦌) y =
      (mapSpace.precomp σR (Local.model C)).app (op ⦋0⦌) b) :
    SSet.π₀.mk y ∈ upperClasses sq vT Hw w U := by
  obtain ⟨fz, rfl⟩ := mapSpace.ofHom_surjective z
  obtain ⟨fb, rfl⟩ := mapSpace.ofHom_surjective b
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at hbl
  rw [restrictOverlap, mapSpace.precomp_ofHom] at hfst
  rw [mapSpace.precomp_ofHom] at hsnd
  replace hbl := mapSpace.ofHom_injective hbl
  let F := forgetLast (j + 2)
  let incl := Functor.whiskerLeft F (Local.Sub.homOfLE (overlapSub_le (n := j + 1) (ε := -1)))
  have hglue : Functor.whiskerLeft F e ≫ v₀ ≫ incl ≫ fz =
      Functor.whiskerLeft F ιE ≫ σR ≫ fb := by
    refine mapSpace.ofHom_injective ?_
    rw [← mapSpace.precomp_ofHom (Functor.whiskerLeft F ιE), ← hsnd,
      ← NatTrans.comp_app_apply, ← pullback.condition, NatTrans.comp_app_apply, hfst,
      mapSpace.precomp_ofHom, ← Category.assoc (Functor.whiskerLeft F e), hev]
  let bu : F ⋙ B ⟶ Local.model C :=
    (isPushout_forgetLast sq).desc (v₀ ≫ incl ≫ fz) (σR ≫ fb) hglue
  rw [mk_mem_upperClasses_iff_cap hC sq hv₀ hv₁ hHw hw₀ U y (mapSpace.ofHom bu)
    (by rw [mapSpace.precomp_ofHom, hfst, mapSpace.precomp_ofHom, IsPushout.inl_desc])
    (by rw [mapSpace.precomp_ofHom, hsnd, IsPushout.inr_desc])]
  refine hU (Set.mem_preimage.2 ?_)
  have hu := hthree (β ≫ fb) (lc ≫ fz) (Functor.whiskerLeft F q' ≫ bu) ?_ (hlow fz) ?_ ?_ ?_
  · rw [Set.mem_preimage, ← mapSpace.precomp_ofHom, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      Slices.precomp_truncationReading, NatTrans.comp_app_apply, ← SSet.mapπ₀_mk] at hu
    exact hu
  · rw [presentedCaps, Set.mem_preimage, SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hb
    exact hb
  · obtain ⟨x, hx, hl⟩ := hfirst
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [← hx, ← hl, ← NatTrans.comp_app_apply (σL.app _) (fb.app _), ← NatTrans.comp_app, hbl,
      NatTrans.comp_app, NatTrans.comp_app_apply, ← NatTrans.comp_app_apply (fz.app _),
      ← fz.naturality, NatTrans.comp_app_apply]
  · obtain ⟨x, hx, hk⟩ := hsecond
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [← hx, ← hk, ← NatTrans.comp_app_apply ((Functor.whiskerLeft F k).app _) (bu.app _),
      ← NatTrans.comp_app, IsPushout.inr_desc, NatTrans.comp_app, NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply (fb.app _), ← fb.naturality, NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply ((forgetLast (j + 2) ⋙ R).map _), σR.naturality,
      NatTrans.comp_app_apply]
  · obtain ⟨o, ho, hl⟩ := htop
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [← ho, ← hl, ← NatTrans.comp_app_apply ((Functor.whiskerLeft F i).app _) (bu.app _),
      ← NatTrans.comp_app, IsPushout.inl_desc]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rfl

end CobordismGeneral.Values
