/-
Composites of maps of homotopy bicategories that agree with an equivalence on 1-morphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedComposition
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product

/-!
# Composites of maps of marked spaces

If two maps of marked spaces compose to one that is an equivalence on the edges between two
marks, so is the composite of their functors.

* `HigherFusion.isEquivalence_homFunctor_comp`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {k : IsMarked σ} {k' : IsMarked σ'} {k'' : IsMarked σ''}
  (F : MarkMap k k') (G : MarkMap k' k'') (K : MarkMap k k'')

/-- An edge between marks, between equal marks. -/
def recastArr {a b a' b' : MarkedBicat k} (f : MarkedArr k a b) (ha : a.mark = a'.mark)
    (hb : b.mark = b'.mark) : MarkedArr k a' b' :=
  ⟨f.edge, f.start_eq.trans ha, f.end_eq.trans hb⟩

/-- Cells between points with equal arrows, after identities of names, are equal. -/
theorem arrow_injective_transport {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q p' q' : HoPoint hZ} (hp : p = p') (hq : q' = q) (f : p ⟶ q) (f' : p' ⟶ q')
    (h : HoPoint.arrow f = HoPoint.arrow f') : f = eqToHom hp ≫ f' ≫ eqToHom hq := by
  subst hp hq
  simpa using HoPoint.arrow_injective h

/-- If a composite of two maps of marked spaces is a third one that is an equivalence on the
edges between two marks, so is the composite of their functors. -/
theorem isEquivalence_homFunctor_comp (hs : F.space ≫ G.space = K.space) (a b : MarkedBicat k)
    (ha : (G.obj (F.obj a)).mark = (K.obj a).mark) (hb : (G.obj (F.obj b)).mark = (K.obj b).mark)
    [(K.homFunctor a b).IsEquivalence] :
    (F.homFunctor a b ⋙ G.homFunctor (F.obj a) (F.obj b)).IsEquivalence := by
  let C := F.homFunctor a b ⋙ G.homFunctor (F.obj a) (F.obj b)
  have e : ∀ f : a ⟶ b, (⟨(C.obj f).edge⟩ : HoPoint (k''.isPinned.segal 1)) =
      ⟨((K.homFunctor a b).obj f).edge⟩ := fun f =>
    congrArg HoPoint.mk (congrArg (fun φ => mapPoint φ f.edge) hs)
  have key : ∀ {f g : a ⟶ b} (φ : f ⟶ g), (C.map φ : (⟨(C.obj f).edge⟩ :
      HoPoint (k''.isPinned.segal 1)) ⟶ ⟨(C.obj g).edge⟩) =
        eqToHom (e f) ≫ (K.homFunctor a b).map φ ≫ eqToHom (e g).symm := fun {f g} φ => by
    refine arrow_injective_transport _ _ _ _ ?_
    change HoPoint.arrow (G.cell (F.cell φ)) = HoPoint.arrow (K.cell φ)
    refine (k'.isPinned.arrow_mapCell k''.isPinned G.space (F.cell φ)).trans ?_
    refine (congrArg (fun u => HoArrow.map _ u)
      (k.isPinned.arrow_mapCell k'.isPinned F.space φ)).trans ?_
    refine (HoArrow.map_map _ _ _).trans (Eq.trans ?_
      (k.isPinned.arrow_mapCell k''.isPinned K.space φ).symm)
    rw [← hs, NatTrans.comp_app]
  exact
    { faithful := ⟨fun {f g} φ ψ h => (K.homFunctor a b).map_injective <| by
        have h' := (key φ).symm.trans (h.trans (key ψ))
        exact (cancel_mono (eqToHom (e g).symm)).1 ((cancel_epi (eqToHom (e f))).1 h')⟩
      full := ⟨fun {f g} c => by
        obtain ⟨φ, hφ⟩ := (K.homFunctor a b).map_surjective
          (eqToHom (e f).symm ≫ c ≫ eqToHom (e g) :)
        refine ⟨φ, (key φ).trans ?_⟩
        rw [hφ]
        simp⟩
      essSurj := ⟨fun g => by
        let g' : K.obj a ⟶ K.obj b := recastArr g ha hb
        refine ⟨(K.homFunctor a b).objPreimage g', ⟨isoOfCell (eqToIso (e _) ≪≫ ?_)⟩⟩
        exact (BraidedDualizability.Reading.pointFunctor _ _).mapIso
          ((K.homFunctor a b).objObjPreimageIso g')⟩ }

end HigherFusion
