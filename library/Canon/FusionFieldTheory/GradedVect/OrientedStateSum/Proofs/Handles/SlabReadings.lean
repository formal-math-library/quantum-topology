/-
The readings of a slab with two circles in a hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutEdgeReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.FoldSlab
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PairLabels

/-!
# The readings of a slab with two circles

In a hub of labels of pairs, marks whose two projections are the label of a circle or the unit
are read in bimodule functors, the fold of pairs giving the functor of pairs of the slab: the
reading of the fold of a 1-morphism is, naturally, the functor of the readings of its projections.

* `FusionFieldTheory.Handles.exists_iso_conj_of_component`: readings through transfers of edges.
* `FusionFieldTheory.Handles.exists_slabReadings`: **the readings and the functor of pairs.**
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable (pt HomTransfer)
open FusionFieldTheory.Boundary (cellsMarkMap)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The classes of labels of two circles are pairs of classes of labels of one. -/
theorem isEquivalence_prod'_segal (hA : IsSymmetricMonoidal A)
    (hC : ∀ m, IsCompleteNFoldSegal (A.obj m)) (e : (A.obj (0 : ℕ)).Obj) :
    ((hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 1)))).IsEquivalence :=
  Core.isEquivalence_prod'_map ((hC _).1.homSpace _ _) ((hC _).1.homSpace _ _)
    ((hC _).1.homSpace _ _) _ _ fun K => isWeakEquivalence_lift_of_pi_lift
      (fun β => (labelHubMap e (SegalGamma.segalMorphism 2 β)).app K)
      ((IsSymmetricMonoidal.loopGamma (n := 2) (k := 1) hA e).2 2 K)

section Component

variable {B B' : NUpleSimplicialSpace.{0} 2} (hB : IsCompleteNFoldSegal B)
  (hB' : IsCompleteNFoldSegal B') (Θ' : B ⟶ B') (hΘ' : ∀ K, IsWeakEquivalence (Θ'.app K))
  {Y' : SimplicialObject (SimplicialObject SSet.{0})} {hr' : ∀ a, IsSegalSpace (Y'.obj a)}
  {hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)} (ψ' : Y' ⟶ B'.cells 1)

include hΘ' in
/-- **Readings through transfers of edges in the component of an arrow.** If a transfer takes `s`
to a conjugate of an arrow, a reading through it reads an edge in the component of the image of
that arrow as `s` between invertible 1-morphisms. -/
theorem exists_iso_conj_of_component {T : Type*} [Bicategory T] {κ : Type} {q : κ → T}
    {x : κ → B.Obj} (Ψ : HomTransfer q fun b => pt hB (x b)) {ι : Type} {f : ι → κ}
    {a : ι → MarkedBicat (isMarked_pinned hr' hc')} (E : HomReading a fun i => q (f i))
    (δ : ∀ i, Equivalence ((cellsMarkMap hB hB' Θ').pseudofunctor.obj (pt hB (x (f i))))
      ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj (a i)))
    (hE : ∀ i j, Nonempty (E.hom i j ⋙ (HomReading.ofTransfer Ψ f).hom i j ⋙
        (cellsMarkMap hB hB' Θ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
      (markMapToHub hB' hr' hc' ψ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
        HomReading.conjFunctor (δ i) (δ j)))
    {i j : ι} (g : a i ⟶ a j) (s : q (f i) ⟶ q (f j)) {y y' : B.Obj} (w : (B.homSpace y y').Obj)
    (hw : IsConjugate ((Ψ.equiv (f i) (f j)).functor.obj s) (Colour.arr hB w))
    (z : (B'.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
    (hg : SSet.π₀.mk (mapPoint ψ' (mapPoint (pinnedι Y') g.edge)) = edgePlace z)
    (hz : SSet.π₀.mk z = SSet.π₀.mk ((Θ'.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app
      (op ⦋0⦌) (((TCPresentation.homSpaceArrow B y y').app (op (zeroIndex 1))).app (op ⦋0⦌) w))) :
    ∃ (u : q (f i) ⟶ q (f i)) (v : q (f j) ⟶ q (f j)),
      CobordismLow.DimensionTwo.DualPart.IsInvertible u ∧
        CobordismLow.DimensionTwo.DualPart.IsInvertible v ∧
        Nonempty ((E.hom i j).obj g ≅ u ≫ s ≫ v) := by
  let I := (HomReading.ofTransfer Ψ f).trans
    (HomReading.ofPseudofunctor (cellsMarkMap hB hB' Θ').pseudofunctor fun i => pt hB (x (f i)))
  have : ∀ i j, (I.hom i j).IsEquivalence := fun i j =>
    have : ((cellsMarkMap hB hB' Θ').pseudofunctor.toPrelaxFunctor.mapFunctor
        (pt hB (x (f i))) (pt hB (x (f j)))).IsEquivalence :=
      isEquivalence_homFunctor_of_isWeakEquivalence
      (fun a => hB.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hB.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      (fun a => hB'.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hB'.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      (ψ := HigherCat.Bridge.cellsMap 1 Θ') (fun _ _ => hΘ' _) (pt hB (x (f i))) (pt hB (x (f j)))
    Functor.isEquivalence_trans ((HomReading.ofTransfer Ψ f).hom i j)
      ((cellsMarkMap hB hB' Θ').pseudofunctor.toPrelaxFunctor.mapFunctor
        (pt hB (x (f i))) (pt hB (x (f j))))
  have hconj : IsConjugate
      (((markMapToHub hB' hr' hc' ψ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _).obj g)
      ((I.hom i j).obj s) :=
    IsConjugate.trans (TwoDim.exists_conj_of_π₀_pinnedι_eq
      (hrows := fun a => hB'.1.1.isSegalSpace_cells_row (by omega) a)
      (hcols := fun b => hB'.1.1.isSegalSpace_cells_column one_pos (by omega) b) _ _
      (((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinnedMap ψ' g.edge)).trans hg).trans
        ((π₀_mk_app_eq _ hz).trans
          (congrArg SSet.π₀.mk (mapPoint_pinnedι_arr_image hB Θ' w).symm))))
      (hw.map (cellsMarkMap hB hB' Θ').pseudofunctor).symm
  obtain ⟨p, q, hp, hq, ⟨k⟩⟩ := hconj
  exact I.exists_iso_conj_of_image E _ δ hE g s hp hq k

end Component

variable (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj}
  (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  (L : FinBimodCat k (vect k) (vect k) →
    ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
  (hL : ∀ M, L M ≍ P.one M) {Q Q₂ : FinBimodCat k (vect k) (vect k)} (c : Composite Q Q Q₂)
  {V' B' : NUpleSimplicialSpace.{0} 2} (hV' : IsCompleteNFoldSegal V')
  (hB' : IsCompleteNFoldSegal B')
  (Θ : (A.obj (2 : ℕ)).homSpace (gammaBase A e (2 : ℕ)) (gammaBase A e (2 : ℕ)) ⟶ V')
  (Θ' : (A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ)) ⟶ B')
  (hΘ : ∀ K, IsWeakEquivalence (Θ.app K)) (hΘ' : ∀ K, IsWeakEquivalence (Θ'.app K))
  {χ : Fin 2 → (V' ⟶ B')} {χm : V' ⟶ B'}
  (hχ : ∀ β, labelHubMap e (SegalGamma.segalMorphism 2 β) ≫ Θ' = Θ ≫ χ β)
  (hχm : labelHubMap e SegalGamma.fold ≫ Θ' = Θ ≫ χm)
  {Y Y' : SimplicialObject (SimplicialObject SSet.{0})} {hr : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {hr' : ∀ a, IsSegalSpace (Y'.obj a)}
  {hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)} (ψ : Y ⟶ V'.cells 1)
  (ψ' : Y' ⟶ B'.cells 1) {g : Fin 2 → (Y ⟶ Y')} {gm : Y ⟶ Y'}
  (hg : ∀ β, g β ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 (χ β))
  (hgm : gm ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 χm)
  {ι : Type} (a : ι → MarkedBicat (isMarked_pinned hr hc)) {f : ι → Bool}
  (hf : Function.Surjective f)

include hobj hL hV' hΘ hΘ' hχ hχm hg hgm hf in
/-- **The readings of a slab with two circles.** The fold of pairs gives functors of pairs which
commute with composition, take pairs to induced functors and have scalar endomorphisms at the
unit, and readings at the marks for which they take the readings of the two projections of a
1-morphism to that of its fold, naturally. -/
theorem exists_slabReadings
    (hM : ∀ i β, Nonempty (Bicategory.Equivalence
      ((cellsMarkMap (isCompleteNFoldSegal_homSpace P.complete _ _) hB' Θ').pseudofunctor.obj
        (pt (isCompleteNFoldSegal_homSpace P.complete _ _)
          (L (cond (f i) Q (regular (vect k))))))
      ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj
        ((pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i))))) :
    ∃ (N : ∀ i j : Bool,
        (cond i Q (regular (vect k)) ⟶ cond j Q (regular (vect k))) ×
          (cond i Q (regular (vect k)) ⟶ cond j Q (regular (vect k))) ⥤
            (cond i Q₂ (regular (vect k)) ⟶ cond j Q₂ (regular (vect k))))
      (κ : ∀ (x : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k)))
          (u : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k))),
          (N true false).obj x ≫ (N false false).obj u ≅
            (N true false).obj (x.1 ≫ u.1, x.2 ≫ u.2)),
      (∀ {x x' : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k))} (φ : x ⟶ x')
          {u u' : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k))}
          (η : u ⟶ u'),
        ((N true false).map φ ▷ (N false false).obj u ≫
            (N true false).obj x' ◁ (N false false).map η) ≫ (κ x' u').hom =
          (κ x u).hom ≫ (N true false).map
            (Prod.mkHom (φ.1 ▷ u.1 ≫ x'.1 ◁ η.1) (φ.2 ▷ u.2 ≫ x'.2 ◁ η.2))) ∧
      (∀ x y R, c.IsInduced (Composite.leftUnit (regular (vect k))) x y R →
        Nonempty ((N true false).obj (x, y) ≅ R)) ∧
      (∀ φ : ((N false false).obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) :
            regular (vect k) ⟶ regular (vect k)) ⟶
          (N false false).obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))),
        ∃ r : k, φ = r • 𝟙 ((N false false).obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) :
            regular (vect k) ⟶ regular (vect k))) ∧
      ∃ (E : ∀ β, HomReading
          (fun i => (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i))
          fun i => cond (f i) Q (regular (vect k)))
        (Em : HomReading (fun i => (pinnedMarkMap gm hr hc hr' hc').pseudofunctor.obj (a i))
          fun i => cond (f i) Q₂ (regular (vect k))),
        (∀ i j, Nonempty
          (((pinnedMarkMap (g 0) hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
              (a i) (a j) ⋙ (E 0).hom i j).prod'
            ((pinnedMarkMap (g 1) hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
              (a i) (a j) ⋙ (E 1).hom i j) ⋙ N (f i) (f j) ≅
          (pinnedMarkMap gm hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
              (a i) (a j) ⋙ Em.hom i j)) ∧
        (∀ β i j (l : (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i) ⟶
            (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a j))
          (s : cond (f i) Q (regular (vect k)) ⟶ cond (f j) Q (regular (vect k)))
          (w : (((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ))
              (gammaBase A e (1 : ℕ))).homSpace
            (L (cond (f i) Q (regular (vect k)))) (L (cond (f j) Q (regular (vect k))))).Obj)
          (z : (B'.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌), w ≍ P.two s →
          SSet.π₀.mk (mapPoint ψ' (mapPoint (pinnedι Y') l.edge)) = edgePlace z →
          SSet.π₀.mk z = SSet.π₀.mk ((Θ'.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app
            (op ⦋0⦌) (((TCPresentation.homSpaceArrow
              ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))) _ _).app
                (op (zeroIndex 1))).app (op ⦋0⦌) w)) →
          ∃ (u : cond (f i) Q (regular (vect k)) ⟶ cond (f i) Q (regular (vect k)))
            (v : cond (f j) Q (regular (vect k)) ⟶ cond (f j) Q (regular (vect k))),
            CobordismLow.DimensionTwo.DualPart.IsInvertible u ∧
              CobordismLow.DimensionTwo.DualPart.IsInvertible v ∧
              Nonempty (((E β).hom i j).obj l ≅ u ≫ s ≫ v)) ∧
        (IsCartesianOnEdges ψ' → ∀ i j,
          (∀ β, ((E β).hom i j).IsEquivalence) ∧ (Em.hom i j).IsEquivalence) := by
  have hV := isCompleteNFoldSegal_homSpace (P.monoidal.2 (2 : ℕ)) (gammaBase A e (2 : ℕ))
    (gammaBase A e (2 : ℕ))
  have hB := isCompleteNFoldSegal_homSpace P.complete (gammaBase A e (1 : ℕ))
    (gammaBase A e (1 : ℕ))
  obtain ⟨zz, hz, hzM⟩ := exists_pairLabels hV hB hV' hB' Θ hΘ Θ' hΘ' ψ ψ' a
    (fun β => labelHubMap e (SegalGamma.segalMorphism 2 β)) χ g hχ hg
    (fun _ i => L (cond (f i) Q (regular (vect k)))) fun β i => hM i β
  let z : Bool → _ := fun b => zz (Function.surjInv hf b)
  have hzb : ∀ b β, Nonempty (hoCat.mk (objMap (labelHubMap e (SegalGamma.segalMorphism 2 β))
      (z b)) ≅ hoCat.mk (L (cond b Q (regular (vect k))))) := fun b β => by
    have := hzM β (Function.surjInv hf b)
    rwa [Function.surjInv_eq hf b] at this
  obtain ⟨Ψ₁, Ψ₂, Ψ₃, κ, hκ, hW, hW₀, c₁, c₂⟩ := exists_foldSlab P hobj L hL c z hzb
  refine ⟨_, κ, hκ, hW, hW₀, ?_⟩
  have := isEquivalence_prod'_segal P.monoidal.1 (fun m => P.monoidal.2 m) e
  have he : ∀ i, Nonempty (Bicategory.Equivalence
      ((cellsMarkMap hV hV' Θ).pseudofunctor.obj (pt hV (z (f i))))
      ((markMapToHub hV' hr hc ψ).pseudofunctor.obj (a i))) := fun i => by
    have i₀ := (hzb (f i) 0).some ≪≫ (hzM 0 i).some.symm
    have i₁ := (hzb (f i) 1).some ≪≫ (hzM 1 i).some.symm
    obtain ⟨t⟩ : Nonempty (hoCat.mk (z (f i)) ≅ hoCat.mk (zz i)) :=
      ⟨((hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 1)))).preimageIso (Iso.prod i₀ i₁)⟩
    refine Extension.nonempty_equivalence_of_π₀_eq
      (fun a => hV'.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hV'.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      (Eq.trans ?_ (π₀_mk_mark_eq_of_equivalence hV' (hz i).some))
    exact π₀_mk_app_eq _ (π₀_mk_app_eq _ (Extension.π₀_mk_eq_of_iso hV t.hom))
  obtain ⟨E₁, E₂, E₃, hE, ⟨δ₁, hδ₁⟩, ⟨δ₂, hδ₂⟩, heq⟩ :=
    exists_pairReadings (hV := hV) (hB := hB) (hr' := hr') (hc' := hc')
    (labelHubMap e (SegalGamma.segalMorphism 2 0)) (labelHubMap e (SegalGamma.segalMorphism 2 1))
    (labelHubMap e SegalGamma.fold) (isEquivalence_homPair_proj P.monoidal.1 e) hV' hB' Θ Θ' hΘ'
    ψ ψ' a hΘ z f Ψ₁ Ψ₂ Ψ₃ (hχ 0) (hχ 1) hχm (hg 0) (hg 1) hgm fun i => (he i).some
  refine ⟨Fin.cons (α := fun β : Fin 2 => HomReading
      (fun i => (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i))
      fun i => cond (f i) Q (regular (vect k))) E₁ (Fin.cons E₂ finZeroElim), E₃, hE,
    Fin.forall_fin_two.2 ⟨fun i j l s w p hw hl hp => exists_iso_conj_of_component hB hB' Θ' hΘ'
        ψ' Ψ₁ E₁ δ₁ hδ₁ l s w (c₁ _ _ s w hw) p hl hp,
      fun i j l s w p hw hl hp => exists_iso_conj_of_component hB hB' Θ' hΘ'
        ψ' Ψ₂ E₂ δ₂ hδ₂ l s w (c₂ _ _ s w hw) p hl hp⟩,
    fun hψ' i j => ⟨Fin.forall_fin_two.2 ⟨(heq hψ' i j).1, (heq hψ' i j).2.1⟩, (heq hψ' i j).2.2⟩⟩

end FusionFieldTheory.Handles
