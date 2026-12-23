/-
The cells of the middle slice of a step from the circles of the slice.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HubSlab
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.KillingStep
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.PairCellsMap
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SliceCells
import Canon.Lemmas.FusionFieldTheory.FullFaithfulAdditive

/-!
# The cells of the middle slice of a step

Let the middle mark of the row of a step and the mark after it be the folds of labels of two
circles.  Then cells at the slice which are folds of cells of pairs, whose projections are the
loops of the two circles, are read at the row, in any reading of it by equivalences, with the
properties that a cut of the step asks for: they compose as pairs, span the cells of the slice and
those into a slice with the selected label at the first circle, and the first fixes the latter.
Readings differ by a full functor which is additive and takes multiples to multiples, so which
reading is used does not matter.  Where the first circle of the cut slice has a label to which
nothing comes from the selected one, no cell but zero goes into it.

## Main results

* `FusionFieldTheory.Handles.HomReading.exists_map_smul`: readings on multiples.
* `FusionFieldTheory.Handles.exists_stepReading`: **the reading of the slice through pairs.**
* `FusionFieldTheory.Handles.exists_stepCells`: **the cells of the middle slice.**
* `FusionFieldTheory.Handles.exists_killedCells`: **the cells into a killed slice.**
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable (pt isMarked_cells)
open FusionFieldTheory.Boundary (cellsMarkMap)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type} [Field k]

/-- A reading between families of bimodule categories multiplies multiples by one function where
the image of an identity has scalar endomorphisms. -/
theorem HomReading.exists_map_smul {ι : Type*} {a c : ι → FinBimodCat k (vect k) (vect k)}
    (Ψ : HomReading a c) (i n : ι)
    (hn : ∀ φ : 𝟙 (c n) ⟶ 𝟙 (c n), ∃ r : k, φ = r • 𝟙 (𝟙 (c n))) :
    ∃ σ : k → k, ∀ {x y : a i ⟶ a n} (r : k) (f : x ⟶ y),
      (Ψ.hom i n).map (r • f) = σ r • (Ψ.hom i n).map f := by
  refine exists_map_smul_eq (Ψ.hom i n) (Ψ.hom n n) (fun b u => Ψ.compIso b u)
    (fun b _ _ φ => Ψ.compIso_natural_right b φ) fun φ => ?_
  obtain ⟨r, hr⟩ := hn ((Ψ.idIso n).hom ≫ φ ≫ (Ψ.idIso n).inv)
  refine ⟨r, ?_⟩
  rw [← cancel_epi (Ψ.idIso n).hom, ← cancel_mono (Ψ.idIso n).inv, Category.assoc, hr]
  simp

variable [IsAlgClosed k]

section Through

variable {Q Q₂ : FinBimodCat k (vect k) (vect k)} [IsSemisimple Q.carrier]
  (W : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k)) ⥤ (Q₂ ⟶ regular (vect k)))
  (c : Composite Q Q Q₂)
  (hW : ∀ (x y : Q ⟶ regular (vect k)) (F : Q₂ ⟶ regular (vect k)),
    c.IsInduced (Composite.leftUnit (regular (vect k))) x y F → Nonempty (W.obj (x, y) ≅ F))
  (W₀ : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k)) ⥤
    (regular (vect k) ⟶ regular (vect k)))
  (κ : ∀ u v, W.obj u ≫ W₀.obj v ≅ W.obj (u.1 ≫ v.1, u.2 ≫ v.2))
  (hκ : ∀ {u u'} (φ : u ⟶ u') {v v'} (ψ : v ⟶ v'),
    (W.map φ ▷ W₀.obj v ≫ W.obj u' ◁ W₀.map ψ) ≫ (κ u' v').hom =
      (κ u v).hom ≫ W.map (Prod.mkHom (φ.1 ▷ v.1 ≫ u'.1 ◁ ψ.1) (φ.2 ▷ v.2 ≫ u'.2 ◁ ψ.2)))
  (hW₀ : ∀ φ : W₀.obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) ⟶
    W₀.obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))), ∃ r : k, φ = r • 𝟙 _)
  {S T : Type*} [Category S] [Category T] (F : Fin 2 → (S ⥤ (Q ⟶ regular (vect k))))
  (Fm : S ⥤ (Q₂ ⟶ regular (vect k))) (η : (F 0).prod' (F 1) ⋙ W ≅ Fm) (lifted : S ⥤ T)
  (R : T ⥤ (Q₂ ⟶ regular (vect k))) (Φ : (Q₂ ⟶ regular (vect k)) ⥤ (Q₂ ⟶ regular (vect k)))
  [Φ.IsEquivalence]
  (hΦ : ∃ σ : k → k, ∀ {u v : Q₂ ⟶ regular (vect k)} (r : k) (f : u ⟶ v),
    Φ.map (r • f) = σ r • Φ.map f)
  (ζ : lifted ⋙ R ≅ Fm ⋙ Φ)
  {G : Type} [Group G] [Fintype G] (hcard : (Fintype.card G : k) ≠ 0)
  {x y t : Q ⟶ regular (vect k)} {A₀ : G → (x ⟶ x)} {A₁ : G → (y ⟶ y)}
  (hA : ∀ g h, A₀ g ≫ A₀ h = A₀ (g * h)) (hA₁ : A₀ 1 = 𝟙 x)
  (hAspan : ∀ φ, ∃ r : G → k, φ = ∑ g, r g • A₀ g)
  (hB : ∀ g h, A₁ g ≫ A₁ h = A₁ (g * h)) (hB₁ : A₁ 1 = 𝟙 y)
  (hBspan : ∀ φ, ∃ r : G → k, φ = ∑ g, r g • A₁ g)
  {β₁ ε₀ : S} (ℓ : G → G → (β₁ ⟶ β₁)) (p : (F 0).obj β₁ ≅ x) (q : (F 1).obj β₁ ≅ y)
  (hp : ∀ g h, (F 0).map (ℓ g h) ≫ p.hom = p.hom ≫ A₀ g)
  (hq : ∀ g h, (F 1).map (ℓ g h) ≫ q.hom = q.hom ≫ A₁ h)
  {σ : t ⟶ x} {r : x ⟶ t} (hr : σ ≫ r = 𝟙 t) (hfix : ∀ g, A₀ g ≫ r = r)
  (p' : (F 0).obj ε₀ ≅ t) (q' : (F 1).obj ε₀ ≅ y) {b₁ : T} (i₁ : b₁ ≅ lifted.obj β₁)
  (loop : G → G → (b₁ ⟶ b₁)) (hloop : ∀ g h, loop g h ≫ i₁.hom = i₁.hom ≫ lifted.map (ℓ g h))

include hW hκ hW₀ η hΦ ζ hcard hA hA₁ hAspan hB hB₁ hBspan p q hp hq hr hfix p' q' i₁ hloop in
/-- **The cells at a second reading.** The cells at slices of pairs, read along a functor which
differs from the reading of the folds by an equivalence that takes multiples to multiples. -/
theorem pairCells_through :
    (∀ g h g' h', R.map (loop g h) ≫ R.map (loop g' h') = R.map (loop (g * g') (h * h'))) ∧
    (∀ {m₁ : T} (C : b₁ ≅ m₁) (ψ : R.obj b₁ ⟶ R.obj m₁),
      ∃ a : G → G → k, ψ = ∑ g, ∑ h, a g h • (R.map (loop g h) ≫ R.map C.hom)) ∧
    ∀ {m₀ : T}, (m₀ ≅ lifted.obj ε₀) →
      (∃ Γ : R.obj b₁ ⟶ R.obj m₀, ∀ ψ : R.obj b₁ ⟶ R.obj m₀, ∃ a : G → k,
        ψ = ∑ h, a h • (R.map (loop 1 h) ≫ Γ)) ∧
      ∀ g (ψ : R.obj b₁ ⟶ R.obj m₀), R.map (loop g 1) ≫ ψ = ψ := by
  have := fun b : Q₂ ⟶ regular (vect k) => hasBinaryBiproduct_self b
  have : Φ.Additive := Φ.additive_of_full_of_faithful
  have hP : ∀ z : Q ⟶ regular (vect k), ∃ Pz : Q₂ ⟶ Q,
      c.IsInduced (Composite.leftUnit Q) z (𝟙 Q) Pz := fun z =>
    c.isRelativeDeligneProduct.exists_isInducedFunctor Q.isFiniteAbelian.abelian
      c.isBimoduleBalanced (Composite.leftUnit Q).isBimoduleBalanced Q₂.leftAction_bilinear.1
      Q₂.rightAction_bilinear.1 Q.leftAction_bilinear.1 Q.rightAction_bilinear.1 z (𝟙 Q)
  choose Pz hPz using hP
  obtain ⟨hM, hspan, hcut, hcutfix⟩ := Tower.pairCells_of_projections W Pz c hPz hW W₀ κ hκ hW₀
    hA hA₁ hAspan hB hB₁ hBspan hcard (F 0) (F 1) Fm η ℓ p q hp hq (Iso.refl β₁) hr hfix p' q'
  let j₁ : R.obj b₁ ≅ Φ.obj (Fm.obj β₁) := R.mapIso i₁ ≪≫ ζ.app β₁
  have hmap : ∀ g h, j₁.hom ≫ Φ.map (Fm.map (ℓ g h)) ≫ j₁.inv = R.map (loop g h) := by
    intro g h
    have hn : R.map (lifted.map (ℓ g h)) ≫ ζ.hom.app β₁ =
        ζ.hom.app β₁ ≫ Φ.map (Fm.map (ℓ g h)) := ζ.hom.naturality (ℓ g h)
    rw [← cancel_mono j₁.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [j₁, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc, ← hn,
      ← Functor.map_comp_assoc, hloop]
  simp only [Iso.refl_hom] at hspan
  obtain ⟨hmul, -, hcut'⟩ := Tower.pairCells_map Φ hΦ hM hspan j₁ j₁
  refine ⟨fun g h g' h' => by simpa only [hmap] using hmul g h g' h', fun {m₁} C ψ => ?_,
    fun {m₀} i₀ => ?_⟩
  · obtain ⟨-, hspan', -⟩ := Tower.pairCells_map Φ hΦ hM hspan j₁ (R.mapIso C.symm ≪≫ j₁)
    obtain ⟨a, ha⟩ := hspan' ψ
    refine ⟨a, ha.trans ?_⟩
    simp only [hmap]
    simp
  · obtain ⟨⟨Γ, hΓ⟩, hfix'⟩ := hcut' hcut hcutfix (R.mapIso i₀ ≪≫ ζ.app ε₀)
    exact ⟨⟨Γ, fun ψ => by simpa only [hmap] using hΓ ψ⟩,
      fun g ψ => by simpa only [hmap] using hfix' g ψ⟩

end Through

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj}
  (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  (L : FinBimodCat k (vect k) (vect k) →
    ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
  (hL : ∀ M, L M ≍ P.one M) {Q Q₂ : FinBimodCat k (vect k) (vect k)} [IsSemisimple Q.carrier]
  (c : Composite Q Q Q₂)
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
  (ψ' : Y' ⟶ B'.cells 1) (hψ' : IsCartesianOnEdges ψ') {g : Fin 2 → (Y ⟶ Y')} {gm : Y ⟶ Y'}
  (hg : ∀ β, g β ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 (χ β))
  (hgm : gm ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 χm)
  (a : Bool → MarkedBicat (isMarked_pinned hr hc))
  (hM : ∀ i β, Nonempty (Bicategory.Equivalence
    ((cellsMarkMap (isCompleteNFoldSegal_homSpace P.complete _ _) hB' Θ').pseudofunctor.obj
      (pt (isCompleteNFoldSegal_homSpace P.complete _ _) (L (cond i Q (regular (vect k))))))
    ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj
      ((pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i)))))
  {pts : Option (Fin 4) → MarkedBicat (isMarked_cells hB')}
  (R : HomReading pts (slabCats (regular (vect k)) Q₂))

set_option maxHeartbeats 1200000 in
omit [IsSemisimple Q.carrier] in
include hobj hL c hV' hΘ hΘ' hχ hχm hψ' hg hgm hM in
/-- **The reading of a slice through pairs.** A functor `W` of pairs of labels takes the readings
`E` of the two projections to a reading of the folds, and where the folds are carried to the row
its reading there is that followed by an equivalence which takes multiples to multiples. -/
theorem exists_stepReading [hR : ∀ i j, (R.hom i j).IsEquivalence]
    (e₁ : Bicategory.Equivalence (pts (some 1))
      ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj
        ((pinnedMarkMap gm hr hc hr' hc').pseudofunctor.obj (a true))))
    (eₙ : Bicategory.Equivalence (pts none)
      ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj
        ((pinnedMarkMap gm hr hc hr' hc').pseudofunctor.obj (a false)))) :
    ∃ (W : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k)) ⥤ (Q₂ ⟶ regular (vect k)))
      (W₀ : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k)) ⥤
        (regular (vect k) ⟶ regular (vect k)))
      (κ : ∀ u v, W.obj u ≫ W₀.obj v ≅ W.obj (u.1 ≫ v.1, u.2 ≫ v.2)),
      (∀ {u u'} (φ : u ⟶ u') {v v'} (η : v ⟶ v'),
        (W.map φ ▷ W₀.obj v ≫ W.obj u' ◁ W₀.map η) ≫ (κ u' v').hom =
          (κ u v).hom ≫ W.map (Prod.mkHom (φ.1 ▷ v.1 ≫ u'.1 ◁ η.1) (φ.2 ▷ v.2 ≫ u'.2 ◁ η.2))) ∧
      (∀ (x y : Q ⟶ regular (vect k)) (F : Q₂ ⟶ regular (vect k)),
        c.IsInduced (Composite.leftUnit (regular (vect k))) x y F →
          Nonempty (W.obj (x, y) ≅ F)) ∧
      (∀ φ : W₀.obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) ⟶
        W₀.obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))), ∃ r : k, φ = r • 𝟙 _) ∧
      ∃ E : ∀ β, HomReading (fun i => (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i))
          fun i => cond i Q (regular (vect k)),
        (∀ β i j (l : (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i) ⟶
            (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a j))
          (s : cond i Q (regular (vect k)) ⟶ cond j Q (regular (vect k)))
          (w : (((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ))
              (gammaBase A e (1 : ℕ))).homSpace
            (L (cond i Q (regular (vect k)))) (L (cond j Q (regular (vect k))))).Obj)
          (z : (B'.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌), w ≍ P.two s →
          SSet.π₀.mk (mapPoint ψ' (mapPoint (pinnedι Y') l.edge)) = edgePlace z →
          SSet.π₀.mk z = SSet.π₀.mk ((Θ'.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app
            (op ⦋0⦌) (((TCPresentation.homSpaceArrow
              ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))) _ _).app
                (op (zeroIndex 1))).app (op ⦋0⦌) w)) →
          ∃ (u : cond i Q (regular (vect k)) ⟶ cond i Q (regular (vect k)))
            (v : cond j Q (regular (vect k)) ⟶ cond j Q (regular (vect k))),
            CobordismLow.DimensionTwo.DualPart.IsInvertible u ∧
              CobordismLow.DimensionTwo.DualPart.IsInvertible v ∧
              Nonempty (((E β).hom i j).obj l ≅ u ≫ s ≫ v)) ∧
        ∃ (Fm : (a true ⟶ a false) ⥤ (Q₂ ⟶ regular (vect k)))
          (Φ : (Q₂ ⟶ regular (vect k)) ⥤ (Q₂ ⟶ regular (vect k))),
          Φ.IsEquivalence ∧
          (∃ τ : k → k, ∀ {u v : Q₂ ⟶ regular (vect k)} (r : k) (f : u ⟶ v),
            Φ.map (r • f) = τ r • Φ.map f) ∧
          Nonempty (((pinnedMarkMap (g 0) hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
              (a true) (a false) ⋙ (E 0).hom true false).prod'
            ((pinnedMarkMap (g 1) hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
              (a true) (a false) ⋙ (E 1).hom true false) ⋙ W ≅ Fm) ∧
          Nonempty (((pinnedMarkMap gm hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
              (a true) (a false) ⋙
            (markMapToHub hB' hr' hc' ψ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
              HomReading.conjFunctor e₁ eₙ) ⋙ R.hom (some 1) none ≅ Fm ⋙ Φ) := by
  obtain ⟨N, κ, hκ, hW, hW₀, E, Em, hE, hcomp, heq⟩ :=
    exists_slabReadings P hobj L hL c hV' hB' Θ Θ' hΘ hΘ' hχ hχm ψ ψ' hg hgm a (f := id)
      Function.surjective_id hM
  refine ⟨N true false, N false false, κ, hκ, hW, hW₀, E, hcomp, ?_⟩
  obtain ⟨η⟩ := hE true false
  -- the functor from the reading of the fold to the reading at the row
  have hEm : ∀ i j, (Em.hom i j).IsEquivalence := fun i j => (heq hψ' i j).2
  let f : Bool → Option (Fin 4) := fun b => cond b (some 1) none
  let a' := fun b => (pinnedMarkMap gm hr hc hr' hc').pseudofunctor.obj (a b)
  let M := markMapToHub hB' hr' hc' ψ'
  let d : ∀ b, Bicategory.Equivalence (pts (f b)) (M.pseudofunctor.obj (a' b)) := fun b =>
    match b with
    | true => e₁
    | false => eₙ
  let Rg : HomReading (fun b => pts (f b))
      fun b => slabCats (regular (vect k)) Q₂ (f b) :=
    { hom := fun i j => R.hom (f i) (f j)
      comp := fun i j l => R.comp (f i) (f j) (f l)
      idIso := fun i => R.idIso (f i) }
  let Ψ := ((Em.inverse.trans (HomReading.ofPseudofunctor M.pseudofunctor a')).conj d).trans Rg
  obtain ⟨τ, hτ⟩ := Ψ.exists_map_smul true false exists_eq_smul_id_regular
  have := hEm true false
  let T := (M.pseudofunctor.toPrelaxFunctor.mapFunctor (a' true) (a' false)) ⋙
    HomReading.conjFunctor e₁ eₙ
  have : T.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    (isEquivalence_homFunctor_of_isCartesianOnEdges hr' hc'
      (fun b => hB'.1.1.isSegalSpace_cells_row (by omega) b)
      (fun b => hB'.1.1.isSegalSpace_cells_column one_pos (by omega) b) hψ' (a' true) (a' false))
    (HomReading.isEquivalence_conjFunctor e₁ eₙ)
  let Φ : (Q₂ ⟶ regular (vect k)) ⥤ (Q₂ ⟶ regular (vect k)) :=
    ((Em.hom true false).inv ⋙ T) ⋙ R.hom (some 1) none
  refine ⟨(pinnedMarkMap gm hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
      (a true) (a false) ⋙ Em.hom true false, Φ,
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance this) (hR (some 1) none),
    ⟨τ, fun r f => hτ r f⟩, ⟨η⟩, ⟨?_⟩⟩
  exact Functor.isoWhiskerLeft _ ((Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (Em.hom true false).asEquivalence.unitIso
      (T ⋙ R.hom (some 1) none))

set_option maxHeartbeats 1200000 in
include hobj hL c hV' hΘ hΘ' hχ hχm hψ' hg hgm hM in
/-- **The cells of the middle slice.** For the readings `E` of the two projections at which the
cells are compared with the labels of circles, loops of pairs in a space over the hub, with
projections `A` and `B`, are read at the row, where their folds are carried, as cells which
compose as pairs, span the cells of the slice and those into a slice cut along the label `t` at the
first circle and are fixed there by the first circle. -/
theorem exists_stepCells [hR : ∀ i j, (R.hom i j).IsEquivalence]
    (e₁ : Bicategory.Equivalence (pts (some 1))
      ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj
        ((pinnedMarkMap gm hr hc hr' hc').pseudofunctor.obj (a true))))
    (eₙ : Bicategory.Equivalence (pts none)
      ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj
        ((pinnedMarkMap gm hr hc hr' hc').pseudofunctor.obj (a false)))) :
    ∃ E : ∀ β, HomReading (fun i => (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i))
        fun i => cond i Q (regular (vect k)),
      (∀ β i j (l : (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i) ⟶
          (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a j))
        (s : cond i Q (regular (vect k)) ⟶ cond j Q (regular (vect k)))
        (w : (((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ))
            (gammaBase A e (1 : ℕ))).homSpace
          (L (cond i Q (regular (vect k)))) (L (cond j Q (regular (vect k))))).Obj)
        (z : (B'.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌), w ≍ P.two s →
        SSet.π₀.mk (mapPoint ψ' (mapPoint (pinnedι Y') l.edge)) = edgePlace z →
        SSet.π₀.mk z = SSet.π₀.mk ((Θ'.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app
          (op ⦋0⦌) (((TCPresentation.homSpaceArrow
            ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))) _ _).app
              (op (zeroIndex 1))).app (op ⦋0⦌) w)) →
        ∃ (u : cond i Q (regular (vect k)) ⟶ cond i Q (regular (vect k)))
          (v : cond j Q (regular (vect k)) ⟶ cond j Q (regular (vect k))),
          CobordismLow.DimensionTwo.DualPart.IsInvertible u ∧
            CobordismLow.DimensionTwo.DualPart.IsInvertible v ∧
            Nonempty (((E β).hom i j).obj l ≅ u ≫ s ≫ v)) ∧
      let F := fun β => (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
        (a true) (a false) ⋙ (E β).hom true false
      let lifted := (pinnedMarkMap gm hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
          (a true) (a false) ⋙
        (markMapToHub hB' hr' hc' ψ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
          HomReading.conjFunctor e₁ eₙ
      ∀ {G : Type} [Group G] [Fintype G], (Fintype.card G : k) ≠ 0 →
      ∀ {x y t : Q ⟶ regular (vect k)} {A₀ : G → (x ⟶ x)} {A₁ : G → (y ⟶ y)},
      (∀ g h, A₀ g ≫ A₀ h = A₀ (g * h)) → A₀ 1 = 𝟙 x →
      (∀ φ, ∃ r : G → k, φ = ∑ g, r g • A₀ g) →
      (∀ g h, A₁ g ≫ A₁ h = A₁ (g * h)) → A₁ 1 = 𝟙 y →
      (∀ φ, ∃ r : G → k, φ = ∑ g, r g • A₁ g) →
      ∀ {β₁ ε₀ : a true ⟶ a false} (ℓ : G → G → (β₁ ⟶ β₁))
        (p : (F 0).obj β₁ ≅ x) (q : (F 1).obj β₁ ≅ y),
      (∀ g h, (F 0).map (ℓ g h) ≫ p.hom = p.hom ≫ A₀ g) →
      (∀ g h, (F 1).map (ℓ g h) ≫ q.hom = q.hom ≫ A₁ h) →
      ∀ {σ : t ⟶ x} {r : x ⟶ t}, σ ≫ r = 𝟙 t → (∀ g, A₀ g ≫ r = r) →
      ((F 0).obj ε₀ ≅ t) → ((F 1).obj ε₀ ≅ y) →
      ∀ {b₁ : pts (some 1) ⟶ pts none} (i₁ : b₁ ≅ lifted.obj β₁) (loop : G → G → (b₁ ⟶ b₁)),
      (∀ g h, loop g h ≫ i₁.hom = i₁.hom ≫ lifted.map (ℓ g h)) →
      (∀ g h g' h', (R.hom (some 1) none).map (loop g h) ≫
          (R.hom (some 1) none).map (loop g' h') =
        (R.hom (some 1) none).map (loop (g * g') (h * h'))) ∧
      (∀ {m₁ : pts (some 1) ⟶ pts none} (C : b₁ ≅ m₁)
        (ψ₁ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj m₁),
        ∃ r : G → G → k, ψ₁ = ∑ g, ∑ h, r g h •
          ((R.hom (some 1) none).map (loop g h) ≫ (R.hom (some 1) none).map C.hom)) ∧
      ∀ {m₀ : pts (some 1) ⟶ pts none}, (m₀ ≅ lifted.obj ε₀) →
        (∃ Γ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj m₀,
          ∀ ψ₁ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj m₀, ∃ r : G → k,
            ψ₁ = ∑ h, r h • ((R.hom (some 1) none).map (loop 1 h) ≫ Γ)) ∧
        ∀ g (ψ₁ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj m₀),
          (R.hom (some 1) none).map (loop g 1) ≫ ψ₁ = ψ₁ := by
  obtain ⟨W, W₀, κ, hκ, hW, hW₀, E, hcomp, Fm, Φ, hΦe, hΦ, ⟨η⟩, ⟨ζ⟩⟩ :=
    exists_stepReading P hobj L hL c hV' hB' Θ Θ' hΘ hΘ' hχ hχm ψ ψ' hψ' hg hgm a hM R e₁ eₙ
  refine ⟨E, hcomp, ?_⟩
  intro F lifted G _ _ hcard x y t A₀ A₁ hA hA₁ hAspan hB hB₁ hBspan β₁ ε₀ ℓ p q hp hq σ r hr₀
    hfix p' q' b₁ i₁ loop hloop
  exact pairCells_through (Q := Q) W c hW W₀ κ hκ hW₀ F Fm η lifted (R.hom (some 1) none) Φ hΦ ζ
    hcard hA hA₁ hAspan hB hB₁ hBspan ℓ p q hp hq hr₀ hfix p' q' i₁ loop hloop

set_option maxHeartbeats 1200000 in
include hobj hL c hV' hΘ hΘ' hχ hχm hψ' hg hgm hM in
/-- **The cells into a killed slice.** For the readings `E` of the two projections, where the first
projection of a slice is a label to which nothing comes from the selected one, cut along it, no
cell but zero goes at the row to that slice from the fold of any pair. -/
theorem exists_killedCells [hR : ∀ i j, (R.hom i j).IsEquivalence]
    (e₁ : Bicategory.Equivalence (pts (some 1))
      ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj
        ((pinnedMarkMap gm hr hc hr' hc').pseudofunctor.obj (a true))))
    (eₙ : Bicategory.Equivalence (pts none)
      ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj
        ((pinnedMarkMap gm hr hc hr' hc').pseudofunctor.obj (a false)))) :
    ∃ E : ∀ β, HomReading (fun i => (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i))
        fun i => cond i Q (regular (vect k)),
      (∀ β i j (l : (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i) ⟶
          (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a j))
        (s : cond i Q (regular (vect k)) ⟶ cond j Q (regular (vect k)))
        (w : (((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ))
            (gammaBase A e (1 : ℕ))).homSpace
          (L (cond i Q (regular (vect k)))) (L (cond j Q (regular (vect k))))).Obj)
        (z : (B'.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌), w ≍ P.two s →
        SSet.π₀.mk (mapPoint ψ' (mapPoint (pinnedι Y') l.edge)) = edgePlace z →
        SSet.π₀.mk z = SSet.π₀.mk ((Θ'.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app
          (op ⦋0⦌) (((TCPresentation.homSpaceArrow
            ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))) _ _).app
              (op (zeroIndex 1))).app (op ⦋0⦌) w)) →
        ∃ (u : cond i Q (regular (vect k)) ⟶ cond i Q (regular (vect k)))
          (v : cond j Q (regular (vect k)) ⟶ cond j Q (regular (vect k))),
          CobordismLow.DimensionTwo.DualPart.IsInvertible u ∧
            CobordismLow.DimensionTwo.DualPart.IsInvertible v ∧
            Nonempty (((E β).hom i j).obj l ≅ u ≫ s ≫ v)) ∧
      let F := fun β => (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
        (a true) (a false) ⋙ (E β).hom true false
      let lifted := (pinnedMarkMap gm hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
          (a true) (a false) ⋙
        (markMapToHub hB' hr' hc' ψ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
          HomReading.conjFunctor e₁ eₙ
      ∀ {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)} (_ : Bicategory.Adjunction s t)
        {x' y' : Q ⟶ regular (vect k)}, (∀ b : t ⟶ x', b = 0) →
      ∀ {β₁ ε₀ : a true ⟶ a false}, ((F 0).obj ε₀ ≅ (t ≫ s) ≫ x') → ((F 1).obj ε₀ ≅ y') →
      ∀ {b₁ m₀ : pts (some 1) ⟶ pts none}, (b₁ ≅ lifted.obj β₁) → (m₀ ≅ lifted.obj ε₀) →
      ∀ ψ₁ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj m₀, ψ₁ = 0 := by
  obtain ⟨W, W₀, κ, hκ, hW, hW₀, E, hcomp, Fm, Φ, hΦe, -, ⟨η⟩, ⟨ζ⟩⟩ :=
    exists_stepReading P hobj L hL c hV' hB' Θ Θ' hΘ hΘ' hχ hχm ψ ψ' hψ' hg hgm a hM R e₁ eₙ
  refine ⟨E, hcomp, ?_⟩
  intro F lifted s t adj x' y' hzero β₁ ε₀ p' q' b₁ m₀ i₁ i₀ ψ₁
  exact Tower.hom_eq_zero_of_cut c W hW adj (x := (F 0).obj β₁) (y := (F 1).obj β₁) hzero Φ
    ((R.hom (some 1) none).mapIso i₁ ≪≫ ζ.app β₁ ≪≫ Φ.mapIso (η.app β₁).symm)
    ((R.hom (some 1) none).mapIso i₀ ≪≫ ζ.app ε₀ ≪≫
      Φ.mapIso ((η.app ε₀).symm ≪≫ W.mapIso (Iso.prod p' q'))) ψ₁

end FusionFieldTheory.Handles
