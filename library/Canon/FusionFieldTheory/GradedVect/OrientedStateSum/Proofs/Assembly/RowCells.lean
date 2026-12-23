/-
The cells of a middle slice at the row of a step, for loops carried from pairs of circles.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.StepCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedPastings
import Mathlib.Algebra.Group.Opposite

/-!
# The cells of a middle slice at a row

A marked space over the hub of a row is carried to it by one map of marked spaces, with the two
middle marks and the last going to the marks of the row.  Let loops at the slice be the folds of
loops of pairs whose projections are read as circles, composing in the order of paths.  Then the
images of these loops at the row compose in that order, span the cells into the moved cut and fix
them along the circle that is filled: this is what a cut of a step asks of its cells.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.nonempty_iso_movedEdge`: a moved edge is the image.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.isIso_movedPart`: moved parts stay invertible.
* `FusionFieldTheory.Handles.exists_rowCells`: **the cells at the row.**
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable (pt isMarked_cells)
open FusionFieldTheory.Boundary (cellsMarkMap)
open FusionFieldTheory.CosliceTwo (SimplexFamily)
open FusionFieldTheory.CosliceTwo.SimplexFamily (CellFamily homMap homMap_obj_edge)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {P : Type} [Preorder P] (G : SimplexFamily W P)
  {a b o : MarkedBicat h} {p q : P} {f : a ⟶ b}

/-- An edge moved invertibly, followed by the image of an arrow, is the image of the composite. -/
theorem nonempty_iso_movedEdge {G' : SimplexFamily W' P}
    (m : CellFamily h' (G.image F.space) G') {a' b' o' : MarkedBicat h'}
    (ha : F.pseudofunctor.obj a = a') (hb : F.pseudofunctor.obj b = b')
    (ho : F.pseudofunctor.obj o = o') {y : b ⟶ o} {y' : b' ⟶ o'} (hy : y'.edge = (F.arr y).edge)
    {f' : a' ⟶ b'} (hpq : p ≤ q) [IsIso (m.at_ hpq)]
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point) :
    Nonempty (f' ≫ y' ≅ (homMap F ha ho).obj (f ≫ y)) := by
  subst ha hb ho
  obtain rfl : y' = F.pseudofunctor.map y := MarkedArr.ext' hy
  let u : (F.arr f).point ≅ f'.point := (G.imageIso F hpq α).symm ≪≫ asIso (m.at_ hpq) ≪≫ α'
  let u' : F.pseudofunctor.map f ≅ f' := ⟨u.hom, u.inv, u.hom_inv_id, u.inv_hom_id⟩
  exact ⟨whiskerRightIso u'.symm _ ≪≫ (F.pseudofunctor.mapComp f y).symm⟩

/-- An invertible part moved invertibly stays invertible. -/
theorem isIso_movedPart {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G')
    {a' b' o' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a')
    (hb : F.pseudofunctor.obj b = b') (ho : F.pseudofunctor.obj o = o') {x : a ⟶ o} {y : b ⟶ o}
    {x' : a' ⟶ o'} {y' : b' ⟶ o'} (hx : x'.edge = (F.arr x).edge)
    (hy : y'.edge = (F.arr y).edge) {f' : a' ⟶ b'} (hpq : p ≤ q) [IsIso (m.at_ hpq)]
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point) (z : x ⟶ f ≫ y) [IsIso z] :
    IsIso (G.movedPart F m ha hb ho hx hy hpq α α' z) := by
  subst ha hb ho
  obtain rfl : x' = F.pseudofunctor.map x := MarkedArr.ext' hx
  obtain rfl : y' = F.pseudofunctor.map y := MarkedArr.ext' hy
  let u : (F.arr f).point ≅ f'.point := (G.imageIso F hpq α).symm ≪≫ asIso (m.at_ hpq) ≪≫ α'
  let u' : F.pseudofunctor.map f ≅ f' := ⟨u.hom, u.inv, u.hom_inv_id, u.inv_hom_id⟩
  exact Iso.isIso_hom ((F.pseudofunctor.map₂Iso (asIso z) ≪≫ F.pseudofunctor.mapComp f y) ≪≫
    whiskerRightIso u' _)

end FusionFieldTheory.CosliceTwo.SimplexFamily

namespace FusionFieldTheory.Handles

/-- An endomorphism carried by isomorphic functors, between equal objects. -/
theorem conjugate_loop {C D : Type*} [Category C] [Category D] (H L : C ⥤ D) (ν : H ≅ L) {b : D}
    {y z : C} (eb : b = H.obj y) (i : y ≅ z) {f : y ⟶ y} {g : z ⟶ z}
    (h : f ≫ i.hom = i.hom ≫ g) :
    (eqToHom eb ≫ H.map f ≫ eqToHom eb.symm) ≫ (eqToIso eb ≪≫ H.mapIso i ≪≫ ν.app z).hom =
      (eqToIso eb ≪≫ H.mapIso i ≪≫ ν.app z).hom ≫ L.map g := by
  subst eb
  have hn : H.map g ≫ ν.hom.app z = ν.hom.app z ≫ L.map g := ν.hom.naturality g
  simp only [eqToHom_refl, eqToIso_refl, Iso.refl_trans, Category.id_comp, Category.comp_id,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc, ← hn,
    ← Functor.map_comp_assoc, h]

/-- Carrying between equal objects is carrying followed by conjugation with identities. -/
theorem nonempty_homMap_iso_conjFunctor {W W' : SimplicialObject (SimplicialObject SSet.{0})}
    {S S' : Type} {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
    {h : IsMarked σ} {h' : IsMarked σ'} (F : MarkMap h h') {a d : MarkedBicat h}
    {a' d' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a') (hd : F.pseudofunctor.obj d = d') :
    ∃ (e : Bicategory.Equivalence a' (F.pseudofunctor.obj a))
      (e' : Bicategory.Equivalence d' (F.pseudofunctor.obj d)),
      Nonempty (homMap F ha hd ≅ F.pseudofunctor.toPrelaxFunctor.mapFunctor a d ⋙
        HomReading.conjFunctor e e') := by
  subst ha hd
  refine ⟨Bicategory.Equivalence.id _, Bicategory.Equivalence.id _,
    ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _
      ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (rightUnitorNatIso _ _).symm _ ≪≫
        Functor.isoWhiskerLeft _ (leftUnitorNatIso _ _).symm)⟩⟩

variable {k : Type} [Field k] [IsAlgClosed k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)
  {e : (A.obj (0 : ℕ)).Obj} (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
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
include hobj hL c hV' hΘ hΘ' hχ hχm hψ' hg hgm hM in
/-- **The cells at the row.** See the module's doc. -/
theorem exists_rowCells [hR : ∀ i j, (R.hom i j).IsEquivalence]
    {a₁ a₃ aₙ : MarkedBicat (isMarked_pinned hr' hc')}
    (h₁ : (pinnedMarkMap gm hr hc hr' hc').pseudofunctor.obj (a true) = a₁)
    (hₙ : (pinnedMarkMap gm hr hc hr' hc').pseudofunctor.obj (a false) = aₙ)
    (q₁ : (markMapToHub hB' hr' hc' ψ').pseudofunctor.obj a₁ = pts (some 1))
    (qe : (markMapToHub hB' hr' hc' ψ').pseudofunctor.obj aₙ = pts none)
    (q₂ : (markMapToHub hB' hr' hc' ψ').pseudofunctor.obj a₃ = pts (some 2)) :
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
      let T := homMap (pinnedMarkMap gm hr hc hr' hc') h₁ hₙ
      let F := fun β => (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
        (a true) (a false) ⋙ (E β).hom true false
      ∀ {G : Type} [Group G] [Fintype G], (Fintype.card G : k) ≠ 0 →
      ∀ {x y t : Q ⟶ regular (vect k)} {A₀ : G → (x ⟶ x)} {A₁ : G → (y ⟶ y)},
      (∀ g h, A₀ g ≫ A₀ h = A₀ (h * g)) → A₀ 1 = 𝟙 x →
      (∀ φ, ∃ r : G → k, φ = ∑ g, r g • A₀ g) →
      (∀ g h, A₁ g ≫ A₁ h = A₁ (h * g)) → A₁ 1 = 𝟙 y →
      (∀ φ, ∃ r : G → k, φ = ∑ g, r g • A₁ g) →
      ∀ {β₁ ε₀ : a true ⟶ a false} (ℓ : G → G → (β₁ ⟶ β₁))
        (p : (F 0).obj β₁ ≅ x) (q : (F 1).obj β₁ ≅ y),
      (∀ g h, (F 0).map (ℓ g h) ≫ p.hom = p.hom ≫ A₀ g) →
      (∀ g h, (F 1).map (ℓ g h) ≫ q.hom = q.hom ≫ A₁ h) →
      ∀ {σ : t ⟶ x} {r : x ⟶ t}, σ ≫ r = 𝟙 t → (∀ g, A₀ g ≫ r = r) →
      ((F 0).obj ε₀ ≅ t) → ((F 1).obj ε₀ ≅ y) →
      -- the arrow at the slice and the loops on it
      ∀ {y₁ : a₁ ⟶ aₙ}
        (i : y₁ ≅ T.obj β₁) (ls : G → G → (y₁ ⟶ y₁)),
      (∀ g h, ls g h ≫ i.hom = i.hom ≫ T.map (ℓ g h)) →
      ∀ {b₁ : pts (some 1) ⟶ pts none}
        (hb₁ : b₁.edge = ((markMapToHub hB' hr' hc' ψ').arr y₁).edge),
      let loop : G → G → (b₁ ⟶ b₁) := fun g h =>
        eqToHom (MarkedArr.ext' (hb₁.trans
            (homMap_obj_edge (markMapToHub hB' hr' hc' ψ') q₁ qe y₁).symm)) ≫
          (homMap (markMapToHub hB' hr' hc' ψ') q₁ qe).map (ls g h) ≫
          eqToHom (MarkedArr.ext' (hb₁.trans
            (homMap_obj_edge (markMapToHub hB' hr' hc' ψ') q₁ qe y₁).symm)).symm
      (∀ g h g' h', (R.hom (some 1) none).map (loop g h) ≫
          (R.hom (some 1) none).map (loop g' h') =
        (R.hom (some 1) none).map (loop (g' * g) (h' * h))) ∧
      (∀ {m₁ : pts (some 1) ⟶ pts none} (C : b₁ ⟶ m₁) [IsIso C]
        (φ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj m₁),
        ∃ r : G → G → k, φ = ∑ g, ∑ h, r g h •
          ((R.hom (some 1) none).map (loop g h) ≫ (R.hom (some 1) none).map C)) ∧
      -- the cut, moved to the row
      ∀ {d : a₁ ⟶ a₃} {y₂ : a₃ ⟶ aₙ}
        (_ : d ≫ y₂ ≅ T.obj ε₀) {I : Type} [Preorder I] (Fr : SimplexFamily (pinned Y') I)
        {Fr' : SimplexFamily (pinned (B'.cells 1)) I}
        (m : CellFamily (isMarked_cells hB') (Fr.image (markMapToHub hB' hr' hc' ψ').space) Fr')
        {i₁ i₂ : I} (hi : i₁ ≤ i₂) [IsIso (m.at_ hi)]
        {d' : pts (some 1) ⟶ pts (some 2)} {b₂ : pts (some 2) ⟶ pts none}
        (_ : b₂.edge = ((markMapToHub hB' hr' hc' ψ').arr y₂).edge)
        (_ : (⟨Fr.edge hi⟩ : HoPoint ((isMarked_pinned hr' hc').isPinned.segal 1)) ≅ d.point)
        (_ : (⟨Fr'.edge hi⟩ : HoPoint ((isMarked_cells hB').isPinned.segal 1)) ≅ d'.point),
      (∃ Γ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (d' ≫ b₂),
        ∀ φ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (d' ≫ b₂),
          ∃ r : G → k, φ = ∑ h, r h • ((R.hom (some 1) none).map (loop 1 h) ≫ Γ)) ∧
      ∀ g (φ : (R.hom (some 1) none).obj b₁ ⟶ (R.hom (some 1) none).obj (d' ≫ b₂)),
        (R.hom (some 1) none).map (loop g 1) ≫ φ = φ := by
  subst h₁ hₙ
  obtain ⟨e₁, eₙ, ⟨ν⟩⟩ := nonempty_homMap_iso_conjFunctor (markMapToHub hB' hr' hc' ψ') q₁ qe
  obtain ⟨E, hcomp, hcells⟩ := exists_stepCells P hobj L hL c hV' hB' Θ Θ' hΘ hΘ' hχ hχm ψ ψ' hψ'
    hg hgm a hM R e₁ eₙ
  refine ⟨E, hcomp, ?_⟩
  intro T F G _ _ hcard x y t A₀ A₁ hA hA₁ hAspan hB hB₁ hBspan β₁ ε₀ ℓ p q hp hq σ r hr₀ hfix
    p' q' y₁ i ls hls b₁ hb₁ loop
  let H := homMap (markMapToHub hB' hr' hc' ψ') q₁ qe
  let : Fintype Gᵐᵒᵖ := Fintype.ofEquiv G MulOpposite.opEquiv
  let eb : b₁ = H.obj y₁ := MarkedArr.ext' (hb₁.trans
    (homMap_obj_edge (markMapToHub hB' hr' hc' ψ') q₁ qe y₁).symm)
  let j := eqToIso eb ≪≫ H.mapIso i ≪≫ ν.app _
  obtain ⟨hmul, hspan, hcut⟩ := hcells (G := Gᵐᵒᵖ)
    (by rwa [Fintype.card_congr (MulOpposite.opEquiv (α := G)).symm])
    (A₀ := fun g => A₀ g.unop) (A₁ := fun g => A₁ g.unop) (fun g h => hA g.unop h.unop) hA₁
    (fun φ => by
      obtain ⟨s, hs⟩ := hAspan φ
      exact ⟨fun g => s g.unop, hs.trans
        (Fintype.sum_equiv MulOpposite.opEquiv _ (fun g => s g.unop • A₀ g.unop) fun _ => rfl)⟩)
    (fun g h => hB g.unop h.unop) hB₁
    (fun φ => by
      obtain ⟨s, hs⟩ := hBspan φ
      exact ⟨fun g => s g.unop, hs.trans
        (Fintype.sum_equiv MulOpposite.opEquiv _ (fun g => s g.unop • A₁ g.unop) fun _ => rfl)⟩)
    (fun g h => ℓ g.unop h.unop) p q (fun g h => hp g.unop h.unop) (fun g h => hq g.unop h.unop)
    hr₀ (fun g => hfix g.unop) p' q' j (fun g h => loop g.unop h.unop) (fun g h =>
      conjugate_loop H _ ν eb i (hls g.unop h.unop))
  refine ⟨fun g h g' h' => hmul (MulOpposite.op g) (MulOpposite.op h) (MulOpposite.op g')
    (MulOpposite.op h'), fun {m₁} C _ φ => ?_,
    fun {d y₂} iε I _ Fr Fr' m {i₁ i₂} hi _ {d' b₂} hb₂ α α' => ?_⟩
  · obtain ⟨s, hs⟩ := hspan (asIso C) φ
    exact ⟨fun g h => s (MulOpposite.op g) (MulOpposite.op h), hs.trans
      (Fintype.sum_equiv MulOpposite.opEquiv.symm _ _ fun g =>
        Fintype.sum_equiv MulOpposite.opEquiv.symm _ _ fun h => rfl)⟩
  obtain ⟨mv⟩ := Fr.nonempty_iso_movedEdge (markMapToHub hB' hr' hc' ψ') m q₁ q₂ qe hb₂ hi α α'
  obtain ⟨⟨Γ, hΓ⟩, hfix'⟩ := hcut (mv ≪≫ H.mapIso iε ≪≫ ν.app _)
  refine ⟨⟨Γ, fun φ => ?_⟩, fun g φ => hfix' (MulOpposite.op g) φ⟩
  obtain ⟨s, hs⟩ := hΓ φ
  exact ⟨fun h => s (MulOpposite.op h), hs.trans
    (Fintype.sum_equiv MulOpposite.opEquiv.symm _ _ fun h => rfl)⟩

end FusionFieldTheory.Handles
