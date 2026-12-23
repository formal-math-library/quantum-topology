/-
The 1-morphisms between two 1-morphisms of a part as semisimple bimodule functors.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.TransferForward
import Canon.FusionFieldTheory.Proofs.Boundary.TwistedEnds
import Canon.FusionFieldTheory.Proofs.Extension.PartTwoHom

/-!
# The transfer of semisimple bimodule functors to a part

The arrows between 1-morphisms of a part on classes of semisimple bimodule categories are, with
their composites, bimodule functors between semisimple labels over separable tensor categories:
the transfer at the labels is read at the paths to them, carried to their starts and read in the
part. So in characteristic zero cells commuting with translations of any two 1-morphisms of the
part go both ways, and exactly one cell between any two arrows is fixed by the automorphisms of
its ends.

## Main definitions and results

* `FusionFieldTheory.Boundary.exists_transfer_part`: **the transfer to a part.**
* `FusionFieldTheory.Boundary.twistedSymm_part`: the symmetry at any 1-morphisms of the part.
* `FusionFieldTheory.Boundary.existsUnique_fixed_part`: the fixed cell there.
-/

open CategoryTheory Bicategory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat
open Simplicial Opposite
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open FusionFieldTheory.Extension (homImage homImageComp homImageId)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- **The transfer along a span.** Bimodule functors go to the arrows of a space with a map to one
reached by a span from the labels, when these maps are equivalences on arrows. -/
theorem nonempty_transfer_of_span {C E : FinTensorCat.{0, 0, 1} k} {κ : Type}
    {q : κ → FinBimodCat k C E} {W Y X : NUpleSimplicialSpace.{0} 2} (hW : IsCompleteNFoldSegal W)
    (hY : IsCompleteNFoldSegal Y) (hX : IsCompleteNFoldSegal X)
    (p₁ : W ⟶ oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj E)) (p₀ : W ⟶ Y) (j : X ⟶ Y)
    {w : κ → W.Obj} {c : κ → X.Obj}
    [∀ i i', (hoCat.map (homSpaceMapOfEq p₁ (x := w i) (y := w i') rfl rfl)).IsEquivalence]
    [∀ i i', (hoCat.map (homSpaceMapOfEq p₀ (x := w i) (y := w i') rfl rfl)).IsEquivalence]
    [∀ i i', (hoCat.map (homSpaceMapOfEq j (x := c i) (y := c i') rfl rfl)).IsEquivalence]
    (e : ∀ i, IsEquivalentObj _ (P.one (q i)) (objMap p₁ (w i)))
    (e₀ : ∀ i, IsEquivalentObj Y (objMap p₀ (w i)) (objMap j (c i))) :
    Nonempty (HomTransfer q fun i => pt hX (c i)) := by
  obtain ⟨Φ, -⟩ := exists_transfer_labels P hW p₁ (q := q)
    (fun i => (HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (e i)).some.symm)
  have : ∀ i i', (homImage (cellsMarkMap hW hY p₀).pseudofunctor
      (obj_cellsMarkMap hW hY p₀ (rfl : objMap p₀ (w i) = _))
      (obj_cellsMarkMap hW hY p₀ (rfl : objMap p₀ (w i') = _))).IsEquivalence := fun i i' =>
    isEquivalence_homImage_cells hW hY p₀ rfl rfl
  have : ∀ i i', (homImage (cellsMarkMap hX hY j).pseudofunctor
      (obj_cellsMarkMap hX hY j (rfl : objMap j (c i) = _))
      (obj_cellsMarkMap hX hY j (rfl : objMap j (c i') = _))).IsEquivalence := fun i i' =>
    isEquivalence_homImage_cells hX hY j rfl rfl
  exact ⟨((Φ.mapPseudofunctor _ fun i => obj_cellsMarkMap hW hY p₀ rfl).conj fun i =>
    (nonempty_equivalence_pt hY
      (HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (e₀ i)).some).some).comapPseudofunctor
        (cellsMarkMap hX hY j).pseudofunctor fun i => obj_cellsMarkMap hX hY j rfl⟩

variable (hD : IsSymmetricMonoidalComplete D) {F : Set (EdgeClasses A)}
  (hF : F ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  {x y : (D.obj (1 : ℕ)).Obj} (hX : IsCompleteNFoldSegal ((D.obj (1 : ℕ)).homSpace x y))

include hD hF hι in
/-- **The transfer to a part.** The arrows between any 1-morphisms of the part are bimodule
functors between semisimple labels over separable tensor categories, with their composites. -/
theorem exists_transfer_part {κ : Type} (c : κ → ((D.obj (1 : ℕ)).homSpace x y).Obj) :
    ∃ (C E : FinTensorCat.{0, 0, 1} k) (q : κ → FinBimodCat k C E),
      IsSeparable k C.carrier ∧ IsSeparable k E.carrier ∧ (∀ i, IsSemisimple (q i).carrier) ∧
      Nonempty (HomTransfer q fun i => pt hX (c i)) := by
  obtain ⟨C, E, γ, δ, g₀, g₁, d₀, d₁, hC, hE, hlabel⟩ := exists_oneLabel_span P hD hF hι x y
  choose w M hM hw hM' using fun i => hlabel (c i)
  have hA := P.complete
  have hB := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hA) γ δ
  have hY := isCompleteNFoldSegal_homSpace hA (objMap (ι.app (1 : ℕ)) x)
    (objMap (ι.app (1 : ℕ)) y)
  have h1 := isCompleteNFoldSegal_oneHom P C E
  let p₁ := homSpaceMapOfEq (pathUple.ev (A.obj (1 : ℕ)) 1) g₁ d₁
  let p₀ := homSpaceMapOfEq (pathUple.ev (A.obj (1 : ℕ)) 0) g₀ d₀
  let j := homSpaceMapOfEq (ι.app (1 : ℕ)) (x := x) (y := y) rfl rfl
  have : ∀ i i', (hoCat.map (homSpaceMapOfEq p₁ (x := w i) (y := w i') rfl rfl)).IsEquivalence :=
    fun i i' => Core.isEquivalence_map_homSpaceMapOfEq hB h1
      (Core.isWeakEquivalence_homSpaceMapOfEq_ev hA 1 g₁ d₁) rfl rfl
  have : ∀ i i', (hoCat.map (homSpaceMapOfEq p₀ (x := w i) (y := w i') rfl rfl)).IsEquivalence :=
    fun i i' => Core.isEquivalence_map_homSpaceMapOfEq hB hY
      (Core.isWeakEquivalence_homSpaceMapOfEq_ev hA 0 g₀ d₀) rfl rfl
  have : ∀ i i', (hoCat.map (homSpaceMapOfEq j (x := c i) (y := c i') rfl rfl)).IsEquivalence :=
    fun i i' =>
      have := isIso_twoHom_part hι (rfl : objMap (ι.app (1 : ℕ)) x = _)
        (rfl : objMap (ι.app (1 : ℕ)) y = _) (u := c i) (v := c i') rfl rfl
      (isEquivalence_and_discrete_iff (isCompleteNFoldSegal_homSpace hX _ _)
        (isCompleteNFoldSegal_homSpace hY _ _) _ fun K => isWeakEquivalence_of_isIso _).1
  exact ⟨C, E, M, hC.separable, hE.separable, hM,
    nonempty_transfer_of_span P hB hY hX p₁ p₀ j hM' hw⟩

include P hD hF hι in
/-- **The symmetry at a part.** Cells commuting with invertible translations of any two
1-morphisms of the part go both ways. -/
theorem twistedSymm_part {c c' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    {t : pt hX c ⟶ pt hX c} (ht : CobordismLow.DimensionTwo.DualPart.IsInvertible t)
    {t' : pt hX c' ⟶ pt hX c'} (ht' : CobordismLow.DimensionTwo.DualPart.IsInvertible t') :
    TwistedSymm (postcomp (pt hX c) t' ⋙ precomp (pt hX c') t) (𝟭 (pt hX c ⟶ pt hX c')) := by
  obtain ⟨C, E, q, hC, hE, hq, ⟨Φ⟩⟩ := exists_transfer_part P hD hF hι hX ![c, c']
  have := hq 0
  have := hq 1
  intro P Q μ ν h
  exact twistedSymm_of_transfer Φ hC hE (i := 0) (j := 1) ht ht' μ ν h

include P hD hF hι in
/-- **The fixed cell at a part.** Exactly one cell between two arrows of the part is fixed by the
automorphisms of its ends. -/
theorem existsUnique_fixed_part {c c' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    (f g : pt hX c ⟶ pt hX c') :
    ∃! z : f ⟶ g, ∀ (i : f ≅ f) (j : g ≅ g), i.hom ≫ z ≫ j.hom = z := by
  obtain ⟨C, E, q, -, -, -, ⟨Φ⟩⟩ := exists_transfer_part P hD hF hι hX ![c, c']
  exact existsUnique_fixed_of_equivalence (k := k) (Φ.equiv 0 1).functor f g

end FusionFieldTheory.Boundary
