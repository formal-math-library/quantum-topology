import Canon.HigherFusion.GappedBoundary.Proofs.EndFusion
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.TransposeMultiples
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.SourceTransposition

/-!
# The endomorphisms of a 1-morphism out of a unit

The endomorphisms of a nonzero 1-morphism `f` out of a unit object of the fully dualizable part of
an embedding of fusion categories form a fusion category.  The 2-morphisms between 1-morphisms from
the unit to itself are equivalent to the endomorphisms of `f`, by whiskering with `f` and the
transposition along a left adjoint of `f`, and this equivalence keeps scalar multiples.

## Main results

* `HigherFusion.exists_isFusionCat_endCategory`: the endomorphisms of `f` are a fusion category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat BraidedDualizability.Reading CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable BraidedDualizability.ThreeCells

noncomputable section


namespace HigherFusion

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The 1-morphisms of a fully dualizable category have adjoints. -/
theorem admitsAdjointCells_one_of_isFullyDualizable (hD : IsFullyDualizableCategory D) :
    AdmitsAdjointCells ((D.obj (1 : ℕ)).cells 1) :=
  CobordismGeneral.DualPart.admitsAdjointCells_of_surjective
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by decide : 1 < 3)
      ((hD.1.2 (1 : ℕ)).2.2 _) _)
    (𝟙 _) (fun x => ⟨x, SSet.mapπ₀_id_apply x⟩)
    (((isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).1 hD).2.2 1 (by decide)
      (by decide))

/-- An identity arrow is isomorphic to the start of the degenerate witness. -/
theorem nonempty_idHom_iso_pathArrow {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (y : X.Obj) (p : (pathsTo X y).Obj) :
    Nonempty (hoCat.mk (X.idHom y) ≅ hoCat.mk (objMap (pathArrow X y) p)) := by
  have hL := isNFoldSegal_pathsTo hX.1 y
  have hw := isWeakEquivalence_toPoint_pathsTo (X := X) y
  obtain ⟨-, -, ⟨c⟩, -⟩ := trivial_homSpace_of_contractible (n := n) hL hw
    (objMap (startPath X y y) (X.idHom y)) p
  have := isIso_homMk_of_contractible (n := n) hL hw c.as
  exact ⟨eqToIso (congrArg hoCat.mk (objMap_pathArrow_idHom y).symm) ≪≫
    (hoCat.map (pathArrow X y)).mapIso (@asIso _ _ _ _ (hoCat.homMk c.as) this)⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Functors that keep products keep scalar multiples. -/
theorem isScalarMultiple_map {x y x' y' : (E.part.obj (1 : ℕ)).Obj}
    {k k' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
    {l l' : ((E.part.obj (1 : ℕ)).homSpace x' y').Obj}
    {T : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace k k') ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace x' y').homSpace l l')}
    (hT : ∀ {a} {φ : a ⟶ a} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := E.part) φ η θ →
      IsUnitMultiple (C := E.part) φ (T.map η) (T.map θ))
    {z : ℂ} {g h} {η θ : g ⟶ h} (H : E.IsScalarMultiple z η θ) :
    E.IsScalarMultiple z (T.map η) (T.map θ) :=
  let ⟨a, φ, hφ, hm⟩ := H
  ⟨a, φ, hφ, hT hm⟩

/-- The inverse of an equivalence that keeps products, followed by composition with a fixed cell,
keeps products. -/
theorem isUnitMultiple_inv_compLeft (hC : IsSymmetricMonoidalComplete D)
    {x y x' y' : (D.obj (1 : ℕ)).Obj} {k k' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    {l m o : ((D.obj (1 : ℕ)).homSpace x' y').Obj}
    (hY : IsCompleteNFoldSegal ((D.obj (1 : ℕ)).homSpace x' y'))
    (c : hoCat (((D.obj (1 : ℕ)).homSpace x' y').homSpace l m))
    (Q : hoCat (((D.obj (1 : ℕ)).homSpace x' y').homSpace m o) ⥤
      hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace k k')) [Q.IsEquivalence]
    (hQ : ∀ {a'} {φ : a' ⟶ a'} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := D) φ η θ →
      IsUnitMultiple (C := D) φ (Q.map η) (Q.map θ))
    {a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {g h : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace k k')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ ((Q.inv ⋙ compLeft (n := 0) hY o c).map η)
      ((Q.inv ⋙ compLeft (n := 0) hY o c).map θ) := by
  simp only [Functor.comp_map]
  exact (H.inv_map hC Q (fun H => hQ H)).compLeft hC _ _

/-- Composition with an invertible cell first is an equivalence. -/
theorem isEquivalence_compLeft_two {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y)
    {a b : Y.Obj} (c : Y.Obj) (j : (Y.homSpace a b).Obj) (hj : IsIso (hoCat.homMk j)) :
    (compLeft (n := 0) hY c (hoCat.mk j)).IsEquivalence :=
  @isEquivalence_compLeft 0 Y hY a b c j hj

/-- An equivalence that keeps products gives, composed with a cell composition with which is an
equivalence, one in the other direction. -/
theorem exists_transposed_keeps (hC : IsSymmetricMonoidalComplete D)
    {x y x' y' : (D.obj (1 : ℕ)).Obj} {k k' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    {l m o : ((D.obj (1 : ℕ)).homSpace x' y').Obj}
    {hY : IsCompleteNFoldSegal ((D.obj (1 : ℕ)).homSpace x' y')}
    {c : hoCat (((D.obj (1 : ℕ)).homSpace x' y').homSpace l m)}
    (hc : (compLeft (n := 0) hY o c).IsEquivalence)
    (Q : hoCat (((D.obj (1 : ℕ)).homSpace x' y').homSpace m o) ⥤
      hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace k k')) [Q.IsEquivalence]
    (hQ : ∀ {a'} {φ : a' ⟶ a'} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := D) φ η θ →
      IsUnitMultiple (C := D) φ (Q.map η) (Q.map θ)) :
    ∃ T : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace k k') ⥤
        hoCat (((D.obj (1 : ℕ)).homSpace x' y').homSpace l o), T.IsEquivalence ∧
      ∀ {a'} {φ : a' ⟶ a'} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := D) φ η θ →
        IsUnitMultiple (C := D) φ (T.map η) (T.map θ) :=
  ⟨Q.inv ⋙ compLeft (n := 0) hY o c, inferInstance,
    fun H => isUnitMultiple_inv_compLeft hC hY c Q hQ H⟩

/-- The endomorphisms of `f` are fusion when an equivalence onto them from the 2-morphisms out of
an identity-like 1-morphism keeps products. -/
theorem exists_isFusionCat_of_keeps {a b : (E.part.obj (1 : ℕ)).Obj}
    (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) (ha : IsUnitObj E.part a)
    {y w : ((E.part.obj (1 : ℕ)).homSpace a a).Obj}
    (k : (((E.part.obj (1 : ℕ)).homSpace a a).homSpace ((E.part.obj (1 : ℕ)).idHom a) y).Obj)
    (hk : IsIso (hoCat.homMk k))
    (Q : hoCat (((E.part.obj (1 : ℕ)).homSpace a a).homSpace y w) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f f)) [Q.IsEquivalence]
    (hQ : ∀ {a'} {φ : a' ⟶ a'} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := E.part) φ η θ →
      IsUnitMultiple (C := E.part) φ (Q.map η) (Q.map θ))
    (hf : ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f)))) :
    ∃ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f := by
  obtain ⟨T, hT, hm⟩ := exists_transposed_keeps E.part_complete
    (isEquivalence_compLeft_two (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) a a)
      w k hk) Q hQ
  exact exists_isFusionCat_of_transposition E f ha T (fun H => isScalarMultiple_map E hm H) hf

/-- Whiskering on the second side followed by composition with a fixed cell keeps products. -/
theorem isUnitMultiple_transposeMap (hC : IsSymmetricMonoidalComplete D)
    {x y z : (D.obj (1 : ℕ)).Obj} {k k' : ((D.obj (1 : ℕ)).homSpace y z).Obj}
    {l l' : ((D.obj (1 : ℕ)).homSpace x y).Obj} {m m' o : ((D.obj (1 : ℕ)).homSpace x z).Obj}
    (τ : (arrowSpan (hC.2 (1 : ℕ)) x y z).swap.Point k l m)
    (τ' : (arrowSpan (hC.2 (1 : ℕ)) x y z).swap.Point k' l' m')
    (j : hoCat (((D.obj (1 : ℕ)).homSpace y z).homSpace k k'))
    (hY : IsCompleteNFoldSegal ((D.obj (1 : ℕ)).homSpace x z))
    (e : hoCat (((D.obj (1 : ℕ)).homSpace x z).homSpace m' o))
    {a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {g h : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace l l')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ
      (((arrowSpan (hC.2 (1 : ℕ)) x y z).swap.whiskerFst τ τ' j ⋙ compRight hY m e).map η)
      (((arrowSpan (hC.2 (1 : ℕ)) x y z).swap.whiskerFst τ τ' j ⋙ compRight hY m e).map θ) := by
  simp only [Functor.comp_map]
  exact (H.whiskerFst_swap hC τ τ' j).compRight hC hY e

-- The implicit arguments of `arrowSpan` at `n := 0` are slow to unify with the literal `3`.
set_option maxHeartbeats 400000 in
/-- The endomorphisms of a nonzero 1-morphism of the fully dualizable part out
of a unit form a fusion category. -/
theorem exists_isFusionCat_endCategory {a b : (E.part.obj (1 : ℕ)).Obj}
    (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) (ha : IsUnitObj E.part a)
    (hf : ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f)))) :
    ∃ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f := by
  have hC := E.part_complete
  have hX := hC.2 (1 : ℕ)
  obtain ⟨w, f', p', τ', l, e₀, hQ⟩ :=
    exists_transposition_source (n := 0) hX
      (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2) f
  obtain ⟨j⟩ := nonempty_idHom_iso_pathArrow (n := 0) hX a
    (objMap (startPath (E.part.obj (1 : ℕ)) a b) f)
  obtain ⟨k, hk⟩ := exists_isIso_homMk (isCompleteNFoldSegal_homSpace hX a a).1 j
  have hY := isCompleteNFoldSegal_homSpace hX a b
  let Q := (arrowSpan (n := 0) hX a a b).swap.whiskerFst (leftUnitPoint hX a b f).swap τ'.swap l ⋙
    compRight hY f e₀
  exact @exists_isFusionCat_of_keeps C E a b f ha _ w k hk Q hQ
    (@fun a' φ g h η θ H => isUnitMultiple_transposeMap hC (leftUnitPoint hX a b f).swap τ'.swap l
      hY e₀ H) hf

end HigherFusion

end

