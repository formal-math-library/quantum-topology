/-
Units of adjunctions out of a unit object of the part are cut.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.AdjointComposite
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.KuennethSummands
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.CutUnits
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.SourceTransposition

/-!
# Cut units out of a unit object

In the fully dualizable part let `F ⊣ G` be an adjunction out of a unit object, `F` having more
than one endomorphism. Its unit is then not zero, so it has an exact inclusion as a retract, and
transposing this retract gives a reading of a retract of the identity of `F` that cuts the unit
to it.

* `HigherFusion.cutsUnit_of_retract`: cut units from a retract of the unit.
* `HigherFusion.FusEmbedding.cutsUnit_of_nontrivial`: **cut units out of a unit object.**
* `HigherFusion.FusEmbedding.nontrivial_end`: non-zero arrows have two classes of endomorphisms.
-/

universe w₁ v₁ u₁

open CategoryTheory CategoryTheory.Limits Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open TensorCat
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable
open BraidedDualizability.ThreeCells (startPath)
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Transpose

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {a b : K} {F : a ⟶ b} {G : b ⟶ a}
  (adj : Bicategory.Adjunction F G)

/-- A 2-morphism out of the identity is the unit cut by its transpose. -/
theorem unit_whiskerRight_transpose (c : 𝟙 a ⟶ F ≫ G) :
    adj.unit ≫ ((λ_ F).inv ≫ adj.homEquiv₂.symm c) ▷ G = c := by
  conv_rhs => rw [← adj.homEquiv₂.apply_symm_apply c, Bicategory.Adjunction.homEquiv₂_apply]
  simp [Bicategory.leftUnitor_inv_whiskerRight, Bicategory.unitors_equal]

/-- The unit is transposed to the identity. -/
theorem transpose_unit : (λ_ F).inv ≫ adj.homEquiv₂.symm adj.unit = 𝟙 F := by
  have h : adj.homEquiv₂.symm adj.unit = (λ_ F).hom := by
    rw [Equiv.symm_apply_eq, Bicategory.Adjunction.homEquiv₂_apply]
    simp
  rw [h, Iso.inv_hom_id]

/-- An endomorphism of the left adjoint is determined by the unit it cuts. -/
theorem eq_of_unit_whiskerRight_eq {E E' : F ⟶ F} (h : adj.unit ≫ E ▷ G = adj.unit ≫ E' ▷ G) :
    E = E' := by
  have key : ∀ T : F ⟶ F, (λ_ F).inv ≫ adj.homEquiv₂.symm (adj.unit ≫ T ▷ G) = T := fun T => by
    have h : adj.homEquiv₂.symm (adj.unit ≫ T ▷ G) = (λ_ F).hom ≫ T := by
      rw [Equiv.symm_apply_eq, Bicategory.Adjunction.homEquiv₂_apply]
      simp
    rw [h, Iso.inv_hom_id_assoc]
  rw [← key E, h, key E']

end Transpose

/-- **A unit with an exact inclusion as a retract is cut.** -/
theorem cutsUnit_of_retract {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    {hX : IsCompleteNFoldSegal X} {u y : X.Obj}
    {F : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX y}
    {G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX u}
    (adj : Bicategory.Adjunction F G) {w : (X.homSpace u u).Obj}
    (ψ : (arrowHom hX u u).obj (hoCat.mk w) ≅ F ≫ G)
    (j : 𝟙 _ ≅ (arrowHom hX u u).obj (hoCat.mk (X.idHom u)))
    {η₀ y₀ : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)}
    (hη : (arrowHom hX u u).map (hoCat.homMk η₀.as) = j.inv ≫ adj.unit ≫ ψ.inv)
    (R : Retract y₀ η₀) (hy₀ : IsExactInclusion y₀) : CutsUnit hX adj := by
  obtain ⟨k, ⟨iF⟩⟩ := exists_arrowHom_iso hX F
  let A := arrowHom hX u u
  obtain ⟨Φ, hΦ⟩ := exists_whiskerRightFunctor hX k (a := X.idHom u) (a' := w) (d := k) (d' := k)
    ((λ_ _).inv ≫ j.hom ▷ _)
    (_ ◁ iF.inv ≫ ψ.hom ▷ F ≫ (α_ F G F).hom ≫ F ◁ adj.counit ≫ (ρ_ F).hom ≫ iF.hom)
  have hΦ' : ∀ e : hoCat ((X.homSpace u u).homSpace (X.idHom u) w),
      (arrowHom hX u y).map (hoCat.homMk (Φ.obj e).as) = iF.inv ≫ ((λ_ F).inv ≫
        adj.homEquiv₂.symm (j.hom ≫ A.map (hoCat.homMk e.as) ≫ ψ.hom)) ≫ iF.hom := fun e => by
    rw [hΦ, Bicategory.Adjunction.homEquiv₂_symm_apply]
    simp [A, ← Bicategory.whisker_exchange_assoc]
  obtain ⟨i₀⟩ := nonempty_iso_of_homMk_eq (isCompleteNFoldSegal_homSpace hX u y)
    (a := (Φ.obj η₀).as) (a' := (X.homSpace u y).idHom k) ((arrowHom hX u y).map_injective (by
      rw [hΦ', hη, hoCat.homMk_idHom, CategoryTheory.Functor.map_id]
      simp [transpose_unit]))
  obtain ⟨l, hl, hl'⟩ := hy₀
  refine ⟨_, ⟨k, iF, hoCat.homMk (Φ.obj y₀).as, ⟨_, rfl, ⟨(R.map Φ).trans (Retract.ofIso i₀)⟩⟩,
    rfl⟩, ψ.inv ≫ A.map l ≫ j.inv, ?_⟩
  have e : adj.unit ≫ (iF.hom ≫ (arrowHom hX u y).map (hoCat.homMk (Φ.obj y₀).as) ≫ iF.inv) ▷ G =
      j.hom ≫ A.map (hoCat.homMk y₀.as) ≫ ψ.hom := by
    refine Eq.trans ?_
      (unit_whiskerRight_transpose adj (j.hom ≫ A.map (hoCat.homMk y₀.as) ≫ ψ.hom))
    rw [hΦ']
    simp
  rw [e]
  refine ⟨?_, w, ψ.symm, l ≫ hoCat.homMk y₀.as, hl', ?_⟩
  · have h := congrArg A.map hl
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
    simp [reassoc_of% h]
  · simp [A]

/-- The unit of an adjunction is read from a class at the identity. -/
theorem exists_unit_reading {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {u y : X.Obj}
    {F : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX y}
    {G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX u}
    (adj : Bicategory.Adjunction F G) :
    ∃ (w : (X.homSpace u u).Obj) (ψ : (arrowHom hX u u).obj (hoCat.mk w) ≅ F ≫ G)
      (j : 𝟙 _ ≅ (arrowHom hX u u).obj (hoCat.mk (X.idHom u)))
      (η₀ : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)),
      (arrowHom hX u u).map (hoCat.homMk η₀.as) = j.inv ≫ adj.unit ≫ ψ.inv := by
  obtain ⟨w, ⟨ψ⟩⟩ := exists_arrowHom_iso hX (F ≫ G)
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX u
  obtain ⟨η, hη⟩ := hoCat.exists_homMk_eq
    (isCompleteNFoldSegal_homSpace hX u u).1.isSegalSpace_zeroSlice
    ((arrowHom hX u u).preimage (j.hom ≫ adj.unit ≫ ψ.hom))
  exact ⟨w, ψ.symm, j.symm, hoCat.mk η, (congrArg _ hη).trans (Functor.map_preimage _ _)⟩

/-- When composing with the classes of 2-morphisms keeps the class of the unit, the left adjoint has
one endomorphism only. -/
theorem subsingleton_end_of_comp_eq {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    {hX : IsCompleteNFoldSegal X} {u y : X.Obj}
    {F : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX y}
    {G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX u}
    (adj : Bicategory.Adjunction F G) {w : (X.homSpace u u).Obj}
    (ψ : (arrowHom hX u u).obj (hoCat.mk w) ≅ F ≫ G)
    (j : 𝟙 _ ≅ (arrowHom hX u u).obj (hoCat.mk (X.idHom u)))
    {η₀ : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)}
    (hη : (arrowHom hX u u).map (hoCat.homMk η₀.as) = j.inv ≫ adj.unit ≫ ψ.inv)
    (h : ∀ d : ((X.homSpace u u).homSpace w w).Obj,
      hoCat.homMk η₀.as ≫ hoCat.homMk d = hoCat.homMk η₀.as) : Subsingleton (F ⟶ F) := by
  have key : ∀ T : F ⟶ F, T = 𝟙 F := fun T => by
    obtain ⟨d, hd⟩ := hoCat.exists_homMk_eq
      (isCompleteNFoldSegal_homSpace hX u u).1.isSegalSpace_zeroSlice
      ((arrowHom hX u u).preimage (ψ.hom ≫ T ▷ G ≫ ψ.inv))
    have e := congrArg (arrowHom hX u u).map (h d)
    rw [Functor.map_comp, hd, Functor.map_preimage, hη] at e
    refine eq_of_unit_whiskerRight_eq adj ?_
    simpa using congrArg (fun t => j.hom ≫ t ≫ ψ.hom) e
  exact ⟨fun T T' => (key T).trans (key T').symm⟩

/-- A zero class absorbs composition when the composite has one endomorphism only. -/
theorem homMk_comp_eq_of_isZero {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {a b : Y.Obj} {η₀ : hoCat (Y.homSpace a b)}
    (hz : IsZero η₀) (d : hoCat (Y.homSpace b b))
    (hp : Subsingleton (End ((compFunctor hY a b b).obj (η₀, d)))) :
    hoCat.homMk η₀.as ≫ hoCat.homMk d.as = hoCat.homMk η₀.as :=
  (homMk_compFunctor_obj hY η₀ d).symm.trans
    (homMk_eq_of_iso hY ⟨hz.from_ _, hz.to_ _, hp.elim _ _, hz.eq_of_src _ _⟩)

/-- **Units are cut** when zero classes absorb composition and other classes have exact inclusions
as retracts, and the left adjoint has more than one endomorphism. -/
theorem cutsUnit_of_summands {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    {hX : IsCompleteNFoldSegal X} {u y : X.Obj} {F : markedObj (n := n + 1) hX u ⟶ markedObj
        (n := n + 1) hX y}
    {G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX u}
    (adj : Bicategory.Adjunction F G) [Nontrivial (F ⟶ F)]
    (hnull : ∀ {w : (X.homSpace u u).Obj}
      {η₀ : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)}, IsZero η₀ →
      ∀ d : hoCat ((X.homSpace u u).homSpace w w),
        hoCat.homMk η₀.as ≫ hoCat.homMk d.as = hoCat.homMk η₀.as)
    (hsummand : ∀ {w : (X.homSpace u u).Obj}
      (η₀ : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)), ¬ IsZero η₀ →
      ∃ y₀, IsExactInclusion y₀ ∧ ∃ i : y₀ ⟶ η₀, ∃ r : η₀ ⟶ y₀, i ≫ r = 𝟙 y₀) :
    CutsUnit hX adj := by
  obtain ⟨w, ψ, j, η₀, hη⟩ := exists_unit_reading hX adj
  have hne : ¬ IsZero η₀ := fun hz => not_subsingleton (F ⟶ F)
    (subsingleton_end_of_comp_eq adj ψ j hη fun d => hnull hz (hoCat.mk d))
  obtain ⟨y₀, hy₀, i, r, hir⟩ := hsummand η₀ hne
  exact cutsUnit_of_retract adj ψ j hη ⟨i, r, hir⟩ hy₀

/-- An object with a zero loop and more than one endomorphism of its identity loop has more than
one class of loops. -/
theorem nontrivial_end_of_isZero {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {f : Y.Obj} {Z : hoCat (Y.homSpace f f)} (hZ : IsZero Z)
    (hf : ¬ Subsingleton (End (hoCat.mk (Y.idHom f)))) : Nontrivial (End (hoCat.mk f)) := by
  refine (subsingleton_or_nontrivial _).resolve_left fun hs => hf ?_
  obtain ⟨k⟩ := nonempty_iso_of_homMk_eq hY (a := Z.as) (a' := Y.idHom f) (hs.elim _ _)
  exact ⟨(hZ.of_iso k.symm).eq_of_src⟩

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A zero class at a unit object absorbs composition. -/
theorem comp_eq_of_isZero {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    {w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj}
    {η₀ : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) w)}
    (hz : IsZero η₀) (d : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace w w)) :
    hoCat.homMk η₀.as ≫ hoCat.homMk d.as = hoCat.homMk η₀.as := by
  obtain ⟨c, φ, hφ⟩ := E.exists_isScalar 0
  have : Subsingleton (End η₀) := ⟨hz.eq_of_src⟩
  have H := (IsNullCell.of_subsingleton E.part_complete (φ := φ) (o := c) (Iso.refl _)
    η₀).compFunctor_first E.part_complete d
  exact homMk_comp_eq_of_isZero (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u) hz d
    ⟨(IsNullCell.isZero E hu hφ H).eq_of_src⟩

/-- **Adjunctions out of a unit object have cut units** when the left adjoint has more than one
endomorphism. -/
theorem cutsUnit_of_nontrivial {u y : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    {F : markedObj (n := 1) (E.part_complete.2 (1 : ℕ)) u ⟶
      markedObj (n := 1) (E.part_complete.2 (1 : ℕ)) y}
    {G : markedObj (n := 1) (E.part_complete.2 (1 : ℕ)) y ⟶
      markedObj (n := 1) (E.part_complete.2 (1 : ℕ)) u}
    (adj : Bicategory.Adjunction F G) [Nontrivial (F ⟶ F)] :
    CutsUnit (n := 0) (E.part_complete.2 (1 : ℕ)) adj :=
  cutsUnit_of_summands (n := 0) (hX := E.part_complete.2 (1 : ℕ)) adj
    (fun hz d => E.comp_eq_of_isZero hu hz d) fun η₀ hne =>
    let ⟨y₀, _, h⟩ := E.exists_summand hu _ η₀ hne
    ⟨y₀, h⟩

set_option maxHeartbeats 800000 in
/-- **A non-zero arrow out of a unit object has more than one class of endomorphisms.** -/
theorem nontrivial_end {u x : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (f : ((E.part.obj (1 : ℕ)).homSpace u x).Obj)
    (hf : ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u x).idHom f)))) :
    Nontrivial (End (hoCat.mk f)) := by
  obtain ⟨w, f', p', τ', l, e₀, hT⟩ := exists_transposition_source (n := 0)
    (E.part_complete.2 (1 : ℕ))
    (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2) f
  obtain ⟨i⟩ := nonempty_idHom_iso_pathArrow (n := 0) (E.part_complete.2 (1 : ℕ)) u
    (objMap (startPath (E.part.obj (1 : ℕ)) u x) f)
  obtain ⟨c, d, hc⟩ := exists_comp_equivalence (n := 0)
    (isCompleteNFoldSegal_homSpace (n := 2) (E.part_complete.2 (1 : ℕ)) u u) i
    (Iso.refl (hoCat.mk w))
  obtain ⟨M, -, L, hL, -⟩ := E.exists_linearComparison_unitArrow hu w
  have hz := @isZero_obj_of_isEquivalence _ _ _ _ _ hT _
    (@isZero_obj_of_isEquivalence _ _ _ _ _ hc _
      (isZero_obj_of_isEquivalence L.inv (isZero_zero M.carrier)))
  exact nontrivial_end_of_isZero (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u x)
    hz hf

end FusEmbedding

end HigherFusion

end
