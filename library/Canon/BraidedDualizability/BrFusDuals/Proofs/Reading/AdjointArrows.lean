/-
Adjoints of arrows: equivalences, composites and commuting squares.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.WitnessCells

/-!
# Adjoints of arrows

In a complete fold Segal space whether the 1-cell of an arrow has adjoints only depends on its
class in the homotopy category; composites keep it, invertible classes have it, so it passes
along commuting squares with invertible sides.

* `BraidedDualizability.Reading.hasAdjointCells_of_homMk_eq`
* `BraidedDualizability.Reading.hasAdjointCells_of_comp_eq`
* `BraidedDualizability.Reading.hasAdjointCells_of_isIso`
* `BraidedDualizability.Reading.hasAdjointCells_of_square`
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.Reading

/-- A 1-morphism of a bicategory with inverses on both sides is invertible. -/
theorem isInvertible_of_left_right {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b}
    {l r : b ⟶ a} (i : l ≫ f ≅ 𝟙 b) (j : f ≫ r ≅ 𝟙 a) : IsInvertible f :=
  ⟨r, ⟨j.symm⟩, ⟨Bicategory.whiskerRightIso ((Bicategory.leftUnitor r).symm ≪≫
    Bicategory.whiskerRightIso i.symm r ≪≫ Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso l j ≪≫ Bicategory.rightUnitor l) f ≪≫ i⟩⟩

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X)

include hX

/-- Arrows of one class have 1-cells in one component. -/
theorem π₀_mk_cellOfArrow_of_homMk_eq {x y : X.Obj} {f g : (X.homSpace x y).Obj}
    (e : hoCat.homMk f = hoCat.homMk g) :
    SSet.π₀.mk (cellOfArrow f) = SSet.π₀.mk (cellOfArrow g) :=
  π₀_mk_cellOfArrow_congr hX ((isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hX x y) f g).2 (π₀_mk_eq_of_homMk_eq hX e))

/-- Having adjoints only depends on the class of an arrow. -/
theorem hasAdjointCells_of_homMk_eq {x y : X.Obj} {f g : (X.homSpace x y).Obj}
    (e : hoCat.homMk f = hoCat.homMk g) (hf : HasAdjointCells (X.cells 1) (cellOfArrow f)) :
    HasAdjointCells (X.cells 1) (cellOfArrow g) :=
  hf.congr (π₀_mk_cellOfArrow_of_homMk_eq hX e)

/-- Two arrows have a witness with the given classes of its first two sides. -/
theorem exists_witness {x y z : X.Obj} (f : (X.homSpace x y).Obj) (g : (X.homSpace y z).Obj) :
    ∃ t : (X.compSpace x y z).Obj, hoCat.homMk (objMap (X.compFirst x y z) t) = hoCat.homMk f ∧
      hoCat.homMk (objMap (X.compSecond x y z) t) = hoCat.homMk g ∧
      hoCat.homMk (objMap (X.compComposite x y z) t) = hoCat.homMk f ≫ hoCat.homMk g := by
  have := (isPairSpan_comp hX x y z).isEquivalence
  let Q := Functor.prod' (hoCat.map (X.compFirst x y z)) (hoCat.map (X.compSecond x y z))
  obtain ⟨t, ht⟩ := hoCat.mk_bijective.2 (Q.objPreimage (hoCat.mk f, hoCat.mk g))
  have i : Q.obj (hoCat.mk t) ≅ (hoCat.mk f, hoCat.mk g) :=
    Q.mapIso (eqToIso ht) ≪≫ Q.objObjPreimageIso _
  have h₁ : hoCat.homMk (objMap (X.compFirst x y z) t) = hoCat.homMk f :=
    hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace hX x y) ((eqToIso (hoCat.map_obj_mk _ t).symm) ≪≫
        (CategoryTheory.Prod.fst _ _).mapIso i))
  have h₂ : hoCat.homMk (objMap (X.compSecond x y z) t) = hoCat.homMk g :=
    hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace hX y z) ((eqToIso (hoCat.map_obj_mk _ t).symm) ≪≫
        (CategoryTheory.Prod.snd _ _).mapIso i))
  exact ⟨t, h₁, h₂, by rw [← h₁, ← h₂, hoCat.homMk_comp]⟩

/-- Composites of arrows with adjoints have adjoints. -/
theorem hasAdjointCells_of_comp_eq {x y z : X.Obj} {f : (X.homSpace x y).Obj}
    {g : (X.homSpace y z).Obj} {h : (X.homSpace x z).Obj}
    (e : hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk h)
    (hf : HasAdjointCells (X.cells 1) (cellOfArrow f))
    (hg : HasAdjointCells (X.cells 1) (cellOfArrow g)) :
    HasAdjointCells (X.cells 1) (cellOfArrow h) := by
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_witness hX f g
  replace hf := hasAdjointCells_of_homMk_eq hX h₁.symm hf
  replace hg := hasAdjointCells_of_homMk_eq hX h₂.symm hg
  refine hasAdjointCells_of_homMk_eq hX (h₃.trans e) ?_
  rw [← edgeOf_cellOfWitness_first] at hf
  rw [← edgeOf_cellOfWitness_second] at hg
  rw [← edgeOf_cellOfWitness_composite]
  let hr := isSegalSpace_oneCells_row hX.1.1
  let hc := isSegalSpace_oneCells_column hX.1.1
  let v : Fin 3 → levelPoint (X.cells 1) 0 := fun i =>
    levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) (cellOfWitness t)
  let F := valueArr hr hc (edgeOf (X.cells 1) (cellOfWitness t) 0 1) (x := v 0) (y := v 1)
    (IsPinned.levelMap_levelMap (by decide) _) (IsPinned.levelMap_levelMap (by decide) _)
  let G := valueArr hr hc (edgeOf (X.cells 1) (cellOfWitness t) 1 2) (x := v 1) (y := v 2)
    (IsPinned.levelMap_levelMap (by decide) _) (IsPinned.levelMap_levelMap (by decide) _)
  obtain ⟨i⟩ := nonempty_valueArr_comp_iso (hrows := hr) (hcols := hc) (cellOfWitness t)
    (x := v 0) (y := v 1) (z := v 2)
    (hx := IsPinned.levelMap_levelMap (by decide) _)
    (hy := IsPinned.levelMap_levelMap (by decide) _)
    (hy' := IsPinned.levelMap_levelMap (by decide) _)
    (hz := IsPinned.levelMap_levelMap (by decide) _)
    (hx' := IsPinned.levelMap_levelMap (by decide) _)
    (hz' := IsPinned.levelMap_levelMap (by decide) _)
  obtain ⟨⟨F', ⟨R₁⟩⟩, ⟨F'', ⟨L₁⟩⟩⟩ := exists_adjunctions_of_hasAdjointCells
    (hrows := hr) (hcols := hc) (isCompleteSegalSpace_oneCells_two hX) (F := F)
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_pinAt _)) hf
  obtain ⟨⟨G', ⟨R₂⟩⟩, ⟨G'', ⟨L₂⟩⟩⟩ := exists_adjunctions_of_hasAdjointCells
    (hrows := hr) (hcols := hc) (isCompleteSegalSpace_oneCells_two hX) (F := G)
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_pinAt _)) hg
  exact hasAdjointCells_pinnedι_of_adjunctions (hrows := hr) (hcols := hc)
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_pinAt _))
    ⟨_, ⟨(R₁.comp R₂).ofIsoLeft i.symm⟩⟩ ⟨_, ⟨(L₂.comp L₁).ofIsoRight i.symm⟩⟩

/-- An arrow whose class is invertible has adjoints. -/
theorem hasAdjointCells_of_isIso {x y : X.Obj} (f : (X.homSpace x y).Obj)
    [IsIso (hoCat.homMk f)] : HasAdjointCells (X.cells 1) (cellOfArrow f) := by
  obtain ⟨g, hg⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice (inv (hoCat.homMk f))
  obtain ⟨t, t₁, -, t₃⟩ := exists_witness hX f g
  obtain ⟨t', -, t₂', t₃'⟩ := exists_witness hX g f
  replace t₃ : hoCat.homMk (objMap (X.compComposite x y x) t) = hoCat.homMk (X.idHom x) := by
    rw [t₃, hg, IsIso.hom_inv_id, hoCat.homMk_idHom]
  replace t₃' : hoCat.homMk (objMap (X.compComposite y x y) t') = hoCat.homMk (X.idHom y) := by
    rw [t₃', hg, IsIso.inv_hom_id, hoCat.homMk_idHom]
  let hr := isSegalSpace_oneCells_row hX.1.1
  let hc := isSegalSpace_oneCells_column hX.1.1
  -- the first side of `t` has a right inverse and the second side of `t'` a left one
  have side : ∀ {p q r : X.Obj} (s : (X.compSpace p q r).Obj) {m : (X.homSpace p r).Obj}
      {w : levelPoint (X.cells 1) 0},
      hoCat.homMk (objMap (X.compComposite p q r) s) = hoCat.homMk m →
      cellOfArrow m = levelMap (SimplexCategory.σ (0 : Fin 1)) w →
      ∃ (a b c : MarkedBicat (isMarked_pinned hr hc)) (F : a ⟶ b) (G : b ⟶ c),
        mapPoint (pinnedι _) F.edge = cellOfArrow (objMap (X.compFirst p q r) s) ∧
        mapPoint (pinnedι _) G.edge = cellOfArrow (objMap (X.compSecond p q r) s) ∧
        IsInvertible (F ≫ G) := by
    intro p q r s m w e hw
    let v : Fin 3 → levelPoint (X.cells 1) 0 := fun i =>
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) (cellOfWitness s)
    obtain ⟨i⟩ := nonempty_valueArr_comp_iso (hrows := hr) (hcols := hc) (cellOfWitness s)
      (x := v 0) (y := v 1) (z := v 2)
      (hx := IsPinned.levelMap_levelMap (by decide) _)
      (hy := IsPinned.levelMap_levelMap (by decide) _)
      (hy' := IsPinned.levelMap_levelMap (by decide) _)
      (hz := IsPinned.levelMap_levelMap (by decide) _)
      (hx' := IsPinned.levelMap_levelMap (by decide) _)
      (hz' := IsPinned.levelMap_levelMap (by decide) _)
    refine ⟨_, _, _, _, _, (mapPoint_pinnedι_pinAt _).trans (edgeOf_cellOfWitness_first s),
      (mapPoint_pinnedι_pinAt _).trans (edgeOf_cellOfWitness_second s),
      IsInvertible.of_iso (isInvertible_of_π₀_eq_degenerate hr hc _ w ?_) i⟩
    exact (congrArg SSet.π₀.mk
      ((mapPoint_pinnedι_pinAt _).trans (edgeOf_cellOfWitness_composite s))).trans
        ((π₀_mk_cellOfArrow_of_homMk_eq hX e).trans (congrArg SSet.π₀.mk hw))
  obtain ⟨w, hw⟩ := cellOfArrow_idHom x
  obtain ⟨w', hw'⟩ := cellOfArrow_idHom y
  obtain ⟨a, b, c, F, G, hF, -, R, ⟨hR⟩, -⟩ := side t t₃ hw
  obtain ⟨a', b', c', G', F', -, hF', L, -, ⟨hL⟩⟩ := side t' t₃' hw'
  have eF : SSet.π₀.mk (mapPoint (pinnedι _) F.edge) = SSet.π₀.mk (cellOfArrow f) :=
    (congrArg SSet.π₀.mk hF).trans (π₀_mk_cellOfArrow_of_homMk_eq hX t₁)
  have eF' : SSet.π₀.mk (mapPoint (pinnedι _) F'.edge) = SSet.π₀.mk (cellOfArrow f) :=
    (congrArg SSet.π₀.mk hF').trans (π₀_mk_cellOfArrow_of_homMk_eq hX t₂')
  obtain ⟨j, k, hj, hk, ⟨i⟩⟩ := exists_conj_valueArr (hrows := hr) (hcols := hc)
    (cellOfArrow f) rfl rfl F' eF'
  obtain ⟨j₀, k₀, hj₀, hk₀, ⟨i₀⟩⟩ := exists_conj_valueArr (hrows := hr) (hcols := hc)
    (cellOfArrow f) rfl rfl F eF
  obtain ⟨j', -, ⟨jl⟩⟩ := hj₀
  obtain ⟨k', ⟨kr⟩, -⟩ := hk
  have lF : (L ≫ G') ≫ F' ≅ 𝟙 _ := Bicategory.associator _ _ _ ≪≫ hL
  have rF : F ≫ G ≫ R ≅ 𝟙 _ := (Bicategory.associator _ _ _).symm ≪≫ hR.symm
  let V := valueArr hr hc (cellOfArrow f) (x := startOf (cellOfArrow f)) rfl rfl
  have hV : IsInvertible V := by
    refine isInvertible_of_left_right (l := k ≫ (L ≫ G') ≫ j) (r := k₀ ≫ (G ≫ R) ≫ j₀) ?_ ?_
    · exact Bicategory.whiskerLeftIso _ ((Bicategory.rightUnitor V).symm ≪≫
          Bicategory.whiskerLeftIso V kr ≪≫ (Bicategory.associator _ _ _).symm) ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso
          (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso k
            (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (L ≫ G') i.symm ≪≫ lF) ≪≫
            Bicategory.rightUnitor k) k' ≪≫ kr.symm
    · exact Bicategory.whiskerRightIso ((Bicategory.leftUnitor V).symm ≪≫
          Bicategory.whiskerRightIso jl.symm V ≪≫ Bicategory.associator _ _ _) _ ≪≫
        Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso j'
          ((Bicategory.associator _ _ _).symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
            Bicategory.whiskerRightIso (Bicategory.whiskerRightIso
              (Bicategory.associator _ _ _ ≪≫ i₀.symm) (G ≫ R) ≪≫ rF) j₀ ≪≫
            Bicategory.leftUnitor j₀) ≪≫ jl
  obtain ⟨e, he⟩ := isInvertible_iff_exists_equivalence.1 hV
  have A : Bicategory.Adjunction e.hom e.inv :=
    ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩
  let e' := Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  have A' : Bicategory.Adjunction e.inv e.hom :=
    ⟨e'.unit.hom, e'.counit.hom, e'.left_triangle_hom, e'.right_triangle_hom⟩
  rw [he] at A A'
  exact hasAdjointCells_pinnedι_of_adjunctions (hrows := hr) (hcols := hc)
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_pinAt _)) ⟨_, ⟨A⟩⟩ ⟨_, ⟨A'⟩⟩

/-- Adjoints pass along commuting squares of classes with invertible sides. -/
theorem hasAdjointCells_of_square {x y x' y' : X.Obj} {f : (X.homSpace x y).Obj}
    {f' : (X.homSpace x' y').Obj} {a : (X.homSpace x x').Obj} {b : (X.homSpace y y').Obj}
    [IsIso (hoCat.homMk a)] [IsIso (hoCat.homMk b)]
    (e : hoCat.homMk f ≫ hoCat.homMk b = hoCat.homMk a ≫ hoCat.homMk f')
    (hf : HasAdjointCells (X.cells 1) (cellOfArrow f)) :
    HasAdjointCells (X.cells 1) (cellOfArrow f') := by
  obtain ⟨a', ha'⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice (inv (hoCat.homMk a))
  obtain ⟨p, hp⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice
    (hoCat.homMk f ≫ hoCat.homMk b)
  have : IsIso (hoCat.homMk a') := by rw [ha']; infer_instance
  refine hasAdjointCells_of_comp_eq hX (f := a') (g := p) ?_
    (hasAdjointCells_of_isIso hX a')
    (hasAdjointCells_of_comp_eq hX hp.symm hf (hasAdjointCells_of_isIso hX b))
  rw [ha', hp, e, IsIso.inv_hom_id_assoc]

end BraidedDualizability.Reading

end
