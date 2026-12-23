import Canon.AlgebraicTopology.Theta.EndSpace
import Canon.CobordismLurie.FunctorCategory.Proofs.GenericCell
import Canon.Lemmas.AlgebraicTopology.Theta.Proofs.CellTower
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.Proofs.EndomorphismInvariance
import Canon.Lemmas.HigherCat.WalkingCellEndomorphisms

/-!
# Endomorphisms in presheaves of spaces on `Θ_N`

Ayala and Francis take `(∞, N)`-categories to be sheaves of spaces on Joyal's category `Θ_N`.  There
the space of `k`-endomorphisms of an object is the homotopy fibre of the source-target map, from
the `k`-morphisms to the boundaries of `k`-cells, over the boundary of the `k`-fold identity.  In an
N-fold Segal space it is `HigherCat.kEnd`.  The two agree when the N-fold Segal space is that of the
sheaf.

## Main definitions and results

* `CategoryTheory.Theta.exists_kEnd_singularSpace`: the N-fold Segal space of a presheaf.
* `CategoryTheory.Theta.exists_kEnd_endSpace`: any N-fold Segal space weakly equivalent to it.
-/

universe u

open CategoryTheory Opposite Simplicial HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace CategoryTheory.Theta

variable {N : ℕ} (F : (Theta N)ᵒᵖ ⥤ TopCat.{u})

/-- There is only one map to the `0`-cell. -/
theorem subsingleton_hom_cell_zero (N : ℕ) (T : Theta N) :
    Subsingleton (T ⟶ cell N 0 (Nat.zero_le N)) := by
  cases N with
  | zero =>
    have h (a b : Discrete PUnit.{1}) : Subsingleton (a ⟶ b) := inferInstance
    exact ⟨fun f g => Quiver.Hom.unop_inj ((h _ _).elim _ _)⟩
  | succ N => exact ⟨fun f g => Quiver.Hom.unop_inj (Wreath.Hom.ext'
      (X := (cell (N + 1) 0 (Nat.zero_le _)).unop) (Y := T.unop)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) fun i =>
        (isEmpty_edges_zero.false i).elim)⟩

/-- The object of the N-uple simplicial space given by an object of a presheaf of spaces. -/
noncomputable def singularObj (y : objects F) : (singularSpace F).Obj :=
  TopCat.toSSetObj₀Equiv.symm (F.map (cellIso N 0 (Nat.zero_le N)).hom.op y)

/-- The transformation of a `k`-morphism takes it as its value at the generic cell. -/
theorem toWalkingCell_comp_evalAt (k : ℕ) (h : k ≤ N) :
    toWalkingCell F k h ≫ coherentNat.evalAt (F := walkingCell.{u} N k ⋙ discrete)
        (op (cellIndex N k)) (ULift.up (Quot.mk _ (𝟙 (cellIndex N k)))) =
      TopCat.toSSet.map (F.map (cellIso N k h).hom.op) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (((isStrictlyGlobular_singularSpace F).cellFamily _).toCoherentNat_evalAt _ _)).trans ?_)
  exact (congrArg (_ ≫ ·) ((singularSpace F).map_id _)).trans (Category.comp_id _)

/-- The `k`-morphisms are the transformations out of the walking `k`-cell. -/
theorem isWeakEquivalence_toWalkingCell (hF : IsNFoldSegal (singularSpace F)) (k : ℕ) (h : k ≤ N) :
    IsWeakEquivalence (toWalkingCell F k h) :=
  IsWeakEquivalence.of_comp_right (CobordismLurie.FunctorCategory.isWeakEquivalence_evalCell
    (X := singularSpace F) (cellIndex N k) (fun _ => TopCat.kanComplex_toSSet_obj _) hF) (by
      refine (congrArg IsWeakEquivalence (toWalkingCell_comp_evalAt F k h)).mpr ?_
      exact isWeakEquivalence_of_isIso _)

/-- The transformation of an identity is the constant map. -/
theorem toWalkingCell_identities (k : ℕ) (h : k ≤ N) (y : objects F) :
    (toWalkingCell F k h).app (op ⦋0⦌)
        (TopCat.toSSetObj₀Equiv.symm (identities F 0 k (Nat.zero_le k) h y)) =
      coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt (walkingCell.{u} N k ⋙ discrete)
        (singularObj F y)) := by
  refine ((isStrictlyGlobular_singularSpace F).cellFamily _).toCoherentNat_app_zero _ _ ?_
  rintro d ⟨⟨f⟩⟩
  let a := (fromMultisimplex N).map f
  let b : _ ⟶ (fromMultisimplex N).obj (cellIndex N 0) :=
    (fromMultisimplex N).map (toZero d.unop)
  let s := cellDegeneracies N 0 k h (Nat.zero_le k)
  have e : F.map s.op ≫ F.map (cellIso N k h).hom.op ≫ F.map a.op =
      F.map (cellIso N 0 (Nat.zero_le N)).hom.op ≫ F.map b.op := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_comp]
    exact congrArg (fun t => F.map (Quiver.Hom.op t))
      ((subsingleton_hom_cell_zero N _).elim ((a ≫ (cellIso N k h).hom) ≫ s)
        (b ≫ (cellIso N 0 (Nat.zero_le N)).hom))
  exact congrArg TopCat.toSSetObj₀Equiv.symm (ConcreteCategory.congr_hom e y)

/-- The `k`-morphism under a `k`-endomorphism. -/
def endSpace.toCell (k : ℕ) (h : k ≤ N) (y : objects F) : endSpace F k h y ⟶ kMorphisms F k h :=
  TopCat.ofHom ⟨fun t => t.1.2.1, by fun_prop⟩

/-- The singular complex of the space of endomorphisms is the homotopy fibre of the singular map. -/
theorem exists_endSpace_of_hoPullback (k : ℕ) (h : k ≤ N) (y : objects F) {x : Δ[0] ⟶ _}
    (hx : x = SSet.const (TopCat.toSSetObj₀Equiv.symm (identities F 0 k (Nat.zero_le k) h y))) :
    ∃ t : hoPullback (TopCat.toSSet.map (sourceTarget F k h))
        (x ≫ TopCat.toSSet.map (sourceTarget F k h)) ⟶ TopCat.toSSet.obj (endSpace F k h y),
      IsWeakEquivalence t ∧
      t ≫ TopCat.toSSet.map (endSpace.toCell F k h y) = hoPullback.fst _ _ := by
  subst hx
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let b := sourceTarget F k h (identities F 0 k (Nat.zero_le k) h y)
  let g : TopCat.of PUnit.{u + 1} ⟶ _ := TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} b)
  have := isIso_singularPullback (sourceTarget F k h) g
  let u : Δ[0] ⟶ TopCat.toSSet.obj (TopCat.of PUnit.{u + 1}) :=
    SSet.const (TopCat.toSSetObj₀Equiv.symm PUnit.unit)
  have : IsIso u := Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀
    (TopCat.isTerminalPUnit.isTerminalObj TopCat.toSSet _) u
  let t := hoPullback.map (f := TopCat.toSSet.map (sourceTarget F k h))
    (g := SSet.const (TopCat.toSSetObj₀Equiv.symm (identities F 0 k (Nat.zero_le k) h y)) ≫
      TopCat.toSSet.map (sourceTarget F k h)) (f' := TopCat.toSSet.map (sourceTarget F k h))
    (g' := TopCat.toSSet.map g) (𝟙 _) u (𝟙 _) rfl rfl
  have ht : IsWeakEquivalence t := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso u) (isWeakEquivalence_id _) _ _
  refine ⟨t ≫ inv (singularPullback (sourceTarget F k h) g),
    ht.comp (isWeakEquivalence_of_isIso _), ?_⟩
  have e : inv (singularPullback (sourceTarget F k h) g) ≫
      TopCat.toSSet.map (endSpace.toCell F k h y) = hoPullback.fst _ _ :=
    (IsIso.inv_comp_eq _).2 (singularPullback_fst _ _).symm
  exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) e).trans
    ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)))

/-- **Endomorphisms of an object of a presheaf of spaces**: when its N-uple simplicial space is an
N-fold Segal space, the `k`-endomorphisms of an object in both are weakly equivalent, compatibly
with the `k`-morphisms under them. -/
theorem exists_kEnd_singularSpace (hF : IsNFoldSegal (singularSpace F)) (k : ℕ) (h : k ≤ N)
    (y : objects F) :
    ∃ e : kEnd k (singularSpace F) (singularObj F y) ⟶ TopCat.toSSet.obj (endSpace F k h y),
      IsWeakEquivalence e ∧
      HomotopyClass.mk (e ≫ TopCat.toSSet.map (endSpace.toCell F k h y) ≫
        TopCat.toSSet.map (F.map (cellIso N k h).hom.op)) =
          HomotopyClass.mk (kEnd.toCell k (singularSpace F) (singularObj F y)) := by
  have hK : ∀ d, SSet.KanComplex ((singularSpace F).obj d) := fun _ =>
    TopCat.kanComplex_toSSet_obj _
  have hi := isWeakEquivalence_toWalkingCell F hF k h
  have := coherentNat.kanComplex_of_kanComplex
    (F := walkingCell.{u} N k ⋙ discrete) hK
  have := coherentNat.kanComplex_of_kanComplex
    (F := (walkingCellBoundary.{u} N k).toFunctor ⋙ discrete) hK
  let x : Δ[0] ⟶ TopCat.toSSet.obj (kMorphisms F k h) :=
    SSet.const (TopCat.toSSetObj₀Equiv.symm (identities F 0 k (Nat.zero_le k) h y))
  let q := coherentNat.res (walkingCellBoundary.{u} N k).ι (singularSpace F)
  let v := coherentNat.evalAt (F := walkingCell.{u} N k ⋙ discrete) (G := singularSpace F)
    (op (cellIndex N k)) (ULift.up (Quot.mk _ (𝟙 (cellIndex N k))))
  have hx : x ≫ toWalkingCell F k h ≫ q = SSet.const (coherentNat.ofNatTrans
      (NUpleSimplicialSpace.constAt _ (singularObj F y))) := by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    refine (congrArg (q.app (op ⦋0⦌)) (toWalkingCell_identities F k h y)).trans ?_
    exact (coherentNat.precomp_ofNatTrans _ _).trans
      (congrArg coherentNat.ofNatTrans (NUpleSimplicialSpace.comp_constAt _ _))
  have key : ∀ z, x ≫ toWalkingCell F k h ≫ q = z →
      ∃ e : hoPullback q z ⟶ hoPullback (TopCat.toSSet.map (sourceTarget F k h))
          (x ≫ TopCat.toSSet.map (sourceTarget F k h)), IsWeakEquivalence e ∧
        HomotopyClass.mk (e ≫ hoPullback.fst _ _ ≫ toWalkingCell F k h) =
          HomotopyClass.mk (hoPullback.fst q z) := by
    rintro _ rfl
    exact (baseComparison F (isWeakEquivalence_toWalkingCell F hF) k h).exists_fibre_map hi x
  obtain ⟨e, he, hf⟩ := key _ hx
  obtain ⟨m, hm, hmc⟩ := exists_kEnd_of_walkingCell hK k (singularObj F y)
  obtain ⟨t, ht, htc⟩ := exists_endSpace_of_hoPullback F k h y (x := x) rfl
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := coherentNat.kanComplex_of_kanComplex (F := representable.{u} (cellIndex N k)) hK
  have := coherentNat.kanComplex_of_kanComplex (F := representableBoundary.{u} (cellIndex N k)) hK
  have := kanComplex_hoPullback q (SSet.const (coherentNat.ofNatTrans
      (NUpleSimplicialSpace.constAt _ (singularObj F y))) : Δ[0] ⟶ _)
  have : SSet.KanComplex (kEnd k (singularSpace F) (singularObj F y)) := kanComplex_hoPullback _ _
  obtain ⟨j, h₁, h₂⟩ := hm.exists_homotopyInverse
  refine ⟨j ≫ e ≫ t, (isWeakEquivalence_of_homotopyInverse j m h₂ h₁).comp (he.comp ht), ?_⟩
  have a₁ : (j ≫ e ≫ t) ≫ TopCat.toSSet.map (endSpace.toCell F k h y) ≫
      TopCat.toSSet.map (F.map (cellIso N k h).hom.op) =
        j ≫ (e ≫ hoPullback.fst _ _ ≫ toWalkingCell F k h) ≫ v := by
    rw [← toWalkingCell_comp_evalAt, ← htc]
    simp only [Category.assoc]
    rfl
  rw [a₁]
  refine (HomotopyClass.mk_comp_congr_right j (HomotopyClass.mk_comp_congr_left hf v)).trans ?_
  rw [← hmc, ← Category.assoc]
  exact (HomotopyClass.mk_comp_congr_left h₂ _).trans (congrArg _ (Category.id_comp _))

/-- **Endomorphisms in the model of presheaves on `Θ_N`**: let an N-fold Segal space `C` with Kan
levels be weakly equivalent to the N-uple simplicial space of a presheaf of spaces `F`.  The
`k`-endomorphisms of an object of `C` are those of any object of `F` in the corresponding component,
compatibly with the `k`-morphisms under them. -/
theorem exists_kEnd_endSpace {C D : NUpleSimplicialSpace.{u} N}
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (hD : ∀ d, SSet.KanComplex (D.obj d))
    (hS : IsNFoldSegal C) {φ : C ⟶ D} (hφ : ∀ d, IsWeakEquivalence (φ.app d))
    {ψ : singularSpace F ⟶ D} (hψ : ∀ d, IsWeakEquivalence (ψ.app d)) (k : ℕ) (h : k ≤ N)
    {x : C.Obj} {y : objects F} (hxy : SSet.π₀.mk (NUpleSimplicialSpace.objMap φ x) =
      SSet.π₀.mk (NUpleSimplicialSpace.objMap ψ (singularObj F y))) :
    ∃ e : kEnd k C x ⟶ TopCat.toSSet.obj (endSpace F k h y), IsWeakEquivalence e ∧
      HomotopyClass.mk (e ≫ TopCat.toSSet.map (endSpace.toCell F k h y) ≫
        TopCat.toSSet.map (F.map (cellIso N k h).hom.op) ≫ ψ.app (op (cellIndex N k))) =
          HomotopyClass.mk (kEnd.toCell k C x ≫ φ.app (op (cellIndex N k))) := by
  have hK : ∀ d, SSet.KanComplex ((singularSpace F).obj d) := fun _ =>
    TopCat.kanComplex_toSSet_obj _
  have hF : IsNFoldSegal (singularSpace F) :=
    (FurtherTheory.FusionLoops.HigherCat.isNFoldSegal_iff_of_levelwise ψ hK hD hψ).2
      ((FurtherTheory.FusionLoops.HigherCat.isNFoldSegal_iff_of_levelwise φ hC hD hφ).1 hS)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hE {X : NUpleSimplicialSpace.{u} N} (hX : ∀ d, SSet.KanComplex (X.obj d)) (z : X.Obj) :
      SSet.KanComplex (kEnd k X z) :=
    have := coherentNat.kanComplex_of_kanComplex (F := representable.{u} (cellIndex N k)) hX
    have := coherentNat.kanComplex_of_kanComplex
      (F := representableBoundary.{u} (cellIndex N k)) hX
    kanComplex_hoPullback _ _
  obtain ⟨a, ha, hac⟩ := exists_kEnd_map hC hD hφ k hxy
  obtain ⟨b, hb, hbc⟩ := exists_kEnd_map hK hD hψ k (x := singularObj F y) rfl
  obtain ⟨e, he, hec⟩ := exists_kEnd_singularSpace F hF k h y
  have := hE hK (singularObj F y)
  have := hE hD (NUpleSimplicialSpace.objMap ψ (singularObj F y))
  obtain ⟨j, h₁, h₂⟩ := hb.exists_homotopyInverse
  refine ⟨a ≫ j ≫ e, ha.comp ((isWeakEquivalence_of_homotopyInverse j b h₂ h₁).comp he), ?_⟩
  have r₁ := HomotopyClass.mk_comp_congr_right (a ≫ j)
    (HomotopyClass.mk_comp_congr_left hec (ψ.app (op (cellIndex N k))))
  have r₂ := HomotopyClass.mk_comp_congr_right (a ≫ j) hbc
  have r₃ := HomotopyClass.mk_comp_congr_right a (HomotopyClass.mk_comp_congr_left h₂
    (kEnd.toCell k D (NUpleSimplicialSpace.objMap ψ (singularObj F y))))
  simp only [Category.assoc, Category.id_comp] at r₁ r₂ r₃ ⊢
  exact r₁.trans (r₂.symm.trans (r₃.trans hac))

end CategoryTheory.Theta
