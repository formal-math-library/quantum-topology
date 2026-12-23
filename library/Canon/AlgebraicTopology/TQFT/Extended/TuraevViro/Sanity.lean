import Canon.AlgebraicTopology.TQFT.Extended.TuraevViro
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Canon.Lemmas.HigherCat.UnitCell
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.ZeroTensorCat
import Canon.TensorCat.TC.Cells.Sanity
import Canon.TensorCat.TC.Presentation.Sanity

/-!
# Tests for Turaev–Viro theories

* The 1-morphisms of the 3-category of fusion categories: the identity of `Vect` is one, the
  identity of a finite tensor category that is not semisimple is none, neither is the bimodule
  category of modules over the dual numbers, and both ends of a bimodule category count.
* The conditions on a theory, computed for the doubling of the natural numbers: the point `a`
  goes to `2a` and nothing else, and the allowed objects and the allowed 1-morphisms each
  have to contain all the even numbers.
* The trivial theory is a Turaev–Viro theory of `Vect`, whatever the presentation.
* A theory determines its fusion category up to Morita equivalence, and is a theory of every
  fusion category Morita equivalent to it; so the trivial theory is no theory of the zero
  category.
-/

noncomputable section

namespace Bordism.TuraevViroTheorySanity

open CategoryTheory Simplicial Opposite HigherCat TensorCat Limits MonoidalCategory
open HigherCat.NUpleSimplicialSpace (objMap)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

universe u w

/-! ### Fusion cells -/

section Cells

variable (k : Type w) [Field k]

/-- The identity bimodule category of `Vect` is a 1-morphism between fusion categories. -/
theorem isFusionCell_regular_vect :
    TuraevViroTheory.IsFusionCell (FinBimodCat.regular (FinTensorCat.vect k)) :=
  have h : IsMultifusion k (FinTensorCat.vect k).carrier := fgModuleCat_isFusion.toIsMultifusion
  ⟨h, h, h.toIsSemisimple⟩

/-- The dual numbers are finite-dimensional. -/
instance finite_dualNumber : Module.Finite k (DualNumber k) := FiniteModules.finite_dualNumber k

/-- The modules over the dual numbers, a bimodule category between two copies of `Vect`, are no
1-morphism between fusion categories, as they are not semisimple. -/
theorem not_isFusionCell_dualNumber :
    ¬ TuraevViroTheory.IsFusionCell
      (CommModules.commBimod k k k (DualNumber k)) :=
  fun h => FiniteModules.not_isSemisimple_dualNumber k h.2.2

/-- In characteristic two, the zero bimodule category from the representations of the group of
order two to `Vect` and the one in the other direction are no 1-morphisms between fusion
categories: both ends have to be semisimple. -/
theorem not_isFusionCell_zero_repCyclicTwo [CharP k 2] :
    ¬ TuraevViroTheory.IsFusionCell
        (FinBimodCat.zero (FinTensorCat.repCyclicTwo k) (FinTensorCat.vect k)) ∧
      ¬ TuraevViroTheory.IsFusionCell
        (FinBimodCat.zero (FinTensorCat.vect k) (FinTensorCat.repCyclicTwo k)) :=
  ⟨fun h => FinTensorCat.not_isSemisimple_repCyclicTwo k h.1.toIsSemisimple,
    fun h => FinTensorCat.not_isSemisimple_repCyclicTwo k h.2.1.toIsSemisimple⟩

variable {k}

/-- Both ends of a 1-morphism between fusion categories are semisimple. -/
theorem isSemisimple_ends_of_isFusionCell {C D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C D) (h : TuraevViroTheory.IsFusionCell M) :
    IsSemisimple C.carrier ∧ IsSemisimple D.carrier :=
  ⟨h.1.toIsSemisimple, h.2.1.toIsSemisimple⟩

end Cells

/-! ### A computed theory -/

section Doubling

variable {n : ℕ}

/-- The symmetric monoidal functor that doubles natural numbers. -/
def double (n : ℕ) : (symmMonoidalFun ((gammaConst (n + 1)).obj (AddCommMonCat.of ℕ))
    ((gammaConst (n + 1)).obj (AddCommMonCat.of ℕ))).Obj :=
  symmMonoidalFun.ofNatTrans
    ((gammaConst (n + 1)).map (AddCommMonCat.ofHom (nsmulAddMonoidHom (α := ℕ) 2)))

/-- The natural number `a` as an object. -/
def el (n a : ℕ) : (((gammaConst (n + 1)).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).Obj :=
  gammaConst.ofElement (n + 1) _ a

/-- The natural number `a` as an arrow, the identity of the object `a`. -/
def arr (n a : ℕ) :
    ((arrowsFunctor n).obj (((gammaConst (n + 1)).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ))).Obj :=
  fun _ => a

/-- Only equal natural numbers are equivalent objects. -/
theorem isEquivalentObj_el_iff (a b : ℕ) :
    IsEquivalentObj (((gammaConst (n + 1)).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)) (el n a) (el n b) ↔ a = b :=
  isEquivalentObj_gammaConst_iff a b

/-- Only equal natural numbers are equivalent arrows. -/
theorem isEquivalentObj_arr_iff (a b : ℕ) :
    IsEquivalentObj ((arrowsFunctor n).obj (((gammaConst (n + 1)).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ))) (arr n a) (arr n b) ↔ a = b :=
  (isEquivalentObj_const_discrete_iff n (Fin 1 → ℕ) _ _).trans
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩

/-- The doubling sends the object `a` to `2a`. -/
theorem evalObj_double (a : ℕ) :
    (symmMonoidalFun.evalObj ((gammaConst (n + 1)).obj (AddCommMonCat.of ℕ)) (el n a)).app (op ⦋0⦌) (double n) = el n (2 * a) :=
  (MonoidalFunSanity.evalObj_ofNatTrans _ _).trans (funext fun _ => rfl)

/-- The doubling sends the arrow `a` to `2a`. -/
theorem evalAt_double (a : ℕ) :
    (symmMonoidalFun.evalAt ((gammaConst (n + 1)).obj (AddCommMonCat.of ℕ)) _ (arr n a)).app (op ⦋0⦌) (double n) = arr n (2 * a) :=
  (MonoidalFunSanity.evalAt_ofNatTrans _ _ _).trans (funext fun _ => rfl)

/-- The doubling is a theory sending `a` to `x` with values in `S` and `T` exactly when `x = 2a`
and both `S` and `T` contain the even numbers. -/
theorem isTheoryOf_double_iff (a x : ℕ) (S T : Set ℕ) :
    TuraevViroTheory.IsTheoryOf (double n) (el n a) (el n x) (el n '' S) (arr n '' T) ↔
      x = 2 * a ∧ (∀ m, 2 * m ∈ S) ∧ ∀ m, 2 * m ∈ T := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, fun m => ?_, fun m => ?_⟩
    · rw [evalObj_double] at h₁
      exact ((isEquivalentObj_el_iff _ _).1 h₁).symm
    · obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := h₂ (el n m)
      rw [evalObj_double] at h
      rwa [(isEquivalentObj_el_iff _ _).1 h]
    · obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := h₃ (arr n m)
      rw [evalAt_double] at h
      rwa [(isEquivalentObj_arr_iff _ _).1 h]
  · rintro ⟨rfl, hS, hT⟩
    refine ⟨?_, fun c => ?_, fun c => ?_⟩
    · rw [evalObj_double]
      exact IsEquivalentObj.refl _ _
    · obtain ⟨m, rfl⟩ : ∃ m, c = el n m :=
        ⟨c 0, funext fun i => congrArg c (Subsingleton.elim i 0)⟩
      refine ⟨_, ⟨_, hS m, rfl⟩, ?_⟩
      rw [evalObj_double]
      exact IsEquivalentObj.refl _ _
    · obtain ⟨m, rfl⟩ : ∃ m, c = arr n m :=
        ⟨c 0, funext fun i => congrArg c (Subsingleton.elim i 0)⟩
      refine ⟨_, ⟨_, hT m, rfl⟩, ?_⟩
      rw [evalAt_double]
      exact IsEquivalentObj.refl _ _

/-- The doubling sends `1` to `2` with all values even. -/
theorem isTheoryOf_double_one :
    TuraevViroTheory.IsTheoryOf (double n) (el n 1) (el n 2) (el n '' {m | Even m})
      (arr n '' {m | Even m}) :=
  (isTheoryOf_double_iff 1 2 _ _).2 ⟨rfl, fun m => even_two_mul m, fun m => even_two_mul m⟩

/-- The doubling does not send `1` to `1`, however many values are allowed, and it is no theory
with values among the even objects and the zero arrow, or the other way round. -/
theorem not_isTheoryOf_double :
    ¬ TuraevViroTheory.IsTheoryOf (double n) (el n 1) (el n 1) (el n '' Set.univ)
        (arr n '' Set.univ) ∧
      ¬ TuraevViroTheory.IsTheoryOf (double n) (el n 1) (el n 2) (el n '' {0})
        (arr n '' Set.univ) ∧
      ¬ TuraevViroTheory.IsTheoryOf (double n) (el n 1) (el n 2) (el n '' Set.univ)
        (arr n '' {0}) := by
  simp only [isTheoryOf_double_iff]
  exact ⟨fun h => by omega, fun h => by simpa using h.2.1 1, fun h => by simpa using h.2.2 1⟩

end Doubling

/-! ### Theories with values in a presented 3-category -/

section Presented

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)

/-- `Vect` is a fusion category. -/
instance isMultifusion_vect : IsMultifusion k (FinTensorCat.vect k).carrier :=
  fgModuleCat_isFusion.toIsMultifusion

omit [IsAlgClosed k] in
/-- The object of `Vect` is, up to a path, the image of an object of `A⟨0⟩`. -/
theorem exists_π₀_mk_gammaBase_eq : ∃ e : (A.obj (0 : ℕ)).Obj,
    SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk (P.obj (FinTensorCat.vect k)) := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete] at he
  exact ⟨e, he⟩

/-- The 1-morphism under the identity of an object is the degenerate arrow on it. -/
theorem objMap_homSpaceArrow_idHom (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj) :
    objMap (homSpaceArrow X x x) (X.idHom x) =
      (X.map (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op).app (op ⦋0⦌) x := by
  have h1 : objMap (homSpaceArrow X x x) (X.idHom x) = SSet.yonedaEquiv
      ((X.objPoint x).app (op (zeroIndex 2)) ≫ (X.curry.σ 0).app (op (zeroIndex 2))) := by
    unfold NUpleSimplicialSpace.idHom
    exact (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).symm.trans rfl |>.symm
  rw [h1]
  have hc : toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)) =
      (consFunctor 2).map ((SimplexCategory.σ 0, 𝟙 (zeroIndex 2)) :
        ((⦋1⦌, zeroIndex 2) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
          (⦋0⦌, zeroIndex 2)) ≫ toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)) :=
    hom_zeroIndex_ext _ _
  rw [hc, op_comp, X.map_comp, SSet.yonedaEquiv_comp]
  refine congrArg _ ?_
  exact SSet.yonedaEquiv_const _

/-- The trivial theory, constant at the unit, is a Turaev–Viro theory of `Vect`. -/
def trivial : TuraevViroTheory P (FinTensorCat.vect k) where
  toFieldTheory := symmMonoidalFun.unitObj _ A (exists_π₀_mk_gammaBase_eq P).choose
  isTheory := by
    have he := (exists_π₀_mk_gammaBase_eq P).choose_spec
    generalize (exists_π₀_mk_gammaBase_eq P).choose = e at he ⊢
    have h0 : ∀ c, (symmMonoidalFun.evalObj A c).app (op ⦋0⦌)
        (symmMonoidalFun.unitObj (HigherBord.PBordFrGamma 3 3) A e) =
        gammaBase A e (1 : ℕ) := fun c =>
      (MonoidalFunSanity.evalObj_ofNatTrans (unitTransFrom _ A e) c).trans
        ((unitTransFrom_app_app _ A e (1 : ℕ) (op (zeroIndex 3)) c).trans
          (unitCell_zeroIndex A e (1 : ℕ)))
    have he' := (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 he
    refine ⟨?_, fun c => ⟨_, ⟨_, isMultifusion_vect, rfl⟩, ?_⟩, fun c =>
      ⟨_, ⟨_, _, _, isFusionCell_regular_vect k, rfl⟩, ?_⟩⟩
    · rw [h0]
      exact he'
    · rw [h0]
      exact he'
    · have h := (symmMonoidalFun.evalAt_unitObj (HigherBord.PBordFrGamma 3 3) A e
        (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) c).trans
          (unitCell_eq_map_toZero A e (1 : ℕ) _)
      rw [unitCell_zeroIndex] at h
      have hk := congrArg (SSet.mapπ₀ ((homSpaceArrow (A.obj (1 : ℕ)) _ _).app (op (zeroIndex 2))))
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal
          (isCompleteNFoldSegal_homSpace P.complete _ _) _ _).1
            (P.one_regular (FinTensorCat.vect k)))
      have hd := congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map
        (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op)) he
      have hp := hd.trans ((congrArg SSet.π₀.mk
        (objMap_homSpaceArrow_idHom (A.obj (1 : ℕ)) _)).symm.trans hk.symm)
      have := P.complete.2.1 ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))
      obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq _ hp
      exact Eq.subst
        (motive := fun y => IsEquivalentObj ((arrowsFunctor 2).obj (A.obj (1 : ℕ))) y _)
        h.symm (isEquivalentObj_of_edge _ ed)

variable {P} {Φ Ψ : FinTensorCat.{0, 0, 1} k} [IsMultifusion k Φ.carrier]
  [IsMultifusion k Ψ.carrier]

/-- Two fusion categories of one theory are Morita equivalent: a theory is determined by its
value at the point. -/
theorem exists_composites_of_eq (T : TuraevViroTheory P Φ) (T' : TuraevViroTheory P Ψ)
    (h : T.toFieldTheory = T'.toFieldTheory) :
    ∃ (M : FinBimodCat k Φ Ψ) (N : FinBimodCat k Ψ Φ),
      Nonempty (FinBimodCat.Composite M N (FinBimodCat.regular Φ)) ∧
        Nonempty (FinBimodCat.Composite N M (FinBimodCat.regular Ψ)) :=
  P.obj_equiv_iff.1 (isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete
    T.isTheory.1.symm (h ▸ T'.isTheory.1))

/-- A theory of `Φ` is one of every fusion category Morita equivalent to `Φ`. -/
def ofMorita (T : TuraevViroTheory P Φ) (M : FinBimodCat k Φ Ψ) (N : FinBimodCat k Ψ Φ)
    (c : FinBimodCat.Composite M N (FinBimodCat.regular Φ))
    (c' : FinBimodCat.Composite N M (FinBimodCat.regular Ψ)) : TuraevViroTheory P Ψ where
  toFieldTheory := T.toFieldTheory
  isTheory := ⟨isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete T.isTheory.1
    (P.obj_equiv_iff.2 ⟨M, N, ⟨c⟩, ⟨c'⟩⟩), T.isTheory.2⟩

/-- The value of a theory at every framed 0-manifold, for instance at the negatively framed
point, is a fusion category. -/
theorem exists_isMultifusion_evalObj (T : TuraevViroTheory P Φ)
    (c : NUpleSimplicialSpace.Obj ((HigherBord.PBordFrGamma 3 3).obj (1 : ℕ))) :
    ∃ C : FinTensorCat.{0, 0, 1} k, IsMultifusion k C.carrier ∧
      IsEquivalentObj (A.obj (1 : ℕ))
        ((symmMonoidalFun.evalObj A c).app (op ⦋0⦌) T.toFieldTheory) (P.obj C) := by
  obtain ⟨_, ⟨C, hC, rfl⟩, h⟩ := T.isTheory.2.1 c
  exact ⟨C, hC, h⟩

/-- The two conditions at the positively framed point agree: the fusion category that occurs as
the value there is, in the target, equivalent to `Φ`. -/
theorem isEquivalentObj_choose_point (T : TuraevViroTheory P Φ) :
    IsEquivalentObj (A.obj (1 : ℕ)) (P.obj Φ)
      (T.isTheory.2.1 (HigherBord.PBordFrGamma.point 3)).choose :=
  isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete T.isTheory.1.symm
    (T.isTheory.2.1 _).choose_spec.2

end Presented

/-! ### The zero category -/

/-- The zero finite tensor category is a fusion category in the sense of Freed and Teleman,
with zero unit object. -/
instance isMultifusion_zero (k : Type) [Field k] :
    IsMultifusion k (FinTensorCat.zero k).carrier where
  abelian := (FinTensorCat.zero k).isFiniteAbelian.abelian
  finite_hom := (FinTensorCat.zero k).isFiniteAbelian.finite_hom
  hasFiniteLength := (FinTensorCat.zero k).isFiniteAbelian.hasFiniteLength
  rigid := (FinTensorCat.zero k).rigid
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  isSemisimpleObject X := isSemisimpleObject_of_isZero (FinTensorCat.isZero_zero k X)
  enoughProjectives := (FinTensorCat.zero k).isFiniteAbelian.enoughProjectives
  finite_simples := (FinTensorCat.zero k).isFiniteAbelian.finite_simples

/-- `Vect` is not Morita equivalent to the zero category: a bimodule category ending at the zero
category has only zero objects, so the universal property would make the identity
transformation of the identity functor of `Vect` zero. -/
theorem isEmpty_composite_zero (k : Type) [Field k]
    (M : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.zero k))
    (N : FinBimodCat k (FinTensorCat.zero k) (FinTensorCat.vect k)) :
    IsEmpty (FinBimodCat.Composite M N (FinBimodCat.regular (FinTensorCat.vect k))) := by
  refine ⟨fun c => ?_⟩
  have hM : ∀ m : M.carrier, IsZero m := fun m =>
    (FinBimodCat.isZero_actionRight_of_isZero M m (FinTensorCat.isZero_zero k _)).of_iso
      (MonoidalCategory.MonoidalRightAction.actionUnitIso m).symm
  have hE : (c.functor.postcompFunctor (FGModuleCat.{0} k)).IsEquivalence :=
    c.isRelativeDeligneProduct.isEquivalence (FGModuleCat.{0} k)
  let F : (FinBimodCat.regular (FinTensorCat.vect k)).carrier ⥤ FGModuleCat.{0} k :=
    𝟭 (FGModuleCat.{0} k)
  have hF : IsRightExactLinear k F := isRightExactLinear_id (A := FGModuleCat.{0} k)
  let G : (rightExactLinear k _ _).FullSubcategory := ⟨F, hF⟩
  have h : (𝟙 G : G ⟶ G) = ObjectProperty.homMk (0 : F ⟶ F) := by
    apply (c.functor.postcompFunctor (FGModuleCat.{0} k)).map_injective
    apply TensorCat.BalancedFunctor.Hom.ext
    ext m : 2
    apply NatTrans.ext
    funext n
    have := (c.functor.isRightExactBilinear.2 n).1
    have : F.Additive := hF.1
    exact (F.map_isZero ((c.functor.functor.flip.obj n).map_isZero (hM m))).eq_of_src _ _
  have h' : (𝟙 (𝟙_ (FGModuleCat k))) = 0 := congrArg
    (fun t : G ⟶ G => t.hom.app (𝟙_ (FGModuleCat k))) h
  exact id_ne_zero_of_bijective_algebraMap (k := k) (C := FGModuleCat k)
    (IsTensor.unit_end (self := fgModuleCat_isFusion.toIsTensor)) h'

/-- The trivial theory is no theory of the zero category. -/
theorem ne_trivial_of_zero {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    (T : TuraevViroTheory P (FinTensorCat.zero k)) :
    T.toFieldTheory ≠ (trivial P).toFieldTheory := by
  intro h
  obtain ⟨M, N, ⟨c⟩, -⟩ := exists_composites_of_eq (trivial P) T h.symm
  exact (isEmpty_composite_zero k M N).false c

end Bordism.TuraevViroTheorySanity

end
