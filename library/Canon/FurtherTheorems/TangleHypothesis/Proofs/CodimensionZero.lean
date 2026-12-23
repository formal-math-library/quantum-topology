import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.FunctorsToNatDelooping
import Canon.FurtherTheorems.TangleHypothesis.Proofs.ArrowMaps
import Canon.FurtherTheorems.TangleHypothesis.Proofs.TailCells
import Canon.Tangle.Higher.MonoidalFunctors
import Canon.TangleGeneral.CodimensionZero.Proofs.Boxes

/-!
# Functors out of the tangles of codimension zero

The only tangles of codimension zero are the empty ones and those that fill their boxes.  A functor
which preserves the unit is therefore an object of the target, and a transformation between two of
them is any arrow.  For the `k`-fold delooping of the natural numbers, with `k > 0`, not all of
these are invertible: the tangle hypothesis, as an equivalence of `(∞, k)`-categories to an
`∞`-groupoid, is false there.

## Main results

* `FurtherTheorems.TangleHypothesis.not_isEssentiallyConstant_monoidalFun`
* `FurtherTheorems.TangleHypothesis.exists_hasAdjoints_not_isEssentiallyConstant`
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherTangle HigherBord
open Canon (MultiSimplex)

noncomputable section

namespace FurtherTheorems.TangleHypothesis

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {k : ℕ}

/-- The multi-index with all entries one, read in one more form. -/
abbrev oneIndex (k : ℕ) : Fin (0 + k) → SimplexCategory :=
  (MultiSimplex.innerIncl (zeroIndex 0)).obj fun _ => ⦋1⦌

/-- In this form too the multi-index has all entries one. -/
theorem oneIndex_eq (k : ℕ) : oneIndex k = fun _ => ⦋1⦌ := funext fun j => by
  induction j using Fin.addCases with
  | left j => exact j.elim0
  | right j => exact innerIncl_obj_natAdd _ _ _

/-- Extension by the maps to zero commutes with maps of multi-indices. -/
theorem comp_extendZeros {m : ℕ} {l l' : Fin (m + k) → SimplexCategory} (u : l' ⟶ l)
    {κ : Fin k → SimplexCategory} (f : (tailIndex m k).obj l ⟶ κ) :
    u ≫ extendZeros f = extendZeros ((tailIndex m k).map u ≫ f) :=
  hom_innerIncl_ext fun i => by
    change u (Fin.natAdd m i) ≫ extendZeros f (Fin.natAdd m i) = _
    rw [extendZeros_natAdd, extendZeros_natAdd]
    exact (Category.assoc (u (Fin.natAdd m i)) (f i) (eqToHom _)).symm

/-- The cell of the delooping labelled by the number one, as a map from the walking cell. -/
def tailOneCell (k : ℕ) :
    (tailIndex 0 k).op ⋙ (NUpleSimplicialSpace.cell.{0} k).obj (fun _ => ⦋1⦌) ⟶
      natDelooping (0 + k) where
  app l := discrete.map (↾fun c => Quot.lift
    (fun f => (cellTuples (𝟭 (Fin (0 + k) → SimplexCategory))).map (extendZeros f).op
      (fun _ => (1 : ℕ) : (cellTuples _).obj (op (oneIndex k))))
    (fun f g ⟨i, hi, c, hc⟩ => by
      have h : ∀ f : (tailIndex 0 k).obj l.unop ⟶ fun _ => ⦋1⦌,
          f i = ((tailIndex 0 k).obj l.unop i).const ⦋1⦌ c →
          (cellTuples (𝟭 (Fin (0 + k) → SimplexCategory))).map (extendZeros f).op
            (fun _ => (1 : ℕ) : (cellTuples _).obj (op (oneIndex k))) = zeroTuple _ _ := fun f hf =>
        map_eq_zeroTuple (extendZeros f) (i := Fin.natAdd 0 i)
          (c := (eqToHom (innerIncl_obj_natAdd (zeroIndex 0) _ i).symm).toOrderHom c)
          ((extendZeros_natAdd f i).trans (congrArg (· ≫ eqToHom _) hf)) _
      exact (h f hc).trans (h g ((hi i le_rfl).symm.trans hc)).symm) c.down)
  naturality l l' u := by
    ext q ⟨⟨f⟩⟩
    refine Eq.trans ?_ (Functor.map_comp_apply (cellTuples (𝟭 (Fin (0 + k) → SimplexCategory)))
      (extendZeros f).op u _)
    exact congrArg (fun g => (cellTuples (𝟭 (Fin (0 + k) → SimplexCategory))).map (Quiver.Hom.op g)
      (fun _ => (1 : ℕ) : (cellTuples _).obj (op (oneIndex k)))) (comp_extendZeros u.unop f).symm

variable (k) in
/-- The shape of the walking cell with all entries one, in the directions of the tangles of
codimension zero. -/
abbrev oneShape : NUpleSimplicialSpace.{0} (0 + k) :=
  (tailIndex 0 k).op ⋙ (NUpleSimplicialSpace.cell.{0} k).obj fun _ => ⦋1⦌

/-- Maps out of a product with the tangles of codimension zero are given at the empty tangles and
at the filling ones. -/
theorem exists_tang_desc {T X : NUpleSimplicialSpace.{0} (0 + k)} (a b : T ⊗ IntN (0 + k) ⟶ X) :
    ∃ θ : T ⊗ Tang 0 0 k ⟶ X, T ◁ Tang.empty 0 0 k ≫ θ = a ∧
      T ◁ TangleGeneral.CodimensionZero.fullMap k ≫ θ = b := by
  obtain ⟨φ, h₁, h₂⟩ := BinaryCofan.IsColimit.desc'
    (TangleGeneral.CodimensionZero.isColimitEmptyFull k) (MonoidalClosed.curry a)
    (MonoidalClosed.curry b)
  exact ⟨MonoidalClosed.uncurry φ, (MonoidalClosed.uncurry_natural_left _ _).symm.trans
    ((congrArg MonoidalClosed.uncurry h₁).trans (MonoidalClosed.uncurry_curry a)),
    (MonoidalClosed.uncurry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.uncurry h₂).trans (MonoidalClosed.uncurry_curry b))⟩

/-- The transition of the diagram of a map is the map. -/
theorem sourceIso_hom_comp_transition {D : Type} [SmallCategory D] {A B : D ⥤ SSet.{0}}
    (η : A ⟶ B) : (sourceIso η).hom ≫ transition (arrowFunctor η) = η ≫ (targetIso η).hom :=
  NatTrans.ext (funext fun d => (Category.id_comp _).trans (congrArg (η.app d ≫ ·) (B.map_id d)))

/-- A map of pointed diagrams out of a product, from a map at the end which is constant on the
pointing. -/
theorem exists_pointed_hom {N : ℕ} {A₀ A T X : NUpleSimplicialSpace.{0} N} (j : A₀ ⟶ A) (x : X.Obj)
    (θ : T ⊗ A ⟶ X) (h : T ◁ j ≫ θ = NUpleSimplicialSpace.constAt _ x) :
    ∃ W : arrowFunctor j ⊗ (CategoryTheory.Prod.snd (Fin 2) _ ⋙ T) ⟶
        arrowFunctor (NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{0} N)) x),
      ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (a : (A.obj K) _⦋0⦌) (c : (T.obj K) _⦋0⦌),
        (W.app ((1 : Fin 2), K)).app (op ⦋0⦌)
            ((a, c) : (A.obj K).obj (op ⦋0⦌) × (T.obj K).obj (op ⦋0⦌)) =
          (θ.app K).app (op ⦋0⦌) ((c, a) : (T.obj K).obj (op ⦋0⦌) × (A.obj K).obj (op ⦋0⦌)) := by
  let u₁ : (Prod.sectR (1 : Fin 2) _ ⋙ arrowFunctor j) ⊗ T ⟶ Prod.sectR (1 : Fin 2) _ ⋙
      arrowFunctor (NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{0} N)) x) :=
    (targetIso j).inv ▷ T ≫ (β_ _ _).hom ≫ θ ≫ (targetIso _).hom
  let u₀ : (Prod.sectR (0 : Fin 2) _ ⋙ arrowFunctor j) ⊗ T ⟶ Prod.sectR (0 : Fin 2) _ ⋙
      arrowFunctor (NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{0} N)) x) :=
    toUnit _ ≫ (sourceIso _).hom
  refine ⟨ofEnds (A := arrowFunctor j ⊗ (CategoryTheory.Prod.snd (Fin 2) _ ⋙ T)) u₀ u₁ ?_,
    fun K a c => rfl⟩
  have e₁ : transition (arrowFunctor j ⊗ (CategoryTheory.Prod.snd (Fin 2) _ ⋙ T)) =
      transition (arrowFunctor j) ▷ T := NatTrans.ext (funext fun d =>
    (congrArg ((arrowFunctor j).map (alongArrow.app d) ⊗ₘ ·) (T.map_id d)).trans
      (tensorHom_id _ _))
  have e₂ : transition (arrowFunctor j) = (sourceIso j).inv ≫ j ≫ (targetIso j).hom := by
    rw [← sourceIso_hom_comp_transition, Iso.inv_hom_id_assoc]
  have e₃ : ((sourceIso j).inv ≫ j ≫ (targetIso j).hom) ≫ (targetIso j).inv =
      (sourceIso j).inv ≫ j := by simp
  have key : ((sourceIso j).inv ≫ j ≫ (targetIso j).hom) ▷ T ≫ u₁ = u₀ ≫ transition
      (arrowFunctor (NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{0} N)) x)) := by
    change _ ≫ (targetIso j).inv ▷ T ≫ (β_ _ _).hom ≫ θ ≫ (targetIso _).hom =
      (toUnit _ ≫ (sourceIso _).hom) ≫ _
    rw [Category.assoc, sourceIso_hom_comp_transition, ← Category.assoc (toUnit _),
      NUpleSimplicialSpace.comp_constAt, ← comp_whiskerRight_assoc, e₃,
      BraidedCategory.braiding_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      reassoc_of% h, ← Category.assoc, ← Category.assoc, NUpleSimplicialSpace.comp_constAt]
  rw [e₁, e₂]
  exact key

/-- **The tangle hypothesis fails in codimension zero for a target that is no `∞`-groupoid.**  The
functors from the tangles of codimension zero to the `k`-fold delooping of the natural numbers do
not form an `∞`-groupoid. -/
theorem not_isEssentiallyConstant_monoidalFun (hk : 0 < k) (x : (natDelooping (0 + k)).Obj) :
    ¬ IsEssentiallyConstant
      (Tang.monoidalFun 0 k (pointedDiagram (natDelooping (0 + k)) x)) := by
  intro h
  let K : Fin k → SimplexCategory := fun _ => ⦋1⦌
  let V := Tang.monoidalFun 0 k (pointedDiagram (natDelooping (0 + k)) x)
  obtain ⟨θ, h₁, h₂⟩ := exists_tang_desc (T := oneShape k) (NUpleSimplicialSpace.constAt _ x)
    (fst _ _ ≫ tailOneCell k)
  obtain ⟨W, hW⟩ := exists_pointed_hom (Tang.empty 0 0 k) x θ h₁
  let w : (V.obj (op K)) _⦋0⦌ := coherentNat.ofNatTrans W
  obtain ⟨Z, hZ⟩ := (h K).bijective_mapπ₀.2 (SSet.π₀.mk w)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective Z
  obtain ⟨J, -⟩ := (IntN.isWeakEquivalence_toUnit (0 + k) (op (zeroIndex _))).bijective_mapπ₀.2
    (SSet.π₀.mk PUnit.unit)
  obtain ⟨J, rfl⟩ := SSet.π₀.mk_surjective J
  let f := toZero (oneIndex k)
  let ε : (tailIndex 0 k).obj (oneIndex k) ⟶ K := fun i =>
    eqToHom (innerIncl_obj_natAdd (zeroIndex 0) K i)
  let q := ((TangleGeneral.CodimensionZero.fullMap k).app _).app _ J
  let v : ((arrowFunctor (Tang.empty 0 0 k) ⊗ (CategoryTheory.Prod.snd (Fin 2) _ ⋙ oneShape k)).obj
      ((1 : Fin 2), op (oneIndex k))) _⦋0⦌ :=
    ⟨((Tang 0 0 k).map f.op).app _ q, ULift.up (Quot.mk _ ε)⟩
  let ev : V.obj (op K) ⟶ (natDelooping (0 + k)).obj (op (oneIndex k)) :=
    coherentNat.evalAt ((1 : Fin 2), op (oneIndex k)) v
  have e1 : ev.app _ w = fun _ => (1 : ℕ) := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((TangleGeneral.CodimensionZero.fullMap k).naturality f.op) (op ⦋0⦌)) J
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h₂
      (op (oneIndex k))) (op ⦋0⦌)) ((ULift.up (Quot.mk _ ε), ((IntN (0 + k)).map f.op).app _ J) :
        ((oneShape k).obj (op (oneIndex k))).obj (op ⦋0⦌) × _)
    refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ((hW _ _ _).trans ?_)
    refine (congrArg (fun a => (θ.app (op (oneIndex k))).app (op ⦋0⦌) ((ULift.up (Quot.mk _ ε), a) :
      ((oneShape k).obj (op (oneIndex k))).obj (op ⦋0⦌) × _)) e.symm).trans (e'.trans ?_)
    have hε : extendZeros ε = 𝟙 (oneIndex k) := hom_innerIncl_ext fun i => by
      rw [extendZeros_natAdd]
      exact eqToHom_trans _ _
    change (cellTuples (𝟭 (Fin (0 + k) → SimplexCategory))).map (extendZeros ε).op _ = _
    rw [hε]
    exact Functor.map_id_apply (cellTuples (𝟭 (Fin (0 + k) → SimplexCategory))) _ _
  let v₀ : ((arrowFunctor (Tang.empty 0 0 k) ⊗ (CategoryTheory.Prod.snd (Fin 2) _ ⋙
      (tailIndex 0 k).op ⋙ (NUpleSimplicialSpace.cell.{0} k).obj (zeroIndex k))).obj
        ((1 : Fin 2), op (zeroIndex (0 + k)))) _⦋0⦌ := ⟨q, ULift.up (Quot.mk _ (toZero _))⟩
  have e2 : V.map (toZero K).op ≫ ev =
      coherentNat.evalAt _ v₀ ≫ (natDelooping (0 + k)).map f.op := by
    refine (coherentNat.precomp_evalAt _ _ _).trans (Eq.trans (congrArg (coherentNat.evalAt _)
      (Prod.ext rfl (congrArg ULift.up (congrArg (Quot.mk _)
        (funext fun _ => Subsingleton.elim _ _)))))
      ((coherentNat.evalAt_map (CategoryTheory.Prod.mkHom (𝟙 (1 : Fin 2)) f.op)
        (hasConstantPaths_discrete _) v₀).trans ?_))
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  have e3 : ev.app _ w = ((natDelooping (0 + k)).map f.op).app _
      ((coherentNat.evalAt _ v₀).app _ Z) :=
    (congrArg (discreteHomEquiv ev) hZ).symm.trans
      (congrArg (fun g => g.app (op ⦋0⦌) Z) e2)
  have e4 : (fun _ => (1 : ℕ)) = zeroTuple (𝟭 (Fin (0 + k) → SimplexCategory)) (op (oneIndex k)) :=
    e1.symm.trans (e3.trans (map_eq_zeroTuple f (i := Fin.natAdd 0 ⟨0, hk⟩) (c := 0) rfl _))
  have e5 : ∀ L : Fin (0 + k) → SimplexCategory, L = (fun _ => ⦋1⦌) →
      (fun _ => (1 : ℕ)) ≠ zeroTuple (𝟭 (Fin (0 + k) → SimplexCategory)) (op L) := by
    rintro _ rfl
    exact oneTuple_ne_zeroTuple _
  exact e5 _ (oneIndex_eq k) e4

/-- For each `k > 0` there is an `(∞, k)`-category with adjoints, and an object, to which the
functors from the tangles of codimension zero do not form an `∞`-groupoid. -/
theorem exists_hasAdjoints_not_isEssentiallyConstant (hk : 0 < k) :
    ∃ (C : NUpleSimplicialSpace.{0} (0 + k)) (x : C.Obj), IsKMonoidal 0 0 C ∧ HasAdjoints C ∧
      ¬ IsEssentiallyConstant (Tang.monoidalFun 0 k (pointedDiagram C x)) :=
  have h := isCompleteNFoldSegal_natDelooping (0 + k)
  ⟨natDelooping (0 + k), zeroTuple (𝟭 _) (op (zeroIndex _)),
    ⟨⟨h.1, h.2.1, fun i _ => h.2.2 i, fun i hi => absurd hi (by simp)⟩,
      fun j hj => absurd hj (Nat.succ_ne_zero j)⟩,
    hasAdjoints_natDelooping _,
    not_isEssentiallyConstant_monoidalFun hk _⟩

end FurtherTheorems.TangleHypothesis
