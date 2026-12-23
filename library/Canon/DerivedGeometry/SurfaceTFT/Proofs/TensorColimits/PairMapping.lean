import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.MultilinearExponential
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.PairFibres
import Canon.Lemmas.InfinityCat.CoherentAdjoinBottom

/-!
# The mapping objects of the correspondence of pairs

The mapping objects between pairs with a fixed second member are those between the first members,
the mapping objects are Kan complexes, and composing with the evaluation
`(Fun^L(V, D), V) ⟶ D` is an isomorphism from the maps into the pair to the operations of two
variables into `D` (Lurie, *Higher algebra*, Remark 4.8.1.18).

## Main results

* `FieldTheoryResults.SurfaceTFT.PairCategory.isIso_firstMember`
* `FieldTheoryResults.SurfaceTFT.PairCategory.kanComplex_sHom`
* `FieldTheoryResults.SurfaceTFT.PairCategory.isIso_postcompEval`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite InfinityCat InfinityCat.PresentableFamily
open SSet hiding fullSubcomplex core

noncomputable section

namespace FieldTheoryResults.SurfaceTFT.PairCategory

/-- The underlying simplex of a composite in a simplicial subcategory. -/
theorem sComp_val {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] {O : Type (u + 1)}
    (P : SimplicialSubcategory C O) {x y z : P.Obj} {d : SimplexCategoryᵒᵖ}
    (a : (P.hom x y : SSet.{u}).obj d) (b : (P.hom y z : SSet.{u}).obj d) :
    (CoherentNerve.sComp (C := P.Obj) (X := x) (Y := y) (Z := z) a b).1 =
      CoherentNerve.sComp a.1 b.1 :=
  rfl

/-- The underlying simplex of the constant simplex at a morphism of a simplicial subcategory. -/
theorem constSimplex_val {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {O : Type (u + 1)} (P : SimplicialSubcategory C O) {x y : P.Obj} (f : x ⟶ y)
    (d : SimplexCategoryᵒᵖ) :
    (show (P.hom x y : SSet.{u}).obj d from CoherentNerve.constSimplex f d).1 =
      CoherentNerve.constSimplex f.1 d :=
  congrArg ((sHom (P.obj x) (P.obj y)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
    (congrArg Subtype.val ((SSet.unitHomEquiv (P.hom x y : SSet.{u})).apply_symm_apply
      ⟨homEquiv' (P.obj x) (P.obj y) f.1, f.2⟩))

variable (V : PresentableObj.{w, u})

/-- The index map of an operation to a family with one member. -/
abbrev allToOne (n : ℕ) : Fin n → Option (Fin 1) := fun _ => some 0

/-- The operations between one-member families are the members. -/
def singleMembers (A B : PresentableObj.{w, u}) :
    overSpace (single A) (single B) (allToOne 1) ⟶
      ((subcategory V).hom (.inr A) (.inr B) : SSet.{u}) :=
  Subcomplex.lift (overSpaceIncl (X := single A) (Y := single B) (allToOne 1))
    (by rintro d _ ⟨s, rfl⟩; exact rfl)

/-- The operations of two variables are the members from a pair to one member. -/
def pairMembers (A B : PresentableObj.{w, u}) :
    overSpace (pair V A) (single B) (allToOne 2) ⟶
      ((subcategory V).hom (.inl A) (.inr B) : SSet.{u}) :=
  Subcomplex.lift (overSpaceIncl (X := pair V A) (Y := single B) (allToOne 2))
    (by rintro d _ ⟨s, rfl⟩ i; exact rfl)

/-- The operations between one-member families are exactly the members. -/
theorem isIso_singleMembers (A B : PresentableObj.{w, u}) : IsIso (singleMembers V A B) := by
  have : ∀ d, IsIso ((singleMembers V A B).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun s t h => overSpaceIncl_app_injective _ d (congrArg Subtype.val h), fun v => ?_⟩
    obtain ⟨s, hs⟩ := exists_overSpaceIncl_app_eq (X := single A) (Y := single B)
      (α := allToOne 1) v.1 (funext fun i => by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact v.2)
    exact ⟨s, Subtype.ext hs⟩
  exact NatIso.isIso_of_isIso_app _

/-- The operations of two variables are exactly the members from a pair to one member. -/
theorem isIso_pairMembers (A B : PresentableObj.{w, u}) : IsIso (pairMembers V A B) := by
  have : ∀ d, IsIso ((pairMembers V A B).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun s t h => overSpaceIncl_app_injective _ d (congrArg Subtype.val h), fun v => ?_⟩
    obtain ⟨s, hs⟩ := exists_overSpaceIncl_app_eq (X := pair V A) (Y := single B)
      (α := allToOne 2) v.1 (funext fun i => v.2 i)
    exact ⟨s, Subtype.ext hs⟩
  exact NatIso.isIso_of_isIso_app _

/-- The simplex of first members. -/
def firstMember (A B : PresentableObj.{w, u}) :
    ((subcategory V).hom (.inl A) (.inl B) : SSet.{u}) ⟶
      ((subcategory V).hom (.inr A) (.inr B) : SSet.{u}) where
  app d := ↾fun v => ⟨CoherentNerve.sComp
      (CoherentNerve.constSimplex (memberIncl (pair V A) (0 : Fin 2)) d)
      (CoherentNerve.sComp v.1 (CoherentNerve.constSimplex (memberHom (pair V B) (0 : Fin 2)) d)),
    (bind_keepIndex_eq_some_iff (v.1.1.1 (0 : Fin 2)) (0 : Fin 2) (0 : Fin 1)).2
      (index_eq_some_of_pair V v 0)⟩
  naturality d d' θ := by
    ext v
    refine Subtype.ext ?_
    refine Eq.trans ?_ (CoherentNerve.sComp_map (C := PresentableFamily.subcategory.{w, u}.Obj) θ
      (CoherentNerve.constSimplex (memberIncl (pair V A) (0 : Fin 2)) d) _).symm
    refine congrArg₂ CoherentNerve.sComp
      (CoherentNerve.map_constSimplex (memberIncl (pair V A) (0 : Fin 2)) θ).symm ?_
    refine Eq.trans ?_ (CoherentNerve.sComp_map (C := PresentableFamily.subcategory.{w, u}.Obj) θ
      v.1 (CoherentNerve.constSimplex (memberHom (pair V B) (0 : Fin 2)) d)).symm
    exact congrArg (CoherentNerve.sComp _)
      (CoherentNerve.map_constSimplex (memberHom (pair V B) (0 : Fin 2)) θ).symm

/-- The second members of a member between pairs are identities. -/
theorem memberIncl_sComp_tail {A B : PresentableObj.{w, u}} {d : SimplexCategoryᵒᵖ}
    (v : ((subcategory V).hom (.inl A) (.inl B) : SSet.{u}).obj d) :
    CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (pair V A) (1 : Fin 2)) d)
        (CoherentNerve.sComp v.1 (CoherentNerve.constSimplex (tail V B) d)) =
      CoherentNerve.sId (single V) d := by
  exact (congrArg (CoherentNerve.sComp _) v.2.2).trans <|
    (CoherentNerve.sComp_constSimplex _ _ _).trans
    ((congrArg (CoherentNerve.constSimplex · d)
      (memberIncl_comp_memberHom (pair V A) (1 : Fin 2))).trans
        (CoherentNerve.constSimplex_id _ _))

/-- The mapping objects between pairs are those between first members. -/
theorem isIso_firstMember (A B : PresentableObj.{w, u}) : IsIso (firstMember V A B) := by
  have : ∀ d, IsIso ((firstMember V A B).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun v v' h => Subtype.ext (sHom_ext_of_members (C := ![A, V]) (D := ![B, V]) v.1 v'.1
      (index_eq_some_of_pair V v) (index_eq_some_of_pair V v') fun i => ?_), fun s => ?_⟩
    · fin_cases i
      · exact congrArg Subtype.val h
      · exact (memberIncl_sComp_tail V v).trans (memberIncl_sComp_tail V v').symm
    · obtain ⟨W, hW, hWm⟩ := exists_sHom_of_members (C := ![A, V]) (D := ![B, V]) (d := d)
        (Fin.cons (α := fun i : Fin 2 => (sHom (single (![A, V] i)) (single (![B, V] i))).obj d)
          s.1 (Fin.cons (α := fun i : Fin 1 =>
            (sHom (single (![A, V] i.succ)) (single (![B, V] i.succ))).obj d)
            (CoherentNerve.sId (single V) d) fun i => i.elim0))
        (fun i q => by
          obtain rfl : q = (0 : Fin 1) := Subsingleton.elim _ _
          fin_cases i
          · exact s.2
          · rfl)
      refine ⟨⟨W, hW (0 : Fin 2), ?_⟩, Subtype.ext (hWm 0)⟩
      refine Eq.trans (sComp_memberHom_absorb W (1 : Fin 2) (1 : Fin 2) fun k =>
        (Iff.of_eq (congrArg (· = some (1 : Fin 2)) (hW k))).trans Option.some_inj).symm ?_
      rw [← CoherentNerve.sComp_constSimplex, CoherentNerve.sComp_assoc]
      exact (congrArg (CoherentNerve.sComp _) (hWm 1)).trans (CoherentNerve.sComp_id _)
  exact NatIso.isIso_of_isIso_app _

/-- The mapping objects of the subcategory are Kan complexes. -/
instance kanComplex_sHom (x y : (subcategory V).Obj) : KanComplex (sHom x y) := by
  have hop : ∀ (X Y : PresentableFamily.subcategory.{w, u}.Obj)
      (α : Fin (toCatFamily X).card → Option (Fin (toCatFamily Y).card)),
      KanComplex (overSpace X Y α) := fun X Y α => by
    have : ∀ k, KanComplex (core (operations X Y α k : SSet.{u}) : SSet.{u}) :=
      fun k => kanComplex_core _
    exact kanComplex_piSSet _
  have hsingle : ∀ A B, KanComplex ((subcategory V).hom (.inr A) (.inr B) : SSet.{u}) :=
    fun A B => by
      have := isIso_singleMembers V A B
      have := hop (single A) (single B) (allToOne 1)
      exact CoherentNerve.AdjoinBottom.kanComplex_of_isIso (inv (singleMembers V A B))
  rcases x with A | A <;> rcases y with B | B
  · have := isIso_firstMember V A B
    have := hsingle A B
    exact CoherentNerve.AdjoinBottom.kanComplex_of_isIso (firstMember V A B)
  · have := isIso_pairMembers V A B
    have := hop (pair V A) (single B) (allToOne 2)
    exact CoherentNerve.AdjoinBottom.kanComplex_of_isIso (inv (pairMembers V A B))
  · change KanComplex ((subcategory V).hom (.inr A) (.inl B) : SSet.{u})
    refine KanComplex.iff.2 fun n i f _ => ?_
    obtain ⟨j, hj⟩ := exists_ne i
    exact ((SSet.yonedaEquiv (f j hj)).2 : False).elim
  · exact hsingle A B

variable {V} {D : PresentableObj.{w, u}}
  (hH : InfinityCat.IsPresentable.{w} (fullSubcomplex ((ihom V.carrier).obj D.carrier)
    (cocontinuousMaps.{w} V.carrier D.carrier) : SSet.{u}))

/-- The colimit preserving functors, as a presentable quasicategory. -/
def internalHom : PresentableObj.{w, u} :=
  ⟨fullSubcomplex ((ihom V.carrier).obj D.carrier) (cocontinuousMaps.{w} V.carrier D.carrier),
    inferInstance, hH⟩

/-- The evaluation, as an operation of two variables. -/
def evalOperation (j : Fin 1) :
    piSSet (fun i : {i : Fin 2 // allToOne 2 i = some j} => (![internalHom hH, V] i.1).carrier) ⟶
      D.carrier :=
  lift (piSSetProj (X := fun i : {i : Fin 2 // allToOne 2 i = some j} =>
        (![internalHom hH, V] i.1).carrier) ⟨1, congrArg some (Subsingleton.elim _ _)⟩)
      (piSSetProj (X := fun i : {i : Fin 2 // allToOne 2 i = some j} =>
        (![internalHom hH, V] i.1).carrier) ⟨0, congrArg some (Subsingleton.elim _ _)⟩ ≫
        (fullSubcomplex _ (cocontinuousMaps.{w} V.carrier D.carrier)).ι) ≫
    (ihom.ev V.carrier).app D.carrier

/-- Evaluation preserves small colimits in each variable. -/
theorem preservesColimitsSeparately_evalOperation (j : Fin 1) :
    PreservesColimitsSeparately.{w} (evalOperation hH j) := by
  have hD : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K D.carrier :=
    fun K hK => D.isPresentable.hasColimitsOfShape hK
  let inc := (fullSubcomplex _ (cocontinuousMaps.{w} V.carrier D.carrier)).ι
  let Z := fun i : {i : Fin 2 // allToOne 2 i = some j} => (![internalHom hH, V] i.1).carrier
  rintro ⟨i, hi⟩ x
  fin_cases i
  · have hinc : PreservesSmallColimits.{w} inc := by
      have := (preservesSmallColimits_fullSubcomplex_lift_iff
        (fun K hK => hasColimitsOfShape_functors (hD K hK))
        (cocontinuousMaps.{w} V.carrier D.carrier) (cocontinuousMaps_closed hD) (𝟙 _)).1
        (PresentableObj.preservesSmallColimits_id _)
      rwa [Category.id_comp] at this
    have h01 : (⟨1, hi⟩ : {i : Fin 2 // allToOne 2 i = some j}) ≠ ⟨0, hi⟩ :=
      fun h => absurd (congrArg Subtype.val h) (show (1 : Fin 2) ≠ 0 by decide)
    let y : V.carrier _⦋0⦌ := x ⟨1, hi⟩ h01
    have h := (preservesSmallColimits_into_functors_iff hD inc).1 hinc y
    refine cast (congrArg PreservesSmallColimits.{w} ?_) h
    have e : inc ≫ SSet.evalAt D.carrier y =
        lift (SSet.const y) inc ≫ (ihom.ev V.carrier).app D.carrier := by
      rw [SSet.evalAt, comp_lift_assoc, SSet.comp_const, Category.comp_id]
    refine e.trans (Eq.trans ?_ (comp_lift_assoc _ _ _ _).symm)
    refine congrArg₂ (fun q r => lift q r ≫ (ihom.ev V.carrier).app D.carrier)
      (piSSetInsert_proj_of_ne (X := Z) ⟨0, hi⟩ x h01).symm ?_
    exact (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ inc) (piSSetInsert_proj_self (X := Z) ⟨0, hi⟩ x))).trans
        (Category.id_comp inc)).symm
  · have h10 : (⟨0, hi⟩ : {i : Fin 2 // allToOne 2 i = some j}) ≠ ⟨1, hi⟩ :=
      fun h => absurd (congrArg Subtype.val h) (show (0 : Fin 2) ≠ 1 by decide)
    let h₀ : (fullSubcomplex _ (cocontinuousMaps.{w} V.carrier D.carrier) : SSet.{u}) _⦋0⦌ :=
      x ⟨0, hi⟩ h10
    have h : PreservesSmallColimits.{w} (homOfVertex (inc.app _ h₀)) :=
      (vertex_mem_fullSubcomplex_iff _).1 h₀.2
    refine cast (congrArg PreservesSmallColimits.{w} ?_) h
    have e : homOfVertex (inc.app _ h₀) = lift (𝟙 V.carrier) (SSet.const h₀ ≫ inc) ≫
        (ihom.ev V.carrier).app D.carrier := by
      rw [homOfVertex_app_eq, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc]
    refine e.trans (Eq.trans ?_ (comp_lift_assoc _ _ _ _).symm)
    refine congrArg₂ (fun q r => lift q r ≫ (ihom.ev V.carrier).app D.carrier)
      (piSSetInsert_proj_self (X := Z) ⟨1, hi⟩ x).symm ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ inc) (piSSetInsert_proj_of_ne (X := Z) ⟨1, hi⟩ x h10))).symm

/-- The evaluation morphism from the pair of the colimit preserving functors to the target. -/
def evalHom : (show (subcategory V).Obj from .inl (internalHom hH)) ⟶
    (show (subcategory V).Obj from .inr D) :=
  ⟨PrLTensor.familyHom ![internalHom hH, V] (fun _ : Fin 1 => D) (allToOne 2) (evalOperation hH)
    (preservesColimitsSeparately_evalOperation hH), fun _ => rfl⟩

/-- The values of a member between pairs at the second member are the arguments. -/
theorem evalSimplex_tail {A B : PresentableObj.{w, u}} {d : SimplexCategoryᵒᵖ}
    (v : ((subcategory V).hom (.inl A) (.inl B) : SSet.{u}).obj d) (c : SimplexCategoryᵒᵖ)
    (f : d ⟶ c) (x : ((toCatFamily (pair V A)).inputs v.1.1.1 (1 : Fin 2)).obj c) :
    CatFamily.evalSimplex (v.1.1.2 (1 : Fin 2)).1 c f x =
      x ⟨(1 : Fin 2), index_eq_some_of_pair V v 1⟩ := by
  let y : ((toCatFamily (pair V A)).inputs
      (CatFamily.compIndex v.1.1.1 (keepIndex (1 : Fin 2))) (0 : Fin 1)).obj c :=
    fun q => x ⟨q.1, (bind_keepIndex_eq_some_iff (v.1.1.1 q.1) (1 : Fin 2) (0 : Fin 1)).1 q.2⟩
  have e := evalSimplex_congr (Y := single V) v.2.2.symm (0 : Fin 1) c f y
  have l := (evalSimplex_sComp (Z := single V) v.1
    (CoherentNerve.constSimplex (tail V B) d) (0 : Fin 1) c f y).trans
      (evalSimplex_memberHom (pair V B) (1 : Fin 2) (0 : Fin 1) d c f _)
  exact l.symm.trans (e.symm.trans
    (evalSimplex_memberHom (pair V A) (1 : Fin 2) (0 : Fin 1) d c f _))

/-- The values of a member between pairs at the first member are those of its first member. -/
theorem evalSimplex_first {A B : PresentableObj.{w, u}} {d : SimplexCategoryᵒᵖ}
    (v : ((subcategory V).hom (.inl A) (.inl B) : SSet.{u}).obj d) (c : SimplexCategoryᵒᵖ)
    (f : d ⟶ c) (x : ((toCatFamily (pair V A)).inputs v.1.1.1 (0 : Fin 2)).obj c) :
    CatFamily.evalSimplex (v.1.1.2 (0 : Fin 2)).1 c f x =
      CatFamily.evalSimplex (((firstMember V A B).app d v).1.1.2 (0 : Fin 1)).1 c f
        (fun _ => x ⟨(0 : Fin 2), index_eq_some_of_pair V v 0⟩) := by
  refine ((evalSimplex_sComp (Z := single B) _ _ (0 : Fin 1) c f _).trans
    ((evalSimplex_sComp (Z := single B) v.1 _ (0 : Fin 1) c f _).trans
      ((evalSimplex_memberHom (pair V B) (0 : Fin 2) (0 : Fin 1) d c f _).trans ?_))).symm
  refine congrArg (CatFamily.evalSimplex (v.1.1.2 (0 : Fin 2)).1 c f) (funext fun q => ?_)
  obtain ⟨q, hq⟩ := q
  obtain rfl : q = (0 : Fin 2) := Option.some.inj ((index_eq_some_of_pair V v q).symm.trans hq)
  exact evalSimplex_memberIncl (pair V A) (0 : Fin 2) d c f _

variable (A : PresentableObj.{w, u})

/-- Composing with evaluation. -/
def postcompEval : ((subcategory V).hom (.inl A) (.inl (internalHom hH)) : SSet.{u}) ⟶
    ((subcategory V).hom (.inl A) (.inr D) : SSet.{u}) where
  app d := ↾fun v => CoherentNerve.sComp (C := (subcategory V).Obj)
    (X := .inl A) (Y := .inl (internalHom hH)) (Z := .inr D) v
    (CoherentNerve.constSimplex (evalHom hH) d)
  naturality d d' θ := by
    ext v
    refine Eq.trans ?_ (CoherentNerve.sComp_map (C := (subcategory V).Obj) θ v
      (CoherentNerve.constSimplex (evalHom hH) d)).symm
    exact congrArg (CoherentNerve.sComp _) (CoherentNerve.map_constSimplex (evalHom hH) θ).symm

omit A in
/-- The values of the evaluation on a pair of values. -/
theorem evalOperation_app {c : SimplexCategoryᵒᵖ}
    (z : (piSSet fun i : {i : Fin 2 // allToOne 2 i = some (0 : Fin 1)} =>
      (![internalHom hH, V] i.1).carrier).obj c) :
    (evalOperation hH (0 : Fin 1)).app c z =
      CatFamily.evalSimplex (z ⟨(0 : Fin 2), rfl⟩ :
        (fullSubcomplex _ (cocontinuousMaps.{w} V.carrier D.carrier) : SSet.{u}).obj c).1
          c (𝟙 c) (z ⟨1, rfl⟩) := by
  refine Eq.trans ?_ (evalSimplex_eq_ev _ c (𝟙 c) _).symm
  rw [Functor.map_id_apply]
  rfl

omit A in
/-- The values of the constant simplex of the evaluation. -/
theorem evalSimplex_evalHom (d c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (z : ((toCatFamily (pair V (internalHom hH))).inputs (allToOne 2) (0 : Fin 1)).obj c) :
    CatFamily.evalSimplex
        ((CoherentNerve.constSimplex (evalHom hH).1 d).1.2 (0 : Fin 1)).1 c f z =
      CatFamily.evalSimplex (z ⟨(0 : Fin 2), rfl⟩ :
        (fullSubcomplex _ (cocontinuousMaps.{w} V.carrier D.carrier) : SSet.{u}).obj c).1
          c (𝟙 c) (z ⟨(1 : Fin 2), rfl⟩) :=
  (evalSimplex_constSimplex (evalHom hH).1 (0 : Fin 1) d c f z).trans
    ((ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk
      (X := toCatFamily (pair V (internalHom hH))) (Y := toCatFamily (single D)) (allToOne 2)
      (evalOperation hH) (0 : Fin 1)) c) z).trans (evalOperation_app hH z))

/-- The values of a composite with evaluation, in terms of the first members. -/
theorem evalSimplex_sComp_evalHom {d : SimplexCategoryᵒᵖ}
    (v : ((subcategory V).hom (.inl A) (.inl (internalHom hH)) : SSet.{u}).obj d)
    (c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (x : ((toCatFamily (pair V A)).inputs (CatFamily.compIndex v.1.1.1
      (CoherentNerve.constSimplex (evalHom hH).1 d).1.1) (0 : Fin 1)).obj c) :
    CatFamily.evalSimplex ((CoherentNerve.sComp v.1
        (CoherentNerve.constSimplex (evalHom hH).1 d)).1.2 (0 : Fin 1)).1 c f x =
      CatFamily.evalSimplex (CatFamily.evalSimplex
          (((firstMember V A (internalHom hH)).app d v).1.1.2 (0 : Fin 1)).1 c f
        fun _ => x ⟨(0 : Fin 2), congrArg (Option.bind · (allToOne 2))
            (index_eq_some_of_pair V v (0 : Fin 2))⟩).1 c (𝟙 c)
        (x ⟨(1 : Fin 2), congrArg (Option.bind · (allToOne 2))
            (index_eq_some_of_pair V v (1 : Fin 2))⟩) := by
  refine (evalSimplex_sComp (Z := single D) v.1 _ (0 : Fin 1) c f x).trans ?_
  refine (evalSimplex_evalHom hH d c f _).trans ?_
  refine (congrArg (CatFamily.evalSimplex _ c (𝟙 c)) (evalSimplex_tail v c f _)).trans ?_
  exact congrArg (fun r => CatFamily.evalSimplex (Subtype.val r) c (𝟙 c) _)
    (evalSimplex_first v c f _)

/-- The underlying simplex of a composite with evaluation. -/
theorem postcompEval_app_val {d : SimplexCategoryᵒᵖ}
    (v : ((subcategory V).hom (.inl A) (.inl (internalHom hH)) : SSet.{u}).obj d) :
    ((postcompEval hH A).app d v).1 =
      CoherentNerve.sComp v.1 (CoherentNerve.constSimplex (evalHom hH).1 d) :=
  (sComp_val (subcategory V) (x := .inl A) (y := .inl (internalHom hH)) (z := .inr D) v
    (CoherentNerve.constSimplex (evalHom hH) d)).trans
      (congrArg (CoherentNerve.sComp v.1) (constSimplex_val (subcategory V) (evalHom hH) d))

/-- A composite with evaluation, when the first members have given values. -/
theorem postcompEval_app_eq {d : SimplexCategoryᵒᵖ}
    (v : ((subcategory V).hom (.inl A) (.inl (internalHom hH)) : SSet.{u}).obj d)
    (s : (overSpace (single A) (single (internalHom hH)) (allToOne 1)).obj d)
    (hs : (singleMembers V A (internalHom hH)).app d s =
      (firstMember V A (internalHom hH)).app d v)
    (t : (overSpace (pair V A) (single D) (allToOne 2)).obj d)
    (ht : ∀ (c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
      (x : ((toCatFamily (pair V A)).inputs (allToOne 2) (0 : Fin 1)).obj c),
      CatFamily.evalSimplex (t (0 : Fin 1)).1.1 c f x =
        CatFamily.evalSimplex (CatFamily.evalSimplex (s (0 : Fin 1)).1.1 c f
          fun _ => x ⟨(0 : Fin 2), rfl⟩).1 c (𝟙 c) (x ⟨(1 : Fin 2), rfl⟩)) :
    (postcompEval hH A).app d v = (pairMembers V A D).app d t := by
  have hidx : CatFamily.compIndex v.1.1.1 (allToOne 2) = allToOne 2 := funext fun q =>
    congrArg (Option.bind · (allToOne 2)) (index_eq_some_of_pair V v q)
  refine Subtype.ext ((postcompEval_app_val hH A v).trans
    (Subtype.ext (CatFamily.mapObj_ext hidx fun k c f x => ?_)))
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine Eq.trans ?_ (ht c f x).symm
  refine (evalSimplex_sComp_evalHom hH A v c f _).trans ?_
  refine congrArg (fun r => CatFamily.evalSimplex (Subtype.val r) c (𝟙 c) _) ?_
  exact evalSimplex_congr (X := single A) (Y := single (internalHom hH))
    (congrArg Subtype.val hs).symm (0 : Fin 1) c f fun _ => x ⟨(0 : Fin 2), rfl⟩

/-- **Composing with evaluation is an isomorphism.** -/
theorem isIso_postcompEval : IsIso (postcompEval hH A) := by
  have := isIso_firstMember V A (internalHom hH)
  have := isIso_singleMembers V A (internalHom hH)
  have := isIso_pairMembers V A D
  let W : {i : Fin 2 // allToOne 2 i = some (0 : Fin 1)} → SSet.{u} :=
    fun i => (![A, V] i.1).carrier
  have hW : ∀ i, Quasicategory (W i) := fun i => inferInstance
  let a : {i : Fin 2 // allToOne 2 i = some (0 : Fin 1)} := ⟨0, rfl⟩
  let b : {i : Fin 2 // allToOne 2 i = some (0 : Fin 1)} := ⟨1, rfl⟩
  obtain ⟨e, he⟩ := exists_iso_multilinearMaps_exponential.{w}
    (ι := {i : Fin 1 // allToOne 1 i = some (0 : Fin 1)}) ⟨0, rfl⟩
    (fun i => Subtype.ext (Subsingleton.elim _ _)) W (a := a) (b := b)
    (fun h => absurd (congrArg Subtype.val h) (show (0 : Fin 2) ≠ 1 by decide))
    (fun k => (show k.1 = 0 ∨ k.1 = 1 by omega).imp Subtype.ext Subtype.ext) D.carrier
    fun K hK => D.isPresentable.hasColimitsOfShape hK
  let τ : overSpace (single A) (single (internalHom hH)) (allToOne 1) ⟶
      overSpace (pair V A) (single D) (allToOne 2) :=
    piSSetLift fun k => match k with
      | ⟨0, _⟩ => piSSetProj ((0 : Fin 1)) ≫ InfinityCat.coreMap e.hom
  let τ' : overSpace (pair V A) (single D) (allToOne 2) ⟶
      overSpace (single A) (single (internalHom hH)) (allToOne 1) :=
    piSSetLift fun k => match k with
      | ⟨0, _⟩ => piSSetProj ((0 : Fin 1)) ≫ InfinityCat.coreMap e.inv
  have hτ' : τ' ≫ τ = 𝟙 _ := piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    ext d x
    exact congrArg (fun m : (_ : SSet.{u}) ⟶ _ => m.app d (x (0 : Fin 1)))
      ((InfinityCat.coreMap_comp e.inv e.hom).symm.trans
          ((congrArg InfinityCat.coreMap e.inv_hom_id).trans
        (InfinityCat.coreMap_id _)))
  have hτ : τ ≫ τ' = 𝟙 _ := piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    ext d x
    exact congrArg (fun m : (_ : SSet.{u}) ⟶ _ => m.app d (x (0 : Fin 1)))
      ((InfinityCat.coreMap_comp e.hom e.inv).symm.trans
          ((congrArg InfinityCat.coreMap e.hom_inv_id).trans
        (InfinityCat.coreMap_id _)))
  have hval : ∀ d s v, (singleMembers V A (internalHom hH)).app d s =
      (firstMember V A (internalHom hH)).app d v →
      (postcompEval hH A).app d v = (pairMembers V A D).app d (τ.app d s) := fun d s v hs =>
    postcompEval_app_eq hH A v s hs _ fun c f x => he d (s (0 : Fin 1)).1 c f x
  have : IsIso τ := ⟨τ', hτ, hτ'⟩
  have key : postcompEval hH A = firstMember V A (internalHom hH) ≫
      inv (singleMembers V A (internalHom hH)) ≫ τ ≫ pairMembers V A D := by
    ext d v
    refine hval d _ v ?_
    exact congrArg (fun m => m.app d ((firstMember V A (internalHom hH)).app d v))
      (IsIso.inv_hom_id (singleMembers V A (internalHom hH)))
  rw [key]
  infer_instance

end FieldTheoryResults.SurfaceTFT.PairCategory
