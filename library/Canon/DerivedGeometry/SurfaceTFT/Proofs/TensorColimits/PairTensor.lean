import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.PairLifts
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.CoCartesianFibration
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LocalizationProducts

/-!
# The tensor with a fixed member, as a coCartesian lift

A universal operation of two variables out of a pair is homotopy coCartesian in the correspondence
of the pairs with a fixed member, and its image in the operad of presentable quasicategories is
coCartesian (Lurie, *Higher algebra*, Proposition 4.8.1.15).

## Main results

* `FieldTheoryResults.SurfaceTFT.PairCategory.exists_universalPairHom`
* `FieldTheoryResults.SurfaceTFT.PairCategory.isHomotopyCoCartesian_side`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite InfinityCat InfinityCat.PresentableFamily
open SSet hiding fullSubcomplex core

noncomputable section

namespace FieldTheoryResults.SurfaceTFT.PairCategory

variable (V : PresentableObj.{w, u})

/-- A universal operation of two variables out of a pair. -/
theorem exists_universalPairHom (hB : HasUniversalBilinearMaps.{w, u})
    (hS : HasUniversalObject.{w, u}) (A : PresentableObj.{w, u}) :
    ∃ (T : PresentableObj.{w, u})
      (e : (show (subcategory V).Obj from .inl A) ⟶ (show (subcategory V).Obj from .inr T)),
      IsUniversalHom (X := pair V A) (Y := single T) e.1 := by
  choose T g hg using fun j : Fin 1 =>
    exists_isUniversalMultilinear hB hS {i : Fin 2 // allToOne 2 i = some j}
      (fun i => ![A, V] i.1)
  refine ⟨T 0, ?_⟩
  obtain ⟨T₀, rfl⟩ : ∃ T₀, T = fun _ => T₀ :=
      ⟨T 0, funext fun j => congrArg T (Subsingleton.elim (α := Fin 1) _ _)⟩
  refine ⟨⟨PrLTensor.familyHom ![A, V] (fun _ : Fin 1 => T₀) (allToOne 2) g
    (fun j => (hg j).preservesColimitsSeparately T₀.hasColimitsOfShape), fun _ => rfl⟩, fun j => ?_⟩
  refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_) (hg j)
  exact congrArg piSSetLift (funext fun _ => (CatFamily.operation_homMk
    (X := toCatFamily (pair V A)) (Y := toCatFamily (single T₀)) (allToOne 2) g j).symm)

variable {V} {A T : PresentableObj.{w, u}}
  {e : (show (subcategory V).Obj from .inl A) ⟶ (show (subcategory V).Obj from .inr T)}

/-- A simplex of the operations of two variables is a member. -/
theorem mem_pairMembers {B : PresentableObj.{w, u}} {d : SimplexCategoryᵒᵖ}
    (x : (sHom (pair V A) (single B)).obj d) (h : x.1.1 = allToOne 2) :
    x ∈ ((subcategory V).hom (.inl A) (.inr B)).obj d :=
  fun i => congrFun h i

/-- A simplex of the operations between one-member families is a member. -/
theorem mem_singleMembers {B : PresentableObj.{w, u}} {d : SimplexCategoryᵒᵖ}
    (x : (sHom (single T) (single B)).obj d) (h : x.1.1 = allToOne 1) :
    x ∈ ((subcategory V).hom (.inr T) (.inr B)).obj d :=
  congrFun h (0 : Fin 1)

/-- **A universal operation out of a pair is homotopy coCartesian in the correspondence.** -/
theorem isHomotopyCoCartesian_side (he : IsUniversalHom (X := pair V A) (Y := single T) e.1) :
    CoherentNerve.IsHomotopyCoCartesian (side V) e := by
  rintro (B | B) β K S a b₀ bS - - - h0 h1
  · exact absurd (show (1 : Fin 2) ≤ 0 from ULift.up_le.1 (leOfHom β.hom)) (by decide)
  let P₁ := (subcategory V).hom (.inr T) (.inr B)
  let P₂ := (subcategory V).hom (.inl A) (.inr B)
  let γ₁ : indexFunctor.{w, u}.obj (single T) ⟶ indexFunctor.{w, u}.obj (single B) := allToOne 1
  let γ₂ : indexFunctor.{w, u}.obj (pair V A) ⟶ indexFunctor.{w, u}.obj (single B) := allToOne 2
  have hidx : CatFamily.index e.1.1 = allToOne 2 := funext fun i => e.2 i
  have hγ : indexFunctor.{w, u}.map e.1 ≫ γ₁ = γ₂ := funext fun i => by
    change (CatFamily.index e.1.1 i).bind _ = some (0 : Fin 1)
    rw [hidx]
    rfl
  obtain ⟨y, b, hy, hya, hb₀, hbS, hb₁⟩ := isHomotopyCoCartesian he (single B) γ₁ K S
    (a ≫ P₁.ι) (b₀ ≫ P₂.ι) (bS ≫ P₂.ι)
    (fun d s _ => funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (a.app d s).2)
    (fun d k _ => (funext fun i => (b₀.app d k).2 i).trans hγ.symm)
    (fun d k _ => (funext fun i => (bS.app d k).2 i).trans hγ.symm)
    (congrArg (· ≫ P₂.ι) h0)
    (fun d s => (congrArg Subtype.val (h1 d s)).trans
      ((sComp_val (subcategory V) (x := .inl A) (y := .inr T) (z := .inr B)
        (CoherentNerve.constSimplex e d) (a.app d s)).trans
        (congrArg (CoherentNerve.sComp · _) (constSimplex_val (subcategory V) e d))))
  have hrange : Subcomplex.range y ≤ P₁ := by
    rintro d _ ⟨k, rfl⟩
    exact mem_singleMembers _ (hy d k 0)
  have hval : ∀ (d : SimplexCategoryᵒᵖ) (z : (K ⊗ Δ[1] : SSet.{u}).obj d),
      b.app d z ∈ P₂.obj d := fun d z => by
    let c : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
    let ε : (K ⊗ Δ[1] : SSet.{u}).obj (op ⦋1⦌) :=
      (K.map (SimplexCategory.const ⦋1⦌ d.unop 0).op z.1, stdSimplex.objEquiv.symm
        (SimplexCategory.mkOfLe 0 (stdSimplex.asOrderHom z.2 0) (Fin.zero_le _)))
    have hindex : ∀ (m m' : SimplexCategoryᵒᵖ) (φ : m ⟶ m')
        (x : (K ⊗ Δ[1] : SSet.{u}).obj m),
        (b.app m' ((K ⊗ Δ[1] : SSet.{u}).map φ x)).1.1 = (b.app m x).1.1 :=
      fun m m' φ x => congrArg (fun r => r.1.1) (NatTrans.naturality_apply b φ x)
    have hK : ∀ j : Fin 2, K.map (SimplexCategory.δ j).op
        (K.map (SimplexCategory.const ⦋1⦌ d.unop 0).op z.1) = K.map c z.1 := fun j =>
      (Functor.map_comp_apply K _ _ z.1).symm.trans rfl
    have h₁ : (K ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op ε =
        (K ⊗ Δ[1] : SSet.{u}).map c z := by
      refine Prod.ext (hK _) ?_
      refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => ?_)))
      fin_cases i
      rfl
    have h₀ : (K ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op ε =
        ι₀.app _ (K.map c z.1) := by
      refine Prod.ext (hK _) ?_
      refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => ?_)))
      fin_cases i
      rfl
    refine mem_pairMembers _ ((hindex _ _ c z).symm.trans ?_)
    rw [← h₁]
    refine (hindex _ _ _ ε).trans ((hindex _ _ (SimplexCategory.δ (1 : Fin 2)).op ε).symm.trans ?_)
    rw [h₀]
    exact (congrArg (fun m => (m.app _ (K.map c z.1)).1.1) hb₀).trans
      (funext fun i => (b₀.app _ (K.map c z.1)).2 i)
  let y' : K ⟶ (P₁ : SSet.{u}) := Subcomplex.lift y hrange
  let b' : K ⊗ Δ[1] ⟶ (P₂ : SSet.{u}) := Subcomplex.lift b (by rintro d _ ⟨k, rfl⟩; exact hval d k)
  refine ⟨y', b', fun _ _ _ => side_hom_subsingleton.elim _ _, ?_, ?_, ?_, fun d k => ?_⟩
  · ext d s
    exact Subtype.ext (congrArg (fun m => m.app d s) hya)
  · ext d s
    exact Subtype.ext (congrArg (fun m => m.app d s) hb₀)
  · ext d s
    exact Subtype.ext (congrArg (fun m => m.app d s) hbS)
  · refine Subtype.ext ((hb₁ d k).trans ?_)
    exact ((sComp_val (subcategory V) (x := .inl A) (y := .inr T) (z := .inr B)
        (CoherentNerve.constSimplex e d) (y'.app d k)).trans
        (congrArg (CoherentNerve.sComp · _) (constSimplex_val (subcategory V) e d))).symm

/-- The edge of a morphism. -/
abbrev edgeOf {x y : (subcategory V).Obj} (f : x ⟶ y) : (Correspondence V) _⦋1⦌ :=
  (CoherentNerve.ofNerve (subcategory V).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The edge of a universal operation out of a pair is coCartesian over the interval. -/
theorem isCoCartesianEdge_edgeOf (he : IsUniversalHom (X := pair V A) (Y := single T) e.1) :
    IsCoCartesianEdge (toInterval V) (edgeOf e) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian.{u, u + 1, u}
    (C := (subcategory V).Obj) (D := Side.{u}) (side V)
    (isConstantOnEdges_side V) (toInterval V) (fun _ _ => rfl) e (isHomotopyCoCartesian_side he)

/-- The inclusion of a simplicial subcategory on morphisms. -/
theorem underlying_inclusion {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {O : Type (u + 1)} (P : SimplicialSubcategory C O) {x y : P.Obj} (f : x ⟶ y) :
    (CoherentNerve.underlying P.inclusion).map f = (f.1 : P.obj x ⟶ P.obj y) :=
  (CoherentNerve.underlying_map P.inclusion f).trans
    ((congrArg (homEquiv' (P.obj x) (P.obj y)).symm (congrArg Subtype.val
      ((SSet.unitHomEquiv (P.hom x y : SSet.{u})).apply_symm_apply
        ⟨homEquiv' (P.obj x) (P.obj y) f.1, f.2⟩))).trans
      (Equiv.symm_apply_apply (homEquiv' (P.obj x) (P.obj y)) f.1))

/-- The edge of a morphism, in a simplicial subcategory, goes to that of its underlying
morphism. -/
theorem mapOfEnriched_inclusion_edge {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {O : Type (u + 1)} (P : SimplicialSubcategory C O) {x y : P.Obj} (f : x ⟶ y) :
    (CoherentNerve.mapOfEnriched P.inclusion).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve P.Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (CoherentNerve.ofNerve C).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (X₀ := P.obj x) (X₁ := P.obj y) f.1) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched P.inclusion) (op ⦋1⦌))
      (ComposableArrows.mk₁ f)).trans ?_
  refine congrArg ((CoherentNerve.ofNerve C).app (op ⦋1⦌)) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact underlying_inclusion P f

/-- The image of the edge of a universal operation out of a pair is coCartesian. -/
theorem isCoCartesianEdge_toOperad_edgeOf
    (he : IsUniversalHom (X := pair V A) (Y := single T) e.1) :
    IsCoCartesianEdge PrLTensor.proj.{w, u} ((toOperad V).app (op ⦋1⦌) (edgeOf e)) :=
  cast (congrArg (IsCoCartesianEdge PrLTensor.proj.{w, u})
    (mapOfEnriched_inclusion_edge (subcategory V) e).symm)
    (PrLTensor.isCoCartesianEdge_of_isUniversalHom e.1 he)

variable (V) in
/-- **The correspondence is a coCartesian fibration over the interval.** -/
theorem isCoCartesianFibration_toInterval (hB : HasUniversalBilinearMaps.{w, u})
    (hS : HasUniversalObject.{w, u}) : IsCoCartesianFibration (toInterval V) := by
  refine ⟨innerFibration_toInterval V, fun x f hf => ?_⟩
  have h₀ : f.obj 0 = sideOf (x.obj ⟨⟨0⟩⟩) := congrArg (fun y => y.obj 0) hf
  by_cases h : f.obj 1 = f.obj 0
  · refine ⟨(Correspondence V).σ 0 x, ?_, ?_,
      isCoCartesianEdge_of_isInvertibleEdge (innerFibration_toInterval V) (Edge.id x)
        (InfinityCat.isInvertibleEdge_σ x)⟩
    · exact (Edge.id x).src_eq
    · rw [σ_naturality_apply]
      exact ComposableArrows.ext₁ h₀.symm (h.trans h₀).symm (side_hom_subsingleton.elim _ _)
  · have hle : (f.obj 0).down ≤ (f.obj 1).down := ULift.up_le.1 (leOfHom (f.map' 0 1).hom)
    obtain ⟨A, hA⟩ : ∃ A, x.obj ⟨⟨0⟩⟩ = (show (subcategory V).Obj from .inl A) := by
      rcases hx : x.obj ⟨⟨0⟩⟩ with A | A
      · exact ⟨A, rfl⟩
      · rw [hx] at h₀
        refine absurd (ULift.ext _ _ (le_antisymm ?_ hle)) h
        rw [h₀]
        exact Fin.le_last _
    rw [hA] at h₀
    obtain ⟨T, e, he⟩ := exists_universalPairHom V hB hS A
    refine ⟨edgeOf e, ?_, ?_, isCoCartesianEdge_edgeOf he⟩
    · refine (δ_naturality_apply (CoherentNerve.ofNerve (subcategory V).Obj)
        (1 : Fin 2) (ComposableArrows.mk₁ e)).symm.trans ?_
      exact CoherentNerve.vertex_ext hA.symm
    · refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_side V) 1 _).trans ?_
      refine ComposableArrows.ext₁ h₀.symm (ULift.ext _ _ ?_) (side_hom_subsingleton.elim _ _)
      change (1 : Fin 2) = (f.obj 1).down
      revert h
      generalize f.obj 1 = s
      intro h
      refine (Fin.eq_one_of_ne_zero _ fun h' => h (ULift.ext _ _ (h'.trans ?_))).symm
      rw [h₀]
      rfl

end FieldTheoryResults.SurfaceTFT.PairCategory
