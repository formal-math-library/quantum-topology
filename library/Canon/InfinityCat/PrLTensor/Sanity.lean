import Canon.AlgebraicTopology.Quasicategory.Presentable.TensorProduct
import Canon.InfinityCat.PrLTensor
import Canon.InfinityCat.PresentableTensor
import Canon.InfinityCat.StableRelativeTensor
import Canon.InfinityCat.CartesianOperad.Sanity
import Canon.InfinityCat.PrL.Sanity
import Canon.Lemmas.InfinityCat.CatInftyTimes.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.InfinityCat.FiniteChainPresentable
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.SSet.MapsToColimitNerve

/-!
# Tests for the operad of presentable infinity-categories

For no variable every map preserves colimits separately, for one variable this is preservation
of colimits and for two it is preservation in each.  The meet of the nerve of `ℕ∞` does; the
projection of a pair of nerves of small types does not, as it is constant in the second variable.
The vertices of the operad are the families of presentable infinity-categories; an edge of the
Cartesian operad between two such families comes from it exactly when its operations preserve
colimits separately, and two of its edges are joined exactly when they are in the Cartesian
operad.  The constant functor at truth is an edge of the Cartesian operad only, and the spaces
of morphisms are Kan complexes, so the operad is an infinity-category.
-/

namespace InfinityCat.PrLTensorSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open CartesianOperadSanity (vertex single pair empty)
open PrLSanity (enatObj typeObj)
open SSet.FoundationsSanity (preservesSmallColimits_nerve_iff)

/-! ### Colimits in each variable -/

/-- A functor of no variable, that is an object, satisfies the condition. -/
theorem preservesColimitsSeparately_of_isEmpty {ι : Type} [DecidableEq ι] [IsEmpty ι]
    {X : ι → SSet.{u}} {Y : SSet.{u}} (f : piSSet X ⟶ Y) :
    PreservesColimitsSeparately.{w} f :=
  fun i => isEmptyElim i

/-- In one variable the condition is preservation of small colimits. -/
theorem preservesColimitsSeparately_unit_iff {C Y : SSet.{u}} (f : C ⟶ Y) :
    PreservesColimitsSeparately.{w} (piSSetProj (X := fun _ : Unit => C) () ≫ f) ↔
      SSet.PreservesSmallColimits.{w} f := by
  refine ⟨fun h => ?_, fun h i x => ?_⟩
  · have h' := h () fun i hi => absurd (Subsingleton.elim _ _) hi
    rw [← Category.assoc, piSSetInsert_proj_self, Category.id_comp] at h'
    exact h'
  · rw [← Category.assoc, piSSetInsert_proj_self, Category.id_comp]
    exact h

/-- In two variables the condition is preservation of colimits in each of them. -/
theorem preservesColimitsSeparately_bool_iff {X : Bool → SSet.{u}} {T : SSet.{u}}
    (P : X false ⊗ X true ⟶ T) :
    PreservesColimitsSeparately.{w}
        (lift (piSSetProj (X := X) false) (piSSetProj (X := X) true) ≫ P) ↔
      PreservesColimitsInEachVariable.{w} P := by
  constructor
  · refine fun h => ⟨fun y => ?_, fun x => ?_⟩
    · have h' := h false fun i hi =>
        ((Bool.eq_false_or_eq_true i).resolve_right hi).symm ▸ y
      rw [← Category.assoc, comp_lift, piSSetInsert_proj_self,
        piSSetInsert_proj_of_ne _ _ Bool.noConfusion] at h'
      exact h'
    · have h' := h true fun i hi =>
        ((Bool.eq_false_or_eq_true i).resolve_left hi).symm ▸ x
      rw [← Category.assoc, comp_lift, piSSetInsert_proj_self,
        piSSetInsert_proj_of_ne _ _ Bool.noConfusion] at h'
      exact h'
  · intro hP i x
    rw [← Category.assoc, comp_lift]
    cases i
    · rw [piSSetInsert_proj_self, piSSetInsert_proj_of_ne _ _ Bool.noConfusion]
      exact hP.1 _
    · rw [piSSetInsert_proj_self, piSSetInsert_proj_of_ne _ _ Bool.noConfusion]
      exact hP.2 _

/-- In two variables the condition is the one of the binary tensor product. -/
theorem preservesColimitsSeparately_bool_iff_binary {X : Bool → SSet.{u}} {T : SSet.{u}}
    (P : X false ⊗ X true ⟶ T) :
    PreservesColimitsSeparately.{w}
        (lift (piSSetProj (X := X) false) (piSSetProj (X := X) true) ≫ P) ↔
      SSet.PreservesSmallColimitsSeparately.{w} P :=
  preservesColimitsSeparately_bool_iff P

/-- The meet of two elements, on the product of two nerves of `ℕ∞`. -/
noncomputable def meetMap : nerve ℕ∞ ⊗ nerve ℕ∞ ⟶ nerve ℕ∞ where
  app _ := ↾fun x =>
    Monotone.functor (f := fun i => x.1.obj i ⊓ x.2.obj i)
      fun _ _ h => inf_le_inf (leOfHom (x.1.map (homOfLE h))) (leOfHom (x.2.map (homOfLE h)))
  naturality _ _ _ := by
    ext x
    rfl

/-- The meet as a functor of the inputs of the fold map of two. -/
noncomputable def meet (j : Fin 1) :
    piSSet (fun i : {_i : Fin 2 // some (0 : Fin 1) = some j} =>
      (![enatObj, enatObj] i.1).carrier) ⟶ enatObj.carrier :=
  lift (piSSetProj (X := fun i : {_i : Fin 2 // some (0 : Fin 1) = some j} =>
        (![enatObj, enatObj] i.1).carrier) ⟨0, congrArg some (Subsingleton.elim _ _)⟩)
      (piSSetProj (X := fun i : {_i : Fin 2 // some (0 : Fin 1) = some j} =>
        (![enatObj, enatObj] i.1).carrier) ⟨1, congrArg some (Subsingleton.elim _ _)⟩) ≫
    meetMap

/-- Example: the meet of `ℕ∞` preserves small colimits in each variable, as
`a ⊓ sup s = sup (a ⊓ s)`. -/
theorem preservesColimitsInEachVariable_meetMap :
    PreservesColimitsInEachVariable.{1} meetMap := by
  have hl : ∀ (a : ℕ∞) (s : Set ℕ∞) (b : ℕ∞), IsLUB s b →
      IsLUB ((fun y : ℕ∞ => a ⊓ y) '' s) (a ⊓ b) := by
    intro a s b hb
    rw [hb.sSup_eq.symm, inf_sSup_eq]
    exact isLUB_biSup
  refine ⟨fun y => ?_, fun x => ?_⟩
  · refine (preservesSmallColimits_nerve_iff.{1, 0} (P := ℕ∞) (Q := ℕ∞) _).2 fun s b _ hb => ?_
    have h := hl (nerveEquiv y) s b hb
    simp only [inf_comm (nerveEquiv y)] at h
    exact h
  · exact (preservesSmallColimits_nerve_iff.{1, 0} (P := ℕ∞) (Q := ℕ∞) _).2
      fun s b _ hb => hl (nerveEquiv x) s b hb

/-- The meet of `ℕ∞` preserves small colimits separately as an operation of two inputs. -/
theorem preservesColimitsSeparately_meet (j : Fin 1) :
    PreservesColimitsSeparately.{1} (meet j) :=
  preservesColimitsSeparately_lift_pair
    (X := fun i : {_i : Fin 2 // some (0 : Fin 1) = some j} => (![enatObj, enatObj] i.1).carrier)
    ⟨0, congrArg some (Subsingleton.elim _ _)⟩ ⟨1, congrArg some (Subsingleton.elim _ _)⟩
    (fun h => absurd (congrArg Subtype.val h) Fin.zero_ne_one)
    (fun i => by
      obtain ⟨i, hi⟩ := i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl)
    meetMap preservesColimitsInEachVariable_meetMap

/-- Non-example: the projection of a pair of nerves of small types to the first one preserves
colimits in the first variable but is constant in the second. -/
theorem not_preservesColimitsSeparately_proj :
    ¬ PreservesColimitsSeparately.{u}
      (piSSetProj (X := fun _ : Bool => typeObj.{u}.carrier) false) := fun h => by
  have h' := h true fun _ _ => nerveEquiv.symm PUnit.{u + 1}
  have h' := (congrArg SSet.PreservesSmallColimits.{u} (piSSetInsert_proj_of_ne
    (X := fun _ : Bool => typeObj.{u}.carrier) true _ Bool.noConfusion)).mp h'
  exact PrLSanity.exists_carrierOf_eq_type_and_not_exists_edge_constPoint.{u}.2.2
    ((PrLSanity.exists_edge_iff (X := typeObj.{u}) (Y := typeObj.{u}) PrLSanity.constPoint.{u}).2 h')

/-! ### The operad -/

/-- The family of infinity-categories under a family of presentable ones. -/
abbrev toFamily {n : ℕ} (C : Fin n → PresentableObj.{w, u}) : CatFamily.{u} :=
  PresentableFamily.toCatFamily ⟨n, C⟩

/-- An object goes to the vertex of its family and lies over its index set. -/
theorem inclusion_object {n : ℕ} (C : Fin n → PresentableObj.{w, u}) :
    PrLTensor.inclusion.app _ (PrLTensor.object C) = vertex (toFamily C) ∧
      PrLTensor.proj.app _ (PrLTensor.object C) = NFin.pt.{u + 1} n := by
  have h : PrLTensor.inclusion.app _ (PrLTensor.object C) = vertex (toFamily C) := by
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
    refine (Category.comp_id _).trans ?_
    ext d σ
    exact NatTrans.naturality_apply (PresentableFamily.subcategory.{w, u}.hom _ _).ι _ _
  refine ⟨h, ?_⟩
  rw [PrLTensor.proj, NatTrans.comp_app, CategoryTheory.comp_apply, h]
  exact CartesianOperadSanity.proj_vertex _

/-- The inclusion takes the edge of a morphism to the edge of its underlying morphism. -/
theorem inclusion_ofNerve_mk₁ {X Y : PresentableFamily.subcategory.{w, u}.Obj} (g : X ⟶ Y) :
    PrLTensor.inclusion.app _
        ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ g)) = CartesianOperadSanity.edge g.1 := by
  refine (CoherentNerve.ofOrderFunctor_comp_enriched
    PresentableFamily.subcategory.{w, u}.inclusion _).trans ?_
  refine congrArg CoherentNerve.ofOrderFunctor
    (congrArg (fun z : ComposableArrows CatFamily.{u} 1 => CoherentNerve.down 1 ⋙ z)
      (a₁ := ComposableArrows.mk₁ g ⋙
        CoherentNerve.underlying PresentableFamily.subcategory.{w, u}.inclusion) ?_)
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((homEquiv' _ _).symm_apply_apply g.1).trans
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- An edge goes to the edge of its morphism and lies over its map. -/
theorem inclusion_edge {m n : ℕ} (C : Fin m → PresentableObj.{w, u})
    (D : Fin n → PresentableObj.{w, u}) (α : Fin m → Option (Fin n))
    (f : ∀ j, piSSet (fun i : {i // α i = some j} => (C i.1).carrier) ⟶ (D j).carrier)
    (hf : ∀ j, PreservesColimitsSeparately.{w} (f j)) :
    PrLTensor.inclusion.app _ (PrLTensor.edge C D α f hf) =
        CartesianOperadSanity.edge (CatFamily.homMk (toFamily C) (toFamily D) α f) ∧
      PrLTensor.proj.app _ (PrLTensor.edge C D α f hf) =
        ComposableArrows.mk₁ (show FinPtd.of.{u + 1} m ⟶ FinPtd.of n from α) := by
  have h : PrLTensor.inclusion.app _ (PrLTensor.edge C D α f hf) =
      CartesianOperadSanity.edge (CatFamily.homMk (toFamily C) (toFamily D) α f) :=
    inclusion_ofNerve_mk₁ _
  refine ⟨h, ?_⟩
  rw [PrLTensor.proj, NatTrans.comp_app, CategoryTheory.comp_apply, h]
  exact CartesianOperadSanity.proj_edge _

/-- The edge runs between the objects. -/
theorem δ_edge {m n : ℕ} (C : Fin m → PresentableObj.{w, u})
    (D : Fin n → PresentableObj.{w, u}) (α : Fin m → Option (Fin n))
    (f : ∀ j, piSSet (fun i : {i // α i = some j} => (C i.1).carrier) ⟶ (D j).carrier)
    (hf : ∀ j, PreservesColimitsSeparately.{w} (f j)) :
    PrLTensor.{w, u}.δ 1 (PrLTensor.edge C D α f hf) = PrLTensor.object C ∧
      PrLTensor.{w, u}.δ 0 (PrLTensor.edge C D α f hf) = PrLTensor.object D :=
  ⟨(SSet.δ_naturality_apply (CoherentNerve.ofNerve _) (n := 0) 1
      (ComposableArrows.mk₁ (PrLTensor.familyHom C D α f hf))).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)),
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve _) (n := 0) 0
      (ComposableArrows.mk₁ (PrLTensor.familyHom C D α f hf))).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))⟩

/-- A morphism of families of presentable infinity-categories is one of the operad exactly when
each of its operations preserves small colimits separately. -/
theorem mem_hom_iff (X Y : PresentableFamily.{w, u})
    (f : PresentableFamily.toCatFamily X ⟶ PresentableFamily.toCatFamily Y) :
    homEquiv' _ _ f ∈ (PresentableFamily.subcategory.{w, u}.hom X Y).obj (op ⦋0⦌) ↔
      ∀ j, PreservesColimitsSeparately.{w} (CatFamily.operation f j) := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq] at h'
    exact (congrArg PresentableFamily.IsMultilinear.{w}
      ((homEquiv' _ _).symm_apply_apply f)).mp h'
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq]
    exact (congrArg PresentableFamily.IsMultilinear.{w}
      ((homEquiv' _ _).symm_apply_apply f)).mpr h

/-- Every edge is given by operations that preserve small colimits separately. -/
theorem exists_eq_edge (s : PrLTensor.{w, u} _⦋1⦌) :
    ∃ (m n : ℕ) (C : Fin m → PresentableObj.{w, u}) (D : Fin n → PresentableObj.{w, u})
      (α : Fin m → Option (Fin n))
      (f : ∀ j, piSSet (fun i : {i // α i = some j} => (C i.1).carrier) ⟶ (D j).carrier)
      (hf : ∀ j, PreservesColimitsSeparately.{w} (f j)),
      s = PrLTensor.edge C D α f hf := by
  have key : ∀ (X Y : PresentableFamily.subcategory.{w, u}.Obj) (g : X ⟶ Y),
      ∃ (m n : ℕ) (C : Fin m → PresentableObj.{w, u}) (D : Fin n → PresentableObj.{w, u})
        (α : Fin m → Option (Fin n))
        (f : ∀ j, piSSet (fun i : {i // α i = some j} => (C i.1).carrier) ⟶ (D j).carrier)
        (hf : ∀ j, PreservesColimitsSeparately.{w} (f j)),
        (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ g) =
          PrLTensor.edge C D α f hf := by
    rintro ⟨m, C⟩ ⟨n, D⟩ ⟨g, hg⟩
    refine ⟨m, n, C, D, CatFamily.index g, CatFamily.operation g,
      (mem_hom_iff ⟨m, C⟩ ⟨n, D⟩ g).1 hg,
      congrArg (fun k => (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ k))
        (Subtype.ext (CartesianOperadSanity.homMk_operation g).symm)⟩
  obtain ⟨m, n, C, D, α, f, hf, h⟩ := key _ _ ((CoherentNerve.underlying s).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))
  exact ⟨m, n, C, D, α, f, hf, (CoherentNerve.eq_ofOrderFunctor_mk₁ s).trans h⟩

/-- Characterisation: an edge of the Cartesian operad comes from the operad exactly when it is
given by operations, between presentable infinity-categories, that preserve small colimits
separately. -/
theorem exists_inclusion_eq_iff (t : CatInftyTimes.{u} _⦋1⦌) :
    (∃ s : PrLTensor.{w, u} _⦋1⦌, PrLTensor.inclusion.app _ s = t) ↔
      ∃ (m n : ℕ) (C : Fin m → PresentableObj.{w, u}) (D : Fin n → PresentableObj.{w, u})
        (α : Fin m → Option (Fin n))
        (f : ∀ j, piSSet (fun i : {i // α i = some j} => (C i.1).carrier) ⟶ (D j).carrier),
        (∀ j, PreservesColimitsSeparately.{w} (f j)) ∧
          t = CartesianOperadSanity.edge (CatFamily.homMk (toFamily C) (toFamily D) α f) := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨m, n, C, D, α, f, hf, rfl⟩ := exists_eq_edge s
    exact ⟨m, n, C, D, α, f, hf, (inclusion_edge C D α f hf).1⟩
  · rintro ⟨m, n, C, D, α, f, hf, rfl⟩
    exact ⟨_, (inclusion_edge C D α f hf).1⟩

/-- Non-example: the family of one nerve of `ℕ` is no object of the operad. -/
theorem not_exists_inclusion_nat :
    ¬ ∃ s : PrLTensor.{1, 0} _⦋0⦌, PrLTensor.inclusion.app _ s =
      vertex (single (⟨nerve ℕ, inferInstance⟩ : SSet.QCat.{0})) := by
  rintro ⟨s, hs⟩
  have h : PresentableFamily.toCatFamily (EnrichedFunctor.obj s ⟨⟨0⟩⟩ : PresentableFamily.subcategory.{1, 0}.Obj) =
      single (⟨nerve ℕ, inferInstance⟩ : SSet.QCat.{0}) :=
    congrArg (fun S : CatInftyTimes.{0} _⦋0⦌ => (EnrichedFunctor.obj S ⟨⟨0⟩⟩ : CatFamily.{0})) hs
  revert h
  generalize (EnrichedFunctor.obj s ⟨⟨0⟩⟩ : PresentableFamily.subcategory.{1, 0}.Obj) = X
  intro h
  obtain ⟨n, C⟩ := X
  obtain rfl : n = 1 := congrArg Sigma.fst h
  have hC := congrArg (ObjectProperty.FullSubcategory.obj (P := SSet.Quasicategory)) (congrFun (eq_of_heq (Sigma.mk.inj h).2) 0)
  obtain ⟨hq, hp⟩ := (C 0).2
  revert hq hp
  rw [show (C 0).1 = nerve ℕ from hC]
  exact fun _ hp => PresentableCategorySanity.not_isPresentable_succ_nerve_nat hp

/-- Example: the meet of `ℕ∞` is an operation of two inputs, over the fold map. -/
theorem exists_edge_meet :
    ∃ s : PrLTensor.{1, 0} _⦋1⦌,
      PrLTensor.{1, 0}.δ 1 s = PrLTensor.object ![enatObj, enatObj] ∧
      PrLTensor.{1, 0}.δ 0 s = PrLTensor.object (fun _ : Fin 1 => enatObj) ∧
      PrLTensor.inclusion.app _ s = CartesianOperadSanity.edge (CatFamily.homMk
        (toFamily ![enatObj, enatObj]) (toFamily fun _ : Fin 1 => enatObj)
        (fun _ => some (0 : Fin 1)) meet) :=
  ⟨PrLTensor.edge ![enatObj, enatObj] (fun _ : Fin 1 => enatObj) (fun _ => some 0) meet
      preservesColimitsSeparately_meet,
    (δ_edge _ _ _ _ _).1, (δ_edge _ _ _ _ _).2, (inclusion_edge _ _ _ _ _).1⟩

/-- An edge between two morphisms of a simplicial subcategory is an edge of the simplicial
category that is a member. -/
theorem exists_edge_obj_iff {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {O : Type (u + 1)} (P : SimplicialSubcategory C O) {x y : P.Obj} (f g : x ⟶ y) :
    (∃ e : (sHom x y) _⦋1⦌, (sHom x y).δ 1 e = homEquiv' x y f ∧
      (sHom x y).δ 0 e = homEquiv' x y g) ↔
    ∃ e : (sHom (P.obj x) (P.obj y)) _⦋1⦌, e ∈ (P.hom x y).obj (op ⦋1⦌) ∧
      (sHom (P.obj x) (P.obj y)).δ 1 e = homEquiv' (P.obj x) (P.obj y) f.1 ∧
      (sHom (P.obj x) (P.obj y)).δ 0 e = homEquiv' (P.obj x) (P.obj y) g.1 := by
  have h : ∀ k : x ⟶ y,
      (homEquiv' x y k).1 = homEquiv' (P.obj x) (P.obj y) k.1 := fun k =>
    congrArg Subtype.val ((SSet.unitHomEquiv (P.hom x y : SSet.{u})).apply_symm_apply
      ⟨homEquiv' _ _ k.1, k.2⟩)
  constructor
  · rintro ⟨⟨e, he⟩, h1, h0⟩
    exact ⟨e, he, (congrArg Subtype.val h1).trans (h f), (congrArg Subtype.val h0).trans (h g)⟩
  · rintro ⟨e, he, h1, h0⟩
    exact ⟨⟨e, he⟩, Subtype.ext (h1.trans (h f).symm), Subtype.ext (h0.trans (h g).symm)⟩

/-- Two morphisms of the operad are joined by a 2-simplex exactly when they are in the Cartesian
operad: its spaces of morphisms are unions of components. -/
theorem joined_iff {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f g : X ⟶ Y) :
    (∃ S : PrLTensor.{w, u} _⦋2⦌,
      PrLTensor.{w, u}.δ 0 S = (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (𝟙 Y)) ∧
      PrLTensor.{w, u}.δ 1 S = (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ f) ∧
      PrLTensor.{w, u}.δ 2 S = (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ g)) ↔
    ∃ S : CatInftyTimes.{u} _⦋2⦌,
      CatInftyTimes.{u}.δ 0 S = CartesianOperadSanity.edge
          (𝟙 (PresentableFamily.subcategory.{w, u}.obj Y)) ∧
      CatInftyTimes.{u}.δ 1 S = CartesianOperadSanity.edge f.1 ∧
      CatInftyTimes.{u}.δ 2 S = CartesianOperadSanity.edge g.1 := by
  refine (CoherentNerve.exists_two_simplex_iff f g).trans
    (((exists_edge_obj_iff PresentableFamily.subcategory.{w, u} f g).trans ?_).trans
      (CartesianOperadSanity.joined_iff f.1 g.1).symm)
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, h⟩
  · rintro ⟨e, h1, h0⟩
    refine ⟨e, fun v => ?_, h1, h0⟩
    have hv : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, v = SimplexCategory.const _ _ k :=
        ⟨v.toOrderHom 0, SimplexCategory.eq_const_of_zero v⟩
      fin_cases k
      · exact Or.inl (SimplexCategory.eq_const_of_zero (SimplexCategory.δ (1 : Fin 2))).symm
      · exact Or.inr (SimplexCategory.eq_const_of_zero (SimplexCategory.δ (0 : Fin 2))).symm
    rcases hv with rfl | rfl
    · exact (congrArg (fun t => PresentableFamily.IsMultilinear.{w} ((homEquiv' _ _).symm t))
        h1).mpr ((congrArg PresentableFamily.IsMultilinear.{w}
          ((homEquiv' _ _).symm_apply_apply f.1)).mpr ((mem_hom_iff X Y f.1).1 f.2))
    · exact (congrArg (fun t => PresentableFamily.IsMultilinear.{w} ((homEquiv' _ _).symm t))
        h0).mpr ((congrArg PresentableFamily.IsMultilinear.{w}
          ((homEquiv' _ _).symm_apply_apply g.1)).mpr ((mem_hom_iff X Y g.1).1 g.2))

/-- The simplices of a Kan complex on chosen vertices form a Kan complex. -/
theorem kanComplex_fullSubcomplex {K : SSet.{u}} [KanComplex K] (S : Set (K _⦋0⦌)) :
    KanComplex (fullSubcomplex K S : SSet.{u}) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  rcases n with - | n
  · obtain ⟨j₀, hj₀⟩ := exists_ne i
    refine ⟨SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ f j₀ hj₀, fun j hj => ?_⟩
    have hjj : j = j₀ := by
      have key : ∀ i j j₀ : Fin 2, j ≠ i → j₀ ≠ i → j = j₀ := by decide
      exact key i j j₀ hj hj₀
    subst hjj
    rw [← Category.assoc]
    refine (congrArg (· ≫ f j hj₀) ?_).trans (Category.id_comp _)
    refine (SSet.stdSimplex.map_comp (SimplexCategory.δ j) (SimplexCategory.σ (0 : Fin 1))).symm.trans ?_
    refine (congrArg (fun g => SSet.stdSimplex.map g)
      (Subsingleton.elim _ (𝟙 (⦋0⦌ : SimplexCategory)))).trans ?_
    exact SSet.stdSimplex.map_id _
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (hf.desc ≫ (fullSubcomplex K S).ι)
  have hface : ∀ j hj, stdSimplex.δ j ≫ σ = f j hj ≫ (fullSubcomplex K S).ι := fun j hj => by
    rw [← horn.ι_ι i j hj, Category.assoc, ← hσ, ← Category.assoc, hf.ι_desc]
  have hle : Subcomplex.range σ ≤ fullSubcomplex K S := range_le_fullSubcomplex σ fun y => by
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    obtain ⟨j, hjk, hji⟩ : ∃ j : Fin (n + 3), j ≠ k ∧ j ≠ i := by
      by_contra h
      have h' : (Finset.univ : Finset (Fin (n + 3))) ⊆ {k, i} := fun j _ => by
        by_cases hj : j = k
        · simp [hj]
        · simp [show j = i from by_contra fun hi => h ⟨j, hj, hi⟩]
      have := (Finset.card_le_card h').trans Finset.card_le_two
      simp at this
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hjk.symm
    have h := ConcreteCategory.congr_hom (congr_app (hface j hji) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm k')
    refine (vertex_mem_fullSubcomplex_iff (P := S) _).1 ?_
    exact h ▸ ((f j hji).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k')).2
  refine ⟨Subcomplex.lift σ hle, fun j hj => ?_⟩
  rw [← cancel_mono (fullSubcomplex K S).ι, Category.assoc, Subcomplex.lift_ι]
  exact hface j hj

/-- The spaces of morphisms are Kan complexes, as their edges are invertible transformations, so
the operad is an infinity-category. -/
theorem quasicategory_and_kanComplex :
    PrLTensor.{w, u}.Quasicategory ∧
      ∀ X Y : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom X Y) := by
  have : ∀ X Y : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom X Y) := fun X Y =>
    kanComplex_fullSubcomplex (K := sHom (PresentableFamily.toCatFamily X)
      (PresentableFamily.toCatFamily Y)) _
  exact ⟨inferInstanceAs
    (SSet.Quasicategory (SimplicialNerve PresentableFamily.subcategory.{w, u}.Obj)), this⟩

/-- Non-example: the constant functor at truth of the truth values, a functor between presentable
infinity-categories, is an edge of the Cartesian operad and of no edge of the operad, as it does
not take the least upper bound of nothing to itself. -/
theorem not_exists_inclusion_const_true :
    IsPresentable.{1} (nerve Prop) ∧ ¬ ∃ s : PrLTensor.{1, 0} _⦋1⦌,
      PrLTensor.inclusion.app _ s =
        (CoherentNerve.ofNerve CatFamily.{0}).app (op ⦋1⦌) (ComposableArrows.mk₁
          (CatFamily.homMk ⟨1, fun _ => (⟨nerve Prop, inferInstance⟩ : SSet.QCat.{0})⟩
            ⟨1, fun _ => (⟨nerve Prop, inferInstance⟩ : SSet.QCat.{0})⟩ (fun i => some i)
            fun j => piSSetProj (X := fun _ : {i : Fin 1 // some i = some j} => nerve Prop)
              ⟨j, rfl⟩ ≫ SSet.const (nerveEquiv.symm True))) := by
  have hp : IsPresentable.{1} (nerve Prop) :=
    isPresentable_nerve_of_forall_exists_le (fun S => ⟨sSup S, isLUB_sSup S⟩)
      fun x S b ⟨y, hy⟩ hb hxb => by
        by_contra hne
        have hall : ∀ z ∈ S, ¬ x ≤ z := fun z hz hle => hne ⟨z, hz, hle⟩
        have hx : x := by
          by_contra hx
          exact hall y hy fun h => absurd h hx
        exact hb.2 (show False ∈ upperBounds S from fun z hz h => hall z hz fun _ => h) (hxb hx)
  refine ⟨hp, fun ⟨s, hs⟩ => ?_⟩
  obtain ⟨m, n, C, D, α, f, hf, rfl⟩ := exists_eq_edge s
  let B : CatFamily.{0} := ⟨1, fun _ => (⟨nerve Prop, inferInstance⟩ : SSet.QCat.{0})⟩
  let p : ∀ j : Fin 1, B.inputs (fun i => some i) j ⟶ B.member j :=
    fun j => piSSetProj (X := fun _ : {i : Fin 1 // some i = some j} => nerve Prop)
      ⟨j, rfl⟩ ≫ SSet.const (nerveEquiv.symm True)
  have h' := CoherentNerve.ofNerve_app_injective _ _
    ((inclusion_edge C D α f hf).1.symm.trans hs)
  have hmk : ∀ {X Y : CatFamily.{0}} (g : X ⟶ Y),
      (fun F : ComposableArrows CatFamily.{0} 1 =>
        PresentableFamily.IsMultilinear.{1} (F.map' 0 1)) (ComposableArrows.mk₁ g) =
      PresentableFamily.IsMultilinear.{1} g := fun _ => rfl
  have hg : PresentableFamily.IsMultilinear.{1}
      (CatFamily.homMk (toFamily C) (toFamily D) α f) := fun j =>
    (congrArg PreservesColimitsSeparately.{1} (CatFamily.operation_homMk
      (X := toFamily C) (Y := toFamily D) α f j)).mpr (hf j)
  have h₁ := (hmk _).mp ((congrArg (fun F : ComposableArrows CatFamily.{0} 1 =>
    PresentableFamily.IsMultilinear.{1} (F.map' 0 1)) h').mp ((hmk _).mpr hg))
  have h₂ := (congrArg PreservesColimitsSeparately.{1}
    (CatFamily.operation_homMk (X := B) (Y := B) (fun i => some i) p (0 : Fin 1))).mp
      (h₁ (0 : Fin 1))
  have hK : IsEmpty ((DiscreteDiagram.sset PEmpty.{1}) _⦋0⦌) :=
    ⟨fun k => (show PEmpty.{1} from k).elim⟩
  obtain ⟨d, hd⟩ := hp.1 (DiscreteDiagram.sset PEmpty.{1})
    (fun _ => (inferInstance : Small.{1} PEmpty.{1})) (DiscreteDiagram.hom fun e => e.elim)
  have h₃ := (mapsToColimit_nerve_iff_isLUB _ _ d).1
    (h₂ ⟨(0 : Fin 1), rfl⟩
      (fun i hi => absurd (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)) hi) _
      (fun _ => (inferInstance : Small.{1} PEmpty.{1})) _ d hd)
  rw [Set.range_eq_empty, isLUB_empty_iff] at h₃
  exact h₃ False trivial

end InfinityCat.PrLTensorSanity
