import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.HigherFusion.FusionTwo.Classification.WittContext.Sanity
import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate.Sanity
import Canon.HigherFusion.FusionTwo.Classification.Spec.Sanity
import Canon.Lemmas.HigherFusion.FusionTwo.NondegenerateDelooping
import Canon.HigherFusion.FusionTwo.Classification.Centre.Sanity
import Canon.Lemmas.SharedLemmasB.SuperWittGroup
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Composite
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CondensedContext
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Constant
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.FundamentalGroup
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MugerFibre
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Primes
import Canon.Lemmas.FurtherProofs.MultifusionClassification.WittPaths
import Canon.Lemmas.ShortProofs.WittVertices.Comparison
import Canon.Lemmas.ShortProofs.WittVertices.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Tests for the Witt space

* A vertex is a context on one object; `omega` sends it to the endomorphisms of its unit with
  their map from `sVect`, and `[-]` sends it to itself.
* The faces of an edge are the restrictions of the two ends of the equivalence to the two
  objects, and `[-]` sends an edge to a weak equivalence of constant contexts.
* Every vertex of the Witt space is the class of a context on one object.
* All endomorphisms of the unit of the delooping of super vector spaces are transparent, and
  `omega` sends the delooping to the component of super vector spaces in `BMF1C^ndeg(sVect)`.
* Every nondegenerate category over `sVect` is, compatibly with the identifications, the
  endomorphisms of the unit of its delooping, so that a context need not be symmetric.
* Taking modules and then endomorphisms of the unit returns the braiding of every category; the
  reverse convention fails this on the toric code.
* `omega` commutes with `[-]` and separates super vector spaces from the toric code.  It is a weak
  equivalence of superspaces, so the contexts on one object have the homotopy type of
  `BMF1C^ndeg(sVect)`.
* Hence `[-]` is defined on the components of `BMF1C^ndeg(sVect)`: vertices of the Witt space with
  equivalent braided categories lie in one component, that of the delooping of either category.
* The components of the Witt space are the contexts on one object up to weak equivalences and
  the contexts on two objects, so `[-]` is onto the components and identifies two objects
  joined by a Witt equivalence; over the complex numbers some vertex is not symmetric.
* Outside characteristic two a Witt equivalence joins super vector spaces and their product with
  the toric code: `[-]` is not injective on components, so edges are more than equivalences.
* Over an algebraically closed field of characteristic zero the components are the elements of the
  super Witt group: `[-]` sends a category to its class.  There are infinitely many.
* The edges of the Witt space are the functors over `sVect` that are weak equivalences of linear
  Gray categories, on all 2-categories of morphisms, and so are all arrows of a simplex.
* The middle face of a triangle is the composite of its two equivalences, on the outer objects.
* Two Witt equivalences with a common end are two sides of a triangle.
* Every Witt equivalence from super vector spaces to themselves is trivial.
* The Witt space is the homotopy fibre of the Müger centre at `sVect`.
* Its paths are the Witt equivalences, with all their higher morphisms.
* Its fundamental group at super vector spaces is trivial.
* The non-trivial edge of `Bℤ/2` acts on a degenerate edge by the parity.
-/

namespace HigherFusion.WittSanity

open CategoryTheory MonoidalCategory Simplicial Opposite

variable (k : Type 1) [Field k]

/-- The vertex at the delooping of super vector spaces. -/
noncomputable def vertex : (wittVertices.{1} k).X _⦋0⦌ :=
  ComposableArrows.mk₀ (Delooping.superContext k)

theorem omega_vertex :
    ((omega k).hom.app (op ⦋0⦌) (vertex k)).obj 0 =
      WittContext.endUnit (Delooping.superContext k) := rfl

theorem omega_vertex_embedding :
    (WittContext.endUnit (Delooping.superContext k)).embedding =
      (Delooping.superCentralCat k).central.fn 0 := rfl

theorem wittClass_vertex :
    ((wittClass k).hom.app (op ⦋0⦌) (vertex k)).obj 0 = Delooping.superContext k := rfl

theorem wittClass_edge {X Y : WittContext.{1, 1} k 0} (Φ : X ⟶ Y) :
    ComposableArrows.hom ((wittClass k).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ Φ)) =
      (WittContext.reindex fun _ : Fin 2 => (0 : Fin 1)).map Φ := rfl

theorem wittClass_surjective_vertices :
    Function.Surjective ((wittClass.{1} k).hom.app (op ⦋0⦌)) := fun x => by
  refine ⟨ComposableArrows.mk₀ (x.obj 0), ?_⟩
  refine ComposableArrows.ext₀ ?_
  exact congrArg (fun f => (WittContext.reindex f).obj (x.obj 0))
    (Subsingleton.elim _ (id : Fin 1 → Fin 1))

theorem endUnit_vertex_transparent :
    ∀ z : (WittContext.endUnit (Delooping.superContext k)).carrier,
      TensorCat.mugerCenter _ z := fun z =>
  (congrFun (WittContext.mugerCenter_eq (Delooping.superContext k) 0).2.2 z).mp
    (Functor.EssSurj.mem_essImage (F := Delooping.superWord k) z)

theorem omega_vertex_component :
    Nonempty (SVectNondegenerateSanity.superObj k ⟶
      ((omega k).hom.app (op ⦋0⦌) (vertex k)).obj 0) := by
  let A := WittContext.endUnit (Delooping.superContext k)
  have hf := A.embedding_linear.2.2.1
  have hn := A.embedding_linear.2.2.2
  have hs : A.embedding.EssSurj := inferInstanceAs (Delooping.superWord k ⋙ 𝟭 _).EssSurj
  exact ⟨{ functor := A.embedding
           braided := A.braided
           equivalence := ⟨A.embedding_linear.1, A.embedding_linear.2.1,
             { faithful := hn, full := hf, essSurj := hs }⟩
           iso := A.embedding.leftUnitor
           isMonoidal := (inferInstance :
             NatTrans.IsMonoidal (Functor.leftUnitor A.embedding).hom) }⟩

theorem face_zero (x : (witt k).X _⦋1⦌) :
    ((witt k).X.map (SimplexCategory.δ (0 : Fin 2)).op x).obj 0 =
      (WittContext.reindex fun _ : Fin 1 => (1 : Fin 2)).obj (x.obj 1) := by
  refine Eq.trans rfl ?_
  exact congrArg (fun f => (WittContext.reindex f).obj (x.obj 1))
    (funext fun i => by fin_cases i; rfl)

theorem face_one (x : (witt k).X _⦋1⦌) :
    ((witt k).X.map (SimplexCategory.δ (1 : Fin 2)).op x).obj 0 =
      (WittContext.reindex fun _ : Fin 1 => (0 : Fin 2)).obj (x.obj 0) := by
  refine Eq.trans rfl ?_
  exact congrArg (fun f => (WittContext.reindex f).obj (x.obj 0))
    (funext fun i => by fin_cases i; rfl)

/-- Outside characteristic two some edge of `Bℤ/2` moves the degenerate edge at a string. -/
theorem exists_witt_smul_ne (h2 : (2 : k) ≠ 0) (X : WittContext.{1, 1} k 1) :
    ∃ e : BZTwo.X _⦋1⦌, HigherCat.smulApp BZTwo.X (witt k).X e (ComposableArrows.mk₁ (𝟙 X)) ≠
      ComposableArrows.mk₁ (𝟙 X) :=
  ⟨BZTwoSanity.edge BZTwoSanity.gen, fun h =>
    WittContextSanity.parityAction_app_ne_id h2 X <|
      ((Category.id_comp _).trans (SpecSanity.pow_gen _ _)).symm.trans
        (eq_of_heq (congr_arg_heq (fun x : (witt k).X _⦋1⦌ => ComposableArrows.hom x) h))⟩

theorem omega_smul_gen :
    ComposableArrows.hom ((omega k).hom.app (op ⦋1⦌)
      (HigherCat.smulApp BZTwo.X (wittVertices.{1} k).X
        (BZTwoSanity.edge BZTwoSanity.gen)
        (ComposableArrows.mk₁ (𝟙 (Delooping.superContext k))))) =
      WittContext.endUnitMap ((WittContext.parityAction 0).app (Delooping.superContext k)) :=
  congrArg WittContext.endUnitFunctor.map
    ((Category.id_comp _).trans (SpecSanity.pow_gen _ _))

/-- `omega` inverts taking modules: every nondegenerate category over `sVect` maps by a compatible
braided equivalence to the endomorphisms of the unit of its delooping. -/
theorem exists_hom_endUnit_context {v : Type*} [Field v] (A : SVectNondegenerate v) :
    Nonempty (A ⟶ WittContext.endUnit (Delooping.context A)) :=
  ⟨{ functor := Delooping.word A ⋙ Delooping.toEndUnit v A.carrier 0
     braided := (inferInstance :
       (Delooping.word A ⋙ Delooping.toEndUnit v A.carrier 0).Braided)
     equivalence := ⟨inferInstanceAs (Delooping.word A ⋙ 𝟭 _).Additive,
       inferInstanceAs ((Delooping.word A ⋙ 𝟭 _).Linear v),
       inferInstanceAs (Delooping.word A ⋙ 𝟭 _).IsEquivalence⟩
     iso := (Functor.associator _ _ _).symm
     isMonoidal := by
       change NatTrans.IsMonoidal (Functor.associator A.embedding (Delooping.word A)
         (Delooping.toEndUnit v A.carrier 0)).inv
       infer_instance }⟩

/-- `omega` sends the vertex of the modules over `A` to a category that receives an equivalence
from `A`. -/
theorem nonempty_hom_omega_context (A : SVectNondegenerate k) :
    Nonempty
      (A ⟶ ((omega k).hom.app (op ⦋0⦌) (ComposableArrows.mk₀ (Delooping.context A))).obj 0) :=
  exists_hom_endUnit_context A

/-- Taking modules and then endomorphisms of the unit returns a category with its braiding,
not with the reverse one. -/
theorem endUnit_context_braiding (A : SVectNondegenerate k) (a b : A.carrier) :
    Functor.LaxMonoidal.μ (Delooping.word A ⋙ Delooping.toEndUnit k A.carrier 0) a b ≫
        (Delooping.word A ⋙ Delooping.toEndUnit k A.carrier 0).map (β_ a b).hom =
      (@BraidedCategory.braiding _ _ _ (WittContext.endUnit (Delooping.context A)).braidedCategory
          ((Delooping.word A ⋙ Delooping.toEndUnit k A.carrier 0).obj a)
          ((Delooping.word A ⋙ Delooping.toEndUnit k A.carrier 0).obj b)).hom ≫
        Functor.LaxMonoidal.μ (Delooping.word A ⋙ Delooping.toEndUnit k A.carrier 0) b a :=
  Functor.LaxBraided.braided a b

/-- Outside characteristic two some context on one object has an endomorphism of its unit that
is not transparent. -/
theorem exists_endUnit_not_transparent (h2 : (2 : k) ≠ 0) :
    ∃ (X : WittContext.{1, 1} k 0) (z : (WittContext.endUnit X).carrier),
      ¬ TensorCat.mugerCenter (WittContext.endUnit X).carrier z := by
  let A := SVectNondegenerateSanity.toricObj k h2
  obtain ⟨f⟩ := exists_hom_endUnit_context A
  obtain ⟨x, hx⟩ := SVectNondegenerateSanity.toricObj_not_transparent k h2
  have := f.equivalence.2.2
  exact ⟨_, f.functor.obj x, fun h => hx (TensorCat.mugerCenter_of_map f.functor h)⟩

/-- The braiding of the endomorphisms of a unit is the inverse interchange at the swapped pair,
and there is a context in which this is not the reverse braiding. -/
theorem exists_endUnit_braiding_ne_reverse (h2 : (2 : k) ≠ 0) :
    ∃ (X : WittContext.{1, 1} k 0) (z w : (WittContext.endUnit X).carrier),
      HEq (β_ z w).hom
          (X.1.toGrayCat.interchange (i := 0) (j := 0) (l := 0) w z).inv ∧
        (β_ z w).hom ≠ (β_ w z).inv := by
  obtain ⟨X, z, hz⟩ := exists_endUnit_not_transparent k h2
  rw [TensorCat.mugerCenter_iff, not_forall] at hz
  obtain ⟨w, hw⟩ := hz
  exact ⟨X, z, w, (X.1.toGrayCat.grayMonoid 0).endUnitBraiding_inv w z,
    fun e => hw ((Iso.comp_hom_eq_id _).2 e)⟩

/-- The square of `omega` and `[-]`. -/
theorem endUnit_wittClass (n : SimplexCategory) (x : (wittVertices.{1} k).X.obj (op n))
    (a : Fin (n.len + 1)) (i : Fin (n.len + 1)) :
    WittContext.endUnit ((WittContext.reindex fun _ : Fin 1 => a).obj
      (((wittClass k).hom.app (op n) x).obj i)) = ((omega k).hom.app (op n) x).obj i := by
  exact congrArg (fun f => WittContext.endUnit ((WittContext.reindex f).obj (x.obj i)))
    (Subsingleton.elim _ (id : Fin 1 → Fin 1))

theorem exists_π₀_omega_eq (y : (bmfNondegenerate.{1} k).X _⦋0⦌) :
    ∃ x : (wittVertices.{1} k).X _⦋0⦌,
      SSet.mapπ₀ (omega k).hom (SSet.π₀.mk x) = SSet.π₀.mk y :=
  ⟨ComposableArrows.mk₀ (Delooping.context (y.obj 0)), (SSet.mapπ₀_mk _ _).trans
    ((SVectNondegenerateSanity.π₀_mk_eq_iff _ _).2
      (exists_hom_endUnit_context (y.obj 0))).symm⟩

/-- `omega` is a weak equivalence of superspaces: contexts on one object are the nondegenerate
categories over super vector spaces, up to homotopy. -/
theorem isEquivariantWeakEquivalence_omega : HigherCat.IsEquivariantWeakEquivalence (omega.{1} k) :=
  ShortProofs.HigherFusion.WittVertices.isEquivariantWeakEquivalence_omega k

theorem isEmpty_hom_endUnit_toric (h2 : (2 : k) ≠ 0) :
    IsEmpty (WittContext.endUnit (Delooping.superContext k) ⟶
      WittContext.endUnit (Delooping.context (SVectNondegenerateSanity.toricObj k h2))) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨g⟩ := omega_vertex_component k
  obtain ⟨t⟩ := SVectNondegenerateSanity.nonempty_hom_symm
    (exists_hom_endUnit_context (SVectNondegenerateSanity.toricObj k h2))
  exact (SVectNondegenerateSanity.isEmpty_superObj_toricObj h2).false
    ((g : SVectNondegenerateSanity.superObj k ⟶ WittContext.endUnit (Delooping.superContext k))
      ≫ f ≫ t)

/-- The two deloopings lie in different components. -/
theorem exists_wittVertices_π₀_ne (h2 : (2 : k) ≠ 0) :
    ∃ x y : (wittVertices.{1} k).X _⦋0⦌, SSet.π₀.mk x ≠ SSet.π₀.mk y := by
  refine ⟨vertex k, ComposableArrows.mk₀ (Delooping.context
    (SVectNondegenerateSanity.toricObj k h2)), fun h => ?_⟩
  have h' := ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ (omega k).hom) h)).trans
    (SSet.mapπ₀_mk _ _)
  exact (isEmpty_hom_endUnit_toric k h2).false
    ((SVectNondegenerateSanity.π₀_mk_eq_iff _ _).1 h').some

/-- Vertices of the Witt space lie in one component exactly when their contexts are related by
weak equivalences and by Witt equivalences, the contexts on two objects. -/
theorem π₀_witt_mk_eq_iff (x y : (witt.{1} k).X _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔
      Relation.EqvGen (fun X Y : WittContext.{1, 1} k 0 => Nonempty (X ⟶ Y) ∨
        ∃ Z : WittContext.{1, 1} k 1,
          (WittContext.reindex fun _ : Fin 1 => (0 : Fin 2)).obj Z = X ∧
            (WittContext.reindex fun _ : Fin 1 => (1 : Fin 2)).obj Z = Y)
        (x.obj 0) (y.obj 0) := by
  rw [SSet.π₀.mk_eq_mk_iff]
  have hv : ∀ z : (witt.{1} k).X _⦋0⦌, ∃ X : WittContext.{1, 1} k 0,
      z = ComposableArrows.mk₀ X ∧ z.obj 0 = X :=
    fun z => ⟨z.obj 0, ComposableArrows.ext₀ rfl, rfl⟩
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨e⟩ := hab
      have h1 := (congrArg (fun t : (witt.{1} k).X _⦋0⦌ => t.obj 0) e.src_eq).symm.trans
        (face_one k e.edge)
      have h0 := (congrArg (fun t : (witt.{1} k).X _⦋0⦌ => t.obj 0) e.tgt_eq).symm.trans
        (face_zero k e.edge)
      refine .trans _ ((WittContext.reindex fun _ : Fin 1 => (0 : Fin 2)).obj (e.edge.obj 1)) _
        (.rel _ _ (.inl ?_)) (.rel _ _ (.inr ⟨e.edge.obj 1, rfl, h0.symm⟩))
      exact ⟨eqToHom h1 ≫ (WittContext.reindex _).map e.edge.hom⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂
  · intro h
    obtain ⟨X, rfl, hX⟩ := hv x
    obtain ⟨Y, rfl, hY⟩ := hv y
    rw [hX, hY] at h
    clear hX hY
    induction h with
    | rel a b hab =>
      refine .rel _ _ ?_
      rcases hab with ⟨⟨f⟩⟩ | ⟨Z, ha, hb⟩
      · refine ⟨SSet.Edge.mk ((wittClass k).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ?_ ?_⟩
        · refine ComposableArrows.ext₀ ((face_one k _).trans ?_)
          exact congrArg (fun g => (WittContext.reindex g).obj a)
            (Subsingleton.elim _ (id : Fin 1 → Fin 1))
        · refine ComposableArrows.ext₀ ((face_zero k _).trans ?_)
          exact congrArg (fun g => (WittContext.reindex g).obj b)
            (Subsingleton.elim _ (id : Fin 1 → Fin 1))
      · exact ⟨SSet.Edge.mk (ComposableArrows.mk₁ (𝟙 Z))
          (ComposableArrows.ext₀ ((face_one k _).trans ha))
          (ComposableArrows.ext₀ ((face_zero k _).trans hb))⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

/-- `[-]` identifies the two objects of a Witt equivalence. -/
theorem π₀_wittClass_ends (Z : WittContext.{1, 1} k 1) :
    SSet.mapπ₀ (wittClass k).hom (SSet.π₀.mk (X := (wittVertices.{1} k).X)
        (ComposableArrows.mk₀ ((WittContext.reindex fun _ : Fin 1 => (0 : Fin 2)).obj Z))) =
      SSet.mapπ₀ (wittClass k).hom (SSet.π₀.mk (X := (wittVertices.{1} k).X)
        (ComposableArrows.mk₀ ((WittContext.reindex fun _ : Fin 1 => (1 : Fin 2)).obj Z))) := by
  refine (SSet.mapπ₀_mk _ _).trans (((π₀_witt_mk_eq_iff k _ _).2 ?_).trans
    (SSet.mapπ₀_mk _ _).symm)
  exact .rel _ _ (.inr ⟨Z, rfl, rfl⟩)

/-- The source's `[-]` on components: the class of a nondegenerate category, which is that of every
context whose unit has endomorphisms in the component of the category. -/
theorem exists_π₀_class :
    ∃ G : SSet.π₀ (bmfNondegenerate.{1} k).X → SSet.π₀ (witt.{1} k).X,
      (∀ c, G (SSet.mapπ₀ (omega k).hom c) = SSet.mapπ₀ (wittClass k).hom c) ∧
        ∀ A : SVectNondegenerate.{1} k, G (SSet.π₀.mk (ComposableArrows.mk₀ A)) =
          SSet.π₀.mk (X := (witt.{1} k).X) (ComposableArrows.mk₀ (Delooping.context A)) := by
  let e := Equiv.ofBijective _ (ShortProofs.HigherFusion.WittVertices.bijective_π₀_omega k)
  have he (c) : SSet.mapπ₀ (wittClass k).hom (e.symm (SSet.mapπ₀ (omega k).hom c)) =
      SSet.mapπ₀ (wittClass k).hom c := congrArg _ (e.symm_apply_apply c)
  refine ⟨fun b => SSet.mapπ₀ (wittClass k).hom (e.symm b), he, fun A => ?_⟩
  let x : (wittVertices.{1} k).X _⦋0⦌ := ComposableArrows.mk₀ (Delooping.context A)
  have hx : SSet.π₀.mk (X := (bmfNondegenerate.{1} k).X) (ComposableArrows.mk₀ A) =
      SSet.mapπ₀ (omega k).hom (SSet.π₀.mk x) :=
    ((SVectNondegenerateSanity.π₀_mk_eq_iff _ _).2 (exists_hom_endUnit_context A)).trans
      (SSet.mapπ₀_mk _ _).symm
  refine (congrArg (fun b => SSet.mapπ₀ (wittClass k).hom (e.symm b)) hx).trans
    ((he _).trans ((SSet.mapπ₀_mk _ _).trans (congrArg _ ?_)))
  refine ComposableArrows.ext₀ ?_
  exact congrArg (fun f => (WittContext.reindex f).obj (Delooping.context A))
    (Subsingleton.elim _ (id : Fin 1 → Fin 1))

/-- Vertices of the Witt space with equivalent braided categories lie in one component. -/
theorem π₀_witt_mk_eq_of_hom (X Y : WittContext.{1, 1} k 0)
    (f : WittContext.endUnit X ⟶ WittContext.endUnit Y) :
    SSet.π₀.mk (X := (witt.{1} k).X) (ComposableArrows.mk₀ X) =
      SSet.π₀.mk (X := (witt.{1} k).X) (ComposableArrows.mk₀ Y) :=
  (π₀_witt_mk_eq_iff k _ _).2 ((ShortProofs.HigherFusion.WittVertices.eqvGen_of_hom_endUnit f).mono
    fun _ _ h => .inl h)

/-- Outside characteristic two `[-]` is not injective on components: two categories that are
not equivalent are Witt equivalent. -/
theorem not_injective_π₀_wittClass (h2 : (2 : k) ≠ 0) :
    ¬ Function.Injective (SSet.mapπ₀ (wittClass.{1} k).hom) := by
  intro hinj
  obtain ⟨Z, -, -, hne⟩ := WittContextSanity.exists_inequivalent_ends k h2
  have h := (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ (omega.{1} k).hom)
    (hinj (π₀_wittClass_ends k Z))).trans (SSet.mapπ₀_mk _ _))
  obtain ⟨f⟩ := SVectNondegenerateSanity.nonempty_hom_symm
    ((SVectNondegenerateSanity.π₀_mk_eq_iff _ _).1 h)
  exact hne f.functor f.braided f.equivalence.2.2.essSurj

/-- Two vertices of the Witt space lie in one component exactly when their braided categories are
super Witt equivalent. -/
theorem π₀_witt_mk_eq_iff_isSuperWittEquivalent [IsAlgClosed k] [CharZero k]
    (x y : (witt.{1} k).X _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ TensorCat.IsSuperWittEquivalent k
      (WittContext.endUnit (x.obj 0)).embedding (WittContext.endUnit (y.obj 0)).embedding :=
  ⟨isSuperWittEquivalent_of_mk_eq, fun h =>
    superClassOfComponent_bijective.1 (SVectNondegenerate.superClass_eq_iff.2 h)⟩

open TensorCat in
attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful in
/-- **The components of the Witt space are the elements of the super Witt group**: `[-]` sends a
category to its class. -/
theorem exists_π₀_witt_equiv_superWittGroup [IsAlgClosed k] [CharZero k] :
    ∃ F : SSet.π₀ (witt.{1} k).X ≃ SuperWittGroup.{1, 1} k,
      ∀ (x : (wittVertices.{1} k).X _⦋0⦌) (D : SuperBraidedFusionCat.{1, 1} k),
        F (SSet.mapπ₀ (wittClass k).hom (SSet.π₀.mk x)) = PresentedGroup.of D ↔
          IsSuperWittEquivalent k (WittContext.endUnit (x.obj 0)).embedding D.emb := by
  refine ⟨(Equiv.ofBijective _ superClassOfComponent_bijective).trans
    (SharedLemmasB.superWittGroupEquiv k).symm.toEquiv, fun x D => ?_⟩
  let A := WittContext.endUnit (x.obj 0)
  refine Iff.trans ?_ (isSuperWittEquivalent_iff_superClass_eq A.essImage_embedding
    (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D)
    (exists_isBraidedEquivalent_superBraidedFusionCat A.essImage_embedding).choose_spec
    (IsBraidedEquivalent.refl k D.Obj)).symm
  rw [← SharedLemmasB.superWittGroupEquiv_symm_superClass]
  refine (SharedLemmasB.superWittGroupEquiv k).symm.injective.eq_iff.trans (Eq.congr_left ?_)
  refine (congrArg superClassOfComponent (SSet.mapπ₀_mk _ _)).trans ?_
  exact congrArg (fun f => (WittContext.endUnit ((WittContext.reindex f).obj (x.obj 0))).superClass)
    (Subsingleton.elim _ (id : Fin 1 → Fin 1))

/-- The Witt space has infinitely many components. -/
theorem infinite_π₀_witt [IsAlgClosed k] [CharZero k] : Infinite (SSet.π₀ (witt.{1} k).X) :=
  HigherFusion.infinite_π₀_witt k

/-- Some two vertices of the Witt space lie in different components. -/
theorem exists_witt_π₀_ne [IsAlgClosed k] [CharZero k] :
    ∃ x y : (witt.{1} k).X _⦋0⦌, SSet.π₀.mk x ≠ SSet.π₀.mk y := by
  have := infinite_π₀_witt k
  obtain ⟨a, b, h⟩ := exists_pair_ne (SSet.π₀ (witt.{1} k).X)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  exact ⟨x, y, h⟩

/-- `[-]` is onto the components of the Witt space. -/
theorem π₀_wittClass_surjective (x : (witt.{1} k).X _⦋0⦌) :
    ∃ y : (wittVertices.{1} k).X _⦋0⦌,
      SSet.mapπ₀ (wittClass k).hom (SSet.π₀.mk y) = SSet.π₀.mk x := by
  obtain ⟨y, rfl⟩ := wittClass_surjective_vertices k x
  exact ⟨y, SSet.mapπ₀_mk _ _⟩

/-- Over the complex numbers the Witt space has the class of super vector spaces and that of a
category that is not symmetric. -/
theorem exists_witt_vertices_complex :
    ∃ x : (witt.{1} CentreSanity.K).X _⦋0⦌, ∃ z : (WittContext.endUnit (x.obj 0)).carrier,
      ¬ TensorCat.mugerCenter (WittContext.endUnit (x.obj 0)).carrier z := by
  have := CentreSanity.charZero_K
  obtain ⟨X, z, hz⟩ := exists_endUnit_not_transparent CentreSanity.K two_ne_zero
  exact ⟨ComposableArrows.mk₀ X, z, hz⟩

/-- **The edges of the Witt space are weak equivalences.**  A functor over `sVect` between two
contexts is one exactly when it is a weak equivalence of linear Gray categories: an equivalence on
all categories of 1-morphisms that reaches every object by sums and condensations. -/
theorem exists_edge_iff_isWeakEquivalence {X Y : WittContext.{1, 1} k 1}
    (Φ : WittContext.toCentralCat X ⟶ WittContext.toCentralCat Y) :
    (∃ (x : (witt.{1} k).X _⦋1⦌) (Ψ : X ⟶ Y), x = ComposableArrows.mk₁ Ψ ∧ Ψ.1 = Φ) ↔
      LinearGrayCat.Functor.IsWeakEquivalence Φ.functor := by
  rw [← WittContextSanity.weakEquivalences_iff]
  exact ⟨fun ⟨_, Ψ, _, h⟩ => h ▸ Ψ.2, fun h => ⟨_, ⟨Φ, h⟩, rfl, rfl⟩⟩

/-- The arrows of every simplex of the Witt space are weak equivalences of linear Gray
categories. -/
theorem isWeakEquivalence_map {n : ℕ} (x : (witt.{1} k).X _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    LinearGrayCat.Functor.IsWeakEquivalence (x.map (homOfLE h)).1.functor :=
  (WittContextSanity.weakEquivalences_iff _).1 (x.map (homOfLE h)).2

/-- The middle face of a triangle is the composite of its two equivalences, restricted to the
outer objects. -/
theorem face_middle (x : (witt.{1} k).X _⦋2⦌) :
    ComposableArrows.hom ((witt k).X.map (SimplexCategory.δ (1 : Fin 3)).op x) =
      (WittContext.reindex (SimplexCategory.δ (1 : Fin 3)).toOrderHom).map
        (x.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
          x.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) := by
  refine Eq.trans rfl (congrArg (WittContext.reindex _).map ?_)
  exact x.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (homOfLE (by decide : (1 : Fin 3) ≤ 2))

/-- Witt equivalences compose: two of them with a common end are two sides of a triangle, up to weak
equivalence. -/
theorem exists_triangle (X Y : WittContext.{1, 1} k 1)
    (Φ : (WittContext.reindex fun _ : Fin 1 => 1).obj X ⟶
      (WittContext.reindex fun _ : Fin 1 => 0).obj Y) :
    ∃ z : (witt.{1} k).X _⦋2⦌,
      Zigzag (((witt k).X.map (SimplexCategory.δ (2 : Fin 3)).op z).obj 0) X ∧
        Zigzag (((witt k).X.map (SimplexCategory.δ (0 : Fin 3)).op z).obj 0) Y := by
  obtain ⟨Z, hX, hY⟩ := WittContext.exists_composite X Y Φ
  refine ⟨ComposableArrows.mk₂ (𝟙 Z) (𝟙 Z), ?_, ?_⟩
  · convert hX using 1
    exact congrArg (fun f => (WittContext.reindex f).obj Z) (funext fun i => by fin_cases i <;> rfl)
  · convert hY using 1
    exact congrArg (fun f => (WittContext.reindex f).obj Z) (funext fun i => by fin_cases i <;> rfl)

/-- Over an algebraically closed field of characteristic zero every Witt equivalence from super
vector spaces to themselves is trivial: weak equivalences join it to the constant context. -/
theorem zigzag_constant_superContext [IsAlgClosed k] [CharZero k] (X : WittContext.{1, 1} k 1)
    (hX : ∀ i, (X.1.central.fn i).IsEquivalence) :
    Zigzag X
      ((WittContext.reindex fun _ : Fin 2 => (0 : Fin 1)).obj (Delooping.superContext k)) := by
  refine WittContext.zigzag_of_isEquivalence X _ hX fun i => ?_
  have h := (WittContext.endUnit (Delooping.superContext k)).embedding_linear.2.2
  exact { faithful := h.2, full := h.1, essSurj := inferInstanceAs (Delooping.superWord k).EssSurj }

open FurtherNotions.MugerFibre in
/-- **The Witt space is the homotopy fibre of the Müger centre** at super vector spaces, on the
space of braided multifusion categories and their Witt equivalences. -/
theorem isHomotopyPullback_mugerCentre :
    HigherCat.IsHomotopyPullback (SSet.stdSimplex.isTerminalObj₀.from (witt k).X) (wittToMorita k)
      (objectPoint (op (superVec k))) (mugerCentre k) :=
  isHomotopyPullback_witt k

/-- **The paths of the Witt space are the Witt equivalences**, with all their higher morphisms. -/
theorem isWeakEquivalence_toPath [IsAlgClosed k] [CharZero k] {W : SSet.{2}} [W.KanComplex]
    {w : (witt k).X ⟶ W} (hw : HigherCat.IsWeakEquivalence w) :
    HigherCat.IsWeakEquivalence (WittContext.toPath w) :=
  WittContext.isWeakEquivalence_toPath hw

/-- The fundamental group of the Witt space at super vector spaces is trivial. -/
theorem subsingleton_fundamentalGroup [IsAlgClosed k] [CharZero k] :
    Subsingleton (FundamentalGroup (SSet.toTop.obj (witt k).X)
      ((witt k).X.toTopVertex (ComposableArrows.mk₀ (Delooping.superContext k)))) :=
  WittContext.subsingleton_fundamentalGroup_witt_superContext k

end HigherFusion.WittSanity
