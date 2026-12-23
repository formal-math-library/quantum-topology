import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.Restriction
import Canon.Lemmas.Links2.OperadicNerve.Coloured

/-!
# Maps of ∞-operads as operations with one input

The maps of ∞-operads are those operations with one input of the simplicial coloured operad of
∞-operads that lie over the identity functor of pointed finite sets.

## Main definitions

* `ComplementaryLemmas.UnaryOperations.functor`: the simplicial functor from the simplicial category of
  ∞-operads to that of the operations with one input.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SimplicialCategory Simplicial Opposite SSet InfinityCat
open SSet.InfinityOperad SSet.InfinityOperad.Aux FurtherNotions.SimplicialOperad

noncomputable section

namespace ComplementaryLemmas.UnaryOperations

attribute [local instance 2000] Classical.decEq

variable {X Y Z : InfinityOperad.{u}} {m : SimplexCategory}

/-- The marked edges of an ∞-operad are its inert edges: degenerate edges are inert. -/
theorem isInertOver_of_mem_marked {e : X.toSSet _⦋1⦌} (he : e ∈ X.toPreoperad.marked) :
    IsInertOver X.proj e := by
  rcases he with he | he
  · exact he
  have : Quasicategory finPointedNerve.{u} :=
    quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (innerFibrations.id_mem _)
  have : Quasicategory X.toSSet :=
    quasicategory_of_innerFibrations_finPointedNerve X.proj X.isInfinityOperad.1
  refine ⟨X.toPreoperad.marked_inert _ (Or.inr he), ?_⟩
  rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at he
  obtain ⟨i, x, rfl⟩ := he
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (FoundationalLemmas.LocalizationFibre.isCocartesianEdge_iff _ _).2
    (isCoCartesianEdge_of_isInvertibleEdge ⟨X.isInfinityOperad.1⟩ (Edge.id x)
      ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id x)))

/-- A family of maps of ∞-operads as a family of operations with one input. -/
def mulSimplex (σ : X.toPreoperad.tensor.obj (SSet.stdSimplex.obj m) ⟶ Y.toPreoperad) :
    MulSimplex (fun _ : PUnit => X) Y m where
  hom := (Pi.π (fun _ : PUnit => X.toSSet) PUnit.unit ▷ SSet.stdSimplex.obj m) ≫ σ.hom.hom
  fn := (Functor.const _).obj FinPointed.SmashProductFunctors.unit
  comm := MulSimplex.comm_of_app fun k x α => by
    refine (congrArg (fun φ : X.toSSet ⊗ SSet.stdSimplex.obj m ⟶ finPointedNerve.{u} =>
      φ.app k (show (X.toSSet ⊗ SSet.stdSimplex.obj m : SSet.{u}).obj k from
        ((Pi.π (fun _ : PUnit => X.toSSet) PUnit.unit).app k x, α))) σ.w).trans (ULift.ext _ _ ?_)
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (Category.id_comp _).symm
  inert e α he := isInertOver_of_mem_marked (σ.hom.map_marked
    (show (X.toSSet ⊗ SSet.stdSimplex.obj m : SSet.{u}) _⦋1⦌ from
      ((Pi.π (fun _ : PUnit => X.toSSet) PUnit.unit).app _ e, α)) ⟨Or.inl (he PUnit.unit), trivial⟩)

/-- Families of maps of ∞-operads are compatible with the restriction of simplices. -/
theorem mulSimplex_pull (σ : X.toPreoperad.tensor.obj (SSet.stdSimplex.obj m) ⟶ Y.toPreoperad)
    {k : SimplexCategory} (f : k ⟶ m) :
    (mulSimplex σ).pull f =
      mulSimplex (X.toPreoperad.tensor.map (SSet.stdSimplex.map f) ≫ σ) :=
  MulSimplex.ext rfl rfl

variable (X Y) in
/-- The map from the space of maps of ∞-operads to the space of operations with one input. -/
def onMaps : Preoperad.mapSpace X.toPreoperad Y.toPreoperad ⟶
    (multimorphismSpace (fun _ : PUnit => X) Y : SSet.{u}) where
  app d := ↾fun σ => (mulSimplex (m := d.unop) σ).toSimplex
  naturality d d' f := by
    ext σ
    exact (congrArg MulSimplex.toSimplex (mulSimplex_pull σ f.unop).symm).trans
      (MulSimplex.map_toSimplex (mulSimplex (m := d.unop) σ) f.unop).symm

/-- The composite of two families of maps, in terms of products with one factor. -/
theorem comp_aux {A B C D : SSet.{u}} (s : A ⊗ D ⟶ B) (t : B ⊗ D ⟶ C)
    (R : (∏ᶜ fun _ : Unit => A) ⟶ ∏ᶜ fun _ : (Σ _ : Unit, Unit) => A)
    (hR : R ≫ Pi.π (fun _ : (Σ _ : Unit, Unit) => A) ⟨(), ()⟩ =
      Pi.π (fun _ : Unit => A) ()) :
    (Pi.π (fun _ : Unit => A) () ▷ D) ≫ lift s (snd A D) ≫ t =
      (R ▷ D) ≫ lift (Pi.lift fun j => ((Pi.lift fun i =>
        Pi.π (fun _ : (Σ _ : Unit, Unit) => A) ⟨j, i⟩) ▷ D) ≫
          (Pi.π (fun _ : Unit => A) () ▷ D) ≫ s) (snd _ D) ≫
            (Pi.π (fun _ : Unit => B) () ▷ D) ≫ t := by
  have h : lift (Pi.lift fun j => ((Pi.lift fun i =>
        Pi.π (fun _ : (Σ _ : Unit, Unit) => A) ⟨j, i⟩) ▷ D) ≫
          (Pi.π (fun _ : Unit => A) () ▷ D) ≫ s) (snd _ D) ≫
            (Pi.π (fun _ : Unit => B) () ▷ D) =
      lift ((Pi.π (fun _ : (Σ _ : Unit, Unit) => A) ⟨(), ()⟩ ▷ D) ≫ s)
        (snd _ D) := by
    rw [lift_whiskerRight, Pi.lift_π, ← Category.assoc, ← comp_whiskerRight, Pi.lift_π]
  rw [← Category.assoc (lift _ _), h, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift,
    ← Category.assoc, ← comp_whiskerRight, hR, whiskerRight_snd, whiskerRight_snd]

/-- The composite of families of maps of ∞-operads is their composite as operations. -/
theorem mulSimplex_comp (σ : X.toPreoperad.tensor.obj (SSet.stdSimplex.obj m) ⟶ Y.toPreoperad)
    (τ : Y.toPreoperad.tensor.obj (SSet.stdSimplex.obj m) ⟶ Z.toPreoperad) :
    mulSimplex (Preoperad.tensorPair σ ≫ τ) =
      MulSimplex.relabel (Equiv.sigmaPUnit PUnit).symm
        (MulSimplex.comp (fun _ : PUnit => mulSimplex σ) (mulSimplex τ)) := by
  refine MulSimplex.ext ?_ (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f =>
    (FinPointed.Aux.smashProductFunctors_hom_ext fun x => ?_).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · exact comp_aux σ.hom.hom τ.hom.hom _
      (Pi.reindex_hom_π (Equiv.sigmaPUnit Unit).symm (fun _ => X.toSSet) ())
  · exact (Category.comp_id _).symm

/-- Different families of maps of ∞-operads are different operations. -/
theorem onMaps_app_injective (d : SimplexCategoryᵒᵖ) : Function.Injective ((onMaps X Y).app d) := by
  intro σ τ h
  have h₁ := congrArg (fun s => (MulSimplex.ofSimplex (m := d.unop) s).hom) h
  have h₂ : (Pi.π (fun _ : Unit => X.toSSet) () ▷ SSet.stdSimplex.obj d.unop) ≫
        σ.hom.hom = (Pi.π (fun _ : Unit => X.toSSet) () ▷ SSet.stdSimplex.obj d.unop) ≫
          τ.hom.hom :=
    (congrArg MulSimplex.hom (MulSimplex.ofSimplex_toSimplex (mulSimplex σ))).symm.trans
      (h₁.trans (congrArg MulSimplex.hom (MulSimplex.ofSimplex_toSimplex (mulSimplex τ))))
  have key {D B : SSet.{u}} (φ : X.toSSet ⊗ D ⟶ B) : (Pi.lift (fun _ : Unit => 𝟙 X.toSSet) ▷ D) ≫
      (Pi.π (fun _ : Unit => X.toSSet) () ▷ D) ≫ φ = φ := by
    rw [← Category.assoc, ← comp_whiskerRight, Pi.lift_π, id_whiskerRight, Category.id_comp]
  exact Preoperad.Hom.ext (Marked.Hom.ext ((key σ.hom.hom).symm.trans
    ((congrArg (fun φ => (Pi.lift (fun _ : Unit => 𝟙 X.toSSet) ▷ _) ≫ φ) h₂).trans
      (key τ.hom.hom))))

/-- An ∞-operad as a colour. -/
abbrev colour (X : InfinityOperad.SimplicialCat.{u}) : Underlying simplicialColoredOperad.{u} :=
  ForgetEnrichment.to (C := InfinityOperad.{u}) SSet.{u} X

/-- The simplicial functor from the simplicial category of ∞-operads to that of the operations with
one input. -/
def functor : EnrichedFunctor SSet.{u} InfinityOperad.SimplicialCat.{u}
    (Underlying simplicialColoredOperad.{u}) where
  obj := colour
  map X Y := onMaps (ForgetEnrichment.to (C := InfinityOperad.{u}) SSet.{u} X)
    (ForgetEnrichment.to (C := InfinityOperad.{u}) SSet.{u} Y)
  map_id X := by
    ext d u
    exact congrArg (MulSimplex.toSimplex (m := d.unop)) (MulSimplex.ext
      (whiskerRight_fst _ _) rfl)
  map_comp X Y Z := by
    ext d ⟨σ, τ⟩
    refine (congrArg MulSimplex.toSimplex (mulSimplex_comp (m := d.unop) σ τ)).trans ?_
    refine congrArg (fun A => (MulSimplex.relabel (Equiv.sigmaPUnit PUnit).symm A).toSimplex) ?_
    exact ((MulSimplex.ofSimplex_toSimplex _).trans (congrArg₂ MulSimplex.comp
      (funext fun _ => MulSimplex.ofSimplex_toSimplex (mulSimplex (m := d.unop) σ))
        (MulSimplex.ofSimplex_toSimplex (mulSimplex (m := d.unop) τ)))).symm

end ComplementaryLemmas.UnaryOperations
