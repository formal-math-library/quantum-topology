import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.HigherCat.DeltaPowerMap
import Canon.Lemmas.HigherCat.SlicePowerMap

/-!
# Families of uple spaces of algebras with a property

For a diagram of simplicial sets over `N((Δⁿ)ᵒᵖ)` with properties of algebras which are stable
under restriction and kept by the maps of the diagram, the uple spaces of algebras with the
properties form a diagram.  For the powers of an infinity-category with more tensor products, or
of a symmetric monoidal one, and the property of being composite, it is the object of composite
algebras.

## Main definitions and results

* `HigherCat.Bridge.predFamily`: the diagram of uple spaces of algebras with properties.
* `HigherCat.Bridge.predFamilyMap`: the map given by a map of diagrams over the base.
* `HigherCat.Bridge.isAlgDelta_predFamily`, `HigherCat.Bridge.isAlgGamma_predFamily`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {n : ℕ} {C C' : SSet.{u}} {p : C ⟶ NDelta.{u} n} {q : C' ⟶ NDelta.{u} n}
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}
  {Q : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C') → Prop}

/-- The map of uple spaces given by a map over the base is the restriction of composition with
it. -/
theorem predUpleMap_predUpleIncl (φ : C' ⟶ C) (hQ : PredStable q Q) (hP : PredStable p P)
    (hφ : φ ≫ p = q)
    (hQP : ∀ I (M : NDelta.over.{u} I ⟶ C'), M ≫ q = NDelta.overProj.{u} I → Q I M →
      P I (M ≫ φ)) :
    predUpleMap φ hQ hP hφ hQP ≫ predUpleIncl hP =
      predUpleIncl hQ ≫ (algAmbient n).map φ := by
  refine NatTrans.ext (funext fun K => ?_)
  show coreMap _ ≫ (core _).ι ≫ _ = ((core _).ι ≫ _) ≫ _
  refine (coreMap_ι_assoc _ _).trans ((congrArg ((core _).ι ≫ ·) ?_).trans
    (Category.assoc _ _ _).symm)
  exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ (Subcomplex.lift_ι _ _))).trans
    (Functor.map_comp _ _ _)

/-- The inclusion of an uple space of algebras with a property is injective. -/
instance mono_predUpleIncl (hP : PredStable p P) : Mono (predUpleIncl hP) :=
  @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun K =>
    inferInstanceAs (Mono (predIncl p P K.unop))

section Family

variable {J : Type*} [Category J] {X : J ⥤ SSet.{u}} {π : ∀ j, X.obj j ⟶ NDelta.{u} n}
  (hπ : ∀ {j j' : J} (f : j ⟶ j'), X.map f ≫ π j' = π j)
  {R : ∀ (j : J) (I : Fin n → SimplexCategory), (NDelta.over.{u} I ⟶ X.obj j) → Prop}
  (hR : ∀ j, PredStable (π j) (R j))
  (hmap : ∀ {j j' : J} (f : j ⟶ j') I (M : NDelta.over.{u} I ⟶ X.obj j),
    M ≫ π j = NDelta.overProj.{u} I → R j I M → R j' I (M ≫ X.map f))

/-- The diagram of uple spaces of algebras with properties kept by the maps of a diagram. -/
noncomputable def predFamily : J ⥤ NUpleSimplicialSpace.{u} (n + 1) where
  obj j := predUple (hR j)
  map f := predUpleMap (X.map f) (hR _) (hR _) (hπ f) (hmap f)
  map_id j := (cancel_mono (predUpleIncl (hR j))).1 <| by
    rw [predUpleMap_predUpleIncl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  map_comp f g := (cancel_mono (predUpleIncl (hR _))).1 <| by
    rw [predUpleMap_predUpleIncl, Category.assoc, predUpleMap_predUpleIncl,
      ← Category.assoc (predUpleMap _ _ _ _ _), predUpleMap_predUpleIncl, Category.assoc,
      Functor.map_comp, Functor.map_comp]

/-- The embedding of the diagram into that of all chains. -/
noncomputable def predFamilyIncl : predFamily hπ hR hmap ⟶ X ⋙ algAmbient n where
  app j := predUpleIncl (hR j)
  naturality j j' f := predUpleMap_predUpleIncl (X.map f) (hR j) (hR j') (hπ f) (hmap f)

variable {X' : J ⥤ SSet.{u}} {π' : ∀ j, X'.obj j ⟶ NDelta.{u} n}
  (hπ' : ∀ {j j' : J} (f : j ⟶ j'), X'.map f ≫ π' j' = π' j)
  {R' : ∀ (j : J) (I : Fin n → SimplexCategory), (NDelta.over.{u} I ⟶ X'.obj j) → Prop}
  (hR' : ∀ j, PredStable (π' j) (R' j))
  (hmap' : ∀ {j j' : J} (f : j ⟶ j') I (M : NDelta.over.{u} I ⟶ X'.obj j),
    M ≫ π' j = NDelta.overProj.{u} I → R' j I M → R' j' I (M ≫ X'.map f))

/-- A map of diagrams over the base which respects the properties gives a map of the diagrams of
uple spaces. -/
noncomputable def predFamilyMap (θ : X ⟶ X') (hθ : ∀ j, θ.app j ≫ π' j = π j)
    (hRR' : ∀ j I (M : NDelta.over.{u} I ⟶ X.obj j), M ≫ π j = NDelta.overProj.{u} I →
      R j I M → R' j I (M ≫ θ.app j)) :
    predFamily hπ hR hmap ⟶ predFamily hπ' hR' hmap' where
  app j := predUpleMap (θ.app j) (hR j) (hR' j) (hθ j) (hRR' j)
  naturality j j' f := (cancel_mono (predUpleIncl (hR' j'))).1 <| by
    show (predUpleMap (X.map f) (hR j) (hR j') (hπ f) (hmap f) ≫ _) ≫ _ =
      (_ ≫ predUpleMap (X'.map f) (hR' j) (hR' j') (hπ' f) (hmap' f)) ≫ _
    rw [Category.assoc, predUpleMap_predUpleIncl, ← Category.assoc, predUpleMap_predUpleIncl,
      Category.assoc, Category.assoc, predUpleMap_predUpleIncl,
      ← Category.assoc (predUpleMap _ _ _ _ _), predUpleMap_predUpleIncl, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, θ.naturality]

end Family

/-- The chains of composite algebras of a simplicial subset, among all chains. -/
theorem mono_and_range_predUpleIncl_comp (φ : C ⟶ C') [Mono φ]
    (h : PredStable p (DeltaAlg.IsComposite p)) (K : Fin (n + 1) → SimplexCategory) :
    Mono ((predUpleIncl h ≫ (algAmbient n).map φ).app (op K)) ∧
      Subcomplex.range ((predUpleIncl h ≫ (algAmbient n).map φ).app (op K)) =
        (algLevel p ((initFunctor n).obj K) (K (Fin.last n))).image
          (((algAmbient n).map φ).app (op K)) := by
  have := mono_algAmbient_map_app (n := n) φ (op K)
  refine ⟨@mono_comp _ _ _ _ _ _ (inferInstanceAs (Mono (predIncl p _ K))) _ this, ?_⟩
  rw [← range_predIncl_eq (p := p) K]
  exact Subcomplex.range_comp _ _

/-- The images under a functor of a natural family of maps to the values of a composite of
functors. -/
def imageTrans {J A B D E : Type*} [Category* J] [Category* A] [Category* B] [Category* D]
    [Category* E] {F₀ : J ⥤ D} {F₁ : J ⥤ A} {F₂ : A ⥤ B} {F₃ : B ⥤ D} (Φ : D ⥤ E)
    (ι : ∀ j, F₀.obj j ⟶ F₃.obj (F₂.obj (F₁.obj j)))
    (h : ∀ {j j' : J} (f : j ⟶ j'), F₀.map f ≫ ι j' = ι j ≫ F₃.map (F₂.map (F₁.map f))) :
    F₀ ⋙ Φ ⟶ F₁ ⋙ F₂ ⋙ F₃ ⋙ Φ where
  app j := Φ.map (ι j)
  naturality _ _ f :=
    (Φ.map_comp _ _).symm.trans ((congrArg Φ.map (h f)).trans (Φ.map_comp _ _))

/-- The diagram of composite algebras of the powers is the `Δᵐ`-object of composite algebras. -/
theorem isAlgDelta_predFamily {m : ℕ} {T : SSet.{u}} (p' : T ⟶ NDelta.{u} (n + m))
    (h : ∀ J, PredStable (slicePower.proj n p' J)
      (DeltaAlg.IsComposite (slicePower.proj n p' J)))
    (hmap : ∀ {j j' : (Fin m → SimplexCategory)ᵒᵖ} (f : j ⟶ j') I
      (M : NDelta.over.{u} I ⟶ (slicePowerFunctor n p').obj j),
      M ≫ slicePower.proj n p' j.unop = NDelta.overProj.{u} I →
        DeltaAlg.IsComposite (slicePower.proj n p' j.unop) I M →
          DeltaAlg.IsComposite (slicePower.proj n p' j'.unop) I
            (M ≫ (slicePowerFunctor n p').map f)) :
    IsAlgDelta n m p' (predFamily (X := slicePowerFunctor n p')
      (π := fun j => slicePower.proj n p' j.unop) (fun f => slicePowerMap_proj p' f.unop)
      (fun j => h j.unop) hmap) :=
  ⟨predFamilyIncl _ _ _ ≫ imageTrans (F₂ := MonoidalClosed.internalHom.flip.obj T) (algAmbient n)
    (fun j => (slicePower n p' j.unop).ι) fun f => slicePowerMap_ι p' f.unop,
    fun J K => mono_and_range_predUpleIncl_comp (slicePower n p' J).ι (h J) K⟩

/-- The diagram of composite algebras of the powers is the `Γ`-object of composite algebras. -/
theorem isAlgGamma_predFamily {V : SSet.{u}} (r : V ⟶ NFin.{u})
    (h : ∀ m, PredStable (deltaPower.proj r n m)
      (DeltaAlg.IsComposite (deltaPower.proj r n m)))
    (hmap : ∀ {j j' : SegalGamma} (f : j ⟶ j') I
      (M : NDelta.over.{u} I ⟶ (deltaPowerFunctor r n).obj j),
      M ≫ deltaPower.proj r n j = NDelta.overProj.{u} I →
        DeltaAlg.IsComposite (deltaPower.proj r n j) I M →
          DeltaAlg.IsComposite (deltaPower.proj r n j') I
            (M ≫ (deltaPowerFunctor r n).map f)) :
    IsAlgGamma r n (predFamily (X := deltaPowerFunctor r n)
      (π := fun j => deltaPower.proj r n j) (fun f => deltaPowerMap_proj r n f) h hmap) :=
  ⟨predFamilyIncl _ _ _ ≫ imageTrans (F₂ := MonoidalClosed.internalHom.flip.obj V) (algAmbient n)
    (fun j => (deltaPower r n j).ι) fun f => deltaPowerMap_ι r n f,
    fun m K => mono_and_range_predUpleIncl_comp (deltaPower r n m).ι (h m) K⟩

end HigherCat.Bridge
