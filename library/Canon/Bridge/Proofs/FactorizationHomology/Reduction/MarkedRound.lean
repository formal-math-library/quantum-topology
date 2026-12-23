/-
Discs attached round a puncture and round a marked point in the reading of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ImageLegs
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Choice
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.PairFilling
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GlueLayers
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairing

/-!
# The round attachments of the reading

Beside a marked surface `X`, a surface without marks is the second member of a pair, and in the
reading of a symmetric monoidal map the value at such a pair is the product of the two values. A
morphism of the pair of `X` and the plane without its origin to `X` therefore attaches the unions of
discs of that plane to the value at `X`, naturally in them and in their isotopies.

* `FactorizationHomology.Bridge.unmarkedOne`, `besideFunctor`: surfaces without marks, alone and
  beside a marked surface.
* `surfaceReading`: the reading at unions of discs without marks.
* `besidePairs`: the pairing.
* `roundCocone`: the attachments of the unions of discs of the plane without its origin.
-/

universe u w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

theorem pairMap_congr {A B A' B' : MarkedPointSurface.{u}} {f f' : A ⟶ A'} {g g' : B ⟶ B'}
    (hf : f = f') (hg : g = g') (h₁ h₂ h₁' h₂') :
    pairMap f g h₁ h₂ = pairMap f' g' h₁' h₂' := by
  subst hf hg
  rfl

theorem pairMap_id (A B : MarkedPointSurface.{u}) :
    pairMap (𝟙 A) (𝟙 B) (hits_id A) (hits_id B) = 𝟙 (markedPair A B) :=
  FamClass.wide_ext (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem pairMap_pairMap {A B A' B' A'' B'' : MarkedPointSurface.{u}} (f : A ⟶ A') (g : B ⟶ B')
    (hf hg) (f' : A' ⟶ A'') (g' : B' ⟶ B'') (hf' hg' h₁ h₂) :
    pairMap f g hf hg ≫ pairMap f' g' hf' hg' = pairMap (f ≫ f') (g ≫ g') h₁ h₂ :=
  FamClass.wide_ext (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem continuous_pairMap {A B A' B' : MarkedPointSurface.{u}} {T : Type*} [TopologicalSpace T]
    (f : T → (A ⟶ A')) (g : T → (B ⟶ B')) (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t, ∀ q ∈ A'.marks, q ∈ range (MarkedPointSurface.forget.map (f t)))
    (h₂ : ∀ t, ∀ q ∈ B'.marks, q ∈ range (MarkedPointSurface.forget.map (g t))) :
    Continuous fun t => pairMap (f t) (g t) (h₁ t) (h₂ t) := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed (X := (markedPair A B).fam) (Y := (markedPair A' B').fam)
    id (fun t => pairMapComponent (f t) (g t)) (fun _ _ => injective_markedForget_map _)
    (fun t i i' hii' x x' => Fam.sigma_mk_ne_of_fst hii'.ne _ _) fun i => ?_
  fin_cases i
  exacts [hf, hg]

/-- Surfaces without marks and all their embeddings. -/
def unmarkedCovered : Surface.{u} false ⥤ CoveredSurface.{u} where
  obj U := ⟨unmarked U⟩
  map f := ⟨unmarkedFunctor.map f, hits_unmarked _⟩

/-- A surface without marks as a family of one member. -/
abbrev unmarkedOne : Surface.{w + 1} false ⥤ coveringClass.{w + 1}.Wide :=
  unmarkedCovered ⋙ coveredSingle

theorem continuous_unmarkedOne (U V : Surface.{w + 1} false) :
    Continuous fun f : U ⟶ V => unmarkedOne.map f :=
  (continuous_coveredSingle_map _ _).comp
    (continuous_induced_rng.2 (continuous_unmarkedFunctor_map U V))

/-- A surface without marks beside a marked one. -/
def besideFunctor (X : MarkedPointSurface.{u}) : Surface.{u} false ⥤ coveringClass.{u}.Wide where
  obj U := markedPair X (unmarked U)
  map f := pairMap (𝟙 X) (unmarkedFunctor.map f) (hits_id X) (hits_unmarked _)
  map_id U := (pairMap_congr rfl (unmarkedFunctor.map_id U) _ _ _ (hits_id _)).trans
    (pairMap_id X (unmarked U))
  map_comp f g := ((pairMap_pairMap (𝟙 X) (unmarkedFunctor.map f) _ _ (𝟙 X) (unmarkedFunctor.map g)
    _ _ (hits_comp' X) (hits_unmarked _)).trans
      (pairMap_congr (Category.comp_id _) (unmarkedFunctor.map_comp f g).symm _ _ _ _)).symm
where
  hits_comp' (X : MarkedPointSurface.{u}) :
      ∀ q ∈ X.marks, q ∈ range (MarkedPointSurface.forget.map (𝟙 X ≫ 𝟙 X)) := by
    rw [Category.comp_id]
    exact hits_id X

theorem continuous_besideFunctor (X : MarkedPointSurface.{u}) (U V : Surface.{u} false) :
    Continuous fun f : U ⟶ V => (besideFunctor X).map f :=
  continuous_pairMap (fun _ : U ⟶ V => 𝟙 X) _ continuous_const
    (continuous_unmarkedFunctor_map U V) (fun _ => hits_id X) fun _ => hits_unmarked _

variable (X : MarkedPointSurface.{w + 1})

theorem comp_inertTo_pairMap {A B A' B' : MarkedPointSurface.{w + 1}} (f : A ⟶ A') (g : B ⟶ B')
    (hf hg) :
    pairMap f g hf hg ≫ inertTo (markedPair A' B') (0 : Fin 2) =
        inertTo (markedPair A B) (0 : Fin 2) ≫
          coveredSingle.map (X := ⟨A⟩) (Y := ⟨A'⟩) ⟨f, hf⟩ ∧
      pairMap f g hf hg ≫ inertTo (markedPair A' B') (1 : Fin 2) =
        inertTo (markedPair A B) (1 : Fin 2) ≫
          coveredSingle.map (X := ⟨B⟩) (Y := ⟨B'⟩) ⟨g, hg⟩ :=
  ⟨comp_inertTo (i := (0 : Fin 2)) (j := (0 : Fin 2)) (pairMap f g hf hg) rfl
      (fun _ h => Option.some_injective _ h) _
      (slot_eq (pairMap f g hf hg).1 (i := (0 : Fin 2)) (j := (0 : Fin 2)) rfl
        (f := f) rfl).symm,
    comp_inertTo (i := (1 : Fin 2)) (j := (1 : Fin 2)) (pairMap f g hf hg) rfl
      (fun _ h => Option.some_injective _ h) _
      (slot_eq (pairMap f g hf hg).1 (i := (1 : Fin 2)) (j := (1 : Fin 2)) rfl
        (f := g) rfl).symm⟩

/-- The morphism from a pair to its first member. -/
def besideFst : besideFunctor X ⟶ (CategoryTheory.Functor.const _).obj (markedOne X) where
  app U := inertTo (markedPair X (unmarked U)) (0 : Fin 2)
  naturality _ _ f := (comp_inertTo_pairMap (𝟙 X) (unmarkedFunctor.map f)
    (hits_id X) (hits_unmarked _)).1.trans
    (congrArg (_ ≫ ·) (coveredSingle.map_id ⟨X⟩))

/-- The morphism from a pair to its second member. -/
def besideSnd : besideFunctor X ⟶ unmarkedOne.{w} where
  app U := inertTo (markedPair X (unmarked U)) (1 : Fin 2)
  naturality _ _ f := (comp_inertTo_pairMap (𝟙 X) (unmarkedFunctor.map f)
    (hits_id X) (hits_unmarked _)).2

/-- Two functors which are jointly an equivalence into a product over two indices are one into
the binary product. -/
theorem isEquivalence_prod'_of_pi' {A : Type*} [Category A] {C : Fin 2 → Type*}
    [∀ i, Category (C i)] (F : ∀ i, A ⥤ C i) [(Functor.pi' F).IsEquivalence] :
    (Functor.prod' (F 0) (F 1)).IsEquivalence := by
  let E : (∀ i, C i) ⥤ C 0 × C 1 := Functor.prod' (Pi.eval C 0) (Pi.eval C 1)
  have : E.Faithful := ⟨fun {x y f g} h => funext fun i => by
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]⟩
  have : E.Full := ⟨fun {x y} f => ⟨Fin.cons f.1 (Fin.cons f.2 finZeroElim), rfl⟩⟩
  have : E.EssSurj := ⟨fun p => ⟨Fin.cons p.1 (Fin.cons p.2 finZeroElim), ⟨Iso.refl _⟩⟩⟩
  have : E.IsEquivalence := { }
  exact inferInstanceAs (Functor.pi' F ⋙ E).IsEquivalence

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}

/-- The reading at unions of discs without marks. -/
abbrev surfaceReading (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k) :
    DiskFunctor.{w, w + 1} (Surface.continuous_comp.{w + 1} false) (Surface.IsDiskUnion false) :=
  (markedReading 𝔾).comap unmarkedOne continuous_unmarkedOne fun _ _ => trivial

variable (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)

/-- The value beside a marked surface is the product of the values. -/
def besidePairs :
    PairedFunctor (markedReading 𝔾) unmarkedOne
      (P' := Surface.IsDiskUnion.{w + 1} false) (fun _ _ => trivial)
      ⟨markedOne X, trivial⟩ where
  functor := besideFunctor X
  continuous_map := continuous_besideFunctor X
  mem _ _ := trivial
  fst := besideFst X
  snd := besideSnd X
  isEquivalence U := by
    have := isEquivalence_markedPicks h hG ⟨markedPair X (unmarked U.1), trivial⟩
    exact isEquivalence_prod'_of_pi' fun i : Fin 2 =>
      ((markedReading 𝔾).map ⟨markedPair X (unmarked U.1), trivial⟩
        (memberSingle ⟨markedPair X (unmarked U.1), trivial⟩ i)).obj
          ⟨inertTo (markedPair X (unmarked U.1)) i⟩

/-- The unions of discs of the plane without its origin attached to the value at a marked surface
along a morphism of their pair. -/
def roundCocone (g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X) :
    (surfaceReading 𝔾).PathCocone puncturedPlane.{w + 1}
      ((markedReading 𝔾).obj ⟨markedOne X, trivial⟩ ⥤
        (markedReading 𝔾).obj ⟨markedOne X, trivial⟩) :=
  ((besidePairs X h hG).filling continuous_unmarkedOne).pull
    (PathCocone.comap (besideFunctor X) (continuous_besideFunctor X) (fun _ _ => trivial)
      (((markedReading 𝔾).tautCocone ⟨markedOne X, trivial⟩).precomp g))

end FactorizationHomology.Bridge

end
