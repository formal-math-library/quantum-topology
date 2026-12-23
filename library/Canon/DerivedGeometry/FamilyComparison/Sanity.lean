import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DeRhamPrestack
import Canon.DerivedGeometry.FamilyComparison
import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.Localization.Sanity
import Canon.Lemmas.DerivedGeometry.CollapsingFamily
import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.DerivedGeometry.EmptyQCohTensor
import Canon.Lemmas.DerivedGeometry.FamilyPullback
import Canon.Lemmas.DerivedGeometry.QCohFibration.FamilyLocalization
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Operators.Pointwise
import Canon.Lemmas.FurtherNotions.NerveFibre

/-!
# Tests for comparisons of categories of operators with families of quasi-coherent sheaves

* An object is over `c` exactly when its base is `c`, and the simplices over `c` form the nerve of
  the fibre category: an edge over another endomorphism of `c` is not among them.
* The pairs are a pullback: an object and dg points form a pair exactly when the points lie over the
  same object, and a map and dg points only if they lie over the same map.
* The categories `QCoh (G c)` with their pullbacks form a coCartesian fibration over `Cᵒᵖ × Fin_*`,
  and a family is the same as a functor from `T` to it over `Cᵒᵖ × Fin_*` that sends coCartesian
  maps to coCartesian ones.
* A family is a comparison exactly when this functor is the localisation of `T` at `W`, if `T` has
  pullbacks and they keep `W`.
* The structure sheaves of the values of a functor form a family, and so do the zero sheaves.
* Pullback keeps the zero sheaf, and the tensor product of no sheaves is the structure sheaf, so
  neither gives the other in a family.
* The family of zero modules does not restrict to the structure sheaf, and over a map that
  collapses the one position it is no family: it keeps the position.
* For the prestack without points, whose tuples of sheaves are one of each length, pointed finite
  sets compare with quasi-coherent sheaves.  A category without objects does not: the sheaves are
  then no localisation of it.
* A comparison carries the maps that are to be inverted to invertible edges.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.FamilyComparisonSanity

variable {k : Type u} [CommRing k] {C T : Type (u + 1)} [Category.{u} C] [Category.{u} T]

/-- An object lies in the fibre over `c` exactly when its base is `c`. -/
theorem mem_operatorFibre_iff (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (c : C) (A : T) :
    nerveEquiv.symm A ∈ (operatorFibre pr c).obj (op ⦋0⦌) ↔ (pr.obj A).1 = op c := by
  refine (InfinityCat.vertex_mem_fibre_iff _ _ _).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg (fun t : ComposableArrows Cᵒᵖ 0 => t.obj 0) h
  · exact ComposableArrows.ext₀ h

/-- An object and a dg point form a pair exactly when the point lies over the base of the
object. -/
theorem mem_familyPairs_iff (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (G : C ⥤ Prestack k) (A : T)
    (x : (Prestack.pointsFamily G : SSet.{u + 1}) _⦋0⦌) :
    ((nerveEquiv.symm A, x) : (nerve T ⊗ Prestack.pointsFamily G : SSet.{u + 1}) _⦋0⦌) ∈
        (familyPairs pr G).obj (op ⦋0⦌) ↔
      (pr.obj A).1 = x.1.obj 0 := by
  constructor
  · intro h
    exact congrArg (fun t : ComposableArrows Cᵒᵖ 0 => t.obj 0) h
  · intro h
    exact ComposableArrows.ext₀ h

/-- A map of `T` lies in the fibre over `c` exactly when it lies over the identity of `c`. -/
theorem edge_mem_operatorFibre_iff (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (c : C) {A B : T} (f : A ⟶ B) :
    ComposableArrows.mk₁ f ∈ (operatorFibre pr c).obj (op ⦋1⦌) ↔
      (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}).IsHomLift (𝟙 (op c)) f :=
  FurtherNotions.NerveFibre.edge_mem_fibre_iff _ _ f

/-- The simplices over `c` form the nerve of the fibre category over `c`. -/
theorem exists_iso_operatorFibre (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (c : C) :
    ∃ e : nerve (Functor.Fiber (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}) (op c)) ≅
        (operatorFibre pr c : SSet.{u + 1}),
      e.hom ≫ (operatorFibre pr c).ι = nerveMap Functor.Fiber.fiberInclusion :=
  FurtherNotions.NerveFibre.exists_iso_fibre _ _

/-- An endomorphism of `c` other than the identity gives an edge between objects over `c` that does
not lie over `c`. -/
theorem edge_notMem_operatorFibre {c : C} {f : c ⟶ c} (hf : f ≠ 𝟙 c) (X : FinPtd.{u + 1}) :
    ComposableArrows.mk₁ ((f.op, 𝟙 X) : (op c, X) ⟶ (op c, X)) ∉
      (operatorFibre (𝟭 (Cᵒᵖ × FinPtd.{u + 1})) c).obj (op ⦋1⦌) := fun h => by
  have := (edge_mem_operatorFibre_iff _ _ _).1 h
  exact hf (Quiver.Hom.op_inj ((IsHomLift.fac' (𝟭 _ ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1})
    (𝟙 (op c)) ((f.op, 𝟙 X) : (op c, X) ⟶ (op c, X))).trans
      ((Category.id_comp _).trans (Category.comp_id _))))

/-- The pairs are the pullback of the chains in `T` and the dg points over the chains in `Cᵒᵖ`. -/
theorem isPullback_familyPairs (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (G : C ⥤ Prestack k) :
    IsPullback ((familyPairs pr G).ι ≫ fst _ _) ((familyPairs pr G).ι ≫ snd _ _)
      (operatorToBase pr) (diagramMappingSimplex.base _) :=
  isPullback_fibreProduct _ _

/-- If `c` has an endomorphism other than the identity and `G c` a dg point, there are a map and dg
points that form no pair, though both their ends do. -/
theorem exists_edge_notMem_familyPairs (G : C ⥤ Prestack k) {c : C} {f : c ⟶ c} (hf : f ≠ 𝟙 c)
    (y : (Prestack.dgPoints (G.obj c) : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : (nerve (Cᵒᵖ × FinPtd.{u + 1}) ⊗ Prestack.pointsFamily G : SSet.{u + 1}) _⦋1⦌,
      (∀ v : ⦋0⦌ ⟶ ⦋1⦌, (nerve _ ⊗ Prestack.pointsFamily G : SSet.{u + 1}).map v.op e ∈
        (familyPairs (𝟭 (Cᵒᵖ × FinPtd.{u + 1})) G).obj (op ⦋0⦌)) ∧
      e ∉ (familyPairs (𝟭 (Cᵒᵖ × FinPtd.{u + 1})) G).obj (op ⦋1⦌) := by
  let g : ((op c, FinPtd.of 1) : Cᵒᵖ × FinPtd.{u + 1}) ⟶ (op c, FinPtd.of 1) := (f.op, 𝟙 _)
  refine ⟨(ComposableArrows.mk₁ g,
      (diagramMappingSimplex.inclusion (G ⋙ Prestack.dgPointsFunctor k) c).app _
        ((Prestack.dgPoints (G.obj c) : SSet.{u + 1}).σ 0 y)),
    fun v => (show (_ : ComposableArrows Cᵒᵖ 0) = _ from ComposableArrows.ext₀ ?_), fun h => ?_⟩
  · exact congrArg Prod.fst ((Fin.forall_fin_two.2 ⟨rfl, rfl⟩ :
      ∀ i, (ComposableArrows.mk₁ g).obj i = (op c, FinPtd.of 1)) (v.toOrderHom 0))
  · have h' := Functor.congr_hom (show (_ : ComposableArrows Cᵒᵖ 1) = _ from h)
      (homOfLE (zero_le_one' (Fin 2)))
    exact hf (Quiver.Hom.op_inj (h'.trans ((Category.id_comp _).trans (Category.comp_id _))))

variable [Algebra ℚ k]

open QCohFibration

/-- The categories `QCoh (G c)` with their pullbacks form a coCartesian fibration over
`Cᵒᵖ × Fin_*`: its part over `c` is `QCoh (G c)`, and its diagram has the pullbacks as its maps. -/
theorem isCoCartesianFibration_total (G : C ⥤ Prestack k) :
    IsCoCartesianFibration (proj G) ∧
      (∀ c : C, ∃ e : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}) ≅
          (InfinityCat.fibre (proj G ≫ fst _ _) (ComposableArrows.mk₀ (AsSmall.up.obj (op c))) :
            SSet.{u + 1}),
        e.hom ≫ (InfinityCat.fibre _ _).ι = inclusion G c) ∧
      ∀ {c c' : C} (f : c ⟶ c'),
        (diagram G).map (AsSmall.up.map f.op) = Prestack.pullback (G.map f) := by
  refine ⟨isCoCartesianFibration_proj G, fun c => ?_, fun f => rfl⟩
  have key : ∀ (p : total G ⟶ nerve (AsSmall.{u + 1} Cᵒᵖ))
      (_ : p = Export.relativeNerve.proj (diagram G) ≫ 𝟙 _),
      ∃ e : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}) ≅
          (InfinityCat.fibre p (ComposableArrows.mk₀ (AsSmall.up.obj (op c))) : SSet.{u + 1}),
        e.hom ≫ (InfinityCat.fibre _ _).ι = inclusion G c := by
    rintro _ rfl
    exact ⟨Monadicity.fibreValueIso (diagram G) (𝟙 _) (AsSmall.up.obj (op c)), rfl⟩
  exact key _ ((lift_fst _ _).trans (Category.comp_id _).symm)

/-- **Families are functors of coCartesian fibrations.**  A family is the same as a functor over
`Cᵒᵖ × Fin_*` from `T` to the family of the categories `QCoh (G c)` that sends coCartesian maps to
coCartesian ones.  The `Λ c` are its restrictions, and `Φ` gives the values of its sheaves: on a
chain in `T` and dg points of the last prestack, it is the value of the last sheaf at them. -/
theorem exists_equiv_functors (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (G : C ⥤ Prestack k) :
    ∃ e : {p : ((familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k) ×
            (∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)) //
          IsFamilyOver pr G p.1 p.2} ≃
        {L : nerve T ⟶ total G // L ≫ proj G = lift (smallBase pr) (operatorToNFin pr) ∧
          ∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
            IsCoCartesianEdge (proj G) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f))},
      ∀ p, (∀ c, (operatorFibre pr c).ι ≫ (e p).1 = p.1.2 c ≫ inclusion G c) ∧
        ∀ {n : ℕ} (w : (familyPairs pr G : SSet.{u + 1}) _⦋n⦌), ∃ s,
          Published3.relativeNerve.lastValue (Monadicity.simplexAt (e p).1 w.1.1) ≍ s ∧
            p.1.1.app _ w =
              (values (G.obj (w.1.2.1.obj (Fin.last n)).unop)).app _ (w.1.2.2, s) :=
  QCohFibration.exists_equiv_functors pr G

/-- The functors over `Cᵒᵖ × Fin_*` from `T` to the family of the categories `QCoh (G c)` that send
coCartesian maps to coCartesian ones. -/
def CoCartesianFunctors (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (G : C ⥤ Prestack k) : Type (u + 1) :=
  {L : nerve T ⟶ total G // L ≫ proj G = lift (smallBase pr) (operatorToNFin pr) ∧
    ∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
      IsCoCartesianEdge (proj G) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f))}

/-- The same in short: families correspond to these functors, and `Λ c` is the restriction of the
functor to the part of `T` over `c`. -/
theorem exists_equiv_coCartesianFunctors (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (G : C ⥤ Prestack k) :
    ∃ e : {p : ((familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k) ×
            (∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)) //
          IsFamilyOver pr G p.1 p.2} ≃ CoCartesianFunctors pr G,
      ∀ p c, (operatorFibre pr c).ι ≫ (e p).1 = p.1.2 c ≫ inclusion G c :=
  (exists_equiv_functors pr G).imp fun _ h p => (h p).1

/-- **Comparisons are localisations.**  If `T` has pullbacks and they keep the class `W` of maps
over identities of `C`, then a family is a comparison exactly when its functor to the family of the
categories `QCoh (G c)` is the localisation of `T` at `W`. -/
theorem isFamilyComparison_iff_isLocalization {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {G : C ⥤ Prestack k}
    (hp : ∀ (A : T) {c : Cᵒᵖ} (f : (pr.obj A).1 ⟶ c), ∃ (B : T) (ψ : A ⟶ B),
      pr.IsStronglyCocartesian ((f, 𝟙 _) : pr.obj A ⟶ (c, (pr.obj A).2)) ψ)
    {W : MorphismProperty T}
    (hW : RelativeLocalization.IsStableVertical (pr ⋙ CategoryTheory.Prod.fst _ _) W)
    {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)}
    (h : IsFamilyOver pr G Φ Λ) :
    ∃ L : nerve T ⟶ total G, L ≫ proj G = lift (smallBase pr) (operatorToNFin pr) ∧
      (∀ c, (operatorFibre pr c).ι ≫ L = Λ c ≫ inclusion G c) ∧
      (IsFamilyComparison pr G W Φ Λ ↔
        InfinityCat.IsLocalization L {e | W (show ComposableArrows T 1 from e).hom}) := by
  obtain ⟨e, he⟩ := QCohFibration.exists_equiv_functors pr G
  let L := e ⟨(Φ, Λ), h⟩
  exact ⟨L.1, L.2.1, (he _).1,
    QCohFibration.isFamilyComparison_iff_isLocalization h L.2.1 L.2.2 (he _).1 hp hW⟩

/-- A comparison carries the maps of `W` in a fibre to invertible edges. -/
theorem invertsEdge_of_isFamilyComparison {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {G : C ⥤ Prestack k}
    {W : MorphismProperty T} {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)}
    (h : IsFamilyComparison pr G W Φ Λ) {c : C} {A B : T} (f : A ⟶ B) (hf : W f)
    (hc : ComposableArrows.mk₁ f ∈ (operatorFibre pr c).obj (op ⦋1⦌)) :
    InvertsEdge (Λ c) ⟨ComposableArrows.mk₁ f, hc⟩ :=
  LocalizationSanity.invertsEdge_of_isLocalization (h.isLocalization c) hf

/-- A constant functor takes its value at each object. -/
theorem evalObj_const {Y E : SSet.{u}} (v : E _⦋0⦌) (y : Y _⦋0⦌) :
    (LocalizationSanity.evalObj y).app _
        (SSet.yonedaEquiv (MonoidalClosed.curry (fst Y Δ[0] ≫ SSet.const v))) = v :=
  (LocalizationSanity.evalObj_vertex (SSet.const v) y).trans
    ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => E.map θ.op v) (Subsingleton.elim _ (𝟙 _))).trans
      (Functor.map_id_apply E _ _))

/-- A simplicial set with nothing in it localises to one with nothing in it. -/
theorem isEmpty_of_isLocalization {X Y : SSet.{u}} {f : X ⟶ Y} {W : Set (X _⦋1⦌)}
    (h : InfinityCat.IsLocalization f W) (hX : ∀ d, IsEmpty (X.obj d)) :
    IsEmpty (Y _⦋0⦌) := by
  refine ⟨fun y => ?_⟩
  let two : SSet.{u} := nerve (ULift.{u} (Fin 2))
  obtain ⟨R, hR, -, -, G, hG, -⟩ := h.2 two inferInstance
  have hone : ∀ a b : (InfinityCat.fullSubcomplex ((ihom X).obj two) (invertingFunctors W two) :
      SSet.{u}) _⦋0⦌, a = b := fun a b => by
    refine Subtype.ext (SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective ?_))
    exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => (hX d).elim x.1)
  let c : ULift.{u} (Fin 2) → ((ihom Y).obj two) _⦋0⦌ := fun i =>
    SSet.yonedaEquiv (MonoidalClosed.curry (fst Y Δ[0] ≫ SSet.const (nerveEquiv.symm i)))
  have hval : ∀ i, (LocalizationSanity.evalObj y).app _ (c i) = nerveEquiv.symm i := fun i =>
    evalObj_const _ _
  have hle : ∀ i, nerveEquiv ((LocalizationSanity.evalObj y).app _
      (G.app _ (R.app _ (c i)))) = i := fun i => by
    obtain ⟨e, he⟩ := EquivalenceSanity.exists_invertible_edge_of_areNaturallyEquivalent hG (c i)
    have h1 : nerveEquiv ((LocalizationSanity.evalObj y).app _ (G.app _ (R.app _ (c i)))) ≤
        nerveEquiv ((LocalizationSanity.evalObj y).app _ (c i)) :=
      EquivalenceSanity.le_of_isInvertibleEdge
        (EquivalenceSanity.isInvertibleEdge_map he (LocalizationSanity.evalObj y))
    have h2 : nerveEquiv ((LocalizationSanity.evalObj y).app _ (c i)) ≤
        nerveEquiv ((LocalizationSanity.evalObj y).app _ (G.app _ (R.app _ (c i)))) :=
      leOfHom (nerve.homEquiv (e.map (LocalizationSanity.evalObj y)))
    rw [hval, Equiv.apply_symm_apply] at h1 h2
    exact le_antisymm h1 h2
  have h01 : (ULift.up 0 : ULift.{u} (Fin 2)) = ULift.up 1 := by
    rw [← hle (ULift.up 0), ← hle (ULift.up 1),
      hone (R.app _ (c (ULift.up 0))) (R.app _ (c (ULift.up 1)))]
  exact absurd (congrArg ULift.down h01) (by decide)

/-- A category without objects compares with the quasi-coherent sheaves of no functor: a prestack
has tuples of sheaves, such as the empty one on the prestack without points. -/
theorem not_isFamilyComparison_of_isEmpty (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (G : C ⥤ Prestack k)
    (W : MorphismProperty T) (hT : IsEmpty T) (c : C)
    (hY : ∀ d, IsEmpty ((G.obj c).points.obj d))
    (Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k)
    (Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)) :
    ¬ IsFamilyComparison pr G W Φ Λ := fun h =>
  (isEmpty_of_isLocalization (h.isLocalization c) fun _ => ⟨fun x => hT.false (x.1.obj 0)⟩).false
    ((Prestack.tensorOfEmpty hY).app _ (InfinityCat.NFin.pt.{u + 1} 0))

/-- An isomorphism is the localisation at no edges. -/
theorem isLocalization_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] [Quasicategory Y]
    (W : Set (X _⦋1⦌)) (hW : ∀ e, e ∉ W) : InfinityCat.IsLocalization f W := by
  refine ⟨inferInstance, fun E hE => ?_⟩
  have := hE
  have : IsIso ((MonoidalClosed.pre f).app E) :=
    ⟨(MonoidalClosed.pre (inv f)).app E,
      by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
        MonoidalClosed.pre_id, NatTrans.id_app],
      by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
        MonoidalClosed.pre_id, NatTrans.id_app]⟩
  let R : (ihom Y).obj E ⟶
      (InfinityCat.fullSubcomplex ((ihom X).obj E) (invertingFunctors W E) : SSet.{u}) :=
    Subcomplex.lift ((MonoidalClosed.pre f).app E) (fun _ _ _ v e he => absurd he (hW e))
  have : IsIso R :=
    ⟨(InfinityCat.fullSubcomplex _ _).ι ≫ inv ((MonoidalClosed.pre f).app E),
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans (IsIso.hom_inv_id _)),
      (cancel_mono (InfinityCat.fullSubcomplex _ (invertingFunctors W E)).ι).1 (by
        simp only [Category.assoc, Category.id_comp]
        exact (congrArg (fun t => _ ≫ _ ≫ t) (Subcomplex.lift_ι _ _)).trans
          ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))⟩
  exact ⟨R, Subcomplex.lift_ι _ _, isEquivalence_of_isIso R⟩

/-- Every chain of pointed finite sets over the one object is in its fibre. -/
theorem operatorFibre_point (c : pointCategory.{u}) :
    operatorFibre (𝟭 (pointCategory.{u}ᵒᵖ × FinPtd.{u + 1})) c = ⊤ := by
  refine Subfunctor.ext (funext fun d => Set.eq_univ_of_forall fun x => ?_)
  induction d using Opposite.rec with | op n =>
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const n ⦋0⦌ 0, ?_⟩
  exact CategoryTheory.Functor.ext (fun i => congrArg op rfl)
    fun i j f => Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Over the prestack without points pointed finite sets compare with the tuples of sheaves, one
of each length, with nothing to invert. -/
theorem exists_isFamilyComparison_empty :
    ∃ Φ Λ, IsFamilyComparison (𝟭 (pointCategory.{u}ᵒᵖ × FinPtd.{u + 1})) (emptyValues k) ⊥ Φ Λ := by
  have hY : ∀ d, IsEmpty ((emptyLocus k).points.obj d) := isEmpty_points_emptyLocus
  have hK : ∀ d, IsEmpty ((familyPairs (𝟭 (pointCategory.{u}ᵒᵖ × FinPtd.{u + 1}))
      (emptyValues k) : SSet.{u + 1}).obj d) := fun d =>
    ⟨fun x => (Prestack.isEmpty_dgPoints hY d).false x.1.2.2⟩
  let Φ : (familyPairs (𝟭 (pointCategory.{u}ᵒᵖ × FinPtd.{u + 1})) (emptyValues k) :
      SSet.{u + 1}) ⟶ moduleFamily k :=
    { app := fun d => ↾fun x => (hK d).elim x
      naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun x => (hK d).elim x }
  let pr := 𝟭 (pointCategory.{u}ᵒᵖ × FinPtd.{u + 1})
  let back : NFin.{u + 1} ⟶ nerve (pointCategory.{u}ᵒᵖ × FinPtd.{u + 1}) :=
    { app := fun _ => ↾fun y => (((Functor.const _).obj (op ⟨⟩)).prod' y :
        ComposableArrows (pointCategory.{u}ᵒᵖ × FinPtd.{u + 1}) _)
      naturality := fun _ _ _ => rfl }
  have hto : IsIso (operatorToNFin pr) :=
    ⟨back, NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      CategoryTheory.Functor.ext (fun i => Prod.ext (congrArg op rfl) rfl) fun i j f =>
        Prod.ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) (by simp; rfl)), rfl⟩
  have hι : ∀ c, IsIso (operatorFibre pr c).ι := fun c => by
    rw [operatorFibre_point c]
    infer_instance
  refine ⟨Φ, fun c => (operatorFibre pr c).ι ≫ operatorToNFin pr ≫ Prestack.tensorOfEmpty hY,
    ⟨NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => (hK d).elim x),
    fun c => NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      (Prestack.isEmpty_dgPoints hY d).elim x.1),
    fun c => ?_, fun e => (hK _).elim e⟩, fun c => ?_⟩
  · rw [Category.assoc, Category.assoc]
    refine congrArg ((operatorFibre pr c).ι ≫ ·) ?_
    exact (congrArg (operatorToNFin pr ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) (Prestack.tensorOfEmpty_ι hY)).trans (lift_snd _ _)))).trans
        (Category.comp_id _)
  · have := hι c
    have : IsIso (Prestack.qcohProj (emptyLocus k)) := Prestack.isIso_qcohProj_of_isEmpty hY
    have : IsIso (Prestack.tensorOfEmpty hY) :=
      ⟨Prestack.qcohProj (emptyLocus k), by
        exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _)
          (Prestack.tensorOfEmpty_ι hY)).trans (lift_snd _ _))), by
        refine (cancel_mono (Prestack.QCohTensor (emptyLocus k)).ι).1 ?_
        rw [Category.assoc, Category.id_comp, Prestack.tensorOfEmpty_ι]
        exact CartesianMonoidalCategory.hom_ext _ _ (Prestack.hom_ihom_dgPoints_ext hY _ _)
          (by rw [Category.assoc, lift_snd, Category.comp_id]; rfl)⟩
    have : Quasicategory (Prestack.QCohTensor (emptyLocus k) : SSet.{u + 1}) :=
      quasicategory_of_iso (asIso (Prestack.tensorOfEmpty hY))
    have : Quasicategory (Prestack.QCohTensor ((emptyValues k).obj c) : SSet.{u + 1}) := this
    have : IsIso ((operatorFibre pr c).ι ≫ operatorToNFin pr ≫ Prestack.tensorOfEmpty hY) :=
      inferInstance
    exact isLocalization_of_isIso _ _ fun e he => he

/-- A section of the family of modules with length one and coCartesian edges gives a sheaf on every
value of a functor to prestacks, and these sheaves form a family. -/
theorem isFamilyOver_of_section (G : C ⥤ Prestack k) (sec : DGAlgebra k ⟶ moduleFamily k)
    (h₁ : sec ≫ moduleFamilyToAlgebra k = 𝟙 _)
    (h₂ : sec ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
    (h₃ : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (sec.app _ e))
    (s : ∀ Y : Prestack k, (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋0⦌)
    (hs : ∀ Y, (s Y).1 = (homVertexEquiv _ _ (Prestack.dgPoints.algebra Y ≫ sec),
      NFin.pt.{u + 1} 1)) :
    IsFamilyOver ((𝟭 Cᵒᵖ).prod' ((Functor.const _).obj (FinPtd.of.{u + 1} 1))) G
        ((familyPairs _ _).ι ≫ snd _ _ ≫ Prestack.pointsFamily.algebra _ ≫ sec)
        (fun c => SSet.const (s (G.obj c))) := by
  refine { comp_proj := ?_, restrict := ?_, proj := ?_, isCoCartesianEdge := fun e _ _ => h₃ _ }
  · simp only [moduleFamilyProj, comp_lift, Category.assoc, h₁, h₂, Category.comp_id,
      SSet.comp_const]
    refine congrArg (lift _) ?_
    exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      CategoryTheory.Functor.ext (fun i => rfl) fun i j f => rfl)
  · intro c
    have hA : diagramMappingSimplex.inclusion (G ⋙ Prestack.dgPointsFunctor k) c ≫
          Prestack.pointsFamily.algebra G = Prestack.dgPoints.algebra (G.obj c) := rfl
    have hv : (ConcreteCategory.hom (((Prestack.QCohTensor (G.obj c)).ι ≫
          fst _ _).app (op ⦋0⦌))) (s (G.obj c)) =
        homVertexEquiv (Prestack.dgPoints (G.obj c) : SSet.{u + 1}) (moduleFamily k)
          (Prestack.dgPoints.algebra (G.obj c) ≫ sec) := congrArg Prod.fst (hs _)
    simp only [SSet.const_comp]
    refine (congrArg (fun v => MonoidalClosed.uncurry (SSet.const v)) hv).trans ?_
    refine (uncurry_const_family (Prestack.dgPoints.algebra (G.obj c) ≫ sec)).trans ?_
    rw [pairsOver, Subcomplex.lift_ι_assoc, lift_snd_assoc, Category.assoc]
    exact congrArg (fst _ _ ≫ ·) ((congrArg (· ≫ sec) hA.symm).trans (Category.assoc _ _ _))
  · intro c
    have hv : (ConcreteCategory.hom ((Prestack.qcohProj (G.obj c)).app (op ⦋0⦌))) (s (G.obj c)) =
        NFin.pt.{u + 1} 1 := congrArg Prod.snd (hs _)
    simp only [SSet.const_comp]
    refine (congrArg SSet.const hv).trans ?_
    exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      CategoryTheory.Functor.ext (fun i => rfl) fun i j f => rfl)

/-- The structure sheaves of the values of a functor to prestacks form a family: pullback keeps the
structure sheaf. -/
theorem isFamilyOver_structure (G : C ⥤ Prestack k) :
    IsFamilyOver ((𝟭 Cᵒᵖ).prod' ((Functor.const _).obj (FinPtd.of.{u + 1} 1))) G
        ((familyPairs _ _).ι ≫ snd _ _ ≫ Prestack.pointsFamily.algebra _ ≫ unitSection k)
        (fun c => SSet.const (Prestack.structureSheaf (G.obj c)).1) :=
  isFamilyOver_of_section G _ (unitSection_algebra k) (unitSection_toNFin k)
    (fun _ => isCoCartesianEdge_unitSection _) (fun Y => (Prestack.structureSheaf Y).1) fun _ => rfl

/-- The zero sheaves of the values of a functor to prestacks form a family. -/
theorem isFamilyOver_zero (G : C ⥤ Prestack k) :
    IsFamilyOver ((𝟭 Cᵒᵖ).prod' ((Functor.const _).obj (FinPtd.of.{u + 1} 1))) G
        ((familyPairs _ _).ι ≫ snd _ _ ≫ Prestack.pointsFamily.algebra _ ≫ zeroSheafSection k)
        (fun c => SSet.const (Prestack.zeroSheaf (G.obj c)).1) :=
  isFamilyOver_of_section G _ (zeroSheafSection_toAlgebra k) (zeroSheafSection_toNFin k)
    (isCoCartesianEdge_zeroSheafSection k) (fun Y => (Prestack.zeroSheaf Y).1) fun _ => rfl

/-- The family of zero modules does not restrict to the structure sheaf. -/
theorem not_isFamilyOver_zero_structure :
    ¬ IsFamilyOver ((Functor.const pointCategory.{u}).obj (op pointCategory.mk.{u},
          FinPtd.of.{u + 1} 1))
        ((Functor.const pointCategory.{u}).obj (Prestack.point k))
        ((familyPairs _ _).ι ≫ snd _ _ ≫ Prestack.pointsFamily.algebra _ ≫ zeroSheafSection k)
        (fun _ => SSet.const (Prestack.structureSheaf (Prestack.point k)).1) := by
  intro h
  let a : (DGAlgebra k) _⦋0⦌ := groundVertex k
  let y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ a, a), rfl⟩
  let c : pointCategory.{u} := ⟨⟩
  let t : (operatorFibre ((Functor.const pointCategory.{u}).obj (op c, FinPtd.of.{u + 1} 1)) c :
      SSet.{u + 1}) _⦋0⦌ :=
    ⟨nerveEquiv.symm c, (mem_operatorFibre_iff _ c c).2 rfl⟩
  have hu : MonoidalClosed.uncurry (SSet.const (X := (operatorFibre
        ((Functor.const pointCategory.{u}).obj (op c, FinPtd.of.{u + 1} 1)) c : SSet.{u + 1}))
        (Prestack.structureSheaf (Prestack.point k)).1 ≫
          (Prestack.QCohTensor (Prestack.point k)).ι ≫ fst _ _) =
      fst _ _ ≫ Prestack.dgPoints.algebra (Prestack.point k) ≫ unitSection k :=
    (congrArg MonoidalClosed.uncurry (SSet.const_comp _ _)).trans (uncurry_const_family _)
  have h1 := congrArg tupleOf (ConcreteCategory.congr_hom
    (NatTrans.congr_app (hu.symm.trans (h.restrict c)) (op ⦋0⦌))
    (show ((Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) ⊗ (operatorFibre
      ((Functor.const pointCategory.{u}).obj (op c, FinPtd.of.{u + 1} 1)) c : SSet.{u + 1}))
        _⦋0⦌ from (y, t)))
  have h2 : unitTuple ((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (semifreeAlgebras k).Obj from a).obj ⟨⟨0⟩⟩) =
      zeroSemifreeTuple ((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (semifreeAlgebras k).Obj from a).obj ⟨⟨0⟩⟩) := h1
  have hP : ∀ {S T : SemifreeTuple k}, S = T → (∀ j, IsEmpty (T.obj j).basis) →
      ∀ i, IsEmpty (S.obj i).basis := fun hST hT => hST ▸ hT
  exact (hP h2 (fun _ => inferInstanceAs (IsEmpty PEmpty.{u + 1})) (0 : Fin 1)).false PUnit.unit

/-- Over a map that collapses the one position the constant family of zero modules, which keeps
that position, is no family. -/
theorem not_isFamilyOver_collapse :
    ¬ IsFamilyOver collapsingPair ((Functor.const twoObjects).obj (Prestack.point ℚ))
        ((familyPairs _ _).ι ≫ snd _ _ ≫ Prestack.pointsFamily.algebra _ ≫ zeroSheafSection ℚ)
        (fun _ => SSet.const (Prestack.zeroSheaf (Prestack.point ℚ)).1) := by
  intro h
  let a : (DGAlgebra ℚ) _⦋0⦌ := groundVertex ℚ
  let y : (Prestack.dgPoints (Prestack.point ℚ) : SSet.{1}) _⦋0⦌ :=
    ⟨((toAnimated ℚ).app _ a, a), rfl⟩
  let x : (Prestack.pointsFamily ((Functor.const twoObjects).obj (Prestack.point ℚ)) :
      SSet.{1}) _⦋1⦌ :=
    ⟨ComposableArrows.mk₁ twoObjects.arrow,
      (Prestack.dgPoints (Prestack.point ℚ) : SSet.{1}).σ 0 y⟩
  let e : (familyPairs collapsingPair ((Functor.const twoObjects).obj (Prestack.point ℚ)) :
      SSet.{1}) _⦋1⦌ := ⟨(ComposableArrows.mk₁ twoObjects.arrow, x), rfl⟩
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (· ≫ snd _ _) h.comp_proj) (op ⦋1⦌)) e
  have h2 : (SSet.const (NFin.pt.{1} 1) : (DGAlgebra ℚ) ⟶ NFin.{1}).app (op ⦋1⦌)
        ((Prestack.pointsFamily.algebra _).app (op ⦋1⦌) x) =
      (ComposableArrows.mk₁ twoObjects.arrow ⋙ collapsingPair ⋙
        CategoryTheory.Prod.snd twoObjectsᵒᵖ FinPtd.{1} : ComposableArrows FinPtd.{1} 1) := by
    rw [← zeroSheafSection_toNFin]
    exact h1
  have h3 := CategoryTheory.Functor.congr_hom h2 (homOfLE (zero_le_one' (Fin 2)))
  refine collapseIndex_arrow_ne ?_
  refine ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)).trans ?_
  exact h3.symm

/-- The structure sheaf of the point is not isomorphic to the zero sheaf. -/
theorem isEmpty_iso_structure_zero :
    IsEmpty (hoObj (Prestack.structureSheaf (Prestack.point ℚ)) ≅
      hoObj (Prestack.zeroSheaf (Prestack.point ℚ))) :=
  ⟨fun i => Prestack.ZeroOnPoint.not_isTensorOf_empty_of_iso i
    (Prestack.ZeroOnPoint.isTensorOf_empty_of_isUnitVertex
      (Prestack.isUnitVertex_structureSheaf_point ℚ))⟩

/-- Every map of a category is strongly coCartesian for its inclusion at an object of another
one. -/
theorem isStronglyCocartesian_prod'_const {D E : Type*} [Category D]
    [Category E] (X : E) {a b : D} (f : a ⟶ b) :
    ((𝟭 D).prod' ((Functor.const D).obj X)).IsStronglyCocartesian
      (((𝟭 D).prod' ((Functor.const D).obj X)).map f) f where
  universal_property' {b'} g φ' h := by
    have h' := @IsHomLift.eq_of_isHomLift _ _ _ _ _ _ _ _ φ' h
    have h₁ : f ≫ g.1 = φ' := congrArg Prod.fst h'
    have h₂ : g.2 = 𝟙 X := (Category.id_comp g.2).symm.trans (congrArg Prod.snd h')
    have hg : g = ((𝟭 D).prod' ((Functor.const D).obj X)).map g.1 := Prod.ext rfl h₂
    refine ⟨g.1, ⟨(congrArg (fun h => ((𝟭 D).prod' ((Functor.const D).obj X)).IsHomLift h g.1)
      hg).mpr inferInstance, h₁⟩, fun χ hχ => ?_⟩
    exact (congrArg Prod.fst (@IsHomLift.eq_of_isHomLift _ _ _ _ _ _ _ g χ hχ.1)).symm

/-- Pullback keeps the zero sheaf, so no family over a map of `C` has the zero sheaf at the end of
the map and the structure sheaf at its start. -/
theorem not_isFamilyOver_zero_pullback
    (Φ : (familyPairs ((𝟭 twoObjectsᵒᵖ).prod' ((Functor.const _).obj (FinPtd.of.{1} 1)))
      ((Functor.const twoObjects).obj (Prestack.point ℚ)) : SSet.{1}) ⟶ moduleFamily ℚ)
    (Λ : ∀ c, (operatorFibre ((𝟭 twoObjectsᵒᵖ).prod' ((Functor.const _).obj (FinPtd.of.{1} 1)))
      c : SSet.{1}) ⟶
        Prestack.QCohTensor (((Functor.const twoObjects).obj (Prestack.point ℚ)).obj c))
    (h₁ : ∀ x, (Λ ⟨1⟩).app (op ⦋0⦌) x = (Prestack.zeroSheaf (Prestack.point ℚ)).1)
    (h₀ : ∀ x, (Λ ⟨0⟩).app (op ⦋0⦌) x = (Prestack.structureSheaf (Prestack.point ℚ)).1) :
    ¬ IsFamilyOver _ ((Functor.const twoObjects).obj (Prestack.point ℚ)) Φ Λ := by
  intro h
  have hv : ∀ c : twoObjects, ComposableArrows.mk₀ (op c) ∈
      (operatorFibre ((𝟭 twoObjectsᵒᵖ).prod' ((Functor.const _).obj (FinPtd.of.{1} 1))) c).obj
        (op ⦋0⦌) := fun c => (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)
  obtain ⟨θ, hθ, -⟩ := h.exists_pullbackIso twoObjects.arrow.unop (A := op ⟨1⟩) (B := op ⟨0⟩)
    rfl rfl twoObjects.arrow (by simp) (isStronglyCocartesian_prod'_const _ _) ⟨_, hv ⟨1⟩⟩ rfl
    ⟨_, hv ⟨0⟩⟩ rfl (h₁ _).symm (h₀ _).symm
  exact isEmpty_iso_structure_zero.false (@asIso _ _ _ _ θ hθ).symm

/-- One sheaf at each end of a map `0 ⟶ 1`, with its pullback along the map. -/
abbrev pullbackPair : twoObjectsᵒᵖ ⥤ twoObjectsᵒᵖ × FinPtd.{1} :=
  (𝟭 _).prod' ((Functor.const _).obj (FinPtd.of 1))

/-- The same in short: a family with the zero sheaf at the end of a map of points does not have the
structure sheaf at its start. -/
theorem ne_structureSheaf_of_eq_zeroSheaf {Φ Λ}
    (h : IsFamilyOver pullbackPair ((Functor.const _).obj (Prestack.point ℚ)) Φ Λ)
    (h₁ : Λ ⟨1⟩ = SSet.const (Prestack.zeroSheaf (Prestack.point ℚ)).1) :
    Λ ⟨0⟩ ≠ SSet.const (Prestack.structureSheaf (Prestack.point ℚ)).1 :=
  fun h₀ => not_isFamilyOver_zero_pullback Φ Λ (fun _ => h₁ ▸ rfl) (fun _ => h₀ ▸ rfl) h

/-- Every map is strongly coCartesian for the identity. -/
theorem isStronglyCocartesian_id {D : Type*} [Category D] {a b : D} (f : a ⟶ b) :
    (𝟭 D).IsStronglyCocartesian f f where
  toIsHomLift := inferInstanceAs ((𝟭 D).IsHomLift ((𝟭 D).map f) f)
  universal_property' {_} g φ' h :=
    ⟨g, ⟨inferInstanceAs ((𝟭 D).IsHomLift ((𝟭 D).map g) g),
      @IsHomLift.eq_of_isHomLift _ _ _ _ (𝟭 D) _ _ (f ≫ g) φ' h⟩, fun χ hχ =>
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (𝟭 D) _ _ g χ hχ.1).symm⟩

/-- The tensor product of no sheaves is the structure sheaf, so no family over pointed finite sets
has the zero sheaf of the point at one position. -/
theorem not_isFamilyOver_zero_unit
    (Φ : (familyPairs (𝟭 (pointCategory.{0}ᵒᵖ × FinPtd.{1}))
      ((Functor.const pointCategory.{0}).obj (Prestack.point ℚ)) : SSet.{1}) ⟶ moduleFamily ℚ)
    (Λ : ∀ c, (operatorFibre (𝟭 (pointCategory.{0}ᵒᵖ × FinPtd.{1})) c : SSet.{1}) ⟶
      Prestack.QCohTensor (((Functor.const pointCategory.{0}).obj (Prestack.point ℚ)).obj c))
    (h₁ : ∀ x, x.1 = ComposableArrows.mk₀ (op ⟨⟩, FinPtd.of 1) →
      (Λ ⟨⟩).app (op ⦋0⦌) x = (Prestack.zeroSheaf (Prestack.point ℚ)).1) :
    ¬ IsFamilyOver (𝟭 _) ((Functor.const _).obj (Prestack.point ℚ)) Φ Λ := by
  intro h
  let A : pointCategory.{0}ᵒᵖ × FinPtd.{1} := (op ⟨⟩, FinPtd.of 0)
  let B : pointCategory.{0}ᵒᵖ × FinPtd.{1} := (op ⟨⟩, FinPtd.of 1)
  let u : A ⟶ B := (𝟙 _, FinPtd.fold.{1} 0)
  have hu : ComposableArrows.mk₁ u ∈ (operatorFibre (𝟭 (pointCategory.{0}ᵒᵖ × FinPtd.{1}))
      ⟨⟩).obj (op ⦋1⦌) := by
    rw [operatorFibre_point]
    trivial
  have hc := h.isCoCartesianEdge_app ⟨⟩ ⟨_, hu⟩ (isStronglyCocartesian_id u)
  refine Prestack.ZeroOnPoint.not_isTensorOf_empty_of_iso (Iso.refl _)
    (Prestack.ZeroOnPoint.isTensorOf_empty_of_isUnitVertex ⟨_, ?_, hc, ?_⟩)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (h.proj ⟨⟩) (op ⦋1⦌)) ⟨_, hu⟩).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine Eq.trans ?_ (h₁ ((operatorFibre _ _ : SSet.{1}).δ 0 ⟨_, hu⟩) (ComposableArrows.ext₀ rfl))
    exact (δ_naturality_apply (Λ ⟨⟩) 0 _).symm

end DerivedGeometry.FamilyComparisonSanity

end
