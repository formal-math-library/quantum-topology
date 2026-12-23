import Canon.DerivedGeometry.Ran
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexCocone
import Canon.Lemmas.InfinityCat.Filtered.DiscreteColimit
import Canon.Lemmas.SSet.FilteredContractible
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Points over the reduced algebras of finite type over a reduced algebra

Let `F` be a functor of sets on algebras and `A` a reduced algebra such that every value at `A`
comes from a subalgebra of finite type and the values at these inject into the value at `A`.
Then the points of `F` over the reduced algebras of finite type over `A` that go to one point over
`A` form a weakly contractible simplicial set.

Points of a separated scheme locally of finite type over a field are such values, and so are their
non-empty finite sets, the points of the Ran space.

## Main results

* `ReducedPoints.isContractible_conePoints_of_descends`: the general statement.
* `ReducedPoints.exists_algebraPoints_descends`, `ReducedPoints.injective_algebraPoints_map`.
* `ReducedPoints.isContractible_conePoints_finiteSubsets`: finite sets of points of a scheme.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open DerivedGeometry InfinityCat AlgebraicGeometry

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type u}

/-- The points of a functor of sets have unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_ofFunctor (F : CommAlgCat.{u} k ⥤ Type u) :
    IsDiscreteLeftFibration (ClassicalPrestack.ofFunctor F).pointsProjection := by
  intro n τ x hx
  obtain ⟨⟨B, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective
    (show ComposableArrows F.Elements 0 from x)
  obtain rfl : B = τ.obj 0 := congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0) hx
  let σ : ComposableArrows F.Elements n :=
    { obj := fun i => ⟨τ.obj i, F.map (τ.map (homOfLE (Fin.zero_le i))) a⟩
      map := fun {i j} f => CategoryOfElements.homMk _ _ (τ.map f) (by
        rw [← Functor.map_comp_apply, ← τ.map_comp]
        rfl)
      map_id := fun i => Subtype.ext (τ.map_id i)
      map_comp := fun f g => Subtype.ext (τ.map_comp f g) }
  have h₀ : σ.obj 0 = ⟨τ.obj 0, a⟩ := congrArg (Sigma.mk (τ.obj 0)) (by
    rw [show (homOfLE (Fin.zero_le (0 : Fin (n + 1)))) = 𝟙 _ from Subsingleton.elim _ _,
      τ.map_id, Functor.map_id_apply])
  refine ⟨σ, ⟨rfl, ComposableArrows.ext₀ h₀⟩, fun s hs => ?_⟩
  obtain ⟨hs, hs₀⟩ := hs
  replace hs₀ := congrArg (fun z : ComposableArrows F.Elements 0 => z.obj 0) hs₀
  replace hs : s ⋙ CategoryOfElements.π F = τ := hs
  subst hs
  have hobj : ∀ i, s.obj i = σ.obj i := fun i => by
    refine Eq.trans ?_ (congrArg (Sigma.mk (s.obj i).1) (congrArg (F.map _)
      (eq_of_heq (Sigma.mk.inj_iff.1 hs₀).2)))
    exact congrArg (Sigma.mk (s.obj i).1) (s.map (homOfLE (Fin.zero_le i))).2.symm
  refine CategoryTheory.Functor.ext hobj fun i j f => CategoryOfElements.ext _ _ _ ?_
  change (CategoryOfElements.π F).map (s.map f) =
    (CategoryOfElements.π F).map (eqToHom (hobj i) ≫ σ.map f ≫ eqToHom (hobj j).symm)
  refine Eq.trans ?_ (((CategoryOfElements.π F).map_comp _ _).trans
    (congrArg₂ (· ≫ ·) (eqToHom_map _ _) (((CategoryOfElements.π F).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) rfl (eqToHom_map _ _))))).symm
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Maps of elements over one map with one target, along which values inject, have one source. -/
theorem source_eq_of_injective {e₁ e₂ : ComposableArrows F.Elements 1}
    (hπ : e₁ ⋙ CategoryOfElements.π F = e₂ ⋙ CategoryOfElements.π F)
    (h₁ : e₁.obj 1 = e₂.obj 1) (hinj : Function.Injective (F.map (e₁.map' 0 1).val)) :
    e₁.obj 0 = e₂.obj 0 := by
  obtain ⟨⟨A₁, a₁⟩, ⟨B₁, b₁⟩, φ₁, rfl⟩ := ComposableArrows.mk₁_surjective e₁
  obtain ⟨⟨A₂, a₂⟩, ⟨B₂, b₂⟩, φ₂, rfl⟩ := ComposableArrows.mk₁_surjective e₂
  obtain rfl : A₁ = A₂ := Functor.congr_obj hπ 0
  obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.1 h₁
  obtain rfl := eq_of_heq hb
  have hφ : φ₁.val = φ₂.val :=
    (Functor.congr_hom hπ (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  refine congrArg (Sigma.mk A₁) (hinj ?_)
  exact φ₁.2.trans (φ₂.2.symm.trans (congrArg (fun f => F.map f a₂) hφ.symm))

/-- The leg of the cocone at one index, as an edge. -/
theorem homotopyEdge_nerveCocone (A : CommAlgCat.{u} k) (B : Index A) :
    (homotopyEdge (nerveCocone (indexForgetCocone A))
        (nerveEquiv.symm B : (nerve (Index A) : SSet.{u + 1}) _⦋0⦌)).edge =
      ComposableArrows.mk₁ B.obj.hom := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp
  rfl

/-- **Points of a functor with descent to the subalgebras of finite type.**  If every value at a
reduced algebra `A` comes from a subalgebra of finite type, whose values inject, the points over
the reduced algebras of finite type over `A` that go to one point over `A` form a weakly
contractible simplicial set. -/
theorem isContractible_conePoints_of_descends (F : CommAlgCat.{u} k ⥤ Type u)
    (A : CommAlgCat.{u} k) [IsReduced A]
    (hsurj : ∀ t : F.obj A, ∃ (S : FGSubalgebra A) (s : F.obj ((diagram A).obj S)),
      F.map ((cocone A).ι.app S) s = t)
    (hinj : ∀ S : FGSubalgebra A, Function.Injective (F.map ((cocone A).ι.app S)))
    {y : (ClassicalPrestack.ofFunctor F).points _⦋0⦌}
    (hy : (ClassicalPrestack.ofFunctor F).pointsProjection.app _ y = nerveEquiv.symm A) :
    IsContractible (Eventual.conePoints (ClassicalPrestack.ofFunctor F).pointsProjection
      (nerveCocone (indexForgetCocone A)) y) := by
  obtain ⟨⟨A', t⟩, rfl⟩ := ComposableArrows.mk₀_surjective
    (show ComposableArrows F.Elements 0 from y)
  obtain rfl : A' = A := congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0) hy
  refine isContractible_of_finite_eqvGen_homotopy fun T _ f => ?_
  let p := (ClassicalPrestack.ofFunctor F).pointsProjection
  let h := nerveCocone (indexForgetCocone A')
  let y₀ := (show (ClassicalPrestack.ofFunctor F).points _⦋0⦌ from
    ComposableArrows.mk₀ (⟨A', t⟩ : F.Elements))
  have hd : IsDiscreteLeftFibration p := isDiscreteLeftFibration_ofFunctor F
  have hend : ι₁ ≫ h = SSet.const (p.app _ y₀) :=
    (ι₁_nerveCocone _).trans (congrArg SSet.const hy.symm)
  -- one subalgebra for the indices and the point
  obtain ⟨S₀, hS₀⟩ := exists_range_le
    (fun x : T _⦋0⦌ => (nerveEquiv ((f ≫ Eventual.conePointsBase p h y₀).app _ x)).obj)
    fun x => (nerveEquiv ((f ≫ Eventual.conePointsBase p h y₀).app _ x)).property.1
  obtain ⟨S₁, s₁, hs₁⟩ := hsurj t
  obtain ⟨S, h₀S, h₁S⟩ := exists_ge_ge S₀ S₁
  let s : F.obj ((diagram A').obj S) := F.map ((diagram A').map (homOfLE h₁S)) s₁
  have hs : F.map ((cocone A').ι.app S) s = t := by
    rw [← Functor.map_comp_apply, (cocone A').w]
    exact hs₁
  obtain ⟨H, hH₀, hH₁⟩ := exists_homotopy_const_nerve (f ≫ Eventual.conePointsBase p h y₀)
    (subObj A' S) fun x =>
      (nonempty_unique_hom _ S ((hS₀ x).trans h₀S)).map fun u =>
        @Equiv.unique _ _ u (isIndex A').fullyFaithfulι.homEquiv
  obtain ⟨G, hG, -, hG₀⟩ :=
    (Eventual.leftFibrations_conePointsBase (h := h)
      (ClassicalPrestack.leftFibrations_pointsProjection _) hend).exists_homotopy_lift
      (⊥ : T.Subcomplex).ι H ((⊥ : T.Subcomplex).ι ▷ _ ≫ fst _ _ ≫ f) f
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) hH₀.symm
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  -- the point over that subalgebra
  let P : F.Elements := ⟨(diagram A').obj S, s⟩
  let P' : F.Elements := ⟨A', t⟩
  let φ : P ⟶ P' := CategoryOfElements.homMk P P' ((cocone A').ι.app S) hs
  let E : Edge (show (ClassicalPrestack.ofFunctor F).points _⦋0⦌ from
      ComposableArrows.mk₀ P) y₀ :=
    Edge.mk (ComposableArrows.mk₁ φ) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have hleg := homotopyEdge_nerveCocone A' (subObj A' S)
  have hE : p.app _ E.edge =
      (homotopyEdge h (nerveEquiv.symm (subObj A' S))).edge :=
    Eq.trans (b := (show (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋1⦌ from
      ComposableArrows.mk₁ (subObj A' S).obj.hom))
      (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm) hleg.symm
  obtain ⟨m, hm, hmE⟩ := Eventual.exists_conePoints E hE
  refine ⟨m, .rel _ _ ⟨RelativeMorphism.Homotopy.mk G hG₀ ?_
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)⟩⟩
  have hbase : (ι₁ ≫ G) ≫ Eventual.conePointsBase p h y₀ =
      SSet.const m ≫ Eventual.conePointsBase p h y₀ := by
    rw [Category.assoc, hG, hH₁, const_comp, hm]
  change ι₁ ≫ G = SSet.const m
  refine Eventual.conePoints_hom_ext_of_discrete hd hbase (hd.hom_ext ?_ fun a => ?_)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg ((ι₁ ≫ G) ≫ ·) Eventual.conePointsStart_comp).trans (Eq.trans ?_
      (congrArg (SSet.const m ≫ ·) Eventual.conePointsStart_comp).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ι₀ ≫ h) hbase).trans (Category.assoc _ _ _))
  · obtain ⟨E₁, hE₁⟩ := Eventual.exists_edge_conePoints ((ι₁ ≫ G).app _ a)
    rw [show (Eventual.conePointsBase p h y₀).app _ ((ι₁ ≫ G).app _ a) =
        nerveEquiv.symm (subObj A' S) by
      rw [← NatTrans.comp_app_apply, Category.assoc, hG, hH₁]
      exact const_app_zero _ _] at hE₁
    have hsrc := source_eq_of_injective (e₁ := ComposableArrows.mk₁ φ)
      (e₂ := (show ComposableArrows F.Elements 1 from E₁.edge)) (hE.trans hE₁.symm)
      (congrArg (fun z : ComposableArrows F.Elements 0 => z.obj 0)
        (E.tgt_eq.trans E₁.tgt_eq.symm))
      (hinj S)
    exact (E₁.src_eq.symm.trans ((ComposableArrows.ext₀ hsrc.symm).trans E.src_eq)).trans
      (hmE.symm.trans (congrArg ((Eventual.conePointsStart p h y₀).app _)
        (const_app_zero m a).symm))

/-! ### Points of schemes -/

section Scheme

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (A : CommAlgCat.{u} k)

/-- The subalgebras of finite type in rings. -/
abbrev ringDiagram : FGSubalgebra A ⥤ CommRingCat.{u} :=
  diagram A ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u}

/-- The cocone of the subalgebras of finite type in rings. -/
abbrev ringCocone : Cocone (ringDiagram A) :=
  (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).mapCocone (cocone A)

/-- An algebra is the colimit of its subalgebras of finite type in rings. -/
def isColimitRingCocone : IsColimit (ringCocone A) := by
  have := reflectsColimit_of_reflectsIsomorphisms (ringDiagram A) (forget CommRingCat.{u})
  refine isColimitOfReflects (forget CommRingCat.{u})
    (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · exact fun (x : A) => ⟨⟨Algebra.adjoin k {x}, ⟨{x}, by simp⟩⟩,
      ⟨x, Algebra.self_mem_adjoin_singleton k x⟩, rfl⟩
  · exact fun i x y h => ⟨i, 𝟙 i, congr((ringDiagram A).map (𝟙 i) $(Subtype.ext h))⟩

/-- **Descent of points.**  A point of a scheme locally of finite type over a field is a point
over a subalgebra of finite type. -/
theorem exists_algebraPoints_descends [LocallyOfFiniteType X.hom]
    (x : (Prestack.algebraPoints X).obj A) :
    ∃ (S : FGSubalgebra A) (s : (Prestack.algebraPoints X).obj ((diagram A).obj S)),
      (Prestack.algebraPoints X).map ((cocone A).ι.app S) s = x := by
  let D : (FGSubalgebra A)ᵒᵖ ⥤ Scheme.{u} := (ringDiagram A).op ⋙ Scheme.Spec
  let c : Cone D := Scheme.Spec.mapCone (ringCocone A).op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec (isColimitRingCocone A).op
  have haff : ∀ i, IsAffine (D.obj i) := fun i => isAffine_Spec _
  have : ∀ {i j} (g : i ⟶ j), IsAffineHom (D.map g) := fun g => isAffineHom_of_isAffine _
  have : LocallyOfFinitePresentation X.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  let t : D ⟶ (Functor.const _).obj (Spec (CommRingCat.of k)) :=
    { app := fun S => ((algSpec (CommRingCat.of k)).obj (op ((diagram A).obj S.unop))).hom
      naturality := fun S T g =>
        (Over.w ((algSpec (CommRingCat.of k)).map ((diagram A).map g.unop).op)).trans
          (Category.comp_id _).symm }
  obtain ⟨S, g, hg, hgt⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t X.hom
    c hc x.left (by
      ext S
      exact (Over.w ((algSpec (CommRingCat.of k)).map ((cocone A).ι.app S.unop).op)).trans
        (Over.w x).symm)
  exact ⟨S.unop, Over.homMk g hgt, Over.OverMorphism.ext hg⟩

/-- **Uniqueness of descents.**  Points of a separated scheme over a reduced subalgebra inject
into the points over the algebra. -/
theorem injective_algebraPoints_map [IsReduced A] [IsSeparated X.hom] (S : FGSubalgebra A) :
    Function.Injective ((Prestack.algebraPoints X).map ((cocone A).ι.app S)) := fun s s' e => by
  have : IsReduced ((diagram A).obj S) := isReduced_diagram A S
  have : AlgebraicGeometry.IsReduced
      (Spec (CommRingCat.of ((diagram A).obj S : Type u))) := inferInstance
  let ι : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ((diagram A).obj S : Type u)) :=
    Spec.map (CommRingCat.ofHom S.1.val.toRingHom)
  have : IsDominant ι := ⟨by
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective).trans_le bot_le)⟩
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated
    (X := Spec (CommRingCat.of ((diagram A).obj S : Type u))) X.hom
    ((Over.w s).trans (Over.w s').symm) (ι := ι)
    (congrArg CommaMorphism.left e))

/-- **The points of the Ran space over an index cocone are contractible.**  For a separated
scheme locally of finite type over a field, the non-empty finite sets of points over the reduced
algebras of finite type over a reduced algebra that go to one set form a weakly contractible
simplicial set. -/
theorem isContractible_conePoints_finiteSubsets [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [IsReduced A]
    {y : (ClassicalPrestack.ofFunctor (finiteSubsets (Prestack.algebraPoints X))).points _⦋0⦌}
    (hy : (ClassicalPrestack.ofFunctor
      (finiteSubsets (Prestack.algebraPoints X))).pointsProjection.app _ y =
        nerveEquiv.symm A) :
    IsContractible (Eventual.conePoints (ClassicalPrestack.ofFunctor
      (finiteSubsets (Prestack.algebraPoints X))).pointsProjection
        (nerveCocone (indexForgetCocone A)) y) := by
  refine isContractible_conePoints_of_descends _ A (fun T => ?_) (fun S T T' e => ?_) hy
  · choose S s hs using fun x : T.1 => exists_algebraPoints_descends X A x.1
    have : Finite T.1 := T.2.1.to_subtype
    obtain ⟨S', hS'⟩ := Finite.exists_le S
    let s' : T.1 → (Prestack.algebraPoints X).obj ((diagram A).obj S') := fun x =>
      (Prestack.algebraPoints X).map ((diagram A).map (homOfLE (hS' x))) (s x)
    have hs' : ∀ x, (Prestack.algebraPoints X).map ((cocone A).ι.app S') (s' x) = x.1 := fun x => by
      rw [← Functor.map_comp_apply, (cocone A).w]
      exact hs x
    have : Nonempty T.1 := T.2.2.to_subtype
    refine ⟨S', ⟨Set.range s', Set.finite_range _, Set.range_nonempty _⟩, Subtype.ext ?_⟩
    refine (Set.range_comp _ _).symm.trans ?_
    refine (congrArg Set.range (funext hs')).trans Subtype.range_coe
  · exact Subtype.ext (Set.image_injective.2 (injective_algebraPoints_map X A S)
      (congrArg Subtype.val e))

end Scheme

end ReducedPoints

end
