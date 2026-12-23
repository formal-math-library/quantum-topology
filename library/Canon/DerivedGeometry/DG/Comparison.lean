import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.DerivedGeometry.DG.Algebra
import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Canon.Lemmas.SSet.KanOfAddCommGroup
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# The animated algebra of a connective commutative dg algebra

A semifree commutative dg algebra `R` gives the functor on polynomial algebras
`k[x₁, …, xₙ] ↦ ([m] ↦ Hom(k[x₁, …, xₙ], Z₀(R ⊗ Ω(Δᵐ))))`, the restricted Yoneda functor of the
infinity-category of dg algebras.  It preserves finite products, so it is an animated algebra.

## Main definitions

* `DerivedGeometry.cyclePoints R`: the functor on polynomial algebras;
* `DerivedGeometry.toAnimated k`: the map `DGAlgebra k ⟶ animatedAlgebras k`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : CommDGAlgCat.{u} k)

/-- The simplicial commutative algebra of degree-zero cycles of `R ⊗ Ω(Δ^•)`. -/
noncomputable def cycleAlgebra : SimplicialObject (CommAlgCat.{u} k) :=
  tensorForms R ⋙ CommDGAlgCat.degreeZeroCycles

/-- The space of maps from a polynomial algebra into the cycles. -/
noncomputable def pointsSpace (a : PolynomialAlgebraCat k) : SSet.{u} where
  obj l := a.Ring →ₐ[k] (cycleAlgebra R).obj l
  map θ := ↾fun g => ((cycleAlgebra R).map θ).hom.comp g
  map_id l := by
    apply ConcreteCategory.hom_ext
    intro g
    show ((cycleAlgebra R).map (𝟙 l)).hom.comp g = g
    rw [(cycleAlgebra R).map_id]
    rfl
  map_comp θ θ' := by
    apply ConcreteCategory.hom_ext
    intro g
    show ((cycleAlgebra R).map (θ ≫ θ')).hom.comp g = _
    rw [(cycleAlgebra R).map_comp]
    rfl

/-- The space of maps out of a polynomial algebra is a Kan complex: it is a power of a simplicial
abelian group. -/
theorem kanComplex_pointsSpace (a : PolynomialAlgebraCat k) : (pointsSpace R a).KanComplex := by
  let _ : ∀ l, AddCommGroup ((pointsSpace R a).obj l) := fun l =>
    Equiv.addCommGroup
      { toFun := fun (g : a.Ring →ₐ[k] (cycleAlgebra R).obj l) i => g (MvPolynomial.X i)
        invFun := MvPolynomial.aeval
        left_inv := fun g => MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i
        right_inv := fun v => funext fun i => MvPolynomial.aeval_X v i }
  refine SSet.kanComplex_of_addCommGroup _ fun {l l'} θ g g' => ?_
  refine MvPolynomial.algHom_ext fun i => ?_
  show ((cycleAlgebra R).map θ).hom (MvPolynomial.aeval _ (MvPolynomial.X i)) =
    MvPolynomial.aeval _ (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  exact map_add ((cycleAlgebra R).map θ).hom
    (DFunLike.coe (F := a.Ring →ₐ[k] (cycleAlgebra R).obj l) g (MvPolynomial.X i))
    (DFunLike.coe (F := a.Ring →ₐ[k] (cycleAlgebra R).obj l) g' (MvPolynomial.X i))

/-- The functor on polynomial algebras of maps into the cycles of `R ⊗ Ω(Δ^•)`. -/
noncomputable def cyclePoints :
    (PolynomialAlgebraCat k)ᵒᵖ ⥤
      ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y where
  obj a := ⟨pointsSpace R a.unop, kanComplex_pointsSpace R a.unop⟩
  map f := ObjectProperty.homMk
    { app := fun _ => ↾fun g => g.comp f.unop }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem takesToPoint_cyclePoints :
    TakesToPoint (spacesOfFunctor (cyclePoints R)) ⟨0⟩ := by
  have : IsIso (toUnit (spaceAt (spacesOfFunctor (cyclePoints R)) ⟨0⟩)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨fun φ ψ _ => MvPolynomial.algHom_ext fun i => i.elim0,
      fun x => ⟨MvPolynomial.aeval fun i => i.elim0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  exact isHomotopyEquivalence_of_isIso _

theorem takesToProduct_cyclePoints (a b : PolynomialAlgebraCat k) :
    TakesToProduct (spacesOfFunctor (cyclePoints R)) (a.inl b) (a.inr b) := by
  rw [TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor]
  have : IsIso (lift ((cyclePoints R).map (a.inl b).op).hom
      ((cyclePoints R).map (a.inr b).op).hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact bijective_restrict ((cycleAlgebra R).obj d) a b
  exact @isHomotopyEquivalence_of_isIso _ _ _ this

variable {R} {S : CommDGAlgCat.{u} k}

/-- A simplex of maps `R ⊗ Ω(Δ^•) → S ⊗ Ω(Δ^•)` and a map of polynomial algebras give a simplex
of maps of spaces of points. -/
noncomputable def pointsMap {d : SimplexCategoryᵒᵖ}
    (φ : (sHom (tensorForms R) (tensorForms S)).obj d) {a b : (PolynomialAlgebraCat k)ᵒᵖ}
    (f : a ⟶ b) : (sHom ((cyclePoints R).obj a) ((cyclePoints S).obj b)).obj d :=
  show Functor.HomObj (pointsSpace R a.unop) (pointsSpace S b.unop) (coyoneda.obj (op d)) from
  { app := fun l θ => ↾fun g =>
      (CommDGAlgCat.degreeZeroCycles.map (φ.app l θ)).hom.comp (g.comp f.unop)
    naturality := fun {l l'} g θ => by
      apply ConcreteCategory.hom_ext
      intro x
      show (CommDGAlgCat.degreeZeroCycles.map (φ.app l' (θ ≫ g))).hom.comp
          ((((cycleAlgebra R).map g).hom.comp x).comp f.unop) =
        ((cycleAlgebra S).map g).hom.comp
          ((CommDGAlgCat.degreeZeroCycles.map (φ.app l θ)).hom.comp (x.comp f.unop))
      have key := congrArg (fun h => (CommDGAlgCat.degreeZeroCycles.map h).hom)
        (φ.naturality g θ)
      exact AlgHom.ext fun z => AlgHom.congr_fun key
        (DFunLike.coe (F := a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l) x
          (DFunLike.coe (F := b.unop.Ring →ₐ[k] a.unop.Ring) f.unop z)) }

variable (k)

/-- The objects of the simplicial category of semifree algebras. -/
abbrev SemifreeObj : Type (u + 1) :=
  (semifreeAlgebras k).Obj

/-- The simplicial functor on a thickened order given by a simplex of dg algebras and a chain of
polynomial algebras. -/
noncomputable def pairingFunctor {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (SemifreeObj k))
    (x : J ⥤ (PolynomialAlgebraCat k)ᵒᵖ) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J)
      (ObjectProperty.FullSubcategory (SSet.KanComplex : ObjectProperty SSet.{u})) where
  obj i := (cyclePoints (S.obj i).1).obj (x.obj i.as)
  map i j :=
    { app := fun d => ↾fun (σ : ComposableArrows (i ⟶ j) d.unop.len) =>
        pointsMap ((S.map i j).app d σ).1
          (x.map (homOfLE (SimplicialThickening.Path.le (σ.obj 0))))
      naturality := fun d d' g => by
        ext σ
        have h := NatTrans.naturality_apply (S.map i j) g σ
        show pointsMap ((S.map i j).app d' ((i ⟶[SSet] j).map g σ)).1 _ = _
        rw [h]
        rfl }
  map_id i := by
    apply (SSet.unitHomEquiv _).injective
    show pointsMap ((S.map i i).app (op ⦋0⦌) ((eId SSet i).app (op ⦋0⦌) PUnit.unit)).1 _ = _
    have h := congrArg (fun t => (SSet.unitHomEquiv _ t)) (S.map_id i)
    refine Eq.trans (congrArg₂ (fun φ f => pointsMap φ f) (congrArg Subtype.val h)
      (show x.map (homOfLE le_rfl) = 𝟙 (x.obj i.as) from x.map_id _)) ?_
    rfl
  map_comp i j l := by
    ext d ⟨σ, τ⟩
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
    have hjl : j.as ≤ l.as := SimplicialThickening.Path.le (τ.obj 0)
    show pointsMap ((S.map i l).app d ((eComp SSet i j l).app d (σ, τ))).1
      (x.map (homOfLE (hij.trans hjl))) = (sHomComp _ _ _).app d
        (pointsMap ((S.map i j).app d σ).1 (x.map (homOfLE hij)),
          pointsMap ((S.map j l).app d τ).1 (x.map (homOfLE hjl)))
    have h := ConcreteCategory.congr_hom (congr_app (S.map_comp i j l) d)
      ((σ, τ) : ((i ⟶[SSet] j) ⊗ (j ⟶[SSet] l) : SSet.{u}).obj d)
    have hx : x.map (homOfLE (hij.trans hjl)) = x.map (homOfLE hij) ≫ x.map (homOfLE hjl) := by
      rw [← x.map_comp]; rfl
    refine Eq.trans (congrArg₂ (fun φ f => pointsMap φ f) (congrArg Subtype.val h) hx) ?_
    rfl

/-- The pairing of a simplex of dg algebras and a chain of polynomial algebras. -/
noncomputable def pairing :
    opIndex (PolynomialAlgebraCat k) ⊗ DGAlgebra k ⟶ SSet.infinityCategoryOfSpaces.{u} where
  app d := ↾fun (y : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len ×
      EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
        (SemifreeObj k)) =>
    pairingFunctor k y.2 (CoherentNerve.down.{u} _ ⋙ y.1 ⋙ AsSmall.down)
  naturality d d' g := by
    ext ⟨x, S⟩
    exact EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans rfl)

/-- The restricted Yoneda functor, into all functors on polynomial algebras. -/
noncomputable def toPresheaves :
    DGAlgebra k ⟶ (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
  curry (pairing k)

variable {k}

/-- The restricted Yoneda functor takes an algebra to its functor of points. -/
theorem toPresheaves_vertex (v : (DGAlgebra k) _⦋0⦌) :
    SSet.homOfVertex ((toPresheaves k).app _ v) =
      spacesOfFunctor (cyclePoints ((v : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin 1))) (SemifreeObj k)).obj ⟨⟨0⟩⟩).1) := by
  have h : (toPresheaves k).app _ v = SSet.diagramVertex
      (lift (𝟙 _) (SSet.const v) ≫ pairing k) := by
    rw [SSet.diagramVertex]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, toPresheaves,
      ← curry_natural_left]
    congr 1
  rw [h, SSet.homOfVertex_diagramVertex_eq]
  ext d y
  refine EnrichedFunctor.ext _ (fun i => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext e σ
  let w : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) (SemifreeObj k) := v
  let i₀ : SimplicialThickening (ULift.{u} (Fin 1)) := ⟨⟨0⟩⟩
  have hp : ∀ p : i₀ ⟶ i₀, p = 𝟙 i₀ := fun p => by
    ext t
    obtain rfl : t = ⟨0⟩ := Subsingleton.elim _ _
    exact ⟨fun _ => SimplicialThickening.Path.left (𝟙 i₀),
      fun _ => p.left⟩
  have hv : ∀ τ, (w.map i₀ i₀).app e τ = CoherentNerve.constSimplex
      (P := w.obj i₀) (Q := w.obj i₀) (𝟙 _) e := fun τ => by
    rw [CoherentNerve.map_app_eq_constSimplex w (𝟙 _) hp e τ]
    exact congrArg (fun f => CoherentNerve.constSimplex f e) ((CoherentNerve.underlying w).map_id _)
  exact (congrArg (fun φ => pointsMap φ _) (congrArg Subtype.val (hv _))).trans rfl

variable (k)

/-- The restricted Yoneda functor from semifree commutative dg algebras to animated algebras: an
algebra `R` goes to the functor that takes `k[x₁, …, xₙ]` to the space whose `m`-simplices are
the `n`-tuples of degree-zero cycles of `R ⊗ Ω(Δᵐ)`, that is, the maps from the polynomial
algebra to `R` in the infinity-category of dg algebras.

See more: lurie-sag, Proposition 25.1.2.2
Convention: for k containing ℚ this is an equivalence of infinity-categories, which is a theorem and no part of the definition. -/
noncomputable def toAnimated : DGAlgebra k ⟶ animatedAlgebras k :=
  SSet.Subcomplex.lift (toPresheaves k) (by
    rintro d _ ⟨y, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    show IsProductPreservingAlgebra k _
    rw [toPresheaves_vertex]
    exact ⟨takesToPoint_cyclePoints _, takesToProduct_cyclePoints _⟩)

end DerivedGeometry
