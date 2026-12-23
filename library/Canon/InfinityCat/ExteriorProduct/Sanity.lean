/-
Tests of exterior products of monoidal functors.
-/
import Canon.InfinityCat.ExteriorProduct
import Canon.InfinityCat.MonoidalFunctorModule.Sanity
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Balance
import Canon.Lemmas.FurtherTheory.FunctorBar.FibreProduct
import Canon.Lemmas.FurtherTheory.FunctorBar.Levels
import Canon.Lemmas.FurtherTheory.InfinityCat.MonoidHomNerve
import Canon.Lemmas.FurtherTheory.InfinityCat.OrderedUnit
import Canon.Lemmas.FurtherTheory.InfinityCat.SquareRectification
import Canon.Lemmas.InfinityCat.CoCartesianFibreProduct
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.FurtherNotions.ExternalProduct.Comparison

/-!
# Tests of exterior products of monoidal functors

Every commutative square of monoidal functors to a monoidal infinity-category has an exterior
product, unique up to natural equivalence: the objects of the bar construction with a square on
their images and a tensor product of its entries are trivially fibred over the objects.  On pairs
`(b, c)` it is `hB b ⊗ hC c`, for every tensor product of the monoidal infinity-category, and it
inverts the edges that multiply neighbouring entries, those coCartesian over the base.

In the monoidal infinity-category of a monoid a square of the exterior product with sides
starting at `x` and `y` exists and has the value `x * y`, so an exterior product multiplies, in
this order, and a constant map is none.  For a homomorphism `φ : K ⟶ M` every object of the bar
construction has a square on its sides and the map `(x, a₁, …, aₙ, y) ↦ x φ(a₁) ⋯ φ(aₙ) y` is the
one exterior product.  Over the point the one map is an exterior product, and in the monoidal
category of an ordered monoid a constant map at another object than the unit is none, even
one below the unit.  Nor is there one for a functor that is only lax monoidal, such as an algebra
other than the unit as a functor from the point.

Of two monoidal functors the bar construction `B ×_A C` is the fibre product of tensored
infinity-categories, is coCartesian over the base and is `B × Aⁿ × C` over `[n]`.  Every fibre
product `M ×_A N` of tensored infinity-categories is equivalent to the bar construction of two maps.
For homomorphisms `φ, ψ : K ⟶ M` the objects of `B ×_A C` over `[n]` are in bijection with
`M × Kⁿ × M`: the family `(x, a₁, …, aₙ, y)` is read as `(x, φ a)` on the right and `(ψ a, y)` on
the left.  A square of monoidal functors that commutes up to natural equivalence is equivalent to
one that commutes strictly.

For two maps of prestacks to a third one, the external product of sheaves on their sources is the
exterior product of the square of pullbacks to the fibre product.
-/

namespace InfinityCat.ExteriorProductSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open MonoidNerve

/-- The edge of the outer arrow at `[n]` is given by the first and the last vertex. -/
theorem ihomEdge_outerArrow (x : (DeltaN.{u} 1)ᵒᵖ) :
    ihomEdge ((NDelta.outerArrow.{u}).app _ (nerveEquiv.symm x)) =
      ComposableArrows.mk₁ ((NatTrans.op DeltaN.outerInterval.{u}).app x) :=
  ihomEdge_curry_nerveHomotopy _ x

/-- The outer arrows end at `[1]`. -/
theorem outerArrow_arrowEnd_one :
    NDelta.outerArrow.{u} ≫ arrowEnd _ 1 = SSet.const (NDelta.corolla 1) := by
  rw [NDelta.outerArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  refine (ι₁_nerveHomotopy _).trans ?_
  exact nerveMap_const (op (DeltaN.corolla.{u} 1))

/-- The values of the squares lie in the underlying infinity-category. -/
theorem value_comp {E : SSet.{u}} (qE : E ⟶ NDelta.{u} 1) :
    exteriorSquares.value qE ≫ qE = SSet.const (NDelta.corolla 1) := by
  have h : pullback.fst _ _ ≫ (coCartesianArrows qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      (pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫
        rightSelfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.outerArrow := by
    have := (pullback.condition : pullback.fst _ _ ≫ _ = (pullback.snd _ _ :
      exteriorSquares qE ⟶ _) ≫ _) =≫ snd _ _
    simpa only [Category.assoc, lift_snd] using this
  rw [exteriorSquares.value, Category.assoc, Category.assoc, ← map_arrowEnd,
    reassoc_of% h, outerArrow_arrowEnd_one, comp_const, comp_const]

section Monoidal

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E}

/-- The outer arrows start at the interval with two further vertices. -/
theorem outerArrow_arrowEnd_zero :
    NDelta.outerArrow.{u} ≫ arrowEnd _ 0 = NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked.{u} := by
  rw [NDelta.outerArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact (ι₀_nerveHomotopy _).trans rfl

/-- **Over a monoidal infinity-category no object of the bar construction is left out**: the
objects together with a square on their images and a tensor product of its entries are trivially
fibred over the objects, so that square and tensor product exist and are unique up to a contractible
choice. -/
theorem trivialFibrations_fst (hE : IsDeltaMonoidal 1 qE) (hhB : IsMonoidalFunctor qB qE hB)
    (hhC : IsMonoidalFunctor qC qE hC) (hfg : f ≫ hB = g ≫ hC) :
    trivialFibrations
      (pullback.fst (functorBar.sides qB qC f g hB hC) (exteriorSquares.sides qE)) :=
  FurtherTheory.ExteriorProduct.trivialFibrations_bar hE outerArrow_arrowEnd_zero hhB hhC hfg

/-- **An exterior product exists** for every commutative square of monoidal functors to a monoidal
infinity-category. -/
theorem exists_isExteriorProduct (hE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (hhB : IsMonoidalFunctor qB qE hB)
    (hhC : IsMonoidalFunctor qC qE hC) (hfg : f ≫ hB = g ≫ hC) :
    ∃ P, IsExteriorProduct qB qC qE f g hB hC p P := by
  obtain ⟨P, hP⟩ := FurtherTheory.ExteriorProduct.exists_value hE.isCoCartesianFibration
    (trivialFibrations_fst hE hhB hhC hfg) (value_comp qE)
  exact ⟨P, hf, hg, hhB, hhC, hfg, (hP P).2 (areNaturallyEquivalent_refl P)⟩

/-- **Exterior products are unique**: in a monoidal infinity-category the exterior products are the
maps naturally equivalent to one of them. -/
theorem isExteriorProduct_iff (hE : IsDeltaMonoidal 1 qE)
    {P P' : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P) :
    IsExteriorProduct qB qC qE f g hB hC p P' ↔ AreNaturallyEquivalent P P' := by
  have := hE.isCoCartesianFibration.1
  have := quasicategory_fibre qE (NDelta.corolla 1)
  obtain ⟨hf, hg, hhB, hhC, hfg, h⟩ := hP
  obtain ⟨P₀, hP₀⟩ := FurtherTheory.ExteriorProduct.exists_value hE.isCoCartesianFibration
    (trivialFibrations_fst hE hhB hhC hfg) (value_comp qE)
  exact ⟨fun h' => ((hP₀ P).1 h).symm.trans ((hP₀ P').1 h'.2.2.2.2.2),
    fun h' => ⟨hf, hg, hhB, hhC, hfg, (hP₀ P').2 (((hP₀ P).1 h).trans h')⟩⟩

/-- The family `(b, f a₁, …, f aₙ)` of `B` in an object `(b, a₁, …, aₙ, c)` of the bar
construction. -/
noncomputable abbrev firstFamily (qB : B ⟶ NDelta.{u} 1) (qC : C ⟶ NDelta.{u} 1) (f : A ⟶ B)
    (g : A ⟶ C) : functorBar qB qC f g ⟶ B :=
  pullback.fst _ _ ≫ rightModuleOfFunctor.source qB f

/-- The family `(g a₁, …, g aₙ, c)` of `C` in an object `(b, a₁, …, aₙ, c)` of the bar
construction. -/
noncomputable abbrev lastFamily (qB : B ⟶ NDelta.{u} 1) (qC : C ⟶ NDelta.{u} 1) (f : A ⟶ B)
    (g : A ⟶ C) : functorBar qB qC f g ⟶ C :=
  pullback.snd _ _ ≫ leftModuleOfFunctor.source qC g

/-- The sides of an object of the bar construction start at the images of its two families. -/
theorem sides_start (qB : B ⟶ NDelta.{u} 1) (qC : C ⟶ NDelta.{u} 1) (f : A ⟶ B) (g : A ⟶ C)
    (hB : B ⟶ E) (hC : C ⟶ E) :
    functorBar.sides qB qC f g hB hC ≫ (arrowEnd E 0 ⊗ₘ arrowEnd E 0) =
      CartesianMonoidalCategory.lift (firstFamily qB qC f g ≫ hB) (lastFamily qB qC f g ≫ hC) := by
  rw [functorBar.sides, lift_map, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    map_arrowEnd, map_arrowEnd]
  rfl

/-- **The exterior product of a pair is the tensor product of its images**: on a family of pairs
`(b, c)`, of objects of the bar construction over `[0]`, an exterior product is `hB b ⊗ hC c`, for
every tensor product of `E`. -/
theorem value_pair {T : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hT : IsMonoidalProduct qE T)
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P) {K : SSet.{u}} (k : K ⟶ functorBar qB qC f g)
    (hk : k ≫ barToBase p _ _ = SSet.const (NDelta.pt fun _ => ⦋0⦌))
    {b c : K ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hb : b ≫ (deltaUnderlying 1 qE).ι = k ≫ firstFamily qB qC f g ≫ hB)
    (hc : c ≫ (deltaUnderlying 1 qE).ι = k ≫ lastFamily qB qC f g ≫ hC) :
    AreNaturallyEquivalent (CartesianMonoidalCategory.lift b c ≫ T) (k ≫ P) :=
  FurtherTheory.ExteriorProduct.areNaturallyEquivalent_value hT outerArrow_arrowEnd_zero
    outerArrow_arrowEnd_one
    ((ihomEdge_outerArrow _).trans (congrArg (fun φ => ComposableArrows.mk₁ φ)
      (congrArg Quiver.Hom.op (funext fun k => by ext i : 3; fin_cases i <;> rfl))))
    hP.1.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2 k hk
    (hb.trans (congrArg (k ≫ ·) (Category.assoc _ _ _)))
    (hc.trans (congrArg (k ≫ ·) (Category.assoc _ _ _)))

/-- **An exterior product is balanced**: it carries the edges of the bar construction that are
coCartesian over the base, which multiply neighbouring entries, to invertible edges. -/
theorem isInvertibleEdge_app (hE : IsDeltaMonoidal 1 qE) (hp : IsCoCartesianFibration p)
    (hqB : IsCoCartesianFibration qB) (hqC : IsCoCartesianFibration qC)
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P) {e : functorBar qB qC f g _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) e) :
    IsInvertibleEdge (Edge.mk' (P.app _ e)) := by
  obtain ⟨hf, hg, hhB, hhC, hfg, h⟩ := hP
  exact FurtherTheory.ExteriorProduct.isInvertibleEdge_app_of_value hE outerArrow_arrowEnd_zero
    outerArrow_arrowEnd_one hp hqB hqC hf hg hhB hhC hfg h he

end Monoidal

/-- An object of the action on itself from the left with a given marked family. -/
theorem exists_selfTensored_object {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1}
    (hE : IsCoCartesianFibration qE) (t : (NDelta.{u} 1) _⦋0⦌) (v : E _⦋0⦌)
    (hv : qE.app _ v = (NDelta.addMarked.{u}).app _ t) :
    ∃ x, (selfTensored.toBase qE).app _ x = t ∧ (selfTensored.source qE).app _ x = v := by
  obtain ⟨σ, -, h₁, h₂⟩ := selfTensored.exists_extension hE
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _)
    (yonedaEquiv.symm t) (yonedaEquiv.symm v) (Subcomplex.isInitialBot.hom_ext _ _)
    (by rw [yonedaEquiv_symm_comp, hv]
        exact (yonedaEquiv_symm_comp t (NDelta.addMarked.{u})).symm)
    (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨yonedaEquiv σ, by rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply],
    by rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]⟩

/-- The same for the action from the right. -/
theorem exists_rightSelfTensored_object {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1}
    (hE : IsCoCartesianFibration qE) (t : (NDelta.{u} 1) _⦋0⦌) (v : E _⦋0⦌)
    (hv : qE.app _ v = (NDelta.addMarkedFirst.{u}).app _ t) :
    ∃ x, (rightSelfTensored.toBase qE).app _ x = t ∧
      (rightSelfTensored.source qE).app _ x = v := by
  obtain ⟨σ, -, h₁, h₂⟩ := rightSelfTensored.exists_extension hE
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _)
    (yonedaEquiv.symm t) (yonedaEquiv.symm v) (Subcomplex.isInitialBot.hom_ext _ _)
    (by rw [yonedaEquiv_symm_comp, hv]
        exact (yonedaEquiv_symm_comp t (NDelta.addMarkedFirst.{u})).symm)
    (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨yonedaEquiv σ, by rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply],
    by rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]⟩

/-- A square lies over an interval. -/
noncomputable abbrev squareBase {E : SSet.{u}} (qE : E ⟶ NDelta.{u} 1) :
    exteriorSquares qE ⟶ NDelta.{u} 1 :=
  pullback.snd _ _ ≫ rightSelfTensored.toBase (selfTensored.toBase qE)

/-- The top family of a square: all its entries. -/
noncomputable abbrev squareTop {E : SSet.{u}} (qE : E ⟶ NDelta.{u} 1) : exteriorSquares qE ⟶ E :=
  pullback.snd _ _ ≫ rightSelfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE

/-- A square over `[n]` with a given top family exists in any coCartesian fibration. -/
theorem exists_square_of {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1} (hp : IsCoCartesianFibration qE)
    {n : ℕ} {v : E _⦋0⦌} (hv : qE.app _ v = NDelta.pt (fun _ => ⦋n + 2⦌)) :
    ∃ s : exteriorSquares qE _⦋0⦌,
      (squareBase qE).app _ s = NDelta.pt (fun _ => ⦋n⦌) ∧ (squareTop qE).app _ s = v := by
  obtain ⟨a, ha, ha'⟩ := exists_selfTensored_object hp (NDelta.pt fun _ => ⦋n + 1⦌)
    v (hv.trans
      (nerveMap_app_mk₀ DeltaN.addMarked.{u}.op (op (DeltaN.of fun _ => ⦋n + 1⦌))).symm)
  obtain ⟨t, ht, ht'⟩ := exists_rightSelfTensored_object
    (selfTensored.isCoCartesianFibration_toBase hp) (NDelta.pt fun _ => ⦋n⦌) a
    (ha.trans (nerveMap_app_mk₀ DeltaN.addMarkedFirst.{u}.op (op (DeltaN.of fun _ => ⦋n⦌))).symm)
  obtain ⟨e, he, he', hec⟩ := hp.2 v
    (ihomEdge ((NDelta.outerArrow.{u}).app _ (NDelta.pt fun _ => ⦋n⦌))) (by
      rw [hv]
      refine (congrArg _ (ihomEdge_outerArrow (op (DeltaN.of fun _ => ⦋n⦌)))).trans ?_
      exact ComposableArrows.ext₀ rfl)
  obtain ⟨w, rfl⟩ := exists_ihomEdge_eq e
  have hmem : w ∈ (coCartesianArrows qE).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 hec
  obtain ⟨s, hs, hs'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    ((coCartesianArrows qE).ι ≫ CartesianMonoidalCategory.lift (arrowEnd _ 0)
      ((ihom (Δ[1] : SSet.{u})).map qE))
    (CartesianMonoidalCategory.lift
      (rightSelfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
      (rightSelfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.outerArrow)))
    (Δ := op ⦋0⦌) ⟨w, hmem⟩ t (Prod.ext
      (((ihomEdge_δ_one_eq w).symm.trans he).trans
        (ha'.symm.trans (congrArg _ ht'.symm)))
      ((ihomEdge_injective ((ihomEdge_map_app _ _).trans he')).trans
        (congrArg ((NDelta.outerArrow.{u}).app _) ht.symm)))
  exact ⟨s, (congrArg _ hs').trans ht, (congrArg (fun t => (selfTensored.source qE).app _
    ((rightSelfTensored.source (selfTensored.toBase qE)).app _ t)) hs').trans
      ((congrArg _ ht').trans ha')⟩

variable (M : Type u) [Monoid M]

/-- A square over `[n]` with a given top family exists. -/
theorem exists_square {n : ℕ} (z : Fin (n + 2) → M) :
    ∃ s : exteriorSquares (proj M) _⦋0⦌,
      (squareBase (proj M)).app _ s = NDelta.pt (fun _ => ⦋n⦌) ∧
        (squareTop (proj M)).app _ s = vertex M z :=
  exists_square_of (isDeltaMonoidal_proj M).isCoCartesianFibration (proj_vertex M z)

variable {M} in
/-- The family at which the first side of a square starts. -/
noncomputable abbrev firstStart (s : exteriorSquares (proj M) _⦋0⦌) :
    nerve (barFunctor.{u} M).Elements _⦋0⦌ :=
  (arrowEnd _ 0).app _ ((exteriorSquares.sides (proj M)).app _ s).1

variable {M} in
/-- The family at which the second side of a square starts. -/
noncomputable abbrev lastStart (s : exteriorSquares (proj M) _⦋0⦌) :
    nerve (barFunctor.{u} M).Elements _⦋0⦌ :=
  (arrowEnd _ 0).app _ ((exteriorSquares.sides (proj M)).app _ s).2

/-- The ends of a square over `[n]` with top family `z`. -/
theorem ends_of_top {n : ℕ} (s : exteriorSquares (proj M) _⦋0⦌)
    (hs : (squareBase (proj M)).app _ s = NDelta.pt (fun _ => ⦋n⦌)) :
    ∃ z : Fin (n + 2) → M, (squareTop (proj M)).app _ s = vertex M z ∧
      firstStart s = vertex M (fun i => z i.castSucc) ∧
      lastStart s = vertex M (fun i => z i.succ) ∧
      (exteriorSquares.value (proj M)).app _ s = (object M (segProd z 0 (n + 2))).1 := by
  let t := (pullback.snd _ _ : exteriorSquares (proj M) ⟶ _).app _ s
  let ε := (pullback.fst _ _ : exteriorSquares (proj M) ⟶ _).app _ s
  have hc := congrArg (fun φ => φ.app (op ⦋0⦌) s) (pullback.condition :
    (pullback.fst _ _ : exteriorSquares (proj M) ⟶ _) ≫ _ = pullback.snd _ _ ≫ _)
  have htop : (selfTensored.source (proj M)).app _
      ((rightSelfTensored.source (selfTensored.toBase (proj M))).app _ t) =
      (arrowEnd _ 0).app _ ε.1 := (congrArg Prod.fst hc).symm
  have hbase : ((ihom (Δ[1] : SSet.{u})).map (proj M)).app _ ε.1 =
      (NDelta.outerArrow.{u}).app _ (NDelta.pt (fun _ => ⦋n⦌)) :=
    (congrArg Prod.snd hc).trans (congrArg ((NDelta.outerArrow.{u}).app _) hs)
  let φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
    SimplexCategory.mkOfLe 0 (Fin.last (n + 2)) (Fin.zero_le _)
  have hp : (proj M).app _ (ihomEdge ε.1) = ComposableArrows.mk₁ (opHom.{u} φ) := by
    rw [← ihomEdge_map_app, hbase]
    refine (ihomEdge_outerArrow (op (DeltaN.of fun _ => ⦋n⦌))).trans ?_
    refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun _ => ?_))
    ext i : 3
    fin_cases i <;> rfl
  have hv : (proj M).app _ ((arrowEnd _ 0).app _ ε.1) = NDelta.pt (fun _ => ⦋n + 2⦌) := by
    refine (congrArg _ (ihomEdge_δ_one_eq ε.1).symm).trans ?_
    refine (δ_naturality_apply (proj M) 1 _).trans ?_
    rw [hp]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨z, hz⟩ := exists_eq_vertex M hv
  obtain ⟨h₁, h₂⟩ := rightSelfTensored_target M t hs (htop.trans hz)
  refine ⟨z, htop.trans hz, ?_, h₂, ?_⟩
  · exact (congrArg (fun φ => φ.app (op ⦋0⦌) t.1)
      (map_arrowEnd (selfTensored.toOperad (proj M)) 0)).trans h₁
  · refine ((ihomEdge_δ_zero_eq ε.1).symm.trans ?_).trans
      (MonoidNerve.vertex_one M (barMap φ.toOrderHom z))
    exact edge_target M φ ((ihomEdge_δ_one_eq ε.1).trans hz) hp

/-- The first side of a square lies over the edge that forgets the first vertex. -/
theorem sides_comp {E : SSet.{u}} (qE : E ⟶ NDelta.{u} 1) :
    exteriorSquares.sides qE ≫ fst _ _ ≫ (ihom (Δ[1] : SSet.{u})).map qE =
        squareBase qE ≫ NDelta.markedFirstArrow ∧
      exteriorSquares.sides qE ≫ snd _ _ ≫ (ihom (Δ[1] : SSet.{u})).map qE =
        squareBase qE ≫ NDelta.markedArrow := by
  constructor
  · rw [exteriorSquares.sides, Category.assoc, lift_fst_assoc, Category.assoc,
      ← Functor.map_comp, squareBase, Category.assoc, ← rightSelfTensored.ι_map]
    rfl
  · rw [exteriorSquares.sides, Category.assoc, lift_snd_assoc, Category.assoc,
      selfTensored.ι_map]
    rw [squareBase, Category.assoc]
    exact congrArg (pullback.snd _ _ ≫ ·) (Category.assoc _ _ _).symm

/-- The vertices over `[n + 1]` come from the vertices over `[n]` only. -/
theorem eq_pt_zero {t : (NDelta.{u} 1) _⦋0⦌}
    (h : (NDelta.addMarkedFirst.{u}).app _ t = NDelta.pt (fun _ => ⦋1⦌)) :
    t = NDelta.pt (fun _ => ⦋0⦌) := by
  obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective t
  have h₁ : DeltaN.addMarkedFirst.op.obj (op (ULift.up I)) = op (DeltaN.of fun _ => ⦋1⦌) :=
    nerveEquiv.symm.injective ((nerveMap_app_mk₀ DeltaN.addMarkedFirst.{u}.op _).symm.trans h)
  refine congrArg (fun J => nerveEquiv.symm (op (DeltaN.of J))) (funext fun k => ?_)
  exact SimplexCategory.ext (Nat.succ.inj
    (congrArg (fun Z : (DeltaN.{u} 1)ᵒᵖ => (Z.unop.shape k).len) h₁))

/-- A square whose first side starts in the underlying infinity-category lies over `[0]`. -/
theorem base_eq {x : M} (s : exteriorSquares (proj M) _⦋0⦌)
    (hx : firstStart s = (object M x).1) :
    (squareBase (proj M)).app _ s = NDelta.pt (fun _ => ⦋0⦌) := by
  refine eq_pt_zero ?_
  have h := congrArg (fun φ => (arrowEnd _ 0).app _ (φ.app (op ⦋0⦌) s)) (sides_comp (proj M)).1
  rw [← NDelta.markedFirstArrow_arrowEnd_zero]
  refine h.symm.trans ((congrArg (fun φ => φ.app (op ⦋0⦌)
    ((exteriorSquares.sides (proj M)).app _ s).1) (map_arrowEnd (proj M) 0)).trans ?_)
  rw [NatTrans.comp_app_apply]
  exact (congrArg ((proj M).app _) (hx.trans (MonoidNerve.vertex_one M fun _ => x).symm)).trans
    (proj_vertex M _)

/-- For any `x` and `y` there is a square whose sides start at `x` and `y`, and every such square
has the value `x * y`. -/
theorem square_value (x y : M) :
    (∃ s : exteriorSquares (proj M) _⦋0⦌,
      firstStart s = (object M x).1 ∧ lastStart s = (object M y).1 ∧
        (exteriorSquares.value (proj M)).app _ s = (object M (x * y)).1) ∧
    ∀ s : exteriorSquares (proj M) _⦋0⦌,
      firstStart s = (object M x).1 → lastStart s = (object M y).1 →
        (exteriorSquares.value (proj M)).app _ s = (object M (x * y)).1 := by
  have hv : ∀ (z : Fin 2 → M), segProd z 0 2 = z 0 * z 1 := fun z => by
    rw [← segProd_mul z (Nat.zero_le 1) (Nat.le_succ 1), segProd_succ z 0 (by omega),
      segProd_succ z 1 (by omega)]
    rfl
  constructor
  · obtain ⟨s, hs, hz⟩ := exists_square M (n := 0) ![x, y]
    obtain ⟨z, h₀, h₁, h₂, h₃⟩ := ends_of_top M s hs
    obtain rfl : z = ![x, y] := vertex_injective M (h₀.symm.trans hz)
    refine ⟨s, h₁.trans (MonoidNerve.vertex_one M _), h₂.trans (MonoidNerve.vertex_one M _), ?_⟩
    rw [h₃, hv]
    rfl
  · intro s hx hy
    obtain ⟨z, -, h₁, h₂, h₃⟩ := ends_of_top M s (base_eq M s hx)
    have e : ∀ {a b : M}, (object M a).1 = (object M b).1 → a = b := fun h =>
      (element_object M _).symm.trans
        ((congrArg (element M) (Subtype.ext h)).trans (element_object M _))
    rw [e (hx.symm.trans (h₁.trans (MonoidNerve.vertex_one M _))),
      e (hy.symm.trans (h₂.trans (MonoidNerve.vertex_one M _))), h₃, hv]
    rfl

/-- An arrow of the infinity-category of a monoid is determined by its start and its image in
the base. -/
theorem arrow_ext {v w : ((ihom (Δ[1] : SSet.{u})).obj (nerve (barFunctor.{u} M).Elements)) _⦋0⦌}
    (h₀ : (arrowEnd _ 0).app _ v = (arrowEnd _ 0).app _ w)
    (h : ((ihom (Δ[1] : SSet.{u})).map (proj M)).app _ v =
      ((ihom (Δ[1] : SSet.{u})).map (proj M)).app _ w) : v = w := by
  refine ihomEdge_injective (elements_simplex_ext _ _ _ ?_ ?_)
  · exact (ihomEdge_map_app (proj M) v).symm.trans
      ((congrArg ihomEdge h).trans (ihomEdge_map_app (proj M) w))
  · exact congrArg nerveEquiv
      (((ihomEdge_δ_one_eq v).trans h₀).trans (ihomEdge_δ_one_eq w).symm)

/-- The objects of the bar construction of a map to the monoid with itself, together with a square
on their sides. -/
noncomputable abbrev barSquares {A : SSet.{u}} (f : A ⟶ nerve (barFunctor.{u} M).Elements) :
    SSet.{u} :=
  pullback (functorBar.sides (proj M) (proj M) f f (𝟙 _) (𝟙 _)) (exteriorSquares.sides (proj M))

/-- The object of the bar construction that carries a square. -/
noncomputable abbrev barSquares.toBar {A : SSet.{u}} (f : A ⟶ nerve (barFunctor.{u} M).Elements) :
    barSquares M f ⟶ functorBar (proj M) (proj M) f f :=
  pullback.fst _ _

/-- The value of a square on an object of the bar construction. -/
noncomputable abbrev barSquares.value {A : SSet.{u}} (f : A ⟶ nerve (barFunctor.{u} M).Elements) :
    barSquares M f ⟶ nerve (barFunctor.{u} M).Elements :=
  pullback.snd _ _ ≫ exteriorSquares.value (proj M)

/-- An object of the bar construction of a map with itself that is given by `x` and `y` has a square
on its sides with the value `x * y`. -/
theorem exists_square_on {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {f : A ⟶ nerve (barFunctor.{u} M).Elements} (hf : f ≫ proj M = p)
    (b : functorBar (proj M) (proj M) f f _⦋0⦌) {x y : M}
    (hx : (firstFamily (proj M) (proj M) f f).app _ b = (object M x).1)
    (hy : (lastFamily (proj M) (proj M) f f).app _ b = (object M y).1) :
    ∃ w : barSquares M f _⦋0⦌, (barSquares.toBar M f).app _ w = b ∧
      (barSquares.value M f).app _ w = (object M (x * y)).1 := by
  let r := (pullback.fst _ _ : functorBar (proj M) (proj M) f f ⟶ _).app _ b
  let l := (pullback.snd _ _ : functorBar (proj M) (proj M) f f ⟶ _).app _ b
  obtain ⟨⟨s, hs₁, hs₂, hs₃⟩, -⟩ := square_value M x y
  have hbase := base_eq M s hs₁
  have hr := MonoidalFunctorModuleSanity.objects_right hf r
  have hl := MonoidalFunctorModuleSanity.objects_left hf l
  have ha : (leftModuleOfFunctor.toAlgebra (proj M) f).app _ l =
      (rightModuleOfFunctor.toAlgebra (proj M) f).app _ r :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) b) (pullback.condition :
      (pullback.fst _ _ : functorBar (proj M) (proj M) f f ⟶ _) ≫ _ = pullback.snd _ _ ≫ _)).symm
  have hr0 : p.app _ ((rightModuleOfFunctor.toAlgebra (proj M) f).app _ r) =
      NDelta.pt (fun _ => ⦋0⦌) := eq_pt_zero (hr.2.2.symm.trans
    ((congrArg _ (hx.trans (MonoidNerve.vertex_one M fun _ => x).symm)).trans (proj_vertex M _)))
  have hfp : ∀ a, (proj M).app _ (f.app (op ⦋0⦌) a) = p.app _ a := fun a =>
    congrArg (fun φ => φ.app (op ⦋0⦌) a) hf
  have e₁ : ((functorBar.sides (proj M) (proj M) f f (𝟙 _) (𝟙 _)).app _ b).1 =
      ((exteriorSquares.sides (proj M)).app _ s).1 := by
    change ((ihom (Δ[1] : SSet.{u})).map (𝟙 _)).app _
      ((rightModuleOfFunctor.arrow (proj M) f).app _ r) = _
    rw [CategoryTheory.Functor.map_id]
    refine arrow_ext M (hx.trans hs₁.symm) ?_
    refine Eq.trans ?_ (((congrArg (fun φ => φ.app (op ⦋0⦌) s) (sides_comp (proj M)).1)).trans
      (congrArg ((NDelta.markedFirstArrow.{u}).app _) hbase)).symm
    exact (((pullback.snd f (rightSelfTensored.toOperad (proj M))).app _ r).2.2).trans
      (congrArg ((NDelta.markedFirstArrow.{u}).app _)
        ((congrArg ((proj M).app _) hr.2.1).trans ((hfp _).trans hr0)))
  have e₂ : ((functorBar.sides (proj M) (proj M) f f (𝟙 _) (𝟙 _)).app _ b).2 =
      ((exteriorSquares.sides (proj M)).app _ s).2 := by
    change ((ihom (Δ[1] : SSet.{u})).map (𝟙 _)).app _
      ((leftModuleOfFunctor.arrow (proj M) f).app _ l) = _
    rw [CategoryTheory.Functor.map_id]
    refine arrow_ext M (hy.trans hs₂.symm) ?_
    refine Eq.trans ?_ (((congrArg (fun φ => φ.app (op ⦋0⦌) s) (sides_comp (proj M)).2)).trans
      (congrArg ((NDelta.markedArrow.{u}).app _) hbase)).symm
    exact (((pullback.snd f (selfTensored.toOperad (proj M))).app _ l).2.2).trans
      (congrArg ((NDelta.markedArrow.{u}).app _)
        ((congrArg ((proj M).app _) hl.2.1).trans ((hfp _).trans
          ((congrArg (p.app _) ha).trans hr0))))
  obtain ⟨w, hw₁, hw₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (functorBar.sides (proj M) (proj M) f f (𝟙 _) (𝟙 _)) (exteriorSquares.sides (proj M)))
    (Δ := op ⦋0⦌) b s (Prod.ext e₁ e₂)
  exact ⟨w, hw₁, (congrArg ((exteriorSquares.value (proj M)).app _) hw₂).trans hs₃⟩

/-- An exterior product of the monoid with itself takes an object of the bar construction that
is given by `x` and `y` to `x * y`. -/
theorem app_of_isExteriorProduct {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {f : A ⟶ nerve (barFunctor.{u} M).Elements}
    {P : functorBar (proj M) (proj M) f f ⟶ (deltaUnderlying 1 (proj M) : SSet.{u})}
    (hP : IsExteriorProduct (proj M) (proj M) (proj M) f f (𝟙 _) (𝟙 _) p P)
    (b : functorBar (proj M) (proj M) f f _⦋0⦌) {x y : M}
    (hx : (firstFamily (proj M) (proj M) f f).app _ b = (object M x).1)
    (hy : (lastFamily (proj M) (proj M) f f).app _ b = (object M y).1) :
    P.app _ b = object M (x * y) := by
  obtain ⟨w, rfl, hw⟩ := exists_square_on M hP.1.1 b hx hy
  exact Subtype.ext ((MonoidNerve.app_eq_of_areNaturallyEquivalent M hP.2.2.2.2.2 w).trans hw)

/-- The unit is a monoidal functor. -/
theorem isMonoidalFunctor_unitMap : IsMonoidalFunctor (𝟙 _) (proj M) (unitMap M) :=
  ⟨rfl, fun _ _ => isCoCartesianEdge_nerveMap_π _ _⟩

/-- The bar construction over the point has an object for each pair of elements. -/
theorem exists_bar_object (x y : M) :
    ∃ b : functorBar (proj M) (proj M) (unitMap M) (unitMap M) _⦋0⦌,
      (rightModuleOfFunctor.source (proj M) (unitMap M)).app _
        ((pullback.fst _ _ : functorBar (proj M) (proj M) (unitMap M) (unitMap M) ⟶ _).app _ b) =
          (object M x).1 ∧
      (leftModuleOfFunctor.source (proj M) (unitMap M)).app _
        ((pullback.snd _ _ : functorBar (proj M) (proj M) (unitMap M) (unitMap M) ⟶ _).app _ b) =
          (object M y).1 := by
  have hp := (isDeltaMonoidal_proj M).isCoCartesianFibration
  have huniq : ∀ {v : (nerve (barFunctor.{u} M).Elements) _⦋0⦌},
      (proj M).app _ v = NDelta.pt (fun _ => ⦋0⦌) →
        (unitMap M).app _ (NDelta.pt fun _ => ⦋0⦌) = v := by
    intro v hv
    obtain ⟨z, rfl⟩ := exists_eq_vertex M hv
    obtain ⟨z', hz'⟩ := exists_eq_vertex M (n := 0)
      (congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌))
        (isMonoidalFunctor_unitMap M).1)
    exact hz'.trans (congrArg (vertex M) (funext fun i => i.elim0))
  have h1 : ∀ a : M, (proj M).app _ (object M a).1 = NDelta.pt (fun _ => ⦋1⦌) := fun a =>
    (congrArg _ (MonoidNerve.vertex_one M fun _ => a).symm).trans (proj_vertex M _)
  obtain ⟨r, hr, hr'⟩ := exists_rightSelfTensored_object hp (NDelta.pt fun _ => ⦋0⦌)
    (object M x).1 ((h1 x).trans
      (nerveMap_app_mk₀ DeltaN.addMarkedFirst.{u}.op (op (DeltaN.of fun _ => ⦋0⦌))).symm)
  obtain ⟨l, hl, hl'⟩ := exists_selfTensored_object hp (NDelta.pt fun _ => ⦋0⦌)
    (object M y).1 ((h1 y).trans
      (nerveMap_app_mk₀ DeltaN.addMarked.{u}.op (op (DeltaN.of fun _ => ⦋0⦌))).symm)
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (unitMap M)
    (rightSelfTensored.toOperad (proj M))) (Δ := op ⦋0⦌) _ r (huniq hr)
  obtain ⟨l₁, hl₁, hl₁'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (unitMap M)
    (selfTensored.toOperad (proj M))) (Δ := op ⦋0⦌) _ l (huniq hl)
  obtain ⟨b, hb, hb'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (rightModuleOfFunctor.toAlgebra (proj M) (unitMap M))
    (leftModuleOfFunctor.toAlgebra (proj M) (unitMap M))) (Δ := op ⦋0⦌) r₁ l₁
      (hr₁.trans hl₁.symm)
  exact ⟨b, (congrArg _ hb).trans ((congrArg _ hr₁').trans hr'),
    (congrArg _ hb').trans ((congrArg _ hl₁').trans hl')⟩

/-- A square lies on the pair `(x, y)`, an object of the bar construction over the point. -/
def IsSquareOn (w : barSquares M (unitMap M) _⦋0⦌) (x y : M) : Prop :=
  (barSquares.toBar M (unitMap M) ≫ firstFamily _ _ _ _).app _ w = (object M x).1 ∧
    (barSquares.toBar M (unitMap M) ≫ lastFamily _ _ _ _).app _ w = (object M y).1

/-- **Squares multiply in the order of their sides.**  On any pair `(x, y)` of the bar construction
over the point there is a square, and every such square has the value `x * y`. -/
theorem value_monoid (x y : M) :
    (∃ w, IsSquareOn M w x y) ∧ ∀ w, IsSquareOn M w x y →
      (barSquares.value M (unitMap M)).app _ w = (object M (x * y)).1 := by
  refine ⟨?_, fun w ⟨hx, hy⟩ => ?_⟩
  · obtain ⟨b, hx, hy⟩ := exists_bar_object M x y
    obtain ⟨w, rfl, -⟩ := exists_square_on M (isMonoidalFunctor_unitMap M).1 b hx hy
    exact ⟨w, hx, hy⟩
  · have h : (functorBar.sides (proj M) (proj M) (unitMap M) (unitMap M) (𝟙 _) (𝟙 _)).app _
        ((barSquares.toBar M (unitMap M)).app _ w) = (exteriorSquares.sides (proj M)).app _
          ((pullback.snd (functorBar.sides _ _ _ _ _ _) _).app _ w) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) w) (pullback.condition (f := functorBar.sides (proj M)
        (proj M) (unitMap M) (unitMap M) (𝟙 _) (𝟙 _)) (g := exteriorSquares.sides (proj M)))
    have h₀ := congrArg (fun φ => φ.app (op ⦋0⦌) ((barSquares.toBar M (unitMap M)).app _ w))
      (sides_start (proj M) (proj M) (unitMap M) (unitMap M) (𝟙 _) (𝟙 _))
    have h₁ : (arrowEnd _ 0).app _ ((functorBar.sides (proj M) (proj M) (unitMap M) (unitMap M)
        (𝟙 _) (𝟙 _)).app _ ((barSquares.toBar M (unitMap M)).app _ w)).1 = (object M x).1 :=
      (congrArg Prod.fst h₀).trans hx
    have h₂ : (arrowEnd _ 0).app _ ((functorBar.sides (proj M) (proj M) (unitMap M) (unitMap M)
        (𝟙 _) (𝟙 _)).app _ ((barSquares.toBar M (unitMap M)).app _ w)).2 = (object M y).1 :=
      (congrArg Prod.snd h₀).trans hy
    rw [h] at h₁ h₂
    exact (square_value M x y).2 _ h₁ h₂

/-- **A map that is not an exterior product.**  For a nontrivial monoid the constant map at the
unit object is not an exterior product of the monoid with itself over the point, though all maps
are monoidal functors. -/
theorem not_isExteriorProduct_const (x : M) (hx : x ≠ 1) :
    IsMonoidalFunctor (𝟙 _) (proj M) (unitMap M) ∧
      ¬ IsExteriorProduct (proj M) (proj M) (proj M) (unitMap M) (unitMap M) (𝟙 _) (𝟙 _)
        (𝟙 _) (SSet.const (object M 1)) := by
  refine ⟨isMonoidalFunctor_unitMap M, fun h => hx ?_⟩
  obtain ⟨b, hb₁, hb₂⟩ := exists_bar_object M x 1
  have := congrArg (element M) (app_of_isExteriorProduct M h b hb₁ hb₂)
  rw [SSet.const_app, element_object, mul_one] at this
  exact ((element_object M 1).symm.trans this).symm

section BarConstruction

open FurtherTheory

variable {K : Type u} [Monoid K] (φ ψ : K →* M)

/-- The start of the first side of an object of the bar construction of two homomorphisms. -/
noncomputable abbrev rightStart
    (b : functorBar (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map ψ) _⦋0⦌) :
    (nerve (barFunctor.{u} M).Elements) _⦋0⦌ :=
  (arrowEnd _ 0).app _ ((functorBar.sides (proj M) (proj M) (MonoidHomNerve.map φ)
    (MonoidHomNerve.map ψ) (𝟙 _) (𝟙 _)).app _ b).1

/-- The start of the second side of an object of the bar construction of two homomorphisms. -/
noncomputable abbrev leftStart
    (b : functorBar (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map ψ) _⦋0⦌) :
    (nerve (barFunctor.{u} M).Elements) _⦋0⦌ :=
  (arrowEnd _ 0).app _ ((functorBar.sides (proj M) (proj M) (MonoidHomNerve.map φ)
    (MonoidHomNerve.map ψ) (𝟙 _) (𝟙 _)).app _ b).2

/-- An object of the action on itself from the right leaves out the first entry of its marked
family. -/
theorem right_target {n : ℕ} (x : (rightSelfTensored (proj M) : SSet.{u}) _⦋0⦌)
    {z : Fin (n + 1) → M}
    (hx : (rightSelfTensored.toBase (proj M)).app _ x = NDelta.pt (fun _ => ⦋n⦌))
    (hz : (rightSelfTensored.source (proj M)).app _ x = vertex M z) :
    (rightSelfTensored.toOperad (proj M)).app _ x = vertex M (fun i => z i.succ) := by
  have hp : (proj M).app _ (ihomEdge x.1) = ComposableArrows.mk₁
      (opHom.{u} (SimplexCategory.δ (0 : Fin (n + 2)))) := by
    rw [← ihomEdge_map_app, show ((ihom (Δ[1] : SSet.{u})).map (proj M)).app _ x.1 =
      (NDelta.markedFirstArrow.{u}).app _ ((rightSelfTensored.toBase (proj M)).app _ x) from x.2.2,
      hx]
    exact ihomEdge_curry_nerveHomotopy _ _
  rw [← barMap_δ_zero M z]
  exact (ihomEdge_δ_zero_eq x.1).symm.trans
    (edge_target M _ ((ihomEdge_δ_one_eq x.1).trans hz) hp)

/-- An object of `M` as tensored over `K` from the right, over `[n]`, is a family `(x, φ a)`. -/
theorem right_source_eq (r : (rightModuleOfFunctor (proj M) (MonoidHomNerve.map φ)) _⦋0⦌)
    {n : ℕ} {a : Fin n → K}
    (ha : (rightModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ)).app _ r = vertex K a) :
    ∃ x : M, (rightModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)).app _ r =
      vertex M (Fin.cons x (φ ∘ a) : Fin (n + 1) → M) := by
  let r' := (pullback.snd (MonoidHomNerve.map φ) (rightSelfTensored.toOperad (proj M))).app _ r
  have hr : (rightSelfTensored.toOperad (proj M)).app _ r' = vertex M (φ ∘ a) :=
    (congrArg (fun θ => θ.app (op ⦋0⦌) r) (pullback.condition : (pullback.fst _ _ :
      rightModuleOfFunctor (proj M) (MonoidHomNerve.map φ) ⟶ _) ≫ _ =
        pullback.snd _ _ ≫ _).symm).trans
      ((congrArg ((MonoidHomNerve.map φ).app _) ha).trans (MonoidHomNerve.map_vertex φ a))
  have hbase : (rightSelfTensored.toBase (proj M)).app _ r' = NDelta.pt (fun _ => ⦋n⦌) :=
    (congrArg ((proj M).app _) hr).trans (proj_vertex M _)
  have hs : (proj M).app _ ((rightSelfTensored.source (proj M)).app _ r') =
      NDelta.pt (fun _ => ⦋n + 1⦌) :=
    (congrArg (fun θ => θ.app (op ⦋0⦌) r') rightSelfTensored.source_comp).trans
      ((congrArg ((NDelta.addMarkedFirst.{u}).app _) hbase).trans (nerveMap_app_mk₀ _ _))
  obtain ⟨z, hz⟩ := exists_eq_vertex M hs
  have h := vertex_injective M ((right_target M r' hbase hz).symm.trans hr)
  refine ⟨z 0, hz.trans (congrArg (vertex M) ?_)⟩
  rw [← h]
  exact (Fin.cons_self_tail z).symm

/-- An object of `M` as tensored over `K` from the left, over `[n]`, is a family `(ψ a, y)`. -/
theorem left_source_eq (l : (leftModuleOfFunctor (proj M) (MonoidHomNerve.map ψ)) _⦋0⦌)
    {n : ℕ} {a : Fin n → K}
    (ha : (leftModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map ψ)).app _ l = vertex K a) :
    ∃ y : M, (leftModuleOfFunctor.source (proj M) (MonoidHomNerve.map ψ)).app _ l =
      vertex M (Fin.snoc (ψ ∘ a) y : Fin (n + 1) → M) := by
  let l' := (pullback.snd (MonoidHomNerve.map ψ) (selfTensored.toOperad (proj M))).app _ l
  have hl : (selfTensored.toOperad (proj M)).app _ l' = vertex M (ψ ∘ a) :=
    (congrArg (fun θ => θ.app (op ⦋0⦌) l) (pullback.condition : (pullback.fst _ _ :
      leftModuleOfFunctor (proj M) (MonoidHomNerve.map ψ) ⟶ _) ≫ _ =
        pullback.snd _ _ ≫ _).symm).trans
      ((congrArg ((MonoidHomNerve.map ψ).app _) ha).trans (MonoidHomNerve.map_vertex ψ a))
  have hbase : (selfTensored.toBase (proj M)).app _ l' = NDelta.pt (fun _ => ⦋n⦌) :=
    (congrArg ((proj M).app _) hl).trans (proj_vertex M _)
  have hs : (proj M).app _ ((selfTensored.source (proj M)).app _ l') =
      NDelta.pt (fun _ => ⦋n + 1⦌) :=
    (congrArg (fun θ => θ.app (op ⦋0⦌) l') selfTensored.source_comp).trans
      ((congrArg ((NDelta.addMarked.{u}).app _) hbase).trans (nerveMap_app_mk₀ _ _))
  obtain ⟨z, hz⟩ := exists_eq_vertex M hs
  have h := vertex_injective M ((selfTensored_target M l' hbase hz).symm.trans hl)
  refine ⟨z (Fin.last n), hz.trans (congrArg (vertex M) ?_)⟩
  rw [← h]
  exact (Fin.snoc_init_self z).symm

/-- The two starts are the marked sources of the two components. -/
theorem starts_eq
    (b : functorBar (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map ψ) _⦋0⦌) :
    rightStart M φ ψ b = (rightModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)).app _
        ((pullback.fst _ _ : functorBar (proj M) (proj M) (MonoidHomNerve.map φ)
          (MonoidHomNerve.map ψ) ⟶ _).app _ b) ∧
      leftStart M φ ψ b = (leftModuleOfFunctor.source (proj M) (MonoidHomNerve.map ψ)).app _
        ((pullback.snd _ _ : functorBar (proj M) (proj M) (MonoidHomNerve.map φ)
          (MonoidHomNerve.map ψ) ⟶ _).app _ b) := by
  have h := congrArg (fun θ => θ.app (op ⦋0⦌) b) (sides_start (proj M) (proj M)
    (MonoidHomNerve.map φ) (MonoidHomNerve.map ψ) (𝟙 _) (𝟙 _))
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **The sides of the bar construction.**  Every object is, for one `n` and one family `a` of
`K`, a family `(x, φ a₁, …, φ aₙ)` on the right and `(ψ a₁, …, ψ aₙ, y)` on the left. -/
theorem bar_objects_sides
    (b : functorBar (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map ψ) _⦋0⦌) :
    ∃ (n : ℕ) (a : Fin n → K) (x y : M),
      rightStart M φ ψ b = vertex M (Fin.cons x (φ ∘ a) : Fin (n + 1) → M) ∧
        leftStart M φ ψ b = vertex M (Fin.snoc (ψ ∘ a) y : Fin (n + 1) → M) := by
  let r := (pullback.fst _ _ : functorBar (proj M) (proj M) (MonoidHomNerve.map φ)
    (MonoidHomNerve.map ψ) ⟶ _).app _ b
  let l := (pullback.snd _ _ : functorBar (proj M) (proj M) (MonoidHomNerve.map φ)
    (MonoidHomNerve.map ψ) ⟶ _).app _ b
  let v := (rightModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ)).app _ r
  obtain ⟨⟨⟨I⟩⟩, hI⟩ := nerveEquiv.symm.surjective ((proj K).app _ v)
  have hv : (proj K).app _ v = NDelta.pt (fun _ => I 0) :=
    hI.symm.trans (congrArg (fun J => nerveEquiv.symm (op (DeltaN.of J)))
      (funext fun k => congrArg I (Subsingleton.elim k 0)))
  obtain ⟨n, hn⟩ : ∃ n, I 0 = ⦋n⦌ := ⟨(I 0).len, rfl⟩
  rw [hn] at hv
  obtain ⟨a, ha⟩ := exists_eq_vertex K hv
  have hal : (leftModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map ψ)).app _ l =
      vertex K a :=
    (congrArg (fun θ => θ.app (op ⦋0⦌) b) (pullback.condition : (pullback.fst _ _ :
      functorBar (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map ψ) ⟶ _) ≫ _ =
        pullback.snd _ _ ≫ _).symm).trans ha
  obtain ⟨x, hx⟩ := right_source_eq M φ r ha
  obtain ⟨y, hy⟩ := left_source_eq M ψ l hal
  exact ⟨n, a, x, y, (starts_eq M φ ψ b).1.trans hx, (starts_eq M φ ψ b).2.trans hy⟩

/-- An object of `M` as tensored over `K` from the right is determined by its family in `K` and
its marked source. -/
theorem right_ext {r r' : (rightModuleOfFunctor (proj M) (MonoidHomNerve.map φ)) _⦋0⦌}
    (h : (rightModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ)).app _ r =
      (rightModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ)).app _ r')
    (h₀ : (rightModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)).app _ r =
      (rightModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)).app _ r') : r = r' := by
  have sq := IsPullback.of_hasPullback (MonoidHomNerve.map φ)
    (rightSelfTensored.toOperad (proj M))
  refine app_ext_of_isPullback sq h (Subtype.ext (arrow_ext M h₀ ?_))
  refine (((pullback.snd _ _ : rightModuleOfFunctor (proj M) (MonoidHomNerve.map φ) ⟶ _).app _
    r).2.2).trans (Eq.trans ?_ (((pullback.snd _ _ :
      rightModuleOfFunctor (proj M) (MonoidHomNerve.map φ) ⟶ _).app _ r').2.2).symm)
  refine congrArg ((NDelta.markedFirstArrow.{u}).app _) (congrArg ((proj M).app _) ?_)
  exact (congrArg (fun θ => θ.app (op ⦋0⦌) r) sq.w).symm.trans
    ((congrArg ((MonoidHomNerve.map φ).app _) h).trans (congrArg (fun θ => θ.app (op ⦋0⦌) r') sq.w))

/-- The same from the left. -/
theorem left_ext {l l' : (leftModuleOfFunctor (proj M) (MonoidHomNerve.map ψ)) _⦋0⦌}
    (h : (leftModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map ψ)).app _ l =
      (leftModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map ψ)).app _ l')
    (h₀ : (leftModuleOfFunctor.source (proj M) (MonoidHomNerve.map ψ)).app _ l =
      (leftModuleOfFunctor.source (proj M) (MonoidHomNerve.map ψ)).app _ l') : l = l' := by
  have sq := IsPullback.of_hasPullback (MonoidHomNerve.map ψ) (selfTensored.toOperad (proj M))
  refine app_ext_of_isPullback sq h (Subtype.ext (arrow_ext M h₀ ?_))
  refine (((pullback.snd _ _ : leftModuleOfFunctor (proj M) (MonoidHomNerve.map ψ) ⟶ _).app _
    l).2.2).trans (Eq.trans ?_ (((pullback.snd _ _ :
      leftModuleOfFunctor (proj M) (MonoidHomNerve.map ψ) ⟶ _).app _ l').2.2).symm)
  refine congrArg ((NDelta.markedArrow.{u}).app _) (congrArg ((proj M).app _) ?_)
  exact (congrArg (fun θ => θ.app (op ⦋0⦌) l) sq.w).symm.trans
    ((congrArg ((MonoidHomNerve.map ψ).app _) h).trans (congrArg (fun θ => θ.app (op ⦋0⦌) l') sq.w))

/-- **The objects over `[n]` are `M × Kⁿ × M`.**  For each `x`, `a₁, …, aₙ` and `y` exactly one
object of the bar construction has the family `a` in `K`, `(x, φ a)` on the right and `(ψ a, y)`
on the left. -/
theorem existsUnique_bar_object {n : ℕ} (a : Fin n → K) (x y : M) :
    ∃! b : functorBar (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map ψ) _⦋0⦌,
      (rightModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ)).app _
          ((pullback.fst _ _ : functorBar (proj M) (proj M) (MonoidHomNerve.map φ)
            (MonoidHomNerve.map ψ) ⟶ _).app _ b) = vertex K a ∧
        rightStart M φ ψ b = vertex M (Fin.cons x (φ ∘ a) : Fin (n + 1) → M) ∧
        leftStart M φ ψ b = vertex M (Fin.snoc (ψ ∘ a) y : Fin (n + 1) → M) := by
  have hp := (isDeltaMonoidal_proj M).isCoCartesianFibration
  obtain ⟨r, hr, hr'⟩ := exists_rightSelfTensored_object hp (NDelta.pt fun _ => ⦋n⦌)
    (vertex M (Fin.cons x (φ ∘ a) : Fin (n + 1) → M))
    ((proj_vertex M _).trans (nerveMap_app_mk₀ DeltaN.addMarkedFirst.{u}.op
      (op (DeltaN.of fun _ => ⦋n⦌))).symm)
  obtain ⟨l, hl, hl'⟩ := exists_selfTensored_object hp (NDelta.pt fun _ => ⦋n⦌)
    (vertex M (Fin.snoc (ψ ∘ a) y : Fin (n + 1) → M))
    ((proj_vertex M _).trans (nerveMap_app_mk₀ DeltaN.addMarked.{u}.op
      (op (DeltaN.of fun _ => ⦋n⦌))).symm)
  have hrt : (MonoidHomNerve.map φ).app _ (vertex K a) =
      (rightSelfTensored.toOperad (proj M)).app _ r := by
    rw [MonoidHomNerve.map_vertex, right_target M r hr hr']
    exact congrArg (vertex M) (funext fun i =>
      (Fin.cons_succ (α := fun _ => M) x (φ ∘ a) i).symm)
  have hlt : (MonoidHomNerve.map ψ).app _ (vertex K a) =
      (selfTensored.toOperad (proj M)).app _ l := by
    rw [MonoidHomNerve.map_vertex, selfTensored_target M l hl hl']
    exact congrArg (vertex M) (funext fun i =>
      (Fin.snoc_castSucc (α := fun _ => M) y (ψ ∘ a) i).symm)
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (MonoidHomNerve.map φ) (rightSelfTensored.toOperad (proj M))) (Δ := op ⦋0⦌) _ r hrt
  obtain ⟨l₁, hl₁, hl₁'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (MonoidHomNerve.map ψ) (selfTensored.toOperad (proj M))) (Δ := op ⦋0⦌) _ l hlt
  have sq := IsPullback.of_hasPullback
    (rightModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ))
    (leftModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map ψ))
  obtain ⟨b, hb, hb'⟩ := exists_app_of_isPullback sq (Δ := op ⦋0⦌) r₁ l₁ (hr₁.trans hl₁.symm)
  refine ⟨b, ⟨(congrArg _ hb).trans hr₁, (starts_eq M φ ψ b).1.trans
    ((congrArg _ hb).trans ((congrArg _ hr₁').trans hr')), (starts_eq M φ ψ b).2.trans
    ((congrArg _ hb').trans ((congrArg _ hl₁').trans hl'))⟩, ?_⟩
  rintro c ⟨hca, hcr, hcl⟩
  have hb₀ : (rightModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ)).app _
      ((pullback.fst _ _ : functorBar (proj M) (proj M) (MonoidHomNerve.map φ)
        (MonoidHomNerve.map ψ) ⟶ _).app _ b) = vertex K a := (congrArg _ hb).trans hr₁
  have hw := fun d => congrArg (fun θ => θ.app (op ⦋0⦌) d) sq.w
  have hfst := right_ext M φ (hca.trans hb₀.symm) (((starts_eq M φ ψ c).1.symm.trans hcr).trans
    (((congrArg _ hb).trans ((congrArg _ hr₁').trans hr')).symm))
  refine app_ext_of_isPullback sq hfst (left_ext M ψ ?_ ?_)
  · exact ((hw c).symm.trans (congrArg
      ((rightModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ)).app _) hfst :)).trans (hw b)
  · exact ((starts_eq M φ ψ c).2.symm.trans hcl).trans
      ((congrArg _ hb').trans ((congrArg _ hl₁').trans hl')).symm

end BarConstruction

section MonoidExample

open FurtherTheory

/-- The product of all entries of a family. -/
def total (v : (nerve (barFunctor.{u} M).Elements) _⦋0⦌) : M :=
  segProd (nerveEquiv v).2 0 ((nerveEquiv v).1.unop.shape 0).len

/-- The last entry of a family. -/
def lastEntry (v : (nerve (barFunctor.{u} M).Elements) _⦋0⦌) : M :=
  segProd (nerveEquiv v).2 (((nerveEquiv v).1.unop.shape 0).len - 1)
    ((nerveEquiv v).1.unop.shape 0).len

theorem total_vertex {n : ℕ} (z : Fin n → M) : total M (vertex M z) = segProd z 0 n := rfl

theorem lastEntry_vertex {n : ℕ} (z : Fin (n + 1) → M) :
    lastEntry M (vertex M z) = z (Fin.last n) :=
  segProd_succ z n (Nat.lt_succ_self n)

variable {M}

/-- Ordered products of a family without its last entry. -/
theorem segProd_castSucc {n : ℕ} (z : Fin (n + 1) → M) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    segProd (fun i : Fin n => z i.castSucc) a b = segProd z a b := by
  induction b, hab using Nat.le_induction with
  | base => rw [segProd_self, segProd_self]
  | succ b hab ih =>
    rw [← segProd_mul _ hab (Nat.le_succ b), ← segProd_mul _ hab (Nat.le_succ b), ih (by omega),
      segProd_succ _ b (by omega), segProd_succ _ b (by omega)]
    rfl

/-- Ordered products of a family without its first entry. -/
theorem segProd_shift {n : ℕ} (z : Fin (n + 1) → M) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    segProd (fun i : Fin n => z i.succ) a b = segProd z (a + 1) (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => rw [segProd_self, segProd_self]
  | succ b hab ih =>
    rw [← segProd_mul _ hab (Nat.le_succ b), ← segProd_mul z (Nat.succ_le_succ hab)
      (Nat.le_succ (b + 1)), ih (by omega), segProd_succ _ b (by omega),
      segProd_succ _ (b + 1) (by omega)]
    rfl

/-- The ordered product of a whole family. -/
theorem segProd_ofFn {n : ℕ} (z : Fin n → M) : segProd z 0 n = (List.ofFn z).prod := by
  refine congrArg List.prod (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
  simp at h₂
  simp [h₂]

/-- The product along a two-sided family is kept by the maps of the bar construction. -/
theorem two_sided_invariant {m n : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (R L : Fin (n + 1) → M) (h : ∀ i : Fin n, R i.succ = L i.castSucc) :
    segProd (barMap (SimplexCategory.addBottom.map α).toOrderHom R) 0 (m + 1) *
        segProd (barMap (SimplexCategory.addTop.map α).toOrderHom L) m (m + 1) =
      segProd R 0 (n + 1) * segProd L n (n + 1) := by
  have hc : (fun i : Fin n => R i.succ) = fun i => L i.castSucc := funext h
  refine (congrArg₂ (· * ·) (segProd_barMap (SimplexCategory.addBottom.map α).toOrderHom R 0
    (m + 1) (Nat.zero_le _) le_rfl) (segProd_barMap (SimplexCategory.addTop.map α).toOrderHom L
    m (m + 1) (Nat.le_succ m) le_rfl)).trans ?_
  have h0 : ((SimplexCategory.addBottom.map α).toOrderHom (⟨0, by omega⟩ : Fin (m + 2)) : ℕ) = 0 :=
    congrArg Fin.val (SimplexCategory.addBottom_map_apply_zero α)
  have h1 : ((SimplexCategory.addBottom.map α).toOrderHom
      (⟨m + 1, by omega⟩ : Fin (m + 2)) : ℕ) = (α.toOrderHom (Fin.last m) : ℕ) + 1 :=
    congrArg Fin.val (SimplexCategory.addBottom_map_apply_succ α (Fin.last m))
  have h2 : ((SimplexCategory.addTop.map α).toOrderHom (⟨m, by omega⟩ : Fin (m + 2)) : ℕ) =
      α.toOrderHom (Fin.last m) :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc α (Fin.last m))
  have h3 : ((SimplexCategory.addTop.map α).toOrderHom (⟨m + 1, by omega⟩ : Fin (m + 2)) : ℕ) =
      n + 1 :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_last α)
  have hb : (α.toOrderHom (Fin.last m) : ℕ) ≤ n :=
    Nat.lt_succ_iff.1 (α.toOrderHom (Fin.last m)).isLt
  change segProd R _ _ * segProd L _ _ = _
  refine (congrArg₂ (· * ·) (congrArg₂ (segProd R) h0 h1)
    (congrArg₂ (segProd L) h2 h3)).trans ?_
  rw [← segProd_mul L hb (Nat.le_succ n), ← mul_assoc,
    ← segProd_castSucc L hb le_rfl, ← hc, segProd_shift R hb le_rfl,
    segProd_mul R (Nat.zero_le _) (Nat.succ_le_succ hb)]

section Bar

variable (M) {K : Type u} [Monoid K] (φ : K →* M)

/-- The bar construction of a homomorphism with itself. -/
noncomputable abbrev monoidBar : SSet.{u} :=
  functorBar (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map φ)

/-- The first component of the bar construction of a homomorphism. -/
noncomputable abbrev rightPart : monoidBar M φ ⟶
    rightModuleOfFunctor (proj M) (MonoidHomNerve.map φ) :=
  pullback.fst _ _

/-- The second component of the bar construction of a homomorphism. -/
noncomputable abbrev leftPart : monoidBar M φ ⟶
    leftModuleOfFunctor (proj M) (MonoidHomNerve.map φ) :=
  pullback.snd _ _

/-- The map of the bar construction of a homomorphism to the base. -/
noncomputable abbrev monoidBase : monoidBar M φ ⟶ NDelta.{u} 1 :=
  rightPart M φ ≫ rightModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ) ≫ proj K

/-- The two marked sources lie over the base with a vertex adjoined first and last. -/
theorem sources_comp :
    (rightPart M φ ≫ rightModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)) ≫ proj M =
        monoidBase M φ ≫ NDelta.addMarkedFirst ∧
      (leftPart M φ ≫ leftModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)) ≫ proj M =
        monoidBase M φ ≫ NDelta.addMarked := by
  constructor
  · simp only [monoidBase, Category.assoc]
    refine congrArg (rightPart M φ ≫ ·) ?_
    rw [rightModuleOfFunctor.source, Category.assoc, rightSelfTensored.source_comp,
      rightSelfTensored.toBase, Category.assoc, ← pullback.condition_assoc]
    rfl
  · have hw : rightPart M φ ≫ rightModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ) =
        leftPart M φ ≫ leftModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ) :=
      pullback.condition
    simp only [monoidBase, Category.assoc]
    rw [reassoc_of% hw]
    refine congrArg (leftPart M φ ≫ ·) ?_
    rw [leftModuleOfFunctor.source, Category.assoc, selfTensored.source_comp, selfTensored.toBase,
      Category.assoc, ← pullback.condition_assoc]
    rfl

/-- An object over `[n]` is a two-sided family `(x, φ a, y)`. -/
theorem two_sided_family {n : ℕ} (b : monoidBar M φ _⦋0⦌)
    (hb : (monoidBase M φ).app _ b = NDelta.pt (fun _ => ⦋n⦌)) :
    ∃ (a : Fin n → K) (x y : M),
      (rightPart M φ ≫ rightModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)).app _ b =
          vertex M (Fin.cons x (φ ∘ a) : Fin (n + 1) → M) ∧
      (leftPart M φ ≫ leftModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)).app _ b =
          vertex M (Fin.snoc (φ ∘ a) y : Fin (n + 1) → M) := by
  obtain ⟨a, ha⟩ := exists_eq_vertex K (v := (rightModuleOfFunctor.toAlgebra (proj M)
    (MonoidHomNerve.map φ)).app _ ((rightPart M φ).app _ b)) hb
  have ha' : (leftModuleOfFunctor.toAlgebra (proj M) (MonoidHomNerve.map φ)).app _
      ((leftPart M φ).app _ b) = vertex K a :=
    (congrArg (fun θ => θ.app (op ⦋0⦌) b) (pullback.condition :
      rightPart M φ ≫ _ = leftPart M φ ≫ _)).symm.trans ha
  obtain ⟨x, hx⟩ := right_source_eq M φ ((rightPart M φ).app _ b) ha
  obtain ⟨y, hy⟩ := left_source_eq M φ ((leftPart M φ).app _ b) ha'
  exact ⟨a, x, y, hx, hy⟩

/-- The product `x φ(a₁) ⋯ φ(aₙ) y` of an object of the bar construction. -/
noncomputable def barProduct (b : monoidBar M φ _⦋0⦌) : M :=
  total M ((rightPart M φ ≫
      rightModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)).app _ b) *
    lastEntry M ((leftPart M φ ≫
      leftModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)).app _ b)

/-- The product takes the same value at the two ends of an edge. -/
theorem barProduct_edge (e : monoidBar M φ _⦋1⦌) :
    barProduct M φ ((monoidBar M φ).δ 1 e) = barProduct M φ ((monoidBar M φ).δ 0 e) := by
  obtain ⟨⟨⟨I⟩⟩, ⟨⟨J⟩⟩, g, hg⟩ :=
    ComposableArrows.mk₁_surjective ((monoidBase M φ).app _ e)
  obtain ⟨n, rfl⟩ : ∃ n, I = fun _ => ⦋n⦌ :=
    ⟨(I 0).len, funext fun k => congrArg I (Subsingleton.elim k 0)⟩
  obtain ⟨m, rfl⟩ : ∃ m, J = fun _ => ⦋m⦌ :=
    ⟨(J 0).len, funext fun k => congrArg J (Subsingleton.elim k 0)⟩
  obtain ⟨α, rfl⟩ : ∃ α, g = opHom α :=
    ⟨g.unop 0, Quiver.Hom.unop_inj (funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rfl)⟩
  have hb : (monoidBase M φ).app _ ((monoidBar M φ).δ 1 e) = NDelta.pt (fun _ => ⦋n⦌) :=
    (δ_naturality_apply _ 1 e).trans
      ((congrArg ((NDelta.{u} 1).δ 1) hg).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨a, x, y, hr, hl⟩ := two_sided_family M φ _ hb
  have h₁ : (proj M).app _ ((rightPart M φ ≫
      rightModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)).app _ e) =
      ComposableArrows.mk₁ (opHom.{u} (SimplexCategory.addBottom.map α)) := by
    rw [← NatTrans.comp_app_apply, (sources_comp M φ).1, NatTrans.comp_app_apply, hg]
    exact (nerveMap_app_mk₁ DeltaN.addMarkedFirst.{u}.op _).trans
      (congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun _ => rfl)))
  have h₂ : (proj M).app _ ((leftPart M φ ≫
      leftModuleOfFunctor.source (proj M) (MonoidHomNerve.map φ)).app _ e) =
      ComposableArrows.mk₁ (opHom.{u} (SimplexCategory.addTop.map α)) := by
    rw [← NatTrans.comp_app_apply, (sources_comp M φ).2, NatTrans.comp_app_apply, hg]
    exact (nerveMap_app_mk₁ DeltaN.addMarked.{u}.op _).trans
      (congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun _ => rfl)))
  rw [barProduct, barProduct, δ_naturality_apply _ 0, δ_naturality_apply _ 0,
    edge_target M (SimplexCategory.addBottom.map α) ((δ_naturality_apply _ 1 e).symm.trans hr) h₁,
    edge_target M (SimplexCategory.addTop.map α) ((δ_naturality_apply _ 1 e).symm.trans hl) h₂,
    hr, hl]
  change segProd _ 0 (n + 1) * segProd _ n (n + 1) =
    segProd _ 0 (m + 1) * segProd _ m (m + 1)
  exact (two_sided_invariant α (Fin.cons x (φ ∘ a)) (Fin.snoc (φ ∘ a) y) fun i =>
    (Fin.cons_succ (α := fun _ => M) x (φ ∘ a) i).trans
      (Fin.snoc_castSucc (α := fun _ => M) y (φ ∘ a) i).symm).symm

/-- Along a simplex the product takes one value at all vertices. -/
theorem barProduct_vertex {d : ℕ} (σ : monoidBar M φ _⦋d⦌) (i : Fin (d + 1)) :
    barProduct M φ ((monoidBar M φ).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op σ) =
      barProduct M φ ((monoidBar M φ).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ) := by
  let g : (⦋1⦌ : SimplexCategory) ⟶ ⦋d⦌ := SimplexCategory.mkOfLe 0 i (Fin.zero_le i)
  have h1 : SimplexCategory.δ 1 ≫ g = SimplexCategory.const ⦋0⦌ ⦋d⦌ 0 := by
    ext j : 3
    fin_cases j
    rfl
  have h0 : SimplexCategory.δ 0 ≫ g = SimplexCategory.const ⦋0⦌ ⦋d⦌ i := by
    ext j : 3
    fin_cases j
    rfl
  rw [← h1, ← h0, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact barProduct_edge M φ _

/-- The map of the bar construction that multiplies all entries. -/
noncomputable def multiply :
    monoidBar M φ ⟶ (deltaUnderlying 1 (proj M) : SSet.{u}) where
  app d := ↾fun σ => (deltaUnderlying 1 (proj M) : SSet.{u}).map
    (SimplexCategory.const d.unop ⦋0⦌ 0).op
    (object M (barProduct M φ ((monoidBar M φ).map (SimplexCategory.const ⦋0⦌ d.unop 0).op σ)))
  naturality d d' θ := by
    ext σ
    change (deltaUnderlying 1 (proj M) : SSet.{u}).map _ (object M _) =
      (deltaUnderlying 1 (proj M) : SSet.{u}).map θ
        ((deltaUnderlying 1 (proj M) : SSet.{u}).map _ (object M _))
    rw [← Functor.map_comp_apply,
      show (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ θ = (SimplexCategory.const d'.unop ⦋0⦌ 0).op
        from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
      barProduct_vertex M φ (d := d.unop.len) σ (θ.unop.toOrderHom 0)]
    refine congrArg (fun v => (deltaUnderlying 1 (proj M) : SSet.{u}).map
      (SimplexCategory.const d'.unop ⦋0⦌ 0).op (object M (barProduct M φ v))) ?_
    refine ((monoidBar M φ).map_comp_apply θ
      (SimplexCategory.const ⦋0⦌ d'.unop 0).op σ).symm.trans ?_
    refine congrArg (fun g => (monoidBar M φ).map g σ) (Quiver.Hom.unop_inj ?_)
    exact SimplexCategory.const_comp _ θ.unop 0

/-- Its value on an object is the product of the entries. -/
theorem multiply_app (b : monoidBar M φ _⦋0⦌) :
    (multiply M φ).app _ b = object M (barProduct M φ b) := by
  change (deltaUnderlying 1 (proj M) : SSet.{u}).map _ (object M _) = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply, Functor.map_id_apply]

end Bar

variable (M) {K : Type u} [Monoid K] (φ : K →* M)

/-- On an object of the bar construction with a square on its sides, the product of the entries
is the value of the square. -/
theorem value_eq_barProduct (b : monoidBar M φ _⦋0⦌) (s : exteriorSquares (proj M) _⦋0⦌)
    (h : (functorBar.sides (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map φ)
      (𝟙 _) (𝟙 _)).app _ b = (exteriorSquares.sides (proj M)).app _ s) :
    (exteriorSquares.value (proj M)).app _ s = (object M (barProduct M φ b)).1 := by
  obtain ⟨⟨⟨I⟩⟩, hI⟩ := nerveEquiv.symm.surjective ((squareBase (proj M)).app _ s)
  obtain ⟨k, rfl⟩ : ∃ k, I = fun _ => ⦋k⦌ :=
    ⟨(I 0).len, funext fun j => congrArg I (Subsingleton.elim j 0)⟩
  obtain ⟨z, -, h₁, h₂, h₃⟩ := ends_of_top M s hI.symm
  rw [firstStart, ← h] at h₁
  rw [lastStart, ← h] at h₂
  have e₁ := (starts_eq M φ φ b).1.symm.trans h₁
  have e₂ := (starts_eq M φ φ b).2.symm.trans h₂
  rw [h₃, barProduct, NatTrans.comp_app_apply, NatTrans.comp_app_apply, e₁, e₂, total_vertex,
    lastEntry_vertex, segProd_castSucc z (Nat.zero_le _) le_rfl,
    ← segProd_mul z (Nat.zero_le (k + 1)) (Nat.le_succ (k + 1)),
    segProd_succ z (k + 1) (by omega)]
  rfl

variable {M} in
/-- Two maps into the infinity-category of a monoid over the same map of the base agree when
they agree on vertices. -/
theorem hom_ext_of_vertices {T : SSet.{u}} {F G : T ⟶ nerve (barFunctor.{u} M).Elements}
    (hp : F ≫ proj M = G ≫ proj M) (h : ∀ t : T _⦋0⦌, F.app _ t = G.app _ t) : F = G := by
  ext ⟨⟨d⟩⟩ σ
  refine elements_simplex_ext _ _ _ (congrArg (fun θ => θ.app (op ⦋d⦌) σ) hp) ?_
  let g := SimplexCategory.const ⦋0⦌ ⦋d⦌ 0
  exact congrArg nerveEquiv (((NatTrans.naturality_apply F g.op σ).symm.trans
    (h (T.map g.op σ))).trans (NatTrans.naturality_apply G g.op σ))

/-- **An exterior product that multiplies.**  The homomorphisms `φ` and `φ` of `K` into `M` have an
exterior product, which sends the object `(x, a₁, …, aₙ, y)` to `x φ(a₁) ⋯ φ(aₙ) y`. -/
theorem exists_isExteriorProduct_monoid :
    ∃ P, IsExteriorProduct (proj M) (proj M) (proj M) (MonoidHomNerve.map φ)
        (MonoidHomNerve.map φ) (𝟙 _) (𝟙 _) (proj K) P ∧
      ∀ (n : ℕ) (a : Fin n → K) (x y : M) (b : monoidBar M φ _⦋0⦌),
        rightStart M φ φ b = vertex M (Fin.cons x (φ ∘ a) : Fin (n + 1) → M) →
        leftStart M φ φ b = vertex M (Fin.snoc (φ ∘ a) y : Fin (n + 1) → M) →
          P.app _ b = object M (x * φ (List.ofFn a).prod * y) := by
  have hid := MonoidalFunctorModuleSanity.isMonoidalFunctor_id (proj M)
  have hf := MonoidHomNerve.isMonoidalFunctor_map φ
  refine ⟨multiply M φ, ⟨hf, hf, hid, hid, rfl, ?_⟩, fun n a x y b hr hl => ?_⟩
  · rw [hom_ext_of_vertices (M := M) (F := pullback.fst _ _ ≫ multiply M φ ≫ _)
      (G := pullback.snd _ _ ≫ exteriorSquares.value (proj M))]
    · exact areNaturallyEquivalent_refl _
    · rw [Category.assoc, Category.assoc, Category.assoc, fibre_ι_comp, value_comp, comp_const,
        comp_const, comp_const]
    · intro w
      refine Eq.trans ?_ (value_eq_barProduct M φ _ _
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition :
          pullback.fst (functorBar.sides (proj M) (proj M) (MonoidHomNerve.map φ)
            (MonoidHomNerve.map φ) (𝟙 _) (𝟙 _)) (exteriorSquares.sides (proj M)) ≫ _ =
              pullback.snd _ _ ≫ _) (op ⦋0⦌)) w)).symm
      exact congrArg Subtype.val (multiply_app M φ _)
  · rw [multiply_app, barProduct, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
      ← (starts_eq M φ φ b).1, ← (starts_eq M φ φ b).2, hr, hl, total_vertex, lastEntry_vertex,
      Fin.snoc_last, ← segProd_mul _ (Nat.zero_le 1) (Nat.le_add_left 1 n),
      segProd_succ _ 0 (Nat.succ_pos n), ← segProd_shift _ (Nat.zero_le n) le_rfl]
    refine congrArg (fun c => object M (x * c * y)) ?_
    rw [map_list_prod, List.map_ofFn]
    exact (segProd_ofFn _).trans rfl

/-- Every object of the bar construction has a square on its sides. -/
theorem exists_square_on_sides (b : monoidBar M φ _⦋0⦌) :
    ∃ s : exteriorSquares (proj M) _⦋0⦌,
      (functorBar.sides (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map φ)
        (𝟙 _) (𝟙 _)).app _ b = (exteriorSquares.sides (proj M)).app _ s := by
  obtain ⟨⟨⟨I⟩⟩, hI⟩ := nerveEquiv.symm.surjective ((monoidBase M φ).app _ b)
  obtain ⟨n, rfl⟩ : ∃ n, I = fun _ => ⦋n⦌ :=
    ⟨(I 0).len, funext fun j => congrArg I (Subsingleton.elim j 0)⟩
  obtain ⟨a, x, y, hr, hl⟩ := two_sided_family M φ b hI.symm
  obtain ⟨s, hs, hz⟩ := exists_square M (Fin.cons x (Fin.snoc (φ ∘ a) y) : Fin (n + 2) → M)
  obtain ⟨z, h₀, h₁, h₂, -⟩ := ends_of_top M s hs
  obtain rfl := vertex_injective M (h₀.symm.trans hz)
  refine ⟨s, Prod.ext (arrow_ext M ?_ ?_) (arrow_ext M ?_ ?_)⟩
  · refine (((starts_eq M φ φ b).1.trans hr).trans ?_).trans h₁.symm
    refine congrArg (vertex M) (funext (Fin.cases rfl fun i => ?_))
    rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
  · change ((ihom (Δ[1] : SSet.{u})).map (proj M)).app _
      (((ihom (Δ[1] : SSet.{u})).map (𝟙 _)).app _ ((rightModuleOfFunctor.arrow (proj M)
        (MonoidHomNerve.map φ)).app _ ((rightPart M φ).app _ b))) = _
    rw [CategoryTheory.Functor.map_id]
    refine Eq.trans ?_ ((congrArg (fun θ => θ.app (op ⦋0⦌) s) (sides_comp (proj M)).1).trans
      (congrArg ((NDelta.markedFirstArrow.{u}).app _) hs)).symm
    refine ((((pullback.snd (MonoidHomNerve.map φ) (rightSelfTensored.toOperad (proj M))).app _
      ((rightPart M φ).app _ b)).2.2).trans (congrArg ((NDelta.markedFirstArrow.{u}).app _) ?_))
    exact ((congrArg (fun θ => θ.app (op ⦋0⦌) ((rightPart M φ).app _ b))
      ((pullback.condition_assoc (proj M)).symm)).trans hI.symm)
  · refine (((starts_eq M φ φ b).2.trans hl).trans ?_).trans h₂.symm
    exact congrArg (vertex M) (funext fun i => (Fin.cons_succ (α := fun _ => M) x _ i).symm)
  · change ((ihom (Δ[1] : SSet.{u})).map (proj M)).app _
      (((ihom (Δ[1] : SSet.{u})).map (𝟙 _)).app _ ((leftModuleOfFunctor.arrow (proj M)
        (MonoidHomNerve.map φ)).app _ ((leftPart M φ).app _ b))) = _
    rw [CategoryTheory.Functor.map_id]
    refine Eq.trans ?_ ((congrArg (fun θ => θ.app (op ⦋0⦌) s) (sides_comp (proj M)).2).trans
      (congrArg ((NDelta.markedArrow.{u}).app _) hs)).symm
    refine ((((pullback.snd (MonoidHomNerve.map φ) (selfTensored.toOperad (proj M))).app _
      ((leftPart M φ).app _ b)).2.2).trans (congrArg ((NDelta.markedArrow.{u}).app _) ?_))
    exact ((congrArg (fun θ => θ.app (op ⦋0⦌) ((leftPart M φ).app _ b))
      ((pullback.condition_assoc (proj M)).symm)).trans
        ((congrArg (fun θ => (proj K).app _ (θ.app (op ⦋0⦌) b)) (pullback.condition :
          rightPart M φ ≫ _ = leftPart M φ ≫ _)).symm.trans hI.symm))

/-- **It is the only one.**  An exterior product of `φ` with itself is the product of the
entries. -/
theorem eq_multiply {P : monoidBar M φ ⟶ (deltaUnderlying 1 (proj M) : SSet.{u})}
    (hP : IsExteriorProduct (proj M) (proj M) (proj M) (MonoidHomNerve.map φ)
      (MonoidHomNerve.map φ) (𝟙 _) (𝟙 _) (proj K) P) : P = multiply M φ := by
  refine (cancel_mono (deltaUnderlying 1 (proj M)).ι).1 (hom_ext_of_vertices (M := M)
    (by rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]) fun b => ?_)
  obtain ⟨s, hs⟩ := exists_square_on_sides M φ b
  obtain ⟨w, hw₁, hw₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (functorBar.sides (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map φ) (𝟙 _) (𝟙 _))
    (exteriorSquares.sides (proj M))) (Δ := op ⦋0⦌) b s hs
  have h : ((P.app _ ((pullback.fst _ _ : pullback (functorBar.sides (proj M) (proj M)
      (MonoidHomNerve.map φ) (MonoidHomNerve.map φ) (𝟙 _) (𝟙 _))
      (exteriorSquares.sides (proj M)) ⟶ _).app _ w))).1 =
      (exteriorSquares.value (proj M)).app _ ((pullback.snd _ _ : pullback (functorBar.sides
        (proj M) (proj M) (MonoidHomNerve.map φ) (MonoidHomNerve.map φ) (𝟙 _) (𝟙 _))
        (exteriorSquares.sides (proj M)) ⟶ _).app _ w) :=
    MonoidNerve.app_eq_of_areNaturallyEquivalent M hP.2.2.2.2.2 w
  rw [hw₁, hw₂, value_eq_barProduct M φ b s hs] at h
  exact h.trans (congrArg Subtype.val (multiply_app M φ b)).symm

end MonoidExample

section OrderedExample

open MonoidBar FurtherTheory.OrderedUnit

variable (M : Type u) [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The squares of the unit: over `[0]` there is one on the sides of each object of the bar
construction of the point, with value the unit. -/
theorem exists_unit_square :
    ∃ w : pullback (functorBar.sides (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) (𝟙 _) (unit M) (unit M))
        (exteriorSquares.sides (orderedBarProj M)) _⦋0⦌,
      ((pullback.snd _ _ : pullback (functorBar.sides (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) (𝟙 _)
          (unit M) (unit M)) (exteriorSquares.sides (orderedBarProj M)) ⟶ _) ≫
        exteriorSquares.value (orderedBarProj M)).app _ w =
          (unit M).app _ (NDelta.corolla 1) := by
  have hE := (isDeltaMonoidal_orderedBarProj M).isCoCartesianFibration
  have hI := isCoCartesianFibration_id (NDelta.{u} 1)
  let pt₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  obtain ⟨r, hr, -⟩ := exists_rightSelfTensored_object hI pt₀
    ((NDelta.addMarkedFirst.{u}).app _ pt₀) rfl
  obtain ⟨l, hl, -⟩ := exists_selfTensored_object hI pt₀ ((NDelta.addMarked.{u}).app _ pt₀) rfl
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (𝟙 _)
    (rightSelfTensored.toOperad (𝟙 (NDelta.{u} 1)))) (Δ := op ⦋0⦌) _ r rfl
  obtain ⟨l₁, hl₁, hl₁'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (𝟙 _)
    (selfTensored.toOperad (𝟙 (NDelta.{u} 1)))) (Δ := op ⦋0⦌) _ l rfl
  obtain ⟨b, hb, hb'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (rightModuleOfFunctor.toAlgebra (𝟙 _) (𝟙 (NDelta.{u} 1)))
    (leftModuleOfFunctor.toAlgebra (𝟙 _) (𝟙 (NDelta.{u} 1)))) (Δ := op ⦋0⦌) r₁ l₁
      (hr₁.trans ((hr.trans hl.symm).trans hl₁.symm))
  have hv : (orderedBarProj M).app _ ((unit M).app _ (NDelta.pt fun _ => ⦋2⦌)) =
      NDelta.pt (fun _ => ⦋2⦌) :=
    congrArg (fun θ => θ.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋2⦌)) (isMonoidalFunctor_unit M).1
  obtain ⟨s, hs, htop⟩ := exists_square_of hE hv
  have hu : ∀ x : ((ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1)) _⦋0⦌,
      (arrowEnd _ 1).app _ (((ihom (Δ[1] : SSet.{u})).map (unit M)).app _ x) =
        (unit M).app _ ((arrowEnd _ 1).app _ x) :=
    fun x => congrArg (fun φ => φ.app (op ⦋0⦌) x) (map_arrowEnd (unit M) 1)
  let t := (pullback.snd _ _ : exteriorSquares (orderedBarProj M) ⟶ _).app _ s
  let ε := (pullback.fst _ _ : exteriorSquares (orderedBarProj M) ⟶ _).app _ s
  let σ := (exteriorSquares.sides (orderedBarProj M)).app _ s
  have hc := congrArg (fun φ => φ.app (op ⦋0⦌) s) (pullback.condition :
    (pullback.fst _ _ : exteriorSquares (orderedBarProj M) ⟶ _) ≫ _ = pullback.snd _ _ ≫ _)
  have hε := arrow_eq (M := M) ((vertex_mem_fullSubcomplex_iff _).1 ε.2)
    ((congrArg Prod.fst hc).trans htop)
  let a := (rightSelfTensored.source (selfTensored.toBase (orderedBarProj M))).app _ t
  have ha := arrow_eq (M := M) (v := a.1) ((vertex_mem_fullSubcomplex_iff _).1 a.2.1) htop
  have hte : IsCoCartesianEdge (selfTensored.toBase (orderedBarProj M)) (ihomEdge t.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 t.2.1
  let τ := ((ihom (Δ[1] : SSet.{u})).map (selfTensored.source (orderedBarProj M))).app _ t.1
  have hτ := arrow_eq (M := M) (v := τ) (by
    rw [ihomEdge_map_app]
    exact selfTensored.isCoCartesianEdge_source hE hte)
    ((congrArg (fun φ => φ.app (op ⦋0⦌) t.1)
      (map_arrowEnd (selfTensored.source (orderedBarProj M)) 0)).trans htop)
  have e₁ : σ.1 = ((ihom (Δ[1] : SSet.{u})).map (unit M)).app _
      ((NDelta.markedFirstArrow.{u}).app _ pt₀) := by
    refine (arrow_eq (M := M) ?_ (((congrArg (fun φ => φ.app (op ⦋0⦌) t.1)
      (map_arrowEnd (selfTensored.toOperad (orderedBarProj M)) 0)).trans
        ((congrArg ((arrowEnd _ 1).app _) ha).trans (hu _))))).trans (congrArg _ ?_)
    · change IsCoCartesianEdge _ (ihomEdge (((ihom (Δ[1] : SSet.{u})).map
        (selfTensored.toOperad (orderedBarProj M))).app _ t.1))
      rw [ihomEdge_map_app]
      exact selfTensored.isCoCartesianEdge_toOperad_of_toBase hE hte
    · exact (congrArg (fun φ => φ.app (op ⦋0⦌) s) (sides_comp (orderedBarProj M)).1).trans
        (congrArg ((NDelta.markedFirstArrow.{u}).app _) hs)
  have e₂ : σ.2 = ((ihom (Δ[1] : SSet.{u})).map (unit M)).app _
      ((NDelta.markedArrow.{u}).app _ pt₀) := by
    let c := (rightSelfTensored.toOperad (selfTensored.toBase (orderedBarProj M))).app _ t
    refine (arrow_eq (M := M) ((vertex_mem_fullSubcomplex_iff _).1 c.2.1)
      (((congrArg (fun φ => φ.app (op ⦋0⦌) t.1)
        (map_arrowEnd (selfTensored.source (orderedBarProj M)) 1)).symm.trans
          ((congrArg ((arrowEnd _ 1).app _) hτ).trans (hu _))))).trans (congrArg _ ?_)
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) s) (sides_comp (orderedBarProj M)).2).trans
      (congrArg ((NDelta.markedArrow.{u}).app _) hs)
  have b₁ : ((functorBar.sides (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) (𝟙 _) (unit M) (unit M)).app _
      b).1 = σ.1 := by
    refine Eq.trans ?_ e₁.symm
    change ((ihom (Δ[1] : SSet.{u})).map (unit M)).app _ _ = _
    refine congrArg _ ((congrArg Subtype.val ((congrArg _ hb).trans hr₁')).trans ?_)
    refine Eq.trans ?_ (r.2.2.trans (congrArg ((NDelta.markedFirstArrow.{u}).app _) hr))
    rw [CategoryTheory.Functor.map_id]
    rfl
  have b₂ : ((functorBar.sides (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) (𝟙 _) (unit M) (unit M)).app _
      b).2 = σ.2 := by
    refine Eq.trans ?_ e₂.symm
    change ((ihom (Δ[1] : SSet.{u})).map (unit M)).app _ _ = _
    refine congrArg _ ((congrArg Subtype.val ((congrArg _ hb').trans hl₁')).trans ?_)
    refine Eq.trans ?_ (l.2.2.trans (congrArg ((NDelta.markedArrow.{u}).app _) hl))
    rw [CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨w, -, hw⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (functorBar.sides (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) (𝟙 _) (unit M) (unit M))
    (exteriorSquares.sides (orderedBarProj M))) (Δ := op ⦋0⦌) b s (Prod.ext b₁ b₂)
  refine ⟨w, (congrArg ((exteriorSquares.value (orderedBarProj M)).app _) hw).trans ?_⟩
  refine (congrArg ((arrowEnd _ 1).app _) hε).trans ((hu _).trans
    (congrArg ((unit M).app _) ?_))
  refine (congrArg ((arrowEnd _ 1).app _) (congrArg Prod.snd hc)).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app outerArrow_arrowEnd_one (op ⦋0⦌)) _).trans
    (SSet.const_app_vertex _ _)

/-- **A transformation to the product is not enough.**  In the monoidal category of an ordered
monoid a constant map at another object than the unit is no exterior product of the units, even
one below the unit. -/
theorem not_isExteriorProduct_other (o : (deltaUnderlying 1 (orderedBarProj M) : SSet.{u}) _⦋0⦌)
    (ho : o.1 ≠ (unit M).app _ (NDelta.corolla 1)) :
    ¬ IsExteriorProduct (𝟙 (NDelta.{u} 1)) (𝟙 _) (orderedBarProj M) (𝟙 _) (𝟙 _) (unit M)
      (unit M) (𝟙 _) (SSet.const o) := by
  rintro ⟨-, -, -, -, -, hnat⟩
  obtain ⟨w, hw⟩ := exists_unit_square M
  refine ho (Eq.trans ?_ ((app_eq_of_areNaturallyEquivalent hnat w).trans hw))
  rw [const_comp, comp_const, SSet.const_app_vertex]
  rfl

end OrderedExample

section LaxExample

open MonoidBar

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M] {x : M}

/-- Products of elements below an element `x` with `1 ≤ x` and `x * x ≤ x` are below `x`. -/
theorem prod_le_of_forall_le (h₁ : 1 ≤ x) (hx : x * x ≤ x)
    (l : List M) (hl : ∀ y ∈ l, y ≤ x) : l.prod ≤ x := by
  induction l with
  | nil => exact h₁
  | cons y l ih =>
    rw [List.prod_cons]
    exact (mul_le_mul' (hl y List.mem_cons_self)
      (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))).trans hx

/-- The families of an object `x` with `1 ≤ x` and `x * x ≤ x` of an ordered monoid. -/
def algebraFunctor (h₁ : 1 ≤ x) (hx : x * x ≤ x) :
    (DeltaN.{u} 1)ᵒᵖ ⥤ OrderedElements (orderedBarFunctor M) where
  obj X := ⟨X, fun _ => x⟩
  map g := ⟨g, fun j => prod_le_of_forall_le h₁ hx _ fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    dsimp only
    split_ifs
    · exact le_rfl
    · exact h₁⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- An object `x` with `1 ≤ x` and `x * x ≤ x` is an algebra in the monoidal category of an ordered
monoid, a functor from the point which is monoidal only for `x = 1`. -/
theorem eq_one_of_isMonoidalFunctor (h₁ : 1 ≤ x) (hx : x * x ≤ x)
    (h : IsMonoidalFunctor (𝟙 _) (orderedBarProj M) (nerveMap (algebraFunctor h₁ hx))) : x = 1 := by
  let g : op (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌) ⟶ op (DeltaN.of fun _ => ⦋1⦌) :=
    Quiver.Hom.op (fun _ => SimplexCategory.const _ ⦋0⦌ 0)
  have e := h.2 (ComposableArrows.mk₁ g) (isCoCartesianEdge_id _)
  have e' := (OrderedElements.isCoCartesianEdge_iff _ _).1
    ((congrArg (IsCoCartesianEdge (orderedBarProj M))
      (nerveMap_app_mk₁ (algebraFunctor h₁ hx) g)).mp e)
  exact (congrFun e' (0 : Fin 1)).symm.trans (MonoidBar.segProd_self _ _)

/-- **Lax functors give no exterior product**: over the point, the functor from the point given by
an algebra `x` other than the unit is not admitted, though the square commutes. -/
theorem not_isExteriorProduct_algebra (h₁ : 1 ≤ x) (hx : x * x ≤ x) (hne : x ≠ 1)
    (P : functorBar (orderedBarProj M) (𝟙 _) (nerveMap (algebraFunctor h₁ hx)) (𝟙 _) ⟶
      (deltaUnderlying 1 (𝟙 (NDelta.{u} 1)) : SSet.{u})) :
    ¬ IsExteriorProduct (orderedBarProj M) (𝟙 _) (𝟙 _) (nerveMap (algebraFunctor h₁ hx)) (𝟙 _)
      (orderedBarProj M) (𝟙 _) (𝟙 _) P :=
  fun h => hne (eq_one_of_isMonoidalFunctor h₁ hx h.1)

end LaxExample

section TensoredInputs

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E}

/-- **The bar construction of tensored infinity-categories.**  Through monoidal functors of monoidal
infinity-categories `B` is tensored from the right and `C` from the left over `A`, and their bar
construction is their fibre product over `A`. -/
theorem bar_tensored (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hqC : IsDeltaMonoidal 1 qC) (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g) :
    IsLeftTensored (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra qB f) ∧
      IsLeftTensored p (leftModuleOfFunctor.toAlgebra qC g) ∧
      IsPullback (pullback.fst _ _ : functorBar qB qC f g ⟶ rightModuleOfFunctor qB f)
        (pullback.snd _ _ : functorBar qB qC f g ⟶ leftModuleOfFunctor qC g)
        (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) :=
  ⟨FurtherTheory.FunctorBar.isLeftTensored_rightModuleOfFunctor hp hqB hf,
    LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hqC hg,
    IsPullback.of_hasPullback _ _⟩

/-- **The bar construction is coCartesian over the base.** -/
theorem isCoCartesianFibration_bar (hp : IsCoCartesianFibration p)
    (hqB : IsCoCartesianFibration qB) (hqC : IsCoCartesianFibration qC)
    (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g) :
    IsCoCartesianFibration (X := functorBar qB qC f g)
      (barToBase p (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g)) := by
  have := hp.1
  have hl := leftModuleOfFunctor.isIsofibration_toAlgebra (f := g) hp hqC
  have : InnerFibration (leftModuleOfFunctor.toAlgebra qC g) := hl.2.2.1
  exact isCoCartesianFibration_fibreProduct
    (IsPullback.of_hasPullback (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)).flip rfl rfl
    (FurtherTheory.ModuleReversal.isCoCartesianFibration_module hf hp hqB)
    (hg.isCoCartesianFibration_module hp hqC) hp
    (fun d hd => ((FurtherTheory.ModuleReversal.isCoCartesianEdge_module_iff hf hp hqB d).1 hd).1)
    (fun d hd => ((hg.isCoCartesianEdge_module_iff hp hqC d).1 hd).1)
    fun s => isIsofibration_fibreMap p (leftModuleOfFunctor.toAlgebra qC g) hl s

/-- The objects of the bar construction over `[n]`. -/
noncomputable abbrev barLevel (p : A ⟶ NDelta.{u} 1) (qB : B ⟶ NDelta.{u} 1)
    (qC : C ⟶ NDelta.{u} 1) (f : A ⟶ B) (g : A ⟶ C) (n : ℕ) : (functorBar qB qC f g).Subcomplex :=
  fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g))
    (NDelta.pt fun _ => ⦋n⦌)

/-- **The levels of the bar construction.**  For monoidal functors of monoidal infinity-categories
it is `B × Aⁿ × C` over `[n]`: the product of `B`, of the families of `n` objects of `A` and of
`C`. -/
theorem bar_levels (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hqC : IsDeltaMonoidal 1 qC) (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g)
    (n : ℕ) :
    ∃ (b : (barLevel p qB qC f g n : SSet.{u}) ⟶ (deltaUnderlying 1 qB : SSet.{u}))
      (a : (barLevel p qB qC f g n : SSet.{u}) ⟶ (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}))
      (c : (barLevel p qB qC f g n : SSet.{u}) ⟶ (deltaUnderlying 1 qC : SSet.{u})),
      IsEquivalence (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift b a) c) ∧
        a ≫ (fibre p _).ι = (barLevel p qB qC f g n).ι ≫ pullback.fst _ _ ≫
          rightModuleOfFunctor.toAlgebra qB f := by
  obtain ⟨w, hw, h⟩ :=
    FurtherTheory.FunctorBar.exists_isEquivalence_functorLevel hp hqB hqC hf hg n
  refine ⟨w ≫ fst _ _ ≫ fst _ _, w ≫ fst _ _ ≫ snd _ _, w ≫ snd _ _, ?_, ?_⟩
  · rwa [← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id, lift_fst_snd,
      Category.comp_id]
  · simpa only [Category.assoc] using h

/-- **Every `M ×_A N` is a bar construction.**  For `M` tensored from the right and `N` tensored
from the left over a monoidal infinity-category `A`, whatever they are, `M ×_A N` is, over `A`,
equivalent to the bar construction of two maps out of `A`. -/
theorem exists_functorBar_of_tensored {M N : SSet.{u}} {r : M ⟶ A} {l : N ⟶ A}
    (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l) :
    ∃ (B C : SSet.{u}) (qB : B ⟶ NDelta.{u} 1) (qC : C ⟶ NDelta.{u} 1) (f : A ⟶ B) (g : A ⟶ C)
      (w : functorBar qB qC f g ⟶ pullback r l), IsEquivalence w ∧
        w ≫ pullback.fst r l ≫ r = pullback.fst _ _ ≫ rightModuleOfFunctor.toAlgebra qB f := by
  obtain ⟨_, -, hr', -⟩ := hr.isIsofibration
  have := hl.isIsofibration.1
  obtain ⟨B, C, qB, qC, f, g, w, hw, h⟩ := FurtherTheory.MappingCylinder.exists_bar r l
  have : InnerFibration (pullback.snd r l) := ⟨MorphismProperty.pullback_snd r l hr'.mem⟩
  have : Quasicategory (pullback r l) := quasicategory_of_innerFibration (pullback.snd r l)
  have := quasicategory_of_trivialFibrations hw
  exact ⟨B, C, qB, qC, f, g, w, isEquivalence_of_trivialFibration w fun n => hw _ inferInstance, h⟩

/-- **Squares that commute up to equivalence lose nothing.**  For a square of monoidal functors
that commutes up to natural equivalence there is a trivial fibration `v` onto `C` through which
`g` factors, and a monoidal functor equivalent to `v ≫ hC` with which the square commutes
strictly, so that it has an exterior product. -/
theorem exists_strict_of_homotopy (hE : IsDeltaMonoidal 1 qE) (hqC : IsCoCartesianFibration qC)
    (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g)
    (hhB : IsMonoidalFunctor qB qE hB) (hhC : IsMonoidalFunctor qC qE hC)
    (h : AreNaturallyEquivalent (g ≫ hC) (f ≫ hB)) :
    ∃ (C' : SSet.{u}) (v : C' ⟶ C) (g' : A ⟶ C') (hC' : C' ⟶ E),
      (MorphismProperty.monomorphisms SSet.{u}).rlp v ∧ IsCoCartesianFibration (v ≫ qC) ∧
        g' ≫ v = g ∧ AreNaturallyEquivalent (v ≫ hC) hC' ∧
        ∃ P, IsExteriorProduct qB (v ≫ qC) qE f g' hB hC' p P := by
  obtain ⟨C', v, g', hC', hv, hm, -, hg', hh', hgv, hsq, he⟩ :=
    FurtherTheory.exists_strict_square hqC hE.isCoCartesianFibration hg hhC h
  exact ⟨C', v, g', hC', hv, hm, hgv, he, exists_isExteriorProduct hE hf hg' hhB hh' hsq⟩

end TensoredInputs

/-- Over the point the one map to the one object is an exterior product. -/
theorem isExteriorProduct_point :
    ∃ P : functorBar (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) (𝟙 _) ⟶
        (deltaUnderlying 1 (𝟙 (NDelta.{u} 1)) : SSet.{u}),
      IsExteriorProduct (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) P := by
  have hv : NDelta.corolla.{u} 1 ∈
      (fibre (𝟙 (NDelta.{u} 1)) (NDelta.corolla 1)).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 rfl
  let o : (deltaUnderlying 1 (𝟙 (NDelta.{u} 1)) : SSet.{u}) _⦋0⦌ := ⟨_, hv⟩
  have hid := MonoidalFunctorModuleSanity.isMonoidalFunctor_id (𝟙 (NDelta.{u} 1))
  refine ⟨SSet.const o, hid, hid, hid, hid, rfl, ?_⟩
  have h₁ := value_comp (𝟙 (NDelta.{u} 1))
  rw [Category.comp_id] at h₁
  rw [h₁, const_comp, comp_const, comp_const]
  exact areNaturallyEquivalent_refl _

/-- A map out of the base that is not over it gives no exterior product, even to the point. -/
theorem not_isExteriorProduct_addMarked
    (P : functorBar (𝟙 (NDelta.{u} 1)) (𝟙 _) NDelta.addMarked NDelta.addMarked ⟶
      (deltaUnderlying 1 (𝟙 (NDelta.{u} 1)) : SSet.{u})) :
    ¬ IsExteriorProduct (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) NDelta.addMarked NDelta.addMarked (𝟙 _)
      (𝟙 _) (𝟙 _) P :=
  fun h => MonoidalFunctorModuleSanity.not_isMonoidalFunctor_addMarked.2 h.1

section Sheaves

open DerivedGeometry DerivedGeometry.Prestack FurtherTheory FurtherNotions.ExternalProduct

/-- **The external product of sheaves is an exterior product.**  For maps `f : X ⟶ Y` and
`g : Z ⟶ Y` of prestacks, the functor `(F, V₁, …, Vₙ, G) ↦ p^* F ⊗ p^* f^* V₁ ⊗ ⋯ ⊗ q^* G` to
sheaves on the fibre product, with projections `p` and `q`, is the exterior product of the square of
pullbacks.  Sheaves on `Z` are taken as sheaves on the path replacement of `g`. -/
theorem isExternalProduct_iff {k : Type u} [CommRing k] {X Y Z : Prestack k} (f : X ⟶ Y) (g : Z ⟶ Y)
    (P : pullback (qcRightModule f).hom (qcModule g).hom ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})) :
    IsExternalProduct f g P ↔
      IsExteriorProduct (associativeMonoidal (qcProj X))
        (associativeMonoidal (qcProj (pathReplacement g)))
        (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
        (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (fibreProduct.fst f g))
        (qcMonoidalPullback (fibreProduct.toPathReplacement f g)) (associativeMonoidal (qcProj Y))
        (barOfEq (qcMonoidalPullback f) _ (ModuleReversal.rightSelfTensored_eq_selfTensored _) ≫
          constantPathsPullback f g ≫ P) :=
  isExternalProduct_iff_isExteriorProduct f g

end Sheaves

end InfinityCat.ExteriorProductSanity
