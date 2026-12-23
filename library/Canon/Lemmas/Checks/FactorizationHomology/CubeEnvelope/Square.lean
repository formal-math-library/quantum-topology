/-
The nerve of little cubes with an active map as a pullback.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope.Arrows
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope.Simplices
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# The nerve of little cubes with an active map as a pullback

The nerve of `Pair n` is the simplicial set of the little cubes with an active arrow of pointed
finite sets out of them.

## Main results

* `Checks.CubeEnvelope.toActive`: the active arrows of the objects, on nerves.
* `Checks.CubeEnvelope.isPullback_toActive`: the pullback square.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalClosed InfinityCat SSet

noncomputable section

namespace Checks.CubeEnvelope

variable {n : ℕ}

/-- Evaluating arrows at an end is natural. -/
theorem map_comp_evalArrow {X Y : SSet.{u}} (g : X ⟶ Y) (i : Fin 2) :
    (ihom Δ[1]).map g ≫ evalArrow Y i = evalArrow X i ≫ g := by
  rw [evalArrow, evalArrow, Category.assoc, ← ihom.ev_naturality, ← Category.assoc,
    ← Category.assoc]
  rfl

/-- The edge of a vertex of the arrows is natural. -/
theorem edgeOfArrowVertex_map {X Y : SSet.{u}} (g : X ⟶ Y) (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    edgeOfArrowVertex (((ihom Δ[1]).map g).app _ v) = g.app _ (edgeOfArrowVertex v) := by
  rw [edgeOfArrowVertex, edgeOfArrowVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right,
    ← Category.assoc, SSet.yonedaEquiv_comp]

/-- The arrows of pointed finite sets of the objects, in the other nerve. -/
def toPointedArrows (n : ℕ) : SimplicialNerve (Pair n) ⟶ (ihom Δ[1]).obj finPointedNerve.{1} :=
  toArrows n ≫ ofArrows ≫ (ihom Δ[1]).map nfinIso.hom

/-- The arrow of a vertex is the arrow of its object. -/
theorem edgeOfArrowVertex_toPointedArrows (T : (SimplicialNerve (Pair n)) _⦋0⦌) :
    edgeOfArrowVertex ((toPointedArrows n).app _ T) =
      nfinIso.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (Pair.arrow (T.obj ⟨⟨0⟩⟩))) := by
  refine (edgeOfArrowVertex_map _ _).trans (congrArg _ ?_)
  refine Eq.trans ?_ (edgeOfArrowVertex_ofArrows (Arrow.mk (Pair.arrow (T.obj ⟨⟨0⟩⟩))))
  exact congrArg (fun v => edgeOfArrowVertex (ofArrows.app _ v))
    (nerveEquiv.injective (a₁ := (toArrows n).app _ T) rfl)

/-- The arrows of the objects are active. -/
theorem range_toPointedArrows_le :
    Subcomplex.range (toPointedArrows n) ≤ activeArrowCategory (𝟙 finPointedNerve.{1}) := by
  refine le_sSup ?_
  rintro _ ⟨T, rfl⟩
  change FinPointed.IsActive (edgeOfArrowVertex ((toPointedArrows n).app _ T)).down.hom
  rw [edgeOfArrowVertex_toPointedArrows]
  rintro (_ | c) hc
  · rfl
  · exact absurd hc (Option.some_ne_none (Pair.index (T.obj ⟨⟨0⟩⟩) c))

/-- The active arrows of the objects. -/
def toActive (n : ℕ) :
    SimplicialNerve (Pair n) ⟶ (activeArrowCategory (𝟙 finPointedNerve.{1}) : SSet.{1}) :=
  Subcomplex.lift (toPointedArrows n) range_toPointedArrows_le

/-- Morphisms of arrows between equal arrows agree when their two components do. -/
theorem arrow_hom_heq {D : Type u} [Category* D] {A B A' B' : Arrow D} {f : A ⟶ B} {g : A' ⟶ B'}
    (hA : A = A') (hB : B = B') (hl : f.left ≍ g.left) (hr : f.right ≍ g.right) : f ≍ g := by
  subst hA hB
  exact heq_of_eq (CommaMorphism.ext (eq_of_heq hl) (eq_of_heq hr))

/-- The arrows at the vertices of a string of arrows. -/
theorem edgeOfArrowVertex_map_ofArrows {d : SimplexCategoryᵒᵖ}
    (x : (nerve (Arrow FinPtd.{1})).obj d) (θ : ⦋0⦌ ⟶ d.unop) :
    edgeOfArrowVertex (((ihom Δ[1]).obj NFin.{1}).map θ.op (ofArrows.app d x)) =
      ComposableArrows.mk₁ (x.obj (θ.toOrderHom 0)).hom := by
  have h : (nerve (Arrow FinPtd.{1})).map θ.op x = nerveEquiv.symm (x.obj (θ.toOrderHom 0)) :=
    ComposableArrows.ext₀ rfl
  rw [← NatTrans.naturality_apply, h]
  exact edgeOfArrowVertex_ofArrows _

/-- A string of arrows is determined by the map to the arrows of the nerve. -/
theorem ofArrows_app_injective (d : SimplexCategoryᵒᵖ) : Function.Injective (ofArrows.app d) := by
  intro x y h
  have hl : (nerveMap (Arrow.leftFunc (C := FinPtd.{1}))).app d x =
      (nerveMap Arrow.leftFunc).app d y := by
    rw [← ofArrows_comp_evalArrow_zero]
    exact congrArg ((evalArrow NFin.{1} 0).app d) h
  have hr : (nerveMap (Arrow.rightFunc (C := FinPtd.{1}))).app d x =
      (nerveMap Arrow.rightFunc).app d y := by
    rw [← ofArrows_comp_evalArrow_one]
    exact congrArg ((evalArrow NFin.{1} 1).app d) h
  have ho : ∀ i, x.obj i = y.obj i := fun i => by
    have hi := congrArg (fun s => edgeOfArrowVertex (((ihom Δ[1]).obj NFin.{1}).map
      (SimplexCategory.const ⦋0⦌ d.unop i).op s)) h
    simp only [edgeOfArrowVertex_map_ofArrows] at hi
    exact congrArg ComposableArrows.arrowEquiv hi
  exact CategoryTheory.Functor.hext ho fun i j f => arrow_hom_heq (ho i) (ho j)
    (CategoryTheory.Functor.hcongr_hom hl f) (CategoryTheory.Functor.hcongr_hom hr f)

/-- The sources of the arrows are the pointed sets of the little cubes. -/
theorem toPointedArrows_comp_evalArrow_zero : toPointedArrows n ≫ evalArrow _ 0 =
    nerveToCubes n ≫ LittleCubesOperad.liftProj n ≫ nfinIso.hom := by
  rw [toPointedArrows, Category.assoc, Category.assoc, map_comp_evalArrow,
    reassoc_of% ofArrows_comp_evalArrow_zero]
  exact congrArg (· ≫ nfinIso.hom) toArrows_comp_left

/-- The targets of the arrows are the pointed sets of the families. -/
theorem toPointedArrows_comp_evalArrow_one : toPointedArrows n ≫ evalArrow _ 1 =
    CoherentNerve.mapOfEnriched (toFamilies n) ≫
      OperadicNerve.proj (FactorizationHomology.CubeObj.points n)
        FactorizationHomology.CubeObj.continuous_comp ≫ nfinIso.hom := by
  rw [toPointedArrows, Category.assoc, Category.assoc, map_comp_evalArrow,
    reassoc_of% ofArrows_comp_evalArrow_one]
  exact congrArg (· ≫ nfinIso.hom) toArrows_comp_right

/-- The nerve of `Pair n` consists of the little cubes with an active arrow. -/
theorem isPullback_toActive (n : ℕ) : IsPullback (nerveToCubes n) (toActive n)
    (LittleCubesOperad.liftProj n ≫ nfinIso.hom)
    ((activeArrowCategory (𝟙 finPointedNerve.{1})).ι ≫ evalArrow _ 0) := by
  have hw : nerveToCubes n ≫ LittleCubesOperad.liftProj n ≫ nfinIso.hom =
      toActive n ≫ (activeArrowCategory (𝟙 finPointedNerve.{1})).ι ≫ evalArrow _ 0 := by
    rw [toActive, Subcomplex.lift_ι_assoc, toPointedArrows_comp_evalArrow_zero]
  have hb : ∀ d, Function.Injective (((ihom Δ[1]).map nfinIso.{1}.hom).app d) := fun d =>
    ((isIso_iff_bijective _).1 inferInstance).1
  refine IsPullback.of_forall_isPullback_app fun ⟨⟨m⟩⟩ => (Types.isPullback_iff _ _ _ _).2
    ⟨congrArg (fun f => f.app (op ⦋m⦌)) hw, fun S T h => ext_simplex h.1
      (ofArrows_app_injective _ (hb _ (congrArg Subtype.val h.2))), fun S x h => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, ((ihom Δ[1]).map nfinIso.{1}.hom).app (op ⦋m⦌) a = x.1 :=
    ((isIso_iff_bijective _).1 inferInstance).2 x.1
  have h₀ : SSet.yonedaEquiv.symm a ≫ evalArrow _ 0 =
      SSet.yonedaEquiv.symm ((LittleCubesOperad.liftProj n).app (op ⦋m⦌) S) := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_)
    refine ((isIso_iff_bijective (nfinIso.{1}.hom.app (op ⦋m⦌))).1 inferInstance).1 ?_
    refine Eq.trans ?_ h.symm
    exact (congrArg (fun f => f.app (op ⦋m⦌) a)
      (map_comp_evalArrow nfinIso.{1}.hom 0)).symm.trans
        (congrArg ((evalArrow _ 0).app (op ⦋m⦌)) ha)
  obtain ⟨α, hα⟩ := exists_natTrans (D := FinPtd.{1}) (SSet.yonedaEquiv.symm a)
    (F₁ := SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫ evalArrow _ 1)) h₀
    (SSet.yonedaEquiv.symm_apply_apply _).symm
  have hact : ∀ i c, α.app i c ≠ none := fun i c hc => by
    have hx := ArrowVertex.mem_largestWith_zero.1 ((activeArrowCategory (𝟙 finPointedNerve.{1})).map
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x.2)
    rw [← ha, ← NatTrans.naturality_apply, edgeOfArrowVertex_map] at hx
    have hi : edgeOfArrowVertex (((ihom Δ[1]).obj NFin.{1}).map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op a) = ComposableArrows.mk₁ (α.app i) := hα i
    rw [hi] at hx
    exact Option.some_ne_none c (hx (some c) hc)
  obtain ⟨T, hT, hT', hT''⟩ := exists_simplex S.down _ α hact
  refine ⟨T, ULift.ext _ _ hT, Subtype.ext (Eq.trans (congrArg
    (((ihom Δ[1]).map nfinIso.{1}.hom).app (op ⦋m⦌)) ?_) ha)⟩
  have : NFin.{1}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{1}).IsStrictSegal
  refine SSet.yonedaEquiv.symm.injective (hom_ext_arrows (Eq.trans ?_ h₀.symm) ?_ fun v => ?_)
  · refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    refine (congrArg (fun f => f.app (op ⦋m⦌) ((toArrows n).app (op ⦋m⦌) T))
      ofArrows_comp_evalArrow_zero).trans ?_
    refine (congrArg (fun f => f.app (op ⦋m⦌) T) toArrows_comp_left).trans ?_
    exact congrArg ((LittleCubesOperad.liftProj n).app (op ⦋m⦌)) (ULift.ext _ _ hT)
  · refine (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)
    exact (congrArg (fun f => f.app (op ⦋m⦌) ((toArrows n).app (op ⦋m⦌) T))
      ofArrows_comp_evalArrow_one).trans hT'
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.{1}.symm.surjective v
    refine Eq.trans ?_ (hα i).symm
    refine (edgeOfArrowVertex_map_ofArrows ((toArrows n).app (op ⦋m⦌) T)
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)).trans ?_
    exact congrArg (fun f : Arrow FinPtd.{1} => ComposableArrows.mk₁ f.hom) (hT'' i)

end Checks.CubeEnvelope
