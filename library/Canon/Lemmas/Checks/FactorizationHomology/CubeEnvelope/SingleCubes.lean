/-
The little cubes inside their envelope and the families of single cubes.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope
import Canon.Lemmas.FurtherTheory.CubeNerve.SingleCubes

/-!
# The little cubes inside their envelope

The little cubes sit inside their symmetric monoidal envelope as the objects whose active map is
an identity.  The equivalence from the envelope to the families of unions of cubes takes them to
the families of single cubes.

## Main result

* `Checks.CubeEnvelope.incl_comp_comparison`: the two inclusions agree.
-/

open CategoryTheory Limits Simplicial Opposite InfinityCat FactorizationHomology SSet FurtherTheory

noncomputable section

namespace Checks.CubeEnvelope

variable {n : ℕ}

/-- An object each of whose points has its one cube gives the family of single cubes. -/
theorem Pair.family_eq_obj {X : Pair n} (h : X = ⟨X.size, X.size, id⟩) :
    X.family = SingleCubes.obj n X.size ∧ ∀ z, (X.number z : ℕ) = z.1 := by
  obtain ⟨c, s, i⟩ := X
  obtain ⟨rfl, -, h⟩ := Pair.mk.inj h
  obtain rfl : i = id := eq_of_heq h
  refine ⟨congrArg (Sigma.mk c) (funext fun j => ULift.ext _ _ ?_), fun z =>
    congrArg Fin.val (Pair.index_number ⟨c, c, id⟩ z)⟩
  exact (Fintype.card_eq_one_iff (α := {a : Fin c // id a = j})).2
    ⟨⟨j, rfl⟩, fun x => Subtype.ext x.2⟩

/-- A family of morphisms between families of single cubes is determined by its little cubes. -/
theorem sigma_eq_single {X Y : CubeObj.Families n} {m l : ℕ}
    {e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin m} {e' : (Σ i : Fin Y.1, Fin (Y.2 i).down) ≃ Fin l}
    (hX : X = SingleCubes.obj n m) (hY : Y = SingleCubes.obj n l) (he : ∀ z, (e z : ℕ) = z.1)
    (he' : ∀ z, (e' z : ℕ) = z.1) {d : SimplexCategoryᵒᵖ} (s : (SimplicialCategory.sHom X Y).obj d)
    (s' : (SimplicialCategory.sHom (SingleCubes.obj n m) (SingleCubes.obj n l)).obj d)
    (h : ∀ t, CubeObj.forget e e' (OperadicNerve.Fam.simplexMap s t) =
      SingleCubes.toLittle (OperadicNerve.Fam.simplexMap s' t)) :
    (⟨X, Y, s⟩ : Σ X Y : CubeObj.Families n, (SimplicialCategory.sHom X Y).obj d) =
      ⟨SingleCubes.obj n m, SingleCubes.obj n l, s'⟩ := by
  subst hX hY
  obtain rfl : e = SingleCubes.numbering n m := Equiv.ext fun z => Fin.ext (he z)
  obtain rfl : e' = SingleCubes.numbering n l := Equiv.ext fun z => Fin.ext (he' z)
  obtain rfl : s = s' := OperadicNerve.Fam.simplexMap_injective (ContinuousMap.ext fun t =>
    (SingleCubes.bijective_toLittle n m l).1 (h t))
  rfl

/-- The little cubes inside their envelope, as little cubes with an active map. -/
def inclPair (n : ℕ) : LittleCubesOperad.lift.{1} n ⟶ SimplicialNerve (Pair n) :=
  symmetricMonoidalEnvelope.incl (LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom) ≫
    (envelopeIso n).inv

/-- Their cubes are the little cubes. -/
theorem inclPair_comp_nerveToCubes : inclPair n ≫ nerveToCubes n = 𝟙 _ := by
  refine (Category.assoc _ _ _).trans
    ((congrArg _ (isPullback_toActive n).isoPullback_inv_fst).trans (pullback.lift_fst _ _ _))

/-- Their arrows are constant. -/
theorem inclPair_comp_toPointedArrows : inclPair n ≫ toPointedArrows n =
    (LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom) ≫ constArrow _ := by
  have h : toPointedArrows n = toActive n ≫ (activeArrowCategory (𝟙 finPointedNerve.{1})).ι :=
    (Subcomplex.lift_ι _ _).symm
  rw [h]
  refine (Category.assoc _ _ _).trans
    ((congrArg _ ((isPullback_toActive n).isoPullback_inv_snd_assoc _)).trans ?_)
  refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
  exact Subcomplex.lift_ι _ _

/-- The arrow of a vertex of the constant arrows is an identity. -/
theorem edgeOfArrowVertex_constArrow {X : SSet.{1}} (v : X _⦋0⦌) :
    edgeOfArrowVertex ((constArrow X).app _ v) = X.σ 0 v := by
  rw [constArrow, SSet.AssocSemiInert.edgeOfArrowVertex_curry,
    CartesianMonoidalCategory.lift_snd]
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => X.map θ.op v) (Subsingleton.elim _ _)

/-- An object whose arrow is an identity has its one cube at each point. -/
theorem Pair.eq_of_arrow_eq_id {X : Pair n} {Z : FinPtd.{1}}
    (h : Arrow.mk X.arrow = Arrow.mk (𝟙 Z)) : X = ⟨X.size, X.size, id⟩ := by
  obtain rfl : FinPtd.of X.size = Z := congrArg (fun f : Arrow FinPtd.{1} => f.left) h
  exact arrow_obj_injective h

/-- The objects of a simplex whose arrows are constant have their one cube at each point. -/
theorem obj_eq_of_constArrow {d : SimplexCategoryᵒᵖ} {T : (SimplicialNerve (Pair n)).obj d}
    {y : finPointedNerve.{1}.obj d} (h : (toPointedArrows n).app d T = (constArrow _).app d y)
    (a : SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1)))) :
    T.obj a = ⟨(T.obj a).size, (T.obj a).size, id⟩ := by
  have h' := congrArg (fun s => edgeOfArrowVertex (((ihom Δ[1]).obj finPointedNerve.{1}).map
    (SimplexCategory.const ⦋0⦌ d.unop a.as.down).op s)) h
  simp only [← NatTrans.naturality_apply, edgeOfArrowVertex_constArrow,
    edgeOfArrowVertex_toPointedArrows] at h'
  generalize finPointedNerve.{1}.map _ y = z at h'
  obtain ⟨Z, hZ⟩ := (nerveEquiv (C := FinPtd.{1})).symm.surjective (nfinIso.{1}.inv.app (op ⦋0⦌) z)
  obtain rfl : nfinIso.{1}.hom.app (op ⦋0⦌) (nerveEquiv.symm Z) = z := by
    rw [hZ]
    exact congrArg (fun f => f.app (op ⦋0⦌) z) nfinIso.{1}.inv_hom_id
  replace h' := ((isIso_iff_bijective (nfinIso.{1}.hom.app (op ⦋1⦌))).1 inferInstance).1
    (h'.trans (σ_naturality_apply nfinIso.{1}.hom 0 (nerveEquiv.symm Z)).symm)
  exact Pair.eq_of_arrow_eq_id (congrArg ComposableArrows.arrowEquiv
    (h'.trans (nerve.σ_zero_nerveEquiv_symm Z)))

/-- On simplices whose objects have their one cube at each point, the families are the families
of single cubes. -/
theorem mapOfEnriched_eq_nerveMap {d : SimplexCategoryᵒᵖ} (T : (SimplicialNerve (Pair n)).obj d)
    (h : ∀ a, T.obj a = ⟨(T.obj a).size, (T.obj a).size, id⟩) :
    (CoherentNerve.mapOfEnriched (toFamilies n)).app d T =
      (SingleCubes.nerveMap n).app d ((nerveToCubes n).app d T) := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun a b e s => ?_
  refine sigma_eq_single (Pair.family_eq_obj (h a)).1 (Pair.family_eq_obj (h b)).1
    (Pair.family_eq_obj (h a)).2 (Pair.family_eq_obj (h b)).2 _ _ fun t => ?_
  exact ((SingleCubes.homeomorph n _ _).apply_symm_apply _).symm

/-- Their families are the families of single cubes. -/
theorem inclPair_comp_toFamilies :
    inclPair n ≫ CoherentNerve.mapOfEnriched (toFamilies n) = SingleCubes.nerveMap n := by
  ext d S
  have h₁ := congrArg (fun f => f.app d S) (inclPair_comp_nerveToCubes (n := n))
  have h₂ := congrArg (fun f => f.app d S) (inclPair_comp_toPointedArrows (n := n))
  exact (mapOfEnriched_eq_nerveMap _ (obj_eq_of_constArrow h₂)).trans
    (congrArg ((SingleCubes.nerveMap n).app d) h₁)

/-- The equivalence takes the little cubes inside their envelope to the families of single
cubes. -/
theorem incl_comp_comparison :
    symmetricMonoidalEnvelope.incl (LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom) ≫
      comparison n = SingleCubes.nerveMap n ≫ (familiesIso n).hom :=
  (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (familiesIso n).hom) inclPair_comp_toFamilies))

end Checks.CubeEnvelope
