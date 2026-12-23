import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelComparison
import Canon.Lemmas.DerivedGeometry.EtaleLift.PathClasses
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothSquareAlgebras
import Canon.Lemmas.DerivedGeometry.SmoothDescent.IdempotentDecomposition
import Canon.Lemmas.DerivedGeometry.SupportConditions.LevelClasses
import Canon.Lemmas.InfinityCat.CoCartesianFactor

/-!
# Paths out of what an idempotent cuts out

A flat map of semifree algebras that on `H₀` is surjective with kernel killed by a class going to
one is coCartesian over `H₀`.  So maps out of the source on which that class becomes one factor
through it up to homotopy, and two maps out of the target into a connective algebra are the ends
of a path as soon as their composites with it are.  Paths into a connective algebra compose, as
maps into its resolution are homotopic exactly when their images are the ends of a path.

## Main results

* `DerivedGeometry.isCoCartesianEdge_algebraEdge_of_idempotent`: coCartesian edges.
* `DerivedGeometry.exists_compStruct_of_idempotent`: factorisations.
* `DerivedGeometry.exists_path_of_comp_path`: paths descend.
* `DerivedGeometry.exists_path_trans`: paths compose.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {R S : (semifreeAlgebras k).Obj}

section

variable {T : CommDGAlgCat.{u} k} (hT : ∀ m : ℤ, m < 0 → ∀ x ∈ T.obj.deg m, x = 0)

include hT in
/-- Lifts to the resolution of the ends of a path have one class. -/
theorem classOfHom_eq_of_path_resolution {l l' : R.1 ⟶ semifreeResolution T}
    (P : R.1 ⟶ PathForms.obj T) {v v' : Fin 2}
    (hv : P ≫ PathForms.eval T v = l ≫ resolutionProj T)
    (hv' : P ≫ PathForms.eval T v' = l' ≫ resolutionProj T) :
    classOfHom (homOfMap (X := R) (Y := ⟨_, isSemifree_semifreeResolution T⟩) l) =
      classOfHom (homOfMap (X := R) (Y := ⟨_, isSemifree_semifreeResolution T⟩) l') := by
  let T' : (semifreeAlgebras k).Obj :=
    ⟨semifreeResolution T, isSemifree_semifreeResolution T⟩
  let q : T'.1 ⟶ T := resolutionProj T
  have hq := surjective_resolutionProj T hT
  have hqk := resolutionProj_exists_primitive T
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  obtain ⟨H, hH⟩ := PathForms.exists_lift_resolution GR hT P
  have heval : ∀ i, (H ≫ PathForms.eval T'.1 i) ≫ q = P ≫ PathForms.eval T i := fun i => by
    rw [← hH, Category.assoc, Category.assoc]
    exact congrArg (H ≫ ·) (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
      (AlgHom.ext fun x => (PathForms.eval_map q i x).symm)))
  have hone : ∀ {g g' : R.1 ⟶ T'.1}, g ≫ q = g' ≫ q →
      classOfHom (homOfMap (X := R) (Y := T') g) = classOfHom (homOfMap (X := R) (Y := T') g') :=
    fun {g g'} h => by
      obtain ⟨γ, h₁, h₀⟩ := exists_edge_of_map_over (X := R) (Y := T') hq hqk h
      exact ((homMk_edgeOfHom_eq_iff _ _).2 ⟨γ, h₁, h₀⟩).symm
  have hend := classOfHom_eq_of_path (X := R) (Z := T') H rfl rfl
  have hends : ∀ i j, classOfHom (homOfMap (X := R) (Y := T') (H ≫ PathForms.eval T'.1 i)) =
      classOfHom (homOfMap (X := R) (Y := T') (H ≫ PathForms.eval T'.1 j)) := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [rfl, hend, hend.symm, rfl]
  exact (hone (hv.symm.trans (heval v).symm)).trans
    ((hends v v').trans (hone ((heval v').trans hv')))

/-- Lifts to the resolution with one class give the ends of a path. -/
theorem exists_path_of_classOfHom_resolution {l l' : R.1 ⟶ semifreeResolution T}
    (h : classOfHom (homOfMap (X := R) (Y := ⟨_, isSemifree_semifreeResolution T⟩) l) =
      classOfHom (homOfMap (X := R) (Y := ⟨_, isSemifree_semifreeResolution T⟩) l')) :
    ∃ Q : R.1 ⟶ PathForms.obj T, Q ≫ PathForms.eval T 0 = l ≫ resolutionProj T ∧
      Q ≫ PathForms.eval T 1 = l' ≫ resolutionProj T := by
  obtain ⟨Q, hQ₀, hQ₁⟩ := exists_path_of_classOfHom_eq (X := R)
    (Z := ⟨_, isSemifree_semifreeResolution T⟩) h
  refine ⟨Q ≫ PathForms.map (resolutionProj T), ?_, ?_⟩
  all_goals rw [Category.assoc]
  · rw [← hQ₀, Category.assoc]
    exact congrArg (Q ≫ ·) (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
      (AlgHom.ext fun x => PathForms.eval_map (resolutionProj T) 0 x)))
  · rw [← hQ₁, Category.assoc]
    exact congrArg (Q ≫ ·) (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
      (AlgHom.ext fun x => PathForms.eval_map (resolutionProj T) 1 x)))

include hT in
/-- **Paths compose.** -/
theorem exists_path_trans {f g h : R.1 ⟶ T} (P Q : R.1 ⟶ PathForms.obj T) {v v' w w' : Fin 2}
    (hv : P ≫ PathForms.eval T v = f) (hv' : P ≫ PathForms.eval T v' = g)
    (hw : Q ≫ PathForms.eval T w = g) (hw' : Q ≫ PathForms.eval T w' = h) :
    ∃ S : R.1 ⟶ PathForms.obj T, S ≫ PathForms.eval T 0 = f ∧ S ≫ PathForms.eval T 1 = h := by
  have hq := surjective_resolutionProj T hT
  have hqk := resolutionProj_exists_primitive T
  obtain ⟨a, ha⟩ := exists_map_over (Y := ⟨_, isSemifree_semifreeResolution T⟩) (X := R) hq hqk f
  obtain ⟨b, hb⟩ := exists_map_over (Y := ⟨_, isSemifree_semifreeResolution T⟩) (X := R) hq hqk g
  obtain ⟨c, hc⟩ := exists_map_over (Y := ⟨_, isSemifree_semifreeResolution T⟩) (X := R) hq hqk h
  rw [← ha, ← hc]
  exact exists_path_of_classOfHom_resolution
    ((classOfHom_eq_of_path_resolution hT P (hv.trans ha.symm) (hv'.trans hb.symm)).trans
      (classOfHom_eq_of_path_resolution hT Q (hw.trans hb.symm) (hw'.trans hc.symm)))

end

variable {ψ : R.1 ⟶ S.1} {a : R.1.zeroCycles}
  (hψ : IsFlatMap ψ) (ha : zeroHomologyMap ψ (CommDGAlgCat.toZeroHomology R.1 a) = 1)
  (hsurj : Function.Surjective (zeroHomologyMap ψ))
  (hker : ∀ x, zeroHomologyMap ψ x = 0 → CommDGAlgCat.toZeroHomology R.1 a * x = 0)

omit [Algebra ℚ k] in
include ha hsurj hker in
/-- On `H₀` such a map is the localisation at the class. -/
theorem isLocalization_away_of_idempotent :
    letI := (zeroHomologyMap ψ).toRingHom.toAlgebra
    IsLocalization.Away (CommDGAlgCat.toZeroHomology R.1 a) S.1.zeroHomology := by
  let := (zeroHomologyMap ψ).toRingHom.toAlgebra
  refine IsLocalization.Away.mk (CommDGAlgCat.toZeroHomology R.1 a) (ha.symm ▸ isUnit_one)
    (fun y => ?_) fun x y hxy => ⟨1, ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨0, x, by rw [pow_zero, mul_one]; rfl⟩
  · rw [pow_one, ← sub_eq_zero, ← mul_sub]
    exact hker _ ((map_sub _ x y).trans (sub_eq_zero.2 hxy))

include hψ ha hsurj hker in
/-- **Such a map is coCartesian over `H₀`.** -/
theorem isCoCartesianEdge_algebraEdge_of_idempotent :
    IsCoCartesianEdge (dgAlgebraPiZero k) (algebraEdge ψ).edge := by
  have key := fun x => zeroClassEquiv_zeroHomologyMap ψ x
  obtain ⟨g, hg⟩ := Localisation.exists_desc_of_eq_one ψ (a := a) (by
    rw [← zeroClassEquiv_toZeroHomology, ← key, ha, map_one])
  refine isCoCartesianEdge_dgEdge_of_localisation g hg
    (bijective_homologyModuleMap hg ?_ (Localisation.isFlatMap_incl a).2 hψ.2)
  have hcomp : ∀ x, homologyZeroMap g (homologyZeroMap (Localisation.incl a) x) =
      homologyZeroMap ψ x := fun x =>
    (DFunLike.congr_fun (homologyZeroMap_comp (Localisation.incl a) g) x).symm.trans
      (congrArg (fun F : R.1 ⟶ S.1 => homologyZeroMap F x) hg)
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · let := (homologyZeroMap (Localisation.incl a)).toAlgebra
    have := Localisation.isLocalization_homologyZeroMap a
    obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj (zeroCycleClass R.1 a) y
    obtain ⟨x, rfl⟩ := (zeroClassEquiv R.1).surjective x
    have hx₀ : zeroHomologyMap ψ x = 0 := by
      refine (zeroClassEquiv S.1).injective ?_
      rw [key, map_zero, ← hcomp]
      exact (congrArg (homologyZeroMap g) hx).symm.trans (by rw [map_mul, hy, zero_mul])
    have h₁ : zeroCycleClass R.1 a * zeroClassEquiv R.1 x = 0 := by
      rw [← zeroClassEquiv_toZeroHomology, ← map_mul, hker x hx₀, map_zero]
    have hu : IsUnit (algebraMap R.1.homologyZero (Localisation.algebra a).homologyZero
        (zeroCycleClass R.1 a)) := IsLocalization.Away.algebraMap_isUnit _
    refine ((hu.pow (m + 1)).mul_left_eq_zero).1 ?_
    rw [pow_succ, ← mul_assoc, hx, ← map_mul, mul_comm, h₁, map_zero]
  · obtain ⟨y, rfl⟩ := (zeroClassEquiv S.1).surjective y
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨_, (hcomp _).trans (key x).symm⟩

include hψ ha hsurj hker in
/-- **Factorisations.**  A map on which the class becomes one factors through such a map up to
homotopy. -/
theorem exists_compStruct_of_idempotent {A : (semifreeAlgebras k).Obj}
    (f : R.1 ⟶ A.1) (hf : zeroHomologyMap f (CommDGAlgCat.toZeroHomology R.1 a) = 1) :
    ∃ φ : S.1 ⟶ A.1,
      Nonempty (SSet.Edge.CompStruct (algebraEdge ψ) (algebraEdge φ) (algebraEdge f)) := by
  have hnat := congrArg (fun F : CommAlgCat.of k R.1.zeroHomology ⟶ _ => F.hom
    (CommDGAlgCat.toZeroHomology R.1 a)) (constantsClass_naturality (X := R) (Y := A) f)
  obtain ⟨l, hl, -⟩ := (Localisation.existsUnique_of_isUnit R a (E := S) ψ
    (isLocalization_away_of_idempotent ha hsurj hker)).2 _
    (edgeMap (dgAlgebraPiZero k) (dgEdge (X := R) (Y := A) f)) (by
      rw [edgeMap_dgEdge (X := R) (Y := A) f]
      simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hnat ⊢
      rw [← AlgHom.comp_apply (eqToHom (pointRing_dgVertex R)).hom, ← CommAlgCat.hom_comp,
        eqToHom_trans, eqToHom_refl, CommAlgCat.hom_id, AlgHom.id_apply, hnat]
      simp [hf])
  obtain ⟨r, -, ⟨s⟩⟩ := (isCoCartesianEdge_algebraEdge_of_idempotent hψ ha hsurj hker
    ).exists_comp_eq (algebraEdge f) l hl
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq r
  obtain rfl := SSet.Edge.ext hφ
  exact ⟨φ, ⟨s⟩⟩

include hψ ha hsurj hker in
/-- **Paths descend.**  Two maps out of the target into a connective algebra are the ends of a
path when their composites with such a map are values of one. -/
theorem exists_path_of_comp_path {T : CommDGAlgCat.{u} k}
    (hT : ∀ m : ℤ, m < 0 → ∀ x ∈ T.obj.deg m, x = 0) {f f' : S.1 ⟶ T}
    (P : R.1 ⟶ PathForms.obj T) {v v' : Fin 2} (hv : P ≫ PathForms.eval T v = ψ ≫ f)
    (hv' : P ≫ PathForms.eval T v' = ψ ≫ f') :
    ∃ Q : S.1 ⟶ PathForms.obj T, Q ≫ PathForms.eval T 0 = f ∧ Q ≫ PathForms.eval T 1 = f' := by
  have := quasicategory_dgAlgebra k
  let T' : (semifreeAlgebras k).Obj :=
    ⟨semifreeResolution T, isSemifree_semifreeResolution T⟩
  let q : T'.1 ⟶ T := resolutionProj T
  have hq := surjective_resolutionProj T hT
  have hqk := resolutionProj_exists_primitive T
  obtain ⟨l, hl⟩ := exists_map_over (X := S) (Y := T') hq hqk f
  obtain ⟨l', hl'⟩ := exists_map_over (X := S) (Y := T') hq hqk f'
  have hcl : classOfHom (homOfMap (X := R) (Y := T') (ψ ≫ l)) =
      classOfHom (homOfMap (X := R) (Y := T') (ψ ≫ l')) :=
    classOfHom_eq_of_path_resolution hT P
      (hv.trans ((congrArg (ψ ≫ ·) hl).symm.trans (Category.assoc ψ l q).symm))
      (hv'.trans ((congrArg (ψ ≫ ·) hl').symm.trans (Category.assoc ψ l' q).symm))
  have hcomp : homMk (V := (SSet.truncation 2).obj (DGAlgebra k)) (algebraEdge ψ).toTruncated ≫
      homMk (algebraEdge (S := T') l).toTruncated =
        homMk (algebraEdge ψ).toTruncated ≫ homMk (algebraEdge (S := T') l').toTruncated :=
    (homMk_algebraEdge_comp ψ l).trans (hcl.trans (homMk_algebraEdge_comp ψ l').symm)
  have harrow : arrowBelow (dgAlgebraPiZero k) (algebraEdge (S := T') l) =
      arrowBelow (dgAlgebraPiZero k) (algebraEdge (S := T') l') := by
    obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := DGAlgebra k)
      (homMk (algebraEdge ψ).toTruncated ≫ homMk (algebraEdge (S := T') l).toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ c).2 hc.symm
    obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff _ _ c).2 (hcomp.symm.trans hc.symm)
    obtain ⟨hu, huniv⟩ := Localisation.existsUnique_of_isUnit R a (E := S) ψ
      (isLocalization_away_of_idempotent ha hsurj hker)
    exact (huniv _ _ (hu.map (arrowBelow (dgAlgebraPiZero k) (algebraEdge (S := T') l)).hom)
      ).unique rfl ((arrowBelow_comp s').trans (arrowBelow_comp s).symm)
  rw [← hl, ← hl']
  exact exists_path_of_classOfHom_resolution (R := S) (l := l) (l' := l')
    ((isCoCartesianEdge_algebraEdge_of_idempotent hψ ha hsurj hker).eq_of_comp_eq harrow hcomp)

end DerivedGeometry

end
