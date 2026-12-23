import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameDiscrete
import Canon.Lemmas.DerivedGeometry.Laft.SpecPushout
import Canon.Lemmas.DerivedGeometry.PointZeroRing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Classical
import Canon.Lemmas.FurtherNotions.AffineLine.SpecLaft

/-!
# Derived zero loci are locally almost of finite type

The spectrum of the semifree algebra of finitely many equations in finitely many variables is the
fibre product of an affine space and a point over an affine space.  So it is locally almost of
finite type.

## Main results

* `DerivedGeometry.Koszul.isLocallyAlmostOfFiniteType_spec_variableAlgebra`: affine spaces.
* `DerivedGeometry.Koszul.isLocallyAlmostOfFiniteType_spec_algebra`: derived zero loci.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits CoherentNerve InfinityCat CommDGAlgCat
open DerivedGeometry.CellExtension DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.Koszul

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The algebra on the variables, as a semifree algebra. -/
abbrev semifreeVariables (k : Type u) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    (semifreeAlgebras k).Obj :=
  semifreeTotal (B := groundSemifree k) (variableCells k n)

/-- Maps out of the algebra on variables agree when they agree on these. -/
theorem variableAlgebra_hom_ext {n : ℕ} {A : CommDGAlgCat.{u} k} {φ ψ : variableAlgebra k n ⟶ A}
    (h : ∀ i, φ.hom.toAlgHom (variableCycle k n i).1 = ψ.hom.toAlgHom (variableCycle k n i).1) :
    φ = ψ :=
  CellExtension.hom_ext (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (Subsingleton.elim _ _)))
    fun i => h i.down

/-- Cycles of degree zero give a map out of the algebra on variables. -/
theorem exists_variableAlgebra_hom {n : ℕ} {A : CommDGAlgCat.{u} k} (x : Fin n → A.zeroCycles) :
    ∃ φ : variableAlgebra k n ⟶ A, ∀ i, φ.hom.toAlgHom (variableCycle k n i).1 = (x i).1 :=
  ⟨CellExtension.liftCycles (ι := ULift.{u} (Fin n)) (fun _ => 0) (fun _ => 0)
      (fun _ => zero_mem _) (fun _ => map_zero (groundAlgebra k).obj.d) (fromGround A)
      (y := fun i => (x i.down).1) (fun i => (x i.down).2.1)
      fun i => (x i.down).2.2.trans (map_zero _).symm,
    fun _ => CellExtension.lift_gen _ _ _ _⟩

/-- The point is locally almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_spec_ground :
    (Spec ((toAnimated k).app _ (CoherentNerve.vertexOf (C := (semifreeAlgebras k).Obj)
      (groundSemifree k)))).IsLocallyAlmostOfFiniteType :=
  isLocallyAlmostOfFiniteType_spec_of_isStronglyInitial
    (isLocallyAlmostOfFiniteType_point (k := k))
    ((SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k).isStronglyInitial_app
      (isStronglyInitial_groundSemifree k)) rfl

/-- One more variable is a pushout. -/
theorem exists_isPushout_variableAlgebra (k : Type u) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    ∃ (i : variableAlgebra k 1 ⟶ variableAlgebra k (n + 1))
      (j : variableAlgebra k n ⟶ variableAlgebra k (n + 1)),
      IsPushout (variableCells k 1).incl (variableCells k n).incl i j := by
  obtain ⟨i, hi⟩ := exists_variableAlgebra_hom fun _ : Fin 1 =>
    variableCycle k (n + 1) (Fin.last n)
  obtain ⟨j, hj⟩ := exists_variableAlgebra_hom fun l : Fin n => variableCycle k (n + 1) l.castSucc
  choose d hd using fun s : PushoutCocone (variableCells k 1).incl (variableCells k n).incl =>
    exists_variableAlgebra_hom (Fin.snoc (α := fun _ => s.pt.zeroCycles)
      (fun l => zeroCyclesMap s.inr (variableCycle k n l))
      (zeroCyclesMap s.inl (variableCycle k 1 0)))
  refine ⟨i, j, ⟨ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (Subsingleton.elim _ _))⟩,
    ⟨PushoutCocone.IsColimit.mk _ d (fun s => variableAlgebra_hom_ext fun l => ?_)
      (fun s => variableAlgebra_hom_ext fun l => ?_) fun s m h₁ h₂ =>
        variableAlgebra_hom_ext fun l => ?_⟩⟩
  · refine (congrArg (d s).hom.toAlgHom (hi l)).trans ((hd s _).trans ?_)
    rw [Fin.snoc_last, Subsingleton.elim l 0]
    rfl
  · refine (congrArg (d s).hom.toAlgHom (hj l)).trans ((hd s _).trans ?_)
    rw [Fin.snoc_castSucc]
    rfl
  · rw [hd]
    refine Fin.lastCases ?_ (fun l => ?_) l
    · rw [Fin.snoc_last, ← hi 0]
      exact congrArg (fun φ : variableAlgebra k 1 ⟶ s.pt => φ.hom.toAlgHom _) h₁
    · rw [Fin.snoc_castSucc, ← hj l]
      exact congrArg (fun φ : variableAlgebra k n ⟶ s.pt => φ.hom.toAlgHom _) h₂

/-- An algebra without higher homology whose `H₀` is a polynomial ring is quasi-isomorphic to the
algebra on the variables. -/
theorem exists_isHomologyBijective_variableAlgebra {n : ℕ} {A : CommDGAlgCat.{u} k}
    (hA : ∀ q : ℤ, q ≠ 0 → ∀ x ∈ A.obj.deg q, A.obj.d x = 0 → ∃ w, A.obj.d w = x)
    (e : MvPolynomial (Fin n) k ≃ₐ[k] A.zeroHomology) :
    ∃ φ : variableAlgebra k n ⟶ A, IsHomologyBijective φ := by
  have hsurj : Function.Surjective A.toZeroHomology := Ideal.Quotient.mk_surjective
  choose x hx using fun i => hsurj (e (MvPolynomial.X i))
  obtain ⟨φ, hφ⟩ := exists_variableAlgebra_hom x
  have h : (zeroHomologyMap φ).comp (Presentation.classMap (variableCycle k n)) = e.toAlgHom := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Eq.trans ?_ (hx i)
    rw [AlgHom.comp_apply, Presentation.classMap, AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact congrArg A.toZeroHomology (Subtype.ext (hφ i))
  refine ⟨φ, isHomologyBijective_of_degree_zero φ (fun q hq y hy _ => ⟨0, ?_⟩) hA
    ⟨fun a b hab => ?_, fun c => ?_⟩⟩
  · rw [eq_zero_of_mem mem_deg_zero hq hy, map_zero]
  · have key : ∀ c, ∃ p, Presentation.classMap (variableCycle k n) p = c := fun c => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨p, hp⟩ := substitution_bijective.2 z.1
      exact ⟨p, congrArg (variableAlgebra k n).toZeroHomology (Subtype.ext hp)⟩
    obtain ⟨p, rfl⟩ := key a
    obtain ⟨q, rfl⟩ := key b
    exact congrArg _ (e.injective (((DFunLike.congr_fun h p).symm.trans hab).trans
      (DFunLike.congr_fun h q)))
  · obtain ⟨p, rfl⟩ := e.surjective c
    exact ⟨Presentation.classMap (variableCycle k n) p, DFunLike.congr_fun h p⟩

/-- The affine line is locally almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_spec_variable :
    (Spec ((toAnimated k).app _
      (CoherentNerve.vertexOf (semifreeVariables k 1)))).IsLocallyAlmostOfFiniteType := by
  have := animatedAlgebras.quasicategory k
  let B := CommAlgCat.of k (MvPolynomial (Fin 1) k)
  obtain ⟨φ, hφ⟩ := exists_isHomologyBijective_variableAlgebra (A := (resolvedObj k B).1)
    (fun q hq x hx hdx => (mem_homogeneousBoundaries_resolvedObj B hq ⟨x, hx, hdx⟩).imp
      fun _ h => h.2)
    (AlgEquiv.ofBijective (resolvedZeroProj B) (bijective_resolvedZeroProj B)).symm
  refine (isLocallyAlmostOfFiniteType_spec_iff (R := semifreeVariables k 1)
    (S := resolvedObj k B) hφ).2 ?_
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm.exists_edge
    (nerveEquiv.symm B)
  obtain ⟨I⟩ := he.nonempty_invStruct
  rw [← resolvedPoints_app_vertex]
  refine isLocallyAlmostOfFiniteType_spec_of_invStruct I ?_
  have h : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm B) =
      animatedAlgebras.ofAlgebra (MvPolynomial (Fin 1) k) := Subtype.ext
    ((SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex
      ((homOfVertex_curry (algebraPointsMap k) _).trans (algebraPointsMap_const k B))))
  exact h ▸ FurtherNotions.isLocallyAlmostOfFiniteType_spec_polynomials k

/-- **Affine spaces are locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_spec_variableAlgebra (n : ℕ) :
    (Spec ((toAnimated k).app _
      (CoherentNerve.vertexOf (semifreeVariables k n)))).IsLocallyAlmostOfFiniteType := by
  induction n with
  | zero =>
    obtain ⟨φ, -⟩ := exists_variableAlgebra_hom (A := groundAlgebra k) (n := 0) Fin.elim0
    exact (isLocallyAlmostOfFiniteType_spec_iff
      (R := semifreeVariables k 0) (S := groundSemifree k)
      (isHomologyBijective_of_inverse (f := φ) (g := (variableCells k 0).incl)
        (variableAlgebra_hom_ext fun i => i.elim0)
        (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (Subsingleton.elim _ _))))).2
      isLocallyAlmostOfFiniteType_spec_ground
  | succ n ih =>
    obtain ⟨i, j, sq⟩ := exists_isPushout_variableAlgebra k n
    exact isLocallyAlmostOfFiniteType_spec_of_isPushout (R := groundSemifree k)
      (S := semifreeVariables k n) (D := semifreeVariables k (n + 1)) (variableCells k 1) sq
      isLocallyAlmostOfFiniteType_spec_ground ih isLocallyAlmostOfFiniteType_spec_variable

/-- The equations are pulled back from the coordinates. -/
theorem push_equationCells {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
    {g : variableAlgebra k m ⟶ variableAlgebra k n} (hg : ∀ j, g.hom.toAlgHom
      (variableCycle k m j).1 = Presentation.substitution (variableCycle k n) (f j)) :
    (equationCells (MvPolynomial.X : Fin m → MvPolynomial (Fin m) k)).push g = equationCells f := by
  have h : ∀ j : ULift.{u} (Fin m), g.hom.toAlgHom (Presentation.substitution (variableCycle k m)
      (MvPolynomial.X j.down)) = Presentation.substitution (variableCycle k n) (f j.down) :=
    fun j => by rw [Presentation.substitution_X, hg]
  have hv : ((equationCells (MvPolynomial.X : Fin m → MvPolynomial (Fin m) k)).push g).val =
      (equationCells f).val :=
    funext fun j => (pushCoeff_coeff _ g _).trans (congrArg _ (h j))
  unfold equationCells at hv ⊢
  unfold CellExtension.ofCycles CellExtension.push at hv ⊢
  congr 1

/-- The equations of the origin resolve the ground ring. -/
theorem exists_isHomologyBijective_coordinates [IsNoetherianRing k] (m : ℕ) :
    ∃ φ : algebra (MvPolynomial.X : Fin m → MvPolynomial (Fin m) k) ⟶ groundAlgebra k,
      IsHomologyBijective φ := by
  classical
  let f : Fin m → MvPolynomial (Fin m) k := MvPolynomial.X
  have hsub : ∀ j, Presentation.substitution (0 : Fin m → (groundAlgebra k).zeroCycles) (f j) = 0 :=
    fun j => Presentation.substitution_X _ j
  obtain ⟨φ, -, -⟩ := exists_hom (A := groundAlgebra k) f 0 0 (fun _ => zero_mem _)
    fun j => (map_zero _).trans (hsub j).symm
  -- the classes of degree zero are scalars on both sides
  have hf : ∀ a : (algebra f).zeroHomology, ∃ r : k, algebraMap k _ r = a := fun a => by
    obtain ⟨p, rfl⟩ := classMap_surjective f a
    have h : Presentation.classMap (coordinate f) =
        (Algebra.ofId k _).comp (MvPolynomial.aeval 0) := MvPolynomial.algHom_ext fun j => by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, Pi.zero_apply, map_zero]
      exact RingHom.mem_ker.1 (ker_classMap f ▸ Ideal.subset_span ⟨j, rfl⟩)
    exact ⟨_, (DFunLike.congr_fun h p).symm⟩
  have hk : Function.Injective (algebraMap k (groundAlgebra k).zeroHomology) :=
    (injective_iff_map_eq_zero _).2 fun r hr => by
      obtain ⟨b, hb, hb'⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hr
      rw [eq_zero_of_mem_groundDeg k (by norm_num) hb, map_zero] at hb'
      exact hb'.symm
  refine ⟨φ, isHomologyBijective_of_degree_zero φ (fun q hq x hx hdx => ?_)
    (fun q hq x hx hdx => ⟨0, by rw [eq_zero_of_mem_groundDeg k hq hx, map_zero]⟩)
    ⟨fun a b hab => ?_, fun c => ?_⟩⟩
  · obtain hq' | ⟨q, rfl⟩ := (lt_or_ge q 0).imp id Int.eq_ofNat_of_zero_le
    · exact ⟨0, (map_zero _).trans (eq_zero_of_isSemifree_of_neg
        (isSemifree_total (equationCells f) (isSemifree_total (variableCells k m)
          (isSemifree_groundAlgebra k))) q hq' x hx).symm⟩
    · obtain ⟨w, -, hw⟩ := exists_d_eq_of_mul_eq_one f (classMap_surjective f) (ker_classMap f)
        (N := 1) (by
          rw [mul_one]
          ext i j
          rw [Matrix.of_apply, MvPolynomial.pderiv_X, Matrix.one_apply, Pi.single_apply]
          split_ifs
          · exact map_one _
          · exact map_zero _)
        (by omega) hx hdx
      exact ⟨w, hw⟩
  · obtain ⟨r, rfl⟩ := hf a
    obtain ⟨s, rfl⟩ := hf b
    rw [AlgHom.commutes, AlgHom.commutes] at hab
    rw [hk hab]
  · obtain ⟨⟨(r : k), -⟩, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨algebraMap k _ r, AlgHom.commutes _ r⟩

/-- **Derived zero loci are locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_spec_algebra [IsNoetherianRing k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) (hf : IsSemifree (algebra f)) :
    (Spec ((toAnimated k).app _ (algebraVertex ⟨algebra f, hf⟩))).IsLocallyAlmostOfFiniteType := by
  let A := semifreeVariables k
  obtain ⟨g, hg⟩ := exists_variableAlgebra_hom fun j => MvPolynomial.aeval (variableCycle k n) (f j)
  let F := equationCells (MvPolynomial.X : Fin m → MvPolynomial (Fin m) k)
  obtain ⟨φ, hφ⟩ := exists_isHomologyBijective_coordinates (k := k) m
  have h := isLocallyAlmostOfFiniteType_spec_of_isPushout (R := A m) (S := A n)
    (D := semifreeTotal (B := A n) (F.push g)) F (F.isPushout_pushHom g)
    (isLocallyAlmostOfFiniteType_spec_variableAlgebra m)
    (isLocallyAlmostOfFiniteType_spec_variableAlgebra n)
    ((isLocallyAlmostOfFiniteType_spec_iff (R := semifreeTotal (B := A m) F)
      (S := groundSemifree k) hφ).2 isLocallyAlmostOfFiniteType_spec_ground)
  rw [push_equationCells f hg] at h
  exact h

end DerivedGeometry.Koszul

end
