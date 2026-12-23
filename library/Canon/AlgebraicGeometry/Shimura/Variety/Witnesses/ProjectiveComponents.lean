/-
The group of components of the Shimura varieties of `PGL₂` over the rational numbers is not trivial.
-/
import Canon.AlgebraicGeometry.Group.Reductive.Semisimple.Sanity
import Canon.AlgebraicGeometry.Shimura.Variety
import Canon.NumberTheory.Automorphic.ArithmeticSubgroup.Sanity
import Canon.AlgebraicGeometry.Shimura.Variety.Witnesses.ProjectiveLinear
import Canon.Lemmas.ComplementaryLemmas.Shimura.SimplyConnected

/-!
# The components of `PGL₂`

The group `PGL₂` over `ℚ` equals its derived group, and `SL₂` is its simply connected cover. Not
every element of `PGL₂` over the finite adèles acts trivially on the components of a Shimura
variety: the determinant, modulo squares and rational numbers, is an obstruction.

* `ComplementaryLemmas.ProjectiveLinear.projective`: `PGL₂` as an algebraic subgroup of `GL(ℚ³)`.
* `ComplementaryLemmas.ProjectiveLinear.pointsEquiv`: its points are the elements of `PGL₂`.
* `ComplementaryLemmas.ProjectiveLinear.isCentralIsogeny_cover`: `SL₂` is a central cover of it.
* `ComplementaryLemmas.ProjectiveLinear.points_eq_commutator`: it is its own derived group.
* `ComplementaryLemmas.ProjectiveLinear.isOpen_adelicSigns`, `componentKernel_le`: an open subgroup that
  contains every adelic point acting trivially on the components.
* `ComplementaryLemmas.ProjectiveLinear.exists_ofFinite_ne_one`: the group of components is not trivial.
-/

open IsDedekindDomain HeightOneSpectrum ShimuraDatum.ConnectedDatumSanity.GL2Model CategoryTheory
open scoped FiniteAdeleRing
open TensorProduct LinearMap.GeneralLinearGroup
open Matrix.GeneralLinearGroup (zeroLocus)
open Matrix.GeneralLinearGroup.AlgebraicSubgroup (glEquiv aeval_basisEntry)
open LinearMap (GeneralLinearGroup)

noncomputable section

namespace ComplementaryLemmas.ProjectiveLinear

/-- The difference between the form `y² + x z` and its transform under the generic matrix. -/
def generic : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  (Matrix.mvPolynomialX (Fin 3) (Fin 3) ℚ).transpose * Jm _ *
    Matrix.mvPolynomialX (Fin 3) (Fin 3) ℚ - Jm _

/-- The equations of the special orthogonal group of `y² + x z` in the entries of a matrix. -/
def equations : Set (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  insert ((Matrix.mvPolynomialX (Fin 3) (Fin 3) ℚ).det - 1)
    (Set.range fun ij : Fin 3 × Fin 3 => generic ij.1 ij.2)

/-- The solutions of the equations are the elements of the special orthogonal group. -/
theorem mem_zeroLocus_equations (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin 3) A) :
    g ∈ zeroLocus equations A ↔ g ∈ soq A := by
  let φ : MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] A :=
    MvPolynomial.aeval fun ij : Fin 3 × Fin 3 => (g : Matrix (Fin 3) (Fin 3) A) ij.1 ij.2
  have hX : (Matrix.mvPolynomialX (Fin 3) (Fin 3) ℚ).map φ = g :=
    Matrix.mvPolynomialX_mapMatrix_aeval ℚ (g : Matrix (Fin 3) (Fin 3) A)
  have hdet : φ ((Matrix.mvPolynomialX (Fin 3) (Fin 3) ℚ).det - 1) =
      (g : Matrix (Fin 3) (Fin 3) A).det - 1 := by
    rw [map_sub, map_one, AlgHom.map_det]
    exact congrArg (fun M => Matrix.det M - 1) hX
  have hgen : ∀ i j, φ (generic i j) = ((g : Matrix (Fin 3) (Fin 3) A).transpose * Jm A * g -
      Jm A) i j := fun i j => by
    have h : generic.map φ = (g : Matrix (Fin 3) (Fin 3) A).transpose * Jm A * g - Jm A := by
      have hJ : (Jm (MvPolynomial (Fin 3 × Fin 3) ℚ)).map φ = Jm A := Jm_map φ.toRingHom
      rw [generic, Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, hJ, hX]
      · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) A => M.transpose * Jm A * g - Jm A) hX
      · exact map_sub φ
    exact congrFun (congrFun h i) j
  change (∀ f ∈ equations, φ f = 0) ↔ _
  rw [equations, Set.forall_mem_insert, Set.forall_mem_range, hdet, sub_eq_zero]
  refine ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, fun ij => ?_⟩⟩
  · refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
    exact (hgen i j).symm.trans (h.2 (i, j))
  · rw [hgen, sub_eq_zero.2 h.1]
    rfl

/-- `PGL₂` as a subgroup of `GL₃` given by equations. -/
def orthogonal : Matrix.GeneralLinearGroup.AlgebraicSubgroup 3 where
  equations := equations
  one_mem A _ _ := (mem_zeroLocus_equations A 1).2 (one_mem _)
  mul_mem A _ _ _ _ hg hh := (mem_zeroLocus_equations A _).2
    (mul_mem ((mem_zeroLocus_equations A _).1 hg) ((mem_zeroLocus_equations A _).1 hh))
  inv_mem A _ _ _ hg := (mem_zeroLocus_equations A _).2
    (inv_mem ((mem_zeroLocus_equations A _).1 hg))

/-- `PGL₂` as an algebraic subgroup of `GL(ℚ³)`. -/
def projective : AlgebraicSubgroup ℚ (Fin 3 → ℚ) :=
  orthogonal.toLinearAlgebraicSubgroup

/-- The points of `projective` are the elements of `PGL₂`. -/
theorem glEquiv_mem_points_iff (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin 3) A) :
    glEquiv 3 A g ∈ projective.points A ↔ g ∈ soq A :=
  (orthogonal.glEquiv_mem_points_toLinearAlgebraicSubgroup_iff A g).trans
    (mem_zeroLocus_equations A g)

/-- The entries in the chosen basis. -/
theorem toMatrixGL_apply {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (A : Type)
    [CommRing A] [Algebra ℚ A] (g : GeneralLinearGroup A (A ⊗[ℚ] V)) (ij) :
    (toMatrixGL A g : Matrix _ _ A) ij.1 ij.2 = coord A g ij := by
  simp [coord, toMatrixGL, Matrix.GeneralLinearGroup.toLin, congrLinearEquiv]

/-- The identification of invertible matrices with automorphisms of `A ⊗ ℚⁿ` is natural in `A`. -/
theorem glMap_glEquiv {n : ℕ} {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (g : GL (Fin n) A) :
    glMap f (glEquiv n A g) = glEquiv n B (Matrix.GeneralLinearGroup.map f.toRingHom g) := by
  apply (toMatrixGL B).injective
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h : (toMatrixGL B (glMap f (glEquiv n A g)) : Matrix _ _ B) i j =
      f ((toMatrixGL A (glEquiv n A g) : Matrix _ _ A) i j) := by
    simp [glMap]
  have hA := toMatrixGL_apply A (glEquiv n A g) (i, j)
  have hB := toMatrixGL_apply B (glEquiv n B (Matrix.GeneralLinearGroup.map f.toRingHom g)) (i, j)
  rw [← aeval_basisEntry] at hA hB
  refine (h.trans (congrArg f hA)).trans (Eq.trans ?_ hB.symm)
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

/-- The map on points is the map on entries. -/
theorem coe_pointsMap {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (G : AlgebraicSubgroup ℚ V) {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (x : G.points A) :
    (AlgebraicSubgroup.pointsMap G f x : GeneralLinearGroup B (B ⊗[ℚ] V)) = glMap f x :=
  rfl

/-- The points of `projective` are `PGL₂`. -/
def pointsEquiv (A : Type) [CommRing A] [Algebra ℚ A] : soq A ≃* projective.points A where
  toFun x := ⟨glEquiv 3 A x.1, (glEquiv_mem_points_iff A _).2 x.2⟩
  invFun y := ⟨(glEquiv 3 A).symm y.1, (glEquiv_mem_points_iff A _).1 (by
    rw [MulEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext ((glEquiv 3 A).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((glEquiv 3 A).apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul (glEquiv 3 A) x.1 y.1)

/-- The identification of `PGL₂` with the points of `projective` is the one of matrices with
automorphisms. -/
theorem coe_pointsEquiv (A : Type) [CommRing A] [Algebra ℚ A] (x : soq A) :
    (pointsEquiv A x : GeneralLinearGroup A (A ⊗[ℚ] (Fin 3 → ℚ))) = glEquiv 3 A x.1 :=
  rfl

/-- The identification of `PGL₂` with the points of `projective` is natural. -/
theorem pointsMap_pointsEquiv {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (x : soq A) : AlgebraicSubgroup.pointsMap projective f (pointsEquiv A x) =
      pointsEquiv B (soqMap f.toRingHom x) := by
  have h : Matrix.GeneralLinearGroup.map f.toRingHom x.1 = (soqMap f.toRingHom x).1 := Units.ext rfl
  refine Subtype.ext ?_
  rw [coe_pointsMap, coe_pointsEquiv, coe_pointsEquiv, glMap_glEquiv, h]

/-- A group functor with the points of `G` is the functor of points of `G`. -/
def isoPointsFunctor {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (G : AlgebraicSubgroup ℚ V) (F : CommAlgCat.{0} ℚ ⥤ GrpCat.{0})
    (e : ∀ A : CommAlgCat.{0} ℚ, F.obj A ≃* G.points A)
    (he : ∀ {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B) (x : F.obj A),
      AlgebraicSubgroup.pointsMap G f.hom (e A x) = e B ((F.map f).hom x)) :
    F ≅ AlgebraicSubgroup.pointsFunctor G :=
  NatIso.ofComponents (fun A => (e A).toGrpIso) fun {A B} f => by
    refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
    rw [GrpCat.hom_comp, GrpCat.hom_comp, MonoidHom.comp_apply, MonoidHom.comp_apply]
    exact (he f x).symm

/-- The functor of points of `projective` is `PGL₂`. -/
def pointsIso : PGL2 ≅ AlgebraicSubgroup.pointsFunctor projective :=
  isoPointsFunctor projective PGL2 (fun A => pointsEquiv A) fun f x => pointsMap_pointsEquiv f.hom x

open AlgebraicGeometry.AffineGroupScheme in
/-- A central isogeny followed by an isomorphism is a central isogeny. -/
theorem isCentralIsogeny_comp_iso {H G G' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {φ : H ⟶ G}
    (h : IsCentralIsogeny φ) (e : G ≅ G') : IsCentralIsogeny (φ ≫ e.hom) := by
  have hbij : ∀ R, Function.Bijective (e.hom.app R).hom := fun R =>
    ConcreteCategory.bijective_of_isIso (e.hom.app R)
  have hcomp : ∀ R x, ((φ ≫ e.hom).app R).hom x = (e.hom.app R).hom ((φ.app R).hom x) :=
    fun _ _ => rfl
  have hker : ∀ R, ((φ ≫ e.hom).app R).hom.ker = (φ.app R).hom.ker := fun R => by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hcomp, map_eq_one_iff _ (hbij R).1]
  refine ⟨(hbij _).2.comp h.1, ?_, fun R => ?_⟩
  · rw [hker]
    exact h.2.1
  · rw [hker]
    exact h.2.2 R

/-- The map from `SL₂` to `projective`. -/
def cover : AlgebraicGroup.SL2.functor ℚ ⟶ AlgebraicSubgroup.pointsFunctor projective :=
  AlgebraicGeometry.AffineGroupScheme.SemisimpleExample.ad ≫ pointsIso.hom

/-- `SL₂` is a central cover of `projective`. -/
theorem isCentralIsogeny_cover : AlgebraicGeometry.AffineGroupScheme.IsCentralIsogeny cover :=
  isCentralIsogeny_comp_iso
    AlgebraicGeometry.AffineGroupScheme.SemisimpleExample.isCentralIsogeny_ad pointsIso

/-- The points of `projective` that come from its simply connected cover are classes of matrices of
determinant one. -/
theorem exists_of_mem_simplyConnectedPoints {A : Type} [CommRing A] [Algebra ℚ A]
    {g : GeneralLinearGroup A (A ⊗[ℚ] (Fin 3 → ℚ))}
    (hg : g ∈ AlgebraicSubgroup.simplyConnectedPoints projective A) :
    ∃ s : Matrix.SpecialLinearGroup (Fin 2) A,
      g = glEquiv 3 A (adGL A (Matrix.SpecialLinearGroup.toGL s)).1 := by
  obtain ⟨g, hg, rfl⟩ := hg
  have h := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1
    (Subgroup.mem_iInf.1 hg (AlgebraicGroup.SL2.functor ℚ)) inferInstance)
      (FieldExtension.isSimplyConnected_sl2 ℚ)) cover) isCentralIsogeny_cover
  obtain ⟨s, rfl⟩ := h
  exact ⟨s, rfl⟩

/-- The map from matrices of determinant one to automorphisms of `A ⊗ ℚ³`. -/
def coverPoints (A : Type) [CommRing A] [Algebra ℚ A] :
    Matrix.SpecialLinearGroup (Fin 2) A →* GeneralLinearGroup A (A ⊗[ℚ] (Fin 3 → ℚ)) :=
  (glEquiv 3 A).toMonoidHom.comp ((soq A).subtype.comp
    ((adGL A).comp Matrix.SpecialLinearGroup.toGL))

/-- Over an algebraically closed field every point of `projective` comes from a matrix of
determinant one. -/
theorem range_coverPoints (F : Type) [Field F] [Algebra ℚ F] [IsAlgClosed F] :
    (coverPoints F).range = projective.points F := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨s, rfl⟩
    exact (glEquiv_mem_points_iff F _).2 (Subtype.property _)
  · obtain ⟨x, hx⟩ : ∃ x : soq F, glEquiv 3 F x.1 = y :=
      ⟨(pointsEquiv F).symm ⟨y, hy⟩, (glEquiv 3 F).apply_symm_apply y⟩
    obtain ⟨g, rfl⟩ := surjective_adGL_of_field F x
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (g : Matrix (Fin 2) (Fin 2) F).det two_pos
    have hdet : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    have hs0 : s ≠ 0 := fun h => hdet (by rw [← hs, h, zero_pow two_ne_zero])
    let m : Matrix.SpecialLinearGroup (Fin 2) F := ⟨s⁻¹ • (g : Matrix (Fin 2) (Fin 2) F), by
      rw [Matrix.det_smul, Fintype.card_fin, ← hs, ← mul_pow, inv_mul_cancel₀ hs0, one_pow]⟩
    have hm : adGL F (Matrix.SpecialLinearGroup.toGL m) = adGL F g := by
      have h : ((g⁻¹ * Matrix.SpecialLinearGroup.toGL m : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) = s⁻¹ • 1 := by
        rw [Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.mul_smul,
          Units.inv_mul]
      have h1 := adGL_of_isScalarG (g⁻¹ * Matrix.SpecialLinearGroup.toGL m) (by
        simp [IsScalarG, h])
      rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at h1
    exact ⟨m, (congrArg (fun x : soq F => glEquiv 3 F x.1) hm).trans hx⟩

/-- The group `projective` is its own derived group. -/
theorem points_eq_commutator :
    projective.points ℂ = ⁅projective.points ℂ, projective.points ℂ⁆ := by
  rw [← range_coverPoints ℂ, MonoidHom.range_eq_map, ← Subgroup.map_commutator]
  congr 1
  exact (Matrix.SL2.commutator_eq_top (F := ℂ) (a := 2) two_ne_zero (by norm_num)).symm

section Topology

open scoped LinearMap.GeneralLinearGroup

/-- The entries of an automorphism of `A ⊗ ℚⁿ` in the standard basis are continuous. -/
theorem continuous_glEquiv_symm_apply {n : ℕ} (A : Type) [CommRing A] [Algebra ℚ A]
    [TopologicalSpace A] [IsTopologicalRing A] (i j : Fin n) :
    Continuous fun g : GeneralLinearGroup A (A ⊗[ℚ] (Fin n → ℚ)) =>
      ((glEquiv n A).symm g : Matrix (Fin n) (Fin n) A) i j := by
  have h : ∀ g : GeneralLinearGroup A (A ⊗[ℚ] (Fin n → ℚ)),
      ((glEquiv n A).symm g : Matrix (Fin n) (Fin n) A) i j =
        MvPolynomial.aeval (coord A g)
          (Matrix.GeneralLinearGroup.AlgebraicSubgroup.stdEntry n (i, j)) := fun g => by
    rw [Matrix.GeneralLinearGroup.AlgebraicSubgroup.aeval_coord_stdEntry,
      ← Matrix.GeneralLinearGroup.AlgebraicSubgroup.glEquiv_toMatrix A ((glEquiv n A).symm g),
      MulEquiv.apply_symm_apply]
  simp only [h, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun ij => ?_)
  simp only [← toMatrixGL_apply]
  have hGL : Continuous (toMatrixGL (V := Fin n → ℚ) A) := continuous_induced_dom
  have hval : Continuous fun g : GeneralLinearGroup A (A ⊗[ℚ] (Fin n → ℚ)) =>
      (toMatrixGL A g).val := Units.continuous_val.comp hGL
  exact hval.matrix_elem ij.1 ij.2

/-- The component of an adelic point of `projective` at the finite places, as an element of
`PGL₂`. -/
def finitePart : ShimuraDatum.adelicPoints projective →* soq 𝔸ᶠ[ℤ, ℚ] :=
  (pointsEquiv 𝔸ᶠ[ℤ, ℚ]).symm.toMonoidHom.comp
    (((MonoidHom.snd _ _).comp (ShimuraDatum.adelicPoints projective).subtype).codRestrict
      (projective.points 𝔸ᶠ[ℤ, ℚ]) fun x => x.2.2)

/-- The adelic points of `projective` whose component at the finite places is in `signGroup`. -/
def adelicSigns : Subgroup (ShimuraDatum.adelicPoints projective) :=
  signGroup.comap finitePart

/-- The subgroup `adelicSigns` is open. -/
theorem isOpen_adelicSigns : IsOpen (adelicSigns : Set (ShimuraDatum.adelicPoints projective)) := by
  have hc : ∀ i j, Continuous fun p : ShimuraDatum.adelicPoints projective =>
      mat (finitePart p) i j := fun i j =>
    (continuous_glEquiv_symm_apply 𝔸ᶠ[ℤ, ℚ] i j).comp (continuous_snd.comp continuous_subtype_val)
  let U : Fin 3 → Fin 3 → Set 𝔸ᶠ[ℤ, ℚ] := fun i j =>
    {a | ∀ v : HeightOneSpectrum ℤ, Valued.v (a v) ≤ 1} ∩
    {a | Valued.v (a IdeleSigns.placeFive - (1 : Matrix (Fin 3) (Fin 3) _) i j) < 1}
  have hU : ∀ i j, IsOpen (U i j) := fun i j => IdeleSigns.isOpen_integral.inter
    ((IdeleSigns.isOpen_valued_lt_one _).preimage
      ((IdeleSigns.continuous_component _).sub continuous_const))
  have h1 : ∀ i j, (1 : Matrix (Fin 3) (Fin 3) 𝔸ᶠ[ℤ, ℚ]) i j ∈ U i j := fun i j => by
    by_cases hij : i = j
    · subst hij
      simp only [U, Matrix.one_apply_eq]
      exact ⟨fun v => (map_one Valued.v).le, by
        change Valued.v ((1 : IdeleSigns.placeFive.adicCompletion ℚ) - 1) < 1
        rw [sub_self, map_zero]
        exact one_pos⟩
    · simp only [U, Matrix.one_apply_ne hij]
      exact ⟨fun v => (map_zero Valued.v).trans_le zero_le_one, by
        change Valued.v ((0 : IdeleSigns.placeFive.adicCompletion ℚ) - 0) < 1
        rw [sub_self, map_zero]
        exact one_pos⟩
  refine Subgroup.isOpen_of_mem_nhds adelicSigns (g := 1) (Filter.mem_of_superset
    ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (hU i j).preimage (hc i j)).mem_nhds ?_) fun p hp => ?_)
  · simp only [Set.mem_iInter, Set.mem_preimage, map_one]
    exact h1
  · simp only [Set.mem_iInter, Set.mem_preimage] at hp
    exact mem_signGroup_of_valued _ (fun v i j => (hp i j).1 v) fun i j => (hp i j).2

/-- The component at the finite places, from the automorphism it gives. -/
theorem finitePart_eq (p : ShimuraDatum.adelicPoints projective) {x : soq 𝔸ᶠ[ℤ, ℚ]}
    (h : glEquiv 3 𝔸ᶠ[ℤ, ℚ] x.1 = p.1.2) : finitePart p = x :=
  (pointsEquiv 𝔸ᶠ[ℤ, ℚ]).symm_apply_eq.2 (Subtype.ext h.symm)

open scoped commutatorElement in
/-- The adelic points of `projective` that act trivially on the components are in `adelicSigns`. -/
theorem componentKernel_le :
    ShimuraDatum.componentKernel projective projective ≤ adelicSigns := by
  let W : Subgroup (GeneralLinearGroup ℂ (ℂ ⊗[ℚ] (Fin 3 → ℚ)) ×
      GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (Fin 3 → ℚ))) :=
    (signGroup.map ((glEquiv 3 𝔸ᶠ[ℤ, ℚ]).toMonoidHom.comp (soq 𝔸ᶠ[ℤ, ℚ]).subtype)).comap
      (MonoidHom.snd _ _)
  refine Subgroup.topologicalClosure_minimal _ (sup_le (fun p hp => ?_) (Subgroup.commutator_le.2
    fun a _ b _ => ?_)) (Subgroup.isClosed_of_isOpen _ isOpen_adelicSigns)
  · have hW : (p : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] (Fin 3 → ℚ)) × _) ∈ W := by
      refine (sup_le (sup_le ?_ ?_) ?_ : _ ≤ W) (Subgroup.mem_subgroupOf.1 hp)
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨x, hx⟩ := (pointsEquiv ℚ).surjective ⟨q, hq⟩
        refine ⟨soqMap (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]) x, soqMap_mem_signGroup x, ?_⟩
        have h := congrArg Subtype.val (pointsMap_pointsEquiv (Algebra.ofId ℚ 𝔸ᶠ[ℤ, ℚ]) x)
        rw [hx] at h
        exact h.symm
      · rintro x hx
        exact ⟨1, one_mem _, (map_one _).trans
          (Subgroup.mem_bot.1 (Subgroup.mem_prod.1 hx).2).symm⟩
      · rintro x hx
        obtain ⟨s, hs⟩ := exists_of_mem_simplyConnectedPoints (Subgroup.mem_prod.1 hx).2
        exact ⟨_, adGL_mem_signGroup_of_det s, hs.symm⟩
    obtain ⟨s, hs, h⟩ := hW
    change finitePart p ∈ signGroup
    rwa [finitePart_eq p h]
  · change finitePart ⁅a, b⁆ ∈ signGroup
    rw [map_commutatorElement]
    exact commutatorElement_mem_signGroup _ _

/-- The group of components of `PGL₂` is not trivial: not every finite adelic point acts trivially
on the components. -/
theorem exists_ofFinite_ne_one : ∃ g : projective.points 𝔸ᶠ[ℤ, ℚ],
    ShimuraDatum.ComponentGroup.ofFinite projective points_eq_commutator g ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_notMem_signGroup
  refine ⟨pointsEquiv 𝔸ᶠ[ℤ, ℚ] x, fun h => hx ?_⟩
  have h1 := componentKernel_le ((QuotientGroup.eq_one_iff _).1 h)
  rw [adelicSigns, Subgroup.mem_comap] at h1
  rwa [finitePart_eq _ (x := x) rfl] at h1

end Topology

end ComplementaryLemmas.ProjectiveLinear
