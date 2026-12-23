import Canon.AlgebraicGeometry.Shimura.Variety
import Canon.Lemmas.ComplementaryLemmas.Shimura.Corepresentable
import Canon.Lemmas.ComplementaryLemmas.Shimura.SimplyConnectedCover

/-!
# The points that come from the simply connected cover

For an algebraic subgroup `G ⊆ GL(V)` over `ℚ` the functor of points is represented by a ring, and
the subgroup `simplyConnectedPoints G A`, an intersection over all simply connected covers of `G`,
is the image of `H(A)` for any one of them, `H ⟶ G`.
-/

noncomputable section

open CategoryTheory TensorProduct Module.Free LinearMap.GeneralLinearGroup AlgebraicGeometry
open LinearMap (GeneralLinearGroup)
open ComplementaryLemmas.AlgebraicSubgroup (pointsMap pointsFunctor simplyConnectedPoints)

namespace ComplementaryLemmas.SimplyConnectedPoints

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The coordinates of an element of `GL(A ⊗ V)` are the entries of its matrix. -/
theorem coord_eq (A : Type) [CommRing A] [Algebra ℚ A] (g : GeneralLinearGroup A (A ⊗[ℚ] V)) :
    coord A g = fun ij => (toMatrixGL A g : Matrix _ _ A) ij.1 ij.2 := by
  funext ij
  simp [coord, toMatrixGL, Matrix.GeneralLinearGroup.toLin, congrLinearEquiv]

/-- The matrix of the image of `g` under a map of algebras. -/
theorem toMatrixGL_glMap {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (g : GeneralLinearGroup A (A ⊗[ℚ] V)) :
    toMatrixGL B (glMap f g) = Matrix.GeneralLinearGroup.map f.toRingHom (toMatrixGL A g) := by
  simp [glMap]

variable (G : AlgebraicSubgroup ℚ V)

/-- The polynomials in the entries of two matrices that vanish if the first lies in `G` and the
second is its inverse. -/
def relations : Ideal (MvPolynomial ((ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V) ⊕
    (ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V)) ℚ) :=
  Ideal.span (MvPolynomial.rename Sum.inl '' G.equations ∪
    Set.range fun ij : ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V =>
      ∑ k, MvPolynomial.X (Sum.inl (ij.1, k)) * MvPolynomial.X (Sum.inr (k, ij.2)) -
        (1 : Matrix _ _ _) ij.1 ij.2)

/-- The coordinate ring of `G`. -/
def CoordRing : Type :=
  MvPolynomial ((ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V) ⊕
    (ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V)) ℚ ⧸ relations G
deriving CommRing, Algebra ℚ

/-- The map from the polynomials to the coordinate ring of `G`. -/
def coordMap : MvPolynomial ((ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V) ⊕
    (ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V)) ℚ →ₐ[ℚ] CoordRing G :=
  Ideal.Quotient.mkₐ ℚ (relations G)

/-- The universal matrix. -/
def universalMatrix : GL (ChooseBasisIndex ℚ V) (CoordRing G) :=
  have h : (Matrix.of fun i j => coordMap G (.X (Sum.inl (i, j)))) *
      Matrix.of (fun i j => coordMap G (.X (Sum.inr (i, j)))) = 1 := by
    ext i j
    have h : coordMap G _ = coordMap G _ :=
      (Ideal.Quotient.eq (I := relations G)).2 (Ideal.subset_span (Or.inr ⟨(i, j), rfl⟩))
    rw [map_sum] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using h
  ⟨_, _, h, mul_eq_one_comm.1 h⟩

/-- The universal point of `G`. -/
def universalPoint : G.points (CoordRing G) :=
  ⟨(toMatrixGL _).symm (universalMatrix G), fun f hf => by
    have h : (fun ij : ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V =>
        (universalMatrix G : Matrix _ _ _) ij.1 ij.2) =
        (coordMap G).comp (MvPolynomial.rename Sum.inl) ∘ .X := by
      funext ij
      simp [universalMatrix]
    rw [coord_eq, MulEquiv.apply_symm_apply, h, ← MvPolynomial.aeval_unique]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩))⟩

/-- A map on the coordinate ring is determined by the image of the universal matrix. -/
theorem algHom_ext {A : Type} [CommRing A] [Algebra ℚ A] {f f' : CoordRing G →ₐ[ℚ] A}
    (h : Matrix.GeneralLinearGroup.map f.toRingHom (universalMatrix G) =
      Matrix.GeneralLinearGroup.map f'.toRingHom (universalMatrix G)) : f = f' := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext ?_)
  rintro (⟨i, j⟩ | ⟨i, j⟩)
  · exact congrArg (fun g : GL (ChooseBasisIndex ℚ V) A => g.val i j) h
  · exact congrArg (fun g : GL (ChooseBasisIndex ℚ V) A => g.inv i j) h

/-- Every point of `G` is the image of the universal one. -/
theorem exists_map_universalMatrix {A : Type} [CommRing A] [Algebra ℚ A] (g : G.points A) :
    ∃ f : CoordRing G →ₐ[ℚ] A,
      Matrix.GeneralLinearGroup.map f.toRingHom (universalMatrix G) = toMatrixGL A g.1 := by
  let M := toMatrixGL A g.1
  let p := MvPolynomial.aeval (R := ℚ) (Sum.elim
    (fun ij : ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V => M.val ij.1 ij.2)
    fun ij : ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V => M.inv ij.1 ij.2)
  have hp : relations G ≤ RingHom.ker p := by
    refine Ideal.span_le.2 ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · have h := g.2 f hf
      rw [coord_eq] at h
      simpa [p, MvPolynomial.aeval_rename] using h
    · have h := congrArg (fun N : Matrix _ _ A => N i j) M.val_inv
      rw [Matrix.mul_apply] at h
      refine RingHom.mem_ker.2 ?_
      simp only [map_sub, map_sum, map_mul, p, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, h]
      obtain rfl | hij := eq_or_ne i j
      · simp
      · simp [Matrix.one_apply_ne hij]
  refine ⟨Ideal.Quotient.liftₐ _ p fun x hx => hp hx, Units.ext (Matrix.ext fun i j => ?_)⟩
  change p (.X (Sum.inl (i, j))) = _
  simp [p, M]

/-- The map of points is the map of matrices. -/
theorem coe_pointsMap {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (x : G.points A) : (pointsMap G f x).1 = glMap f x.1 := rfl

/-- The maps on the coordinate ring of `G` are the points of `G`. -/
theorem bijective_pointsMap (A : Type) [CommRing A] [Algebra ℚ A] :
    Function.Bijective fun f : CoordRing G →ₐ[ℚ] A => pointsMap G f (universalPoint G) := by
  have h (f : CoordRing G →ₐ[ℚ] A) : toMatrixGL A (pointsMap G f (universalPoint G)).1 =
      Matrix.GeneralLinearGroup.map f.toRingHom (universalMatrix G) :=
    (toMatrixGL_glMap f _).trans (by simp [universalPoint])
  refine ⟨fun f f' hf => algHom_ext G ?_, fun g => ?_⟩
  · rw [← h, ← h]
    exact congrArg (fun g : G.points A => toMatrixGL A g.1) hf
  · obtain ⟨f, hf⟩ := exists_map_universalMatrix G g
    exact ⟨f, Subtype.ext ((toMatrixGL A).injective ((h f).trans hf))⟩

/-- There is a universal point of `G`. -/
theorem exists_universalPoint : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (u : G.points R),
    ∀ (A : Type) [CommRing A] [Algebra ℚ A],
      Function.Bijective fun f : R →ₐ[ℚ] A => pointsMap G f u :=
  ⟨CoordRing G, _, _, universalPoint G, bijective_pointsMap G⟩

/-- The functor of points of `G` is representable. -/
instance : (pointsFunctor G ⋙ forget GrpCat).IsCorepresentable := by
  obtain ⟨R, _, _, u, h⟩ := exists_universalPoint G
  exact isCorepresentable_of_bijective (pointsFunctor G) (R := .of ℚ R) u fun A =>
    (h A).comp (ConcreteCategory.homEquiv (X := CommAlgCat.of ℚ R) (Y := A)).bijective

/-- **The points that come from the simply connected cover** are the image of the points of any
simply connected group `H` that is a central isogeny over `G`. -/
theorem simplyConnectedPoints_eq {H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    [hH : (H ⋙ forget GrpCat).IsCorepresentable] (sH : AlgebraicGroup.IsSimplyConnected H)
    {φ : H ⟶ pointsFunctor G} (hφ : AffineGroupScheme.IsCentralIsogeny φ) (A : Type) [CommRing A]
    [Algebra ℚ A] : simplyConnectedPoints G A =
      (φ.app (.of ℚ A)).hom.range.map (G.points A).subtype := by
  refine congrArg (Subgroup.map _) (le_antisymm
    (iInf_le_of_le H (iInf_le_of_le hH (iInf_le_of_le sH (iInf_le_of_le φ (iInf_le _ hφ))))) ?_)
  refine le_iInf fun _ => le_iInf fun _ => le_iInf fun sH' => le_iInf fun _ => le_iInf fun hφ' => ?_
  obtain ⟨α, rfl⟩ := SimplyConnectedCover.exists_iso sH sH' hφ hφ'
  rintro _ ⟨x, rfl⟩
  exact ⟨(α.hom.app _).hom x, rfl⟩

end ComplementaryLemmas.SimplyConnectedPoints
