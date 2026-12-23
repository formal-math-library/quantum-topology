import Canon.CategoryTheory.Monoidal.TensorCategory.GeneralLinear
import Canon.CategoryTheory.Monoidal.TensorCategory.Symmetric.Sanity
import Canon.Lemmas.CategoryTheory.GeneralLinearCoordinate
import Canon.Lemmas.CategoryTheory.GeneralLinearLine
import Canon.Lemmas.CategoryTheory.IsometryUnique

/-!
# Tests for the general linear group scheme

* The points of `GL(V)` (`existsUnique_hom`, `hom_ext`), and its uniqueness (`exists_iso`,
  `exists_iso_symmetricAlgebra`).
* The rational line: `GL(ℚ)` exists and is the multiplicative group, with the polynomials in two
  variables as symmetric algebra and the Laurent polynomials as algebra of functions
  (`lineGL`, `exists_generalLinearGroupScheme_line`, `exists_iso_laurentPolynomial`,
  `nonempty_iso_mvPolynomial`); its points are the units (`existsUnique_hom_iff_mul_eq_one`);
  its algebra of functions is not finite-dimensional, and is not the unit algebra
  (`not_finite_functions`, `isEmpty_iso_trivial`).
* The spaces `ℚⁿ`, in particular the plane: the relations on two morphisms out of `(ℚⁿ)* ⊗ ℚⁿ`
  say that their matrices of values at the `eⁱ ⊗ eⱼ` are inverse to each other on both sides,
  `X * Y = 1 = Y * X` (`rel_space_iff`, `rel_ofMatrix_iff`); `GL(ℚⁿ)` exists, with the
  polynomials in the entries of two matrices `X`, `Y` as symmetric algebra and their quotient by
  the entries of `X * Y - 1` and `Y * X - 1` as algebra of functions (`spaceGL`), and its points
  are the invertible matrices (`existsUnique_hom_iff_mul_eq_one_space`).
* In general, the points of `GL(V)` are the invertible matrices: a point is determined by its
  matrix of coordinates, because the inverse matrix is unique (`hom_ext_coordinates`), the
  matrix of coordinates of a point has an inverse (`exists_rel_coordinates`), and a matrix with
  an inverse is the matrix of coordinates of exactly one point (`existsUnique_hom_coordinates`).
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj TensorProduct

namespace CategoryTheory.GeneralLinearGroupScheme

section General

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D]
  {I : C ⥤ D} [I.Braided] {V : C} [HasRightDual V]

/-- The relations of the general linear group scheme are preserved by a morphism of monoid
objects. -/
theorem Rel.map_of_isMonHom {A B : CommMon D} {x y : I.obj (Vᘁ ⊗ V) ⟶ A.X} (h : Rel I V A x y)
    (g : A.X ⟶ B.X) [IsMonHom g] : Rel I V B (x ≫ g) (y ≫ g) := by
  have hm : ∀ {Z : D} (z : Z ⟶ I.obj (Vᘁ ⊗ V) ⊗ I.obj (Vᘁ ⊗ V)),
      z ≫ ((x ≫ g) ⊗ₘ (y ≫ g)) ≫ μ[B.X] = (z ≫ (x ⊗ₘ y) ≫ μ[A.X]) ≫ g := by
    intro Z z
    simp only [← tensorHom_comp_tensorHom, Category.assoc, IsMonHom.mul_hom]
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [hm]
    simp only [Category.assoc]
    rw [reassoc_of% h1, IsMonHom.one_hom]
  · rw [hm]
    simp only [Category.assoc]
    rw [reassoc_of% h2, IsMonHom.one_hom]

/-- The relations of the general linear group scheme are preserved by morphisms of commutative
algebras. -/
theorem Rel.map {A B : CommMon D} {x y : I.obj (Vᘁ ⊗ V) ⟶ A.X} (h : Rel I V A x y)
    (g : A ⟶ B) : Rel I V B (x ≫ g.hom.hom) (y ≫ g.hom.hom) :=
  @Rel.map_of_isMonHom _ _ _ _ _ _ _ _ _ _ _ _ A B _ _ h g.hom.hom g.hom.isMonHom_hom

variable [∀ X : D, PreservesFilteredColimitsOfSize.{u, u} (tensorLeft X)]
  {hI : PrTensor.IsIndCompletion I}

/-- The matrix of coordinates of the general linear group scheme: the first copy of `V* ⊗ V`
in the algebra of functions. -/
abbrev x (G : GeneralLinearGroupScheme I V hI) : I.obj (Vᘁ ⊗ V) ⟶ G.functions.X :=
  G.inl ≫ G.proj.hom.hom

/-- The matrix of coordinates of the inverse: the second copy of `V* ⊗ V` in the algebra of
functions. -/
abbrev y (G : GeneralLinearGroupScheme I V hI) : I.obj (Vᘁ ⊗ V) ⟶ G.functions.X :=
  G.inr ≫ G.proj.hom.hom

/-- The matrix of coordinates of a point `φ` is the image under `φ` of the matrix of
coordinates of the general linear group scheme, which is the matrix of coordinates of the
identity. -/
theorem coordinates_eq (G : GeneralLinearGroupScheme I V hI) {B : CommMon D}
    (φ : G.functions ⟶ B) :
    G.coordinates φ = G.x ≫ φ.hom.hom ∧ G.coordinates (𝟙 G.functions) = G.x :=
  ⟨(Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm.trans (Category.comp_id _)⟩

/-- The matrix of coordinates of a composite `φ ≫ ψ` is the matrix of coordinates of `φ`
followed by `ψ`. -/
theorem coordinates_comp (G : GeneralLinearGroupScheme I V hI) {B B' : CommMon D}
    (φ : G.functions ⟶ B) (ψ : B ⟶ B') :
    G.coordinates (φ ≫ ψ) = G.coordinates φ ≫ ψ.hom.hom :=
  (congrArg (G.inl ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- The points of the general linear group scheme: a pair of morphisms `x'`, `y'` from the image
of `V* ⊗ V` to a commutative algebra `B` that satisfy the relations is the image of the two
matrices of coordinates under exactly one morphism of commutative algebras from the algebra of
functions to `B`. -/
theorem existsUnique_hom (G : GeneralLinearGroupScheme I V hI) (B : CommMon D)
    (x' y' : I.obj (Vᘁ ⊗ V) ⟶ B.X) (h : Rel I V B x' y') :
    ∃! ψ : G.functions ⟶ B, G.x ≫ ψ.hom.hom = x' ∧ G.y ≫ ψ.hom.hom = y' := by
  obtain ⟨φ, ⟨hφx, hφy⟩, hφu⟩ := G.existsUnique_desc B x' y'
  obtain ⟨ψ, hψ, hψu⟩ := G.existsUnique_lift B φ (hφx.symm ▸ hφy.symm ▸ h)
  subst hψ
  exact ⟨ψ, ⟨(Category.assoc _ _ _).trans hφx, (Category.assoc _ _ _).trans hφy⟩,
    fun ψ' hψ' => hψu ψ' (hφu (G.proj ≫ ψ')
      ⟨(Category.assoc _ _ _).symm.trans hψ'.1, (Category.assoc _ _ _).symm.trans hψ'.2⟩)⟩

/-- Conversely, the images of the two matrices of coordinates under a morphism of commutative
algebras from the algebra of functions satisfy the relations. -/
theorem rel_comp_hom (G : GeneralLinearGroupScheme I V hI) {B : CommMon D}
    (ψ : G.functions ⟶ B) : Rel I V B (G.x ≫ ψ.hom.hom) (G.y ≫ ψ.hom.hom) :=
  G.rel.map ψ

/-- A morphism of commutative algebras out of the algebra of functions is determined by the
images of the two matrices of coordinates. -/
theorem hom_ext (G : GeneralLinearGroupScheme I V hI) {B : CommMon D} {f g : G.functions ⟶ B}
    (hx : G.x ≫ f.hom.hom = G.x ≫ g.hom.hom) (hy : G.y ≫ f.hom.hom = G.y ≫ g.hom.hom) : f = g :=
  (G.existsUnique_hom B _ _ (G.rel_comp_hom g)).unique ⟨hx, hy⟩ ⟨rfl, rfl⟩

/-- The general linear group scheme is unique: the algebras of functions of two of them are
isomorphic by an isomorphism that carries the matrices of coordinates to each other. -/
theorem exists_iso (G G' : GeneralLinearGroupScheme I V hI) :
    ∃ e : G.functions ≅ G'.functions,
      G.x ≫ e.hom.hom.hom = G'.x ∧ G.y ≫ e.hom.hom.hom = G'.y := by
  obtain ⟨ψ, ⟨hx, hy⟩, -⟩ := G.existsUnique_hom G'.functions G'.x G'.y G'.rel
  obtain ⟨ψ', ⟨hx', hy'⟩, -⟩ := G'.existsUnique_hom G.functions G.x G.y G.rel
  refine ⟨⟨ψ, ψ', G.hom_ext ?_ ?_, G'.hom_ext ?_ ?_⟩, hx, hy⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ψ'.hom.hom) hx).trans (hx'.trans (Category.comp_id _).symm))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ψ'.hom.hom) hy).trans (hy'.trans (Category.comp_id _).symm))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ψ.hom.hom) hx').trans (hx.trans (Category.comp_id _).symm))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ψ.hom.hom) hy').trans (hy.trans (Category.comp_id _).symm))

/-- The symmetric algebra of a general linear group scheme is unique: the symmetric algebras of
two of them are isomorphic by an isomorphism that carries the two copies of the image of
`V* ⊗ V` to each other. -/
theorem exists_iso_symmetricAlgebra (G G' : GeneralLinearGroupScheme I V hI) :
    ∃ e : G.symmetricAlgebra ≅ G'.symmetricAlgebra,
      G.inl ≫ e.hom.hom.hom = G'.inl ∧ G.inr ≫ e.hom.hom.hom = G'.inr := by
  obtain ⟨φ, ⟨hx, hy⟩, -⟩ := G.existsUnique_desc G'.symmetricAlgebra G'.inl G'.inr
  obtain ⟨φ', ⟨hx', hy'⟩, -⟩ := G'.existsUnique_desc G.symmetricAlgebra G.inl G.inr
  refine ⟨⟨φ, φ', ?_, ?_⟩, hx, hy⟩
  · exact (G.existsUnique_desc G.symmetricAlgebra G.inl G.inr).unique
      ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ'.hom.hom) hx).trans hx'),
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ'.hom.hom) hy).trans hy')⟩
      ⟨Category.comp_id _, Category.comp_id _⟩
  · exact (G'.existsUnique_desc G'.symmetricAlgebra G'.inl G'.inr).unique
      ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.hom.hom) hx').trans hx),
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.hom.hom) hy').trans hy)⟩
      ⟨Category.comp_id _, Category.comp_id _⟩

end General

section Line

open LaurentPolynomial GeneralLinearLine
open scoped ModuleCat.MonModuleEquivalenceAlgebra

/-- The relations of the general linear group scheme of the rational line: the values of `x`
and `y` at `id ⊗ 1` are inverse to each other. -/
theorem rel_line_iff (B : CommMon (ModuleCat.{0} ℚ)) (x y : vecι.obj (lineᘁ ⊗ line) ⟶ B.X) :
    Rel vecι line B x y ↔ x.hom idTmulOne * y.hom idTmulOne = 1 := by
  constructor
  · rintro ⟨h, -⟩
    rw [← comul_mul_apply, ← evaluation_one_apply]
    exact congrArg (fun f => f.hom idTmulOne) h
  · intro h
    exact ⟨hom_ext_line (((comul_mul_apply B x y).trans h).trans (evaluation_one_apply B).symm),
      hom_ext_line
        (((comul_braiding_mul_apply B x y).trans h).trans (evaluation_one_apply B).symm)⟩

/-- The general linear group scheme of the rational line is the multiplicative group: its
symmetric algebra is the algebra of polynomials in two variables `X₀`, `X₁`, and its algebra of
functions is the algebra of Laurent polynomials, with `X₀ ↦ T` and `X₁ ↦ T⁻¹`. -/
def lineGL : GeneralLinearGroupScheme vecι line isIndCompletion_vecι where
  symmetricAlgebra := ofAlgebra (MvPolynomial (Fin 2) ℚ)
  inl := entry (MvPolynomial.X 0)
  inr := entry (MvPolynomial.X 1)
  existsUnique_desc B f g := by
    refine ⟨homOfAlgHom B (polyLift B (f.hom idTmulOne) (g.hom idTmulOne)),
      ⟨hom_ext_line ?_, hom_ext_line ?_⟩, fun φ hφ => hom_ext_of_algHomOfHom
        (MvPolynomial.algHom_ext fun i => ?_)⟩
    · exact (congrArg (polyLift B _ _) (entry_apply _)).trans (polyLift_X_zero B _ _)
    · exact (congrArg (polyLift B _ _) (entry_apply _)).trans (polyLift_X_one B _ _)
    · fin_cases i
      · change algHomOfHom B φ (MvPolynomial.X 0) = polyLift B _ _ (MvPolynomial.X 0)
        rw [polyLift_X_zero, ← hφ.1]
        exact congrArg φ.hom.hom.hom
          (entry_apply (M := (ofAlgebra (MvPolynomial (Fin 2) ℚ)).X) (MvPolynomial.X 0)).symm
      · change algHomOfHom B φ (MvPolynomial.X 1) = polyLift B _ _ (MvPolynomial.X 1)
        rw [polyLift_X_one, ← hφ.2]
        exact congrArg φ.hom.hom.hom
          (entry_apply (M := (ofAlgebra (MvPolynomial (Fin 2) ℚ)).X) (MvPolynomial.X 1)).symm
  functions := ofAlgebra ℚ[T;T⁻¹]
  proj := mapOfAlgHom polyToLaurent
  rel := by
    have hx : ((entry (MvPolynomial.X 0) : vecι.obj (lineᘁ ⊗ line) ⟶ _) ≫
        (mapOfAlgHom polyToLaurent).hom.hom).hom idTmulOne = (T 1 : ℚ[T;T⁻¹]) :=
      (congrArg polyToLaurent (entry_apply _)).trans polyToLaurent_X_zero
    have hy : ((entry (MvPolynomial.X 1) : vecι.obj (lineᘁ ⊗ line) ⟶ _) ≫
        (mapOfAlgHom polyToLaurent).hom.hom).hom idTmulOne = (T (-1) : ℚ[T;T⁻¹]) :=
      (congrArg polyToLaurent (entry_apply _)).trans polyToLaurent_X_one
    have h : (T 1 * T (-1) : ℚ[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
    exact (rel_line_iff _ _ _).2 ((congrArg₂ (· * ·) hx hy).trans h)
  existsUnique_lift B φ h := by
    have hab := (rel_line_iff B _ _).1 h
    have hba := hab
    rw [(commRingOfCommMon B).mul_comm] at hba
    let u : (B.X : Type)ˣ := ⟨_, _, hab, hba⟩
    have hφ : algHomOfHom B φ = (SymmetricTensorSanity.laurentLift B u).comp polyToLaurent := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · change _ = SymmetricTensorSanity.laurentLift B u (polyToLaurent (MvPolynomial.X 0))
        rw [polyToLaurent_X_zero, SymmetricTensorSanity.laurentLift_T, zpow_one]
        exact congrArg φ.hom.hom.hom
          (entry_apply (M := (ofAlgebra (MvPolynomial (Fin 2) ℚ)).X) (MvPolynomial.X 0)).symm
      · change _ = SymmetricTensorSanity.laurentLift B u (polyToLaurent (MvPolynomial.X 1))
        rw [polyToLaurent_X_one, SymmetricTensorSanity.laurentLift_T, zpow_neg_one]
        exact congrArg φ.hom.hom.hom
          (entry_apply (M := (ofAlgebra (MvPolynomial (Fin 2) ℚ)).X) (MvPolynomial.X 1)).symm
    refine ⟨homOfAlgHom B (SymmetricTensorSanity.laurentLift B u),
      hom_ext_of_algHomOfHom hφ.symm, fun ψ hψ => ?_⟩
    refine hom_ext_of_algHomOfHom (SymmetricTensorSanity.laurent_algHom_ext ?_)
    have h1 : algHomOfHom B ψ (T 1) = algHomOfHom B φ (MvPolynomial.X 0) := by
      rw [← hψ]
      exact congrArg ψ.hom.hom.hom polyToLaurent_X_zero.symm
    rw [h1, hφ]
    exact congrArg (SymmetricTensorSanity.laurentLift B u) polyToLaurent_X_zero

/-- The value at `id ⊗ 1` of the matrix of coordinates of `lineGL` is `T`. -/
theorem lineGL_x_apply : (lineGL.inl ≫ lineGL.proj.hom.hom).hom idTmulOne = (T 1 : ℚ[T;T⁻¹]) :=
  (congrArg polyToLaurent (entry_apply _)).trans polyToLaurent_X_zero

/-- The value at `id ⊗ 1` of the matrix of coordinates of the inverse of `lineGL` is `T⁻¹`. -/
theorem lineGL_y_apply :
    (lineGL.inr ≫ lineGL.proj.hom.hom).hom idTmulOne = (T (-1) : ℚ[T;T⁻¹]) :=
  (congrArg polyToLaurent (entry_apply _)).trans polyToLaurent_X_one

/-- The general linear group scheme of the rational line exists and is the multiplicative
group: its algebra of functions is the algebra of Laurent polynomials, and the two matrices of
coordinates have the values `T` and `T⁻¹` at `id ⊗ 1`. -/
theorem exists_generalLinearGroupScheme_line :
    ∃ (G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι)
      (e : G.functions ≅ ofAlgebra ℚ[T;T⁻¹]),
      e.hom.hom.hom.hom ((G.inl ≫ G.proj.hom.hom).hom idTmulOne) = (T 1 : ℚ[T;T⁻¹]) ∧
        e.hom.hom.hom.hom ((G.inr ≫ G.proj.hom.hom).hom idTmulOne) = (T (-1) : ℚ[T;T⁻¹]) :=
  ⟨lineGL, Iso.refl _, (congrArg polyToLaurent (entry_apply _)).trans polyToLaurent_X_zero,
    (congrArg polyToLaurent (entry_apply _)).trans polyToLaurent_X_one⟩

/-- Every general linear group scheme of the rational line is the multiplicative group: its
algebra of functions is isomorphic to the algebra of Laurent polynomials, the two matrices of
coordinates having the values `T` and `T⁻¹` at `id ⊗ 1`. -/
theorem exists_iso_laurentPolynomial
    (G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι) :
    ∃ e : G.functions ≅ ofAlgebra ℚ[T;T⁻¹],
      e.hom.hom.hom.hom (G.x.hom idTmulOne) = (T 1 : ℚ[T;T⁻¹]) ∧
        e.hom.hom.hom.hom (G.y.hom idTmulOne) = (T (-1) : ℚ[T;T⁻¹]) := by
  obtain ⟨e, hx, hy⟩ := G.exists_iso lineGL
  exact ⟨e, (congrArg (fun f => f.hom idTmulOne) hx).trans
      ((congrArg polyToLaurent (entry_apply _)).trans polyToLaurent_X_zero),
    (congrArg (fun f => f.hom idTmulOne) hy).trans
      ((congrArg polyToLaurent (entry_apply _)).trans polyToLaurent_X_one)⟩

/-- The symmetric algebra of every general linear group scheme of the rational line is the
algebra of polynomials in two variables. -/
theorem nonempty_iso_mvPolynomial
    (G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι) :
    Nonempty (G.symmetricAlgebra ≅ ofAlgebra (MvPolynomial (Fin 2) ℚ)) :=
  let ⟨e, _⟩ := G.exists_iso_symmetricAlgebra lineGL
  ⟨e⟩

/-- The algebra of functions of a general linear group scheme of the rational line is not a
finite-dimensional vector space: it lies in the ind-completion and not in the category of
finite-dimensional vector spaces. -/
theorem not_finite_functions (G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι) :
    ¬ Module.Finite ℚ G.functions.X := by
  intro h
  have h' : Module.Finite ℚ G.functions.toMon.X := h
  obtain ⟨e, -⟩ := G.exists_iso_laurentPolynomial
  exact not_finite_laurentPolynomial (Module.Finite.of_surjective e.hom.hom.hom.hom fun p =>
    ⟨e.inv.hom.hom.hom p, congrArg (fun f => f.hom.hom.hom p) e.inv_hom_id⟩)

/-- The unit algebra `ℚ`, in which the relations hold for the two morphisms with value `1` at
`id ⊗ 1`, is not the algebra of functions of a general linear group scheme of the rational
line. -/
theorem isEmpty_iso_trivial (G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι) :
    Rel vecι line (CommMon.trivial (ModuleCat.{0} ℚ)) (entry (1 : ℚ)) (entry (1 : ℚ)) ∧
      IsEmpty (G.functions ≅ CommMon.trivial (ModuleCat.{0} ℚ)) := by
  refine ⟨(rel_line_iff _ _ _).2 ?_, ⟨fun e => G.not_finite_functions ?_⟩⟩
  · exact (congrArg₂ (· * ·) (entry_apply _) (entry_apply _)).trans (mul_one _)
  · have : Module.Finite ℚ (CommMon.trivial (ModuleCat.{0} ℚ)).toMon.X :=
      inferInstanceAs (Module.Finite ℚ ℚ)
    exact Module.Finite.of_surjective e.inv.hom.hom.hom fun p =>
      ⟨e.hom.hom.hom.hom p, congrArg (fun f => f.hom.hom.hom p) e.hom_inv_id⟩

/-- The points of the general linear group scheme of the rational line are the units: for a
commutative algebra `B`, a morphism of commutative algebras from the algebra of functions to
`B` sends the values at `id ⊗ 1` of the two matrices of coordinates to elements `a`, `b` with
`a * b = 1`, and every such pair comes from exactly one morphism. -/
theorem existsUnique_hom_iff_mul_eq_one
    (G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι)
    (B : CommMon (ModuleCat.{0} ℚ)) (a b : B.X) :
    (∃! ψ : G.functions ⟶ B, ψ.hom.hom.hom (G.x.hom idTmulOne) = a ∧
      ψ.hom.hom.hom (G.y.hom idTmulOne) = b) ↔ a * b = 1 := by
  constructor
  · rintro ⟨ψ, ⟨rfl, rfl⟩, -⟩
    exact (hom_mul ψ _ _).symm.trans
      ((congrArg ψ.hom.hom.hom ((rel_line_iff _ _ _).1 G.rel)).trans (hom_one ψ))
  · intro h
    obtain ⟨ψ, ⟨hx, hy⟩, hu⟩ := G.existsUnique_hom B (entry a) (entry b)
      ((rel_line_iff _ _ _).2 (by rw [entry_apply, entry_apply]; exact h))
    refine ⟨ψ, ⟨(congrArg (fun f => f.hom idTmulOne) hx).trans (entry_apply a),
      (congrArg (fun f => f.hom idTmulOne) hy).trans (entry_apply b)⟩, fun ψ' hψ' => hu ψ' ⟨?_, ?_⟩⟩
    · exact hom_ext_line (hψ'.1.trans (entry_apply a).symm)
    · exact hom_ext_line (hψ'.2.trans (entry_apply b).symm)

end Line

section Space

open GeneralLinearLine GeneralLinearCoordinate
open scoped ModuleCat.MonModuleEquivalenceAlgebra

/-- The relations of the general linear group scheme of the space `ℚⁿ`: the matrices of values
of `x` and `y` at the `eⁱ ⊗ eⱼ` are inverse to each other, on both sides. In particular, for the
plane `ℚ²`, the relations on two `2 × 2` matrices `X`, `Y` are `X * Y = 1 = Y * X`. -/
theorem rel_space_iff {n : ℕ} (B : CommMon (ModuleCat.{0} ℚ))
    (x y : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ B.X) :
    Rel vecι (space n) B x y ↔
      toMatrix x * toMatrix y = 1 ∧ toMatrix y * toMatrix x = 1 := by
  have h1 : (vecι.map (glComul (space n)) ≫ Functor.OplaxMonoidal.δ vecι _ _ ≫ (x ⊗ₘ y) ≫
        μ[B.X] = vecι.map (ε_ (space n) (space n)ᘁ) ≫ Functor.OplaxMonoidal.η vecι ≫ η[B.X]) ↔
      toMatrix x * toMatrix y = 1 := by
    have hc : ∀ i j : Fin n, ∑ k, x.hom (coordTmul i k) * y.hom (coordTmul k j) =
        (toMatrix x * toMatrix y) i j := fun i j =>
      (Matrix.mul_apply (M := toMatrix x) (N := toMatrix y)).symm
    constructor
    · intro h
      funext i j
      exact ((hc i j).symm.trans (comul_mul_coordTmul B x y i j).symm).trans
        ((congrArg (fun f => f.hom (coordTmul i j)) h).trans
          ((evaluation_one_coordTmul B i j).trans (Matrix.one_apply (i := i) (j := j)).symm))
    · intro h
      exact hom_ext_space fun i j =>
        ((comul_mul_coordTmul B x y i j).trans ((hc i j).trans (congrFun (congrFun h i) j))).trans
          ((Matrix.one_apply (i := i) (j := j)).trans (evaluation_one_coordTmul B i j).symm)
  have h2 : (vecι.map (glComul (space n) ≫ (β_ _ _).hom) ≫ Functor.OplaxMonoidal.δ vecι _ _ ≫
        (x ⊗ₘ y) ≫ μ[B.X] =
        vecι.map (ε_ (space n) (space n)ᘁ) ≫ Functor.OplaxMonoidal.η vecι ≫ η[B.X]) ↔
      toMatrix y * toMatrix x = 1 := by
    have hc : ∀ i j : Fin n, ∑ k, x.hom (coordTmul k j) * y.hom (coordTmul i k) =
        (toMatrix y * toMatrix x) i j := fun i j =>
      (Finset.sum_congr rfl fun k _ => (commRingOfCommMon B).mul_comm _ _).trans
        (Matrix.mul_apply (M := toMatrix y) (N := toMatrix x)).symm
    constructor
    · intro h
      funext i j
      exact ((hc i j).symm.trans (comul_braiding_mul_coordTmul B x y i j).symm).trans
        ((congrArg (fun f => f.hom (coordTmul i j)) h).trans
          ((evaluation_one_coordTmul B i j).trans (Matrix.one_apply (i := i) (j := j)).symm))
    · intro h
      exact hom_ext_space fun i j =>
        ((comul_braiding_mul_coordTmul B x y i j).trans
          ((hc i j).trans (congrFun (congrFun h i) j))).trans
          ((Matrix.one_apply (i := i) (j := j)).trans (evaluation_one_coordTmul B i j).symm)
  exact and_congr h1 h2

/-- Every pair of `n × n` matrices with entries in a commutative algebra `B` is the pair of
matrices of values of two morphisms out of `(ℚⁿ)* ⊗ ℚⁿ`, and these satisfy the relations of the
general linear group scheme of `ℚⁿ` if and only if the matrices are inverse to each other. -/
theorem rel_ofMatrix_iff {n : ℕ} (B : CommMon (ModuleCat.{0} ℚ))
    (X Y : Matrix (Fin n) (Fin n) B.X) :
    Rel vecι (space n) B (ofMatrix X) (ofMatrix Y) ↔ X * Y = 1 ∧ Y * X = 1 := by
  rw [rel_space_iff, toMatrix_ofMatrix, toMatrix_ofMatrix]

/-- The matrix of values of the composite of a morphism out of `(ℚⁿ)* ⊗ ℚⁿ` with a morphism of
commutative algebras. -/
theorem toMatrix_ofMatrix_comp {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A]
    {B : CommMon (ModuleCat.{0} ℚ)} (M : Matrix (Fin n) (Fin n) A) (φ : ofAlgebra A ⟶ B) :
    toMatrix ((ofMatrix M : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ (ofAlgebra A).X) ≫ φ.hom.hom) =
      M.map (algHomOfHom B φ) := by
  funext i j
  exact congrArg φ.hom.hom.hom (ofMatrix_apply (M := (ofAlgebra A).X) M i j)

/-- The general linear group scheme of the space `ℚⁿ`: its symmetric algebra is the algebra of
polynomials in the entries of two `n × n` matrices `X`, `Y`, and its algebra of functions is
the quotient by the ideal generated by the entries of `X * Y - 1` and of `Y * X - 1`. -/
def spaceGL (n : ℕ) : GeneralLinearGroupScheme vecι (space n) isIndCompletion_vecι where
  symmetricAlgebra := ofAlgebra (Poly n)
  inl := ofMatrix (matX n)
  inr := ofMatrix (matY n)
  existsUnique_desc B f g := by
    refine ⟨homOfAlgHom B (spaceLift B (toMatrix f) (toMatrix g)),
      ⟨hom_ext_space fun i j => ?_, hom_ext_space fun i j => ?_⟩, fun φ hφ =>
        hom_ext_of_algHomOfHom (poly_algHom_ext (fun i j => ?_) (fun i j => ?_))⟩
    · exact (congrArg (spaceLift B _ _) (ofMatrix_apply _ i j)).trans (spaceLift_matX B _ _ i j)
    · exact (congrArg (spaceLift B _ _) (ofMatrix_apply _ i j)).trans (spaceLift_matY B _ _ i j)
    · exact ((congrArg φ.hom.hom.hom
        (ofMatrix_apply (M := (ofAlgebra (Poly n)).X) (matX n) i j)).symm.trans
          (congrArg (fun k => k.hom (coordTmul i j)) hφ.1)).trans (spaceLift_matX B _ _ i j).symm
    · exact ((congrArg φ.hom.hom.hom
        (ofMatrix_apply (M := (ofAlgebra (Poly n)).X) (matY n) i j)).symm.trans
          (congrArg (fun k => k.hom (coordTmul i j)) hφ.2)).trans (spaceLift_matY B _ _ i j).symm
  functions := ofAlgebra (Poly n ⧸ Ideal.span (relSet n))
  proj := mapOfAlgHom (Ideal.Quotient.mkₐ ℚ (Ideal.span (relSet n)))
  rel := by
    refine (rel_space_iff _ _ _).2 ⟨?_, ?_⟩
    · exact (congrArg₂ (· * ·) (toMatrix_ofMatrix_comp (matX n) _)
        (toMatrix_ofMatrix_comp (matY n) _)).trans (mk_matX_mul_matY n)
    · exact (congrArg₂ (· * ·) (toMatrix_ofMatrix_comp (matY n) _)
        (toMatrix_ofMatrix_comp (matX n) _)).trans (mk_matY_mul_matX n)
  existsUnique_lift B φ h := by
    obtain ⟨h1, h2⟩ := (rel_space_iff B _ _).1 h
    refine existsUnique_quotient_lift (relSet n) B φ ?_
    have h1' : (matX n).map (algHomOfHom B φ) * (matY n).map (algHomOfHom B φ) = 1 :=
      (congrArg₂ (· * ·) (toMatrix_ofMatrix_comp (matX n) φ)
        (toMatrix_ofMatrix_comp (matY n) φ)).symm.trans h1
    have h2' : (matY n).map (algHomOfHom B φ) * (matX n).map (algHomOfHom B φ) = 1 :=
      (congrArg₂ (· * ·) (toMatrix_ofMatrix_comp (matY n) φ)
        (toMatrix_ofMatrix_comp (matX n) φ)).symm.trans h2
    rintro a ⟨i, j, rfl | rfl⟩
    · exact (congrFun (congrFun (map_mul_sub_one (algHomOfHom B φ).toRingHom (matX n) (matY n))
        i) j).trans (congrFun (congrFun (sub_eq_zero.2 h1') i) j)
    · exact (congrFun (congrFun (map_mul_sub_one (algHomOfHom B φ).toRingHom (matY n) (matX n))
        i) j).trans (congrFun (congrFun (sub_eq_zero.2 h2') i) j)

/-- The points of a general linear group scheme of `ℚⁿ` are the invertible matrices: for a
commutative algebra `B`, a morphism of commutative algebras from the algebra of functions to `B`
sends the two matrices of coordinates to matrices `X`, `Y` of values at the `eⁱ ⊗ eⱼ` with
`X * Y = 1 = Y * X`, and every such pair of matrices comes from exactly one morphism. -/
theorem existsUnique_hom_iff_mul_eq_one_space {n : ℕ}
    (G : GeneralLinearGroupScheme vecι (space n) isIndCompletion_vecι)
    (B : CommMon (ModuleCat.{0} ℚ)) (X Y : Matrix (Fin n) (Fin n) B.X) :
    (∃! ψ : G.functions ⟶ B, toMatrix (G.x ≫ ψ.hom.hom) = X ∧ toMatrix (G.y ≫ ψ.hom.hom) = Y) ↔
      X * Y = 1 ∧ Y * X = 1 := by
  constructor
  · rintro ⟨ψ, ⟨rfl, rfl⟩, -⟩
    exact (rel_space_iff B _ _).1 (G.rel_comp_hom ψ)
  · intro h
    obtain ⟨ψ, ⟨hx, hy⟩, hu⟩ := G.existsUnique_hom B (ofMatrix X) (ofMatrix Y)
      ((rel_ofMatrix_iff B X Y).2 h)
    refine ⟨ψ, ⟨(congrArg toMatrix hx).trans (toMatrix_ofMatrix X),
      (congrArg toMatrix hy).trans (toMatrix_ofMatrix Y)⟩, fun ψ' hψ' => hu ψ' ⟨?_, ?_⟩⟩
    · exact (ofMatrix_toMatrix _).symm.trans (congrArg ofMatrix hψ'.1)
    · exact (ofMatrix_toMatrix _).symm.trans (congrArg ofMatrix hψ'.2)

end Space

section Points

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D]
  {I : C ⥤ D} [I.Braided] {V : C} [HasRightDual V]
  [∀ X : D, PreservesFilteredColimitsOfSize.{u, u} (tensorLeft X)]
  {hI : PrTensor.IsIndCompletion I}

/-- A point of the general linear group scheme is determined by its matrix of coordinates: two
morphisms of commutative algebras out of the algebra of functions with the same matrix of
coordinates are equal, because the inverse of a matrix is unique. -/
theorem hom_ext_coordinates (G : GeneralLinearGroupScheme I V hI) {B : CommMon D}
    {f g : G.functions ⟶ B} (h : G.coordinates f = G.coordinates g) : f = g := by
  have e : G.x ≫ f.hom.hom = G.x ≫ g.hom.hom :=
    (G.coordinates_eq f).1.symm.trans (h.trans (G.coordinates_eq g).1)
  exact G.hom_ext e (IsometryUnique.rel_eq (G.rel_comp_hom f)
    ((congrArg (fun t => Rel I V B t (G.y ≫ g.hom.hom)) e).mpr (G.rel_comp_hom g)))

/-- The matrix of coordinates of a point of the general linear group scheme has an inverse: the
relations hold for it and the image of the matrix of coordinates of the inverse. -/
theorem exists_rel_coordinates (G : GeneralLinearGroupScheme I V hI) {B : CommMon D}
    (ψ : G.functions ⟶ B) : ∃ y', Rel I V B (G.coordinates ψ) y' :=
  ⟨G.y ≫ ψ.hom.hom, (congrArg (fun t => Rel I V B t (G.y ≫ ψ.hom.hom))
    (G.coordinates_eq ψ).1).mpr (G.rel_comp_hom ψ)⟩

/-- The points of the general linear group scheme are the invertible matrices: a matrix `x'`
with entries in a commutative algebra `B` that has an inverse, a matrix `y'` for which the
relations hold, is the matrix of coordinates of exactly one morphism of commutative algebras
from the algebra of functions to `B`. -/
theorem existsUnique_hom_coordinates (G : GeneralLinearGroupScheme I V hI) (B : CommMon D)
    (x' : I.obj (Vᘁ ⊗ V) ⟶ B.X) (h : ∃ y', Rel I V B x' y') :
    ∃! ψ : G.functions ⟶ B, G.coordinates ψ = x' := by
  obtain ⟨y', hy⟩ := h
  obtain ⟨ψ, ⟨hx, -⟩, -⟩ := G.existsUnique_hom B x' y' hy
  have hψ : G.coordinates ψ = x' := (G.coordinates_eq ψ).1.trans hx
  exact ⟨ψ, hψ, fun ψ' hψ' => G.hom_ext_coordinates (hψ'.trans hψ.symm)⟩

end Points

end CategoryTheory.GeneralLinearGroupScheme

end
