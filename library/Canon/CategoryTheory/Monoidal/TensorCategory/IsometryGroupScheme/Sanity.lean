import Canon.CategoryTheory.Monoidal.TensorCategory.IsometryGroupScheme
import Canon.CategoryTheory.Monoidal.TensorCategory.GeneralLinear.Sanity
import Canon.Lemmas.CategoryTheory.IsometryCoordinate
import Canon.Lemmas.CategoryTheory.IsometryHopf
import Canon.Lemmas.CategoryTheory.IsometryLine
import Canon.Lemmas.CategoryTheory.IsometryUnique

/-!
# Tests for the orthogonal and symplectic group schemes

The closed subscheme (`IsometryGroupScheme.Subscheme`):

* Its points are the isometries (`Subscheme.rel_proj_comp`, `Subscheme.exists_proj_comp_eq_iff`),
  the quotient map is an epimorphism (`Subscheme.hom_ext`), the subscheme is unique
  (`Subscheme.exists_iso`), and it does not depend on the choice of the general linear group
  scheme (`Subscheme.exists_of_generalLinearGroupScheme`).
* The rational line with the pairing `s ⊗ t ↦ s * t`: the subscheme exists, with the group
  algebra `ℚ[ℤ/2]` as algebra of functions (`subscheme_line`, `exists_subscheme_line`,
  `Subscheme.exists_iso_sign`); its points are the square roots of `1`
  (`Subscheme.existsUnique_hom_iff_mul_self_eq_one`, `Subscheme.existsUnique_hom_rat_iff`); it
  is not the general linear group scheme (`not_rel_lineGL`, `not_subscheme_lineGL`,
  `Subscheme.not_isIso_proj`); the line has no skew-symmetric isomorphism to its dual
  (`not_skew_line`).
* The spaces `ℚⁿ`: the equation says `Xᵀ * J * X = J` for the matrix of values `X` and the Gram
  matrix `J` of the pairing (`rel_space_iff`); the subscheme exists for every isomorphism to the
  dual (`subscheme_space`), and its points are the invertible matrices `X` with `Xᵀ * J * X = J`
  (`Subscheme.existsUnique_hom_space_iff`). The symplectic subscheme of the plane is the special
  linear group (`Subscheme.existsUnique_hom_symplecticPlane_iff`), and the points of the
  orthogonal subscheme of `ℚⁿ` are the orthogonal matrices
  (`Subscheme.existsUnique_hom_orthogonalSpace_iff`).

The group structure (`IsometryGroupScheme`):

* The group law says that the comultiplication is the product of matrices and the counit the
  identity matrix: for the line the value of the matrix of coordinates is a group-like element
  (`groupRel_line_iff`), for `ℚⁿ` it says `Δ Xᵢⱼ = ∑ Xᵢₖ ⊗ Xₖⱼ` (`groupRel_space_iff`); a matrix
  with value `2` is not multiplicative for the trivial group (`not_groupRel_entry_two`).
* The orthogonal group scheme of the rational line exists and is the group `μ₂`, with the
  Hopf algebra `ℚ[ℤ/2]` as algebra of functions (`lineO`, `exists_isometryGroupScheme_line`);
  the value of its matrix of coordinates is group-like and fixed by the antipode
  (`comul_coordinates_line`, `antipode_coordinates_line`), and its group structure is that of
  the group algebra (`comul_comp_iso_sign`).
* The group scheme of isometries of `ℚⁿ` exists for every symmetric or skew-symmetric
  isomorphism to the dual, with the Hopf algebra `IsometryAlgebra J` as algebra of functions
  (`spaceIsometry`): in particular the symplectic group scheme `Sp(ℚ²)` of the plane
  (`symplecticPlane`) and the orthogonal group schemes `O(ℚⁿ)` (`orthogonalSpace`). In every
  group scheme of isometries of `ℚⁿ` the comultiplication is the product of matrices and the
  antipode the inverse matrix (`comul_coordinates_space`, `antipode_mul_coordinates_space`).
* In general, a point of the subscheme is determined by its matrix of coordinates
  (`Subscheme.hom_ext_coordinates`), and the group structure is unique: the Hopf algebra
  structure is determined by the algebra of functions and its matrix of coordinates
  (`eq_hopf_of_groupRel`).
* The existence of the group schemes of isometries of the `ℚⁿ`, stated as theorems
  (`nonempty_isometryGroupScheme_space`, `nonempty_isometryGroupScheme_symplecticForm`,
  `nonempty_isometryGroupScheme_euclideanForm`).
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj TensorProduct

namespace CategoryTheory.IsometryGroupScheme

section General

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D]
  {I : C ⥤ D} [I.Braided] {V : C} [HasRightDual V]

/-- The action of the image of a matrix of coordinates under a morphism `g : R ⟶ S` is the
action of the matrix followed by `g` on the factor `R`. -/
theorem action_comp {R S : CommMon D} (x : I.obj (Vᘁ ⊗ V) ⟶ R.X) (g : R.X ⟶ S.X) :
    action I V S (x ≫ g) = action I V R x ≫ I.obj V ◁ g := by
  simp [action]

/-- The equation `b_R ∘ (g ⊗ g) = b_R` is preserved by a morphism of monoid objects. -/
theorem Rel.map_of_isMonHom {b : V ⊗ V ⟶ 𝟙_ C} {R S : CommMon D} {x : I.obj (Vᘁ ⊗ V) ⟶ R.X}
    (h : Rel I V b R x) (g : R.X ⟶ S.X) [IsMonHom g] : Rel I V b S (x ≫ g) := by
  have key : (I.obj V ◁ g ⊗ₘ I.obj V ◁ g) ≫ tensorμ (I.obj V) S.X (I.obj V) S.X ≫
      ((Functor.LaxMonoidal.μ I V V ≫ I.map b ≫ Functor.OplaxMonoidal.η I) ⊗ₘ μ[S.X]) ≫
        (λ_ S.X).hom =
      (tensorμ (I.obj V) R.X (I.obj V) R.X ≫
        ((Functor.LaxMonoidal.μ I V V ≫ I.map b ≫ Functor.OplaxMonoidal.η I) ⊗ₘ μ[R.X]) ≫
          (λ_ R.X).hom) ≫ g := by
    have hμ : (g ⊗ₘ g) ≫ μ[S.X] = μ[R.X] ≫ g := (IsMonHom.mul_hom g).symm
    rw [← id_tensorHom, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, hμ,
      id_tensorHom_id, Category.id_comp]
    simp only [Category.assoc]
    rw [← leftUnitor_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id]
  unfold Rel at h ⊢
  rw [action_comp, ← tensorHom_comp_tensorHom_assoc, key, ← Category.assoc, ← Category.assoc,
    ← Category.assoc]
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% h, IsMonHom.one_hom]

/-- The equation `b_R ∘ (g ⊗ g) = b_R` is preserved by morphisms of commutative algebras. -/
theorem Rel.map {b : V ⊗ V ⟶ 𝟙_ C} {R S : CommMon D} {x : I.obj (Vᘁ ⊗ V) ⟶ R.X}
    (h : Rel I V b R x) (g : R ⟶ S) : Rel I V b S (x ≫ g.hom.hom) :=
  @Rel.map_of_isMonHom _ _ _ _ _ _ _ _ _ _ _ _ _ R S _ h g.hom.hom g.hom.isMonHom_hom

variable [∀ X : D, PreservesFilteredColimitsOfSize.{u, u} (tensorLeft X)]
  {hI : PrTensor.IsIndCompletion I} {G : GeneralLinearGroupScheme I V hI} {B : V ≅ Vᘁ}

variable {F : CommMon D} {p : G.functions ⟶ F}

/-- The points of the subscheme are isometries: the matrix of coordinates of the image in
`GL(V)` of an `R`-point satisfies the equation `b_R ∘ (g ⊗ g) = b_R`. -/
theorem Subscheme.rel_proj_comp (O : Subscheme G B F p) {R : CommMon D} (ψ : F ⟶ R) :
    Rel I V (pairing B.hom) R (G.coordinates (p ≫ ψ)) :=
  (G.coordinates_comp p ψ).symm ▸ O.1.map ψ

/-- The points of the subscheme are exactly the isometries: an `R`-point `φ` of `GL(V)` factors
through the quotient map if and only if its matrix of coordinates satisfies the equation
`b_R ∘ (g ⊗ g) = b_R`. -/
theorem Subscheme.exists_proj_comp_eq_iff (O : Subscheme G B F p) {R : CommMon D}
    (φ : G.functions ⟶ R) :
    (∃ ψ : F ⟶ R, p ≫ ψ = φ) ↔ Rel I V (pairing B.hom) R (G.coordinates φ) := by
  constructor
  · rintro ⟨ψ, rfl⟩
    exact O.rel_proj_comp ψ
  · intro h
    exact (O.2 R φ h).exists

/-- The subscheme is closed: the quotient map is an epimorphism of commutative algebras. -/
theorem Subscheme.hom_ext (O : Subscheme G B F p) {R : CommMon D} {f g : F ⟶ R}
    (h : p ≫ f = p ≫ g) : f = g :=
  (O.2 R (p ≫ g) (O.rel_proj_comp g)).unique h rfl

/-- The subscheme is unique: the algebras of functions of two of them are isomorphic by an
isomorphism that carries the quotient maps to each other. -/
theorem Subscheme.exists_iso (O : Subscheme G B F p) {F' : CommMon D} {p' : G.functions ⟶ F'}
    (O' : Subscheme G B F' p') : ∃ e : F ≅ F', p ≫ e.hom = p' := by
  obtain ⟨ψ, hψ, -⟩ := O.2 F' p' O'.1
  obtain ⟨ψ', hψ', -⟩ := O'.2 F p O.1
  refine ⟨⟨ψ, ψ', O.hom_ext ?_, O'.hom_ext ?_⟩, hψ⟩
  · rw [← Category.assoc, hψ, hψ', Category.comp_id]
  · rw [← Category.assoc, hψ', hψ, Category.comp_id]

/-- The subscheme does not depend on the choice of the general linear group scheme: a
subscheme of isometries over `G` gives one over every general linear group scheme `G'` of
`V`, with the same algebra of functions and the same matrix of coordinates. -/
theorem Subscheme.exists_of_generalLinearGroupScheme (O : Subscheme G B F p)
    (G' : GeneralLinearGroupScheme I V hI) :
    ∃ p' : G'.functions ⟶ F, Subscheme G' B F p' ∧ G'.coordinates p' = G.coordinates p := by
  obtain ⟨e₀, hx, -⟩ := GeneralLinearGroupScheme.exists_iso G' G
  have key : ∀ {R : CommMon D} (φ : G.functions ⟶ R),
      G'.coordinates (e₀.hom ≫ φ) = G.coordinates φ := fun φ =>
    ((G'.coordinates_eq (e₀.hom ≫ φ)).1.trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ φ.hom.hom) hx).trans (G.coordinates_eq φ).1.symm)
  refine ⟨e₀.hom ≫ p, ⟨(key p).symm ▸ O.1, fun R φ' h => ?_⟩, key p⟩
  have h' : Rel I V (pairing B.hom) R (G.coordinates (e₀.inv ≫ φ')) := by
    rw [← key (e₀.inv ≫ φ'), Iso.hom_inv_id_assoc]
    exact h
  obtain ⟨ψ, hψ, hu⟩ := O.2 R (e₀.inv ≫ φ') h'
  refine ⟨ψ, ?_, fun ψ' hψ' => hu ψ' ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (e₀.hom ≫ ·) hψ).trans (Iso.hom_inv_id_assoc e₀ φ'))
  · exact (Iso.inv_hom_id_assoc e₀ (p ≫ ψ')).symm.trans
      (congrArg (e₀.inv ≫ ·) ((Category.assoc _ _ _).symm.trans hψ'))

end General

section Line

open GeneralLinearLine IsometryLine GeneralLinearGroupScheme LaurentPolynomial
open scoped ModuleCat.MonModuleEquivalenceAlgebra

/-- The equation `b_R ∘ (g ⊗ g) = b_R` for the rational line and the pairing `s ⊗ t ↦ s * t`:
the value of `x` at `id ⊗ 1` has square `1`. -/
theorem rel_line_iff (R : CommMon (ModuleCat.{0} ℚ)) (x : vecι.obj (lineᘁ ⊗ line) ⟶ R.X) :
    Rel vecι line (pairing lineDualIso.hom) R x ↔ x.hom idTmulOne * x.hom idTmulOne = 1 := by
  have hl := pairing_mul_apply R (pairing lineDualIso.hom) (action vecι line R x)
    (action vecι line R x) _ _ (action_apply R x) (action_apply R x)
  have hr := pairing_unit_apply R (pairing lineDualIso.hom)
  rw [show pairingValue (pairing lineDualIso.hom) = 1 from pairingValue_lineDualIso, one_smul]
    at hl hr
  constructor
  · intro h
    exact hl.symm.trans ((congrArg (fun f => f.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) h).trans hr)
  · intro h
    exact hom_ext_tensor (hl.trans (h.trans hr.symm))

/-- The pairing of the isomorphism `1 ↦ id` from the rational line to its dual is symmetric. -/
theorem symmetric_lineDualIso :
    (β_ line line).hom ≫ pairing lineDualIso.hom = pairing lineDualIso.hom :=
  braiding_pairing_lineDualIso

/-- No isomorphism from the rational line to its dual is skew-symmetric: the line has
orthogonal group schemes only. -/
theorem not_skew_line (B : line ≅ lineᘁ) :
    (β_ line line).hom ≫ pairing B.hom ≠ -pairing B.hom :=
  braiding_pairing_ne_neg B

/-- The subscheme of isometries of the rational line, with the pairing `s ⊗ t ↦ s * t`, is the
scheme `μ₂` of square roots of `1`: the group algebra `ℚ[ℤ/2]`, the quotient of the Laurent
polynomials by `T * T = 1`, is its algebra of functions. -/
theorem subscheme_line :
    Subscheme lineGL lineDualIso (ofAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
      (mapOfAlgHom laurentToSign) := by
  refine ⟨(rel_line_iff _ _).2 ?_, fun R φ h => ?_⟩
  · have h : (lineGL.coordinates (mapOfAlgHom laurentToSign)).hom idTmulOne = signGen :=
      (congrArg laurentToSign lineGL_x_apply).trans laurentToSign_T
    exact (congrArg₂ (· * ·) h h).trans signGen_mul_signGen
  · have hφ : (lineGL.coordinates φ).hom idTmulOne = algHomOfHom R φ (T 1) :=
      congrArg φ.hom.hom.hom lineGL_x_apply
    have hr : algHomOfHom R φ (T 1) * algHomOfHom R φ (T 1) = 1 :=
      (congrArg₂ (· * ·) hφ hφ).symm.trans ((rel_line_iff R _).1 h)
    refine ⟨homOfAlgHom R (signLift R _ hr), hom_ext_of_algHomOfHom
      (SymmetricTensorSanity.laurent_algHom_ext ?_), fun ψ hψ => sign_hom_ext ?_⟩
    · exact (congrArg (signLift R _ hr) laurentToSign_T).trans (signLift_signGen R _ hr)
    · refine Eq.trans ?_ (signLift_signGen R _ hr).symm
      rw [← hψ]
      exact congrArg ψ.hom.hom.hom laurentToSign_T.symm

/-- Every subscheme of isometries of the rational line over `lineGL` is the scheme `μ₂`: its
algebra of functions is isomorphic to the group algebra `ℚ[ℤ/2]`, the matrix of coordinates
having the generator as its value at `id ⊗ 1`. -/
theorem Subscheme.exists_iso_sign {F : CommMon (ModuleCat.{0} ℚ)} {p : lineGL.functions ⟶ F}
    (O : Subscheme lineGL lineDualIso F p) :
    ∃ e : F ≅ ofAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2))),
      e.hom.hom.hom.hom ((lineGL.coordinates p).hom idTmulOne) = signGen := by
  obtain ⟨e, he⟩ := O.exists_iso subscheme_line
  refine ⟨e, ?_⟩
  have h := congrArg (fun f => f.hom.hom.hom (T 1 : ℚ[T;T⁻¹])) he
  exact (congrArg (fun q => e.hom.hom.hom.hom (p.hom.hom.hom q)) lineGL_x_apply).trans
    (h.trans laurentToSign_T)

/-- The subscheme of isometries of the rational line exists and is the scheme `μ₂`: over some
general linear group scheme of the line there is one, and the algebra of functions of each is
the group algebra `ℚ[ℤ/2]`, the matrix of coordinates having the generator as its value at
`id ⊗ 1`. -/
theorem exists_subscheme_line :
    ∃ G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι,
      (∃ (F : CommMon (ModuleCat.{0} ℚ)) (p : G.functions ⟶ F),
        Subscheme G lineDualIso F p) ∧
      ∀ (F : CommMon (ModuleCat.{0} ℚ)) (p : G.functions ⟶ F), Subscheme G lineDualIso F p →
        ∃ e : F ≅ ofAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2))),
          e.hom.hom.hom.hom ((G.coordinates p).hom idTmulOne) = signGen :=
  ⟨lineGL, ⟨_, _, subscheme_line⟩, fun _ _ O => O.exists_iso_sign⟩

/-- The points of the subscheme of isometries of the rational line are the square roots of
`1`: for a commutative algebra `R`, the matrix of coordinates of the image in `GL(V)` of a
morphism of commutative algebras from the algebra of functions to `R` has at `id ⊗ 1` a value
`a` with `a * a = 1`, and every such element comes from exactly one morphism. -/
theorem Subscheme.existsUnique_hom_iff_mul_self_eq_one {F : CommMon (ModuleCat.{0} ℚ)}
    {p : lineGL.functions ⟶ F} (O : Subscheme lineGL lineDualIso F p)
    (R : CommMon (ModuleCat.{0} ℚ)) (a : R.X) :
    (∃! ψ : F ⟶ R, (lineGL.coordinates (p ≫ ψ)).hom idTmulOne = a) ↔ a * a = 1 := by
  constructor
  · rintro ⟨ψ, rfl, -⟩
    exact (rel_line_iff R _).1 (O.rel_proj_comp ψ)
  · intro h
    obtain ⟨φ, ⟨hx, -⟩, -⟩ := (existsUnique_hom_iff_mul_eq_one lineGL R a a).2 h
    have hφ : Rel vecι line (pairing lineDualIso.hom) R (lineGL.coordinates φ) :=
      (rel_line_iff R _).2 ((congrArg₂ (· * ·) hx hx).trans h)
    obtain ⟨ψ, hψ⟩ := (O.exists_proj_comp_eq_iff φ).2 hφ
    subst hψ
    refine ⟨ψ, hx, fun ψ' hψ' => O.hom_ext (hom_ext_of_algHomOfHom
      (SymmetricTensorSanity.laurent_algHom_ext ?_))⟩
    have key : ∀ χ : F ⟶ R, algHomOfHom R (p ≫ χ) (T 1) =
        (lineGL.coordinates (p ≫ χ)).hom idTmulOne :=
      fun χ => congrArg (fun q => χ.hom.hom.hom (p.hom.hom.hom q)) lineGL_x_apply.symm
    exact (key ψ').trans (hψ'.trans ((key ψ).trans hx).symm)

/-- The subscheme of isometries of the rational line has exactly two rational points, `1` and
`-1`: it is neither the trivial group nor the multiplicative group. -/
theorem Subscheme.existsUnique_hom_rat_iff {F : CommMon (ModuleCat.{0} ℚ)}
    {p : lineGL.functions ⟶ F} (O : Subscheme lineGL lineDualIso F p) (a : ℚ) :
    (∃! ψ : F ⟶ ofAlgebra ℚ, (lineGL.coordinates (p ≫ ψ)).hom idTmulOne = a) ↔
      a = 1 ∨ a = -1 :=
  (O.existsUnique_hom_iff_mul_self_eq_one (ofAlgebra ℚ) a).trans mul_self_eq_one_iff

/-- The matrix of coordinates of the general linear group scheme of the rational line does not
satisfy the equation `b_R ∘ (g ⊗ g) = b_R`: the general linear group scheme, with the identity
as quotient map, is not its own subscheme of isometries. -/
theorem not_rel_lineGL :
    ¬ Rel vecι line (pairing lineDualIso.hom) lineGL.functions
      (lineGL.coordinates (𝟙 lineGL.functions)) := fun h =>
  T_one_mul_T_one_ne_one
    ((congrArg₂ (· * ·) lineGL_x_apply lineGL_x_apply).symm.trans ((rel_line_iff _ _).1 h))

/-- The general linear group scheme of the rational line, with the identity as quotient map,
is not its own subscheme of isometries. -/
theorem not_subscheme_lineGL :
    ¬ Subscheme lineGL lineDualIso lineGL.functions (𝟙 lineGL.functions) := fun O =>
  not_rel_lineGL O.1

/-- The quotient map from the general linear group scheme of the rational line to a subscheme
of isometries is not an isomorphism. -/
theorem Subscheme.not_isIso_proj {F : CommMon (ModuleCat.{0} ℚ)} {p : lineGL.functions ⟶ F}
    (O : Subscheme lineGL lineDualIso F p) : ¬ IsIso p := by
  intro hiso
  have h := O.rel_proj_comp (inv p)
  rw [IsIso.hom_inv_id] at h
  exact not_rel_lineGL h

end Line

section Space

open GeneralLinearLine GeneralLinearCoordinate IsometryCoordinate GeneralLinearGroupScheme
open scoped ModuleCat.MonModuleEquivalenceAlgebra

/-- The equation `b_R ∘ (g ⊗ g) = b_R` for the space `ℚⁿ` and a pairing `b` with Gram matrix
`J`: the matrix `X` of values of `x` at the `eⁱ ⊗ eⱼ` satisfies `Xᵀ * J * X = J`. -/
theorem rel_space_iff {n : ℕ} (b : space n ⊗ space n ⟶ 𝟙_ (FGModuleCat.{0} ℚ))
    (R : CommMon (ModuleCat.{0} ℚ)) (x : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ R.X) :
    Rel vecι (space n) b R x ↔
      (toMatrix x).transpose * (gram b).map (algebraMap ℚ R.X) * toMatrix x =
        (gram b).map (algebraMap ℚ R.X) := by
  have hl : ∀ i j : Fin n, _ = _ := fun i j =>
    pairing_mul_apply R b (action vecι (space n) R x) (action vecι (space n) R x)
      (fun k => x.hom (coordTmul k i)) (fun l => x.hom (coordTmul l j)) i j
      (action_apply R x i) (action_apply R x j)
  have hr := pairing_unit_apply R b
  have hm : ∀ i j : Fin n, ((toMatrix x).transpose * (gram b).map (algebraMap ℚ R.X) *
      toMatrix x) i j = ∑ k, ∑ l, gram b k l • (x.hom (coordTmul k i) * x.hom (coordTmul l j)) :=
    fun i j => transpose_mul_map_mul_apply (gram b) (toMatrix x) i j
  have hJ : ∀ i j : Fin n, (gram b).map (algebraMap ℚ R.X) i j = gram b i j • (1 : R.X) :=
    fun i j => Algebra.algebraMap_eq_smul_one (gram b i j)
  constructor
  · intro h
    funext i j
    exact (hm i j).trans ((hl i j).symm.trans
      ((congrArg (fun f => f.hom (basisVec i ⊗ₜ[ℚ] basisVec j)) h).trans
        ((hr i j).trans (hJ i j).symm)))
  · intro h
    exact hom_ext_tensor fun i j => (hl i j).trans ((hm i j).symm.trans
      ((congrFun (congrFun h i) j).trans ((hJ i j).trans (hr i j).symm)))

/-- The matrix of values of the matrix of coordinates of `spaceGL n` under a morphism of
commutative algebras. -/
theorem toMatrix_coordinates_spaceGL {n : ℕ} {R : CommMon (ModuleCat.{0} ℚ)}
    (φ : (spaceGL n).functions ⟶ R) :
    toMatrix ((spaceGL n).coordinates φ) =
      (coordX n).map (algHomOfHom R φ) := by
  funext i j
  exact congrArg (fun p => φ.hom.hom.hom (Ideal.Quotient.mk (Ideal.span (relSet n)) p))
    (ofMatrix_apply (M := (ofAlgebra (Poly n)).X) (matX n) i j)

/-- A point of the general linear group scheme `spaceGL n` of `ℚⁿ` satisfies the equation
`b_R ∘ (g ⊗ g) = b_R` if and only if it vanishes on the entries of `Xᵀ * J * X - J`, for the
matrix of coordinates `X` and the Gram matrix `J` of the pairing `b`. -/
theorem rel_spaceGL_iff {n : ℕ} (b : space n ⊗ space n ⟶ 𝟙_ (FGModuleCat.{0} ℚ))
    (R : CommMon (ModuleCat.{0} ℚ)) (φ : (spaceGL n).functions ⟶ R) :
    Rel vecι (space n) b R ((spaceGL n).coordinates φ) ↔
      ∀ a ∈ isometrySet (gram b), φ.hom.hom.hom a = 0 := by
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) R.X =>
    M.transpose * (gram b).map (algebraMap ℚ R.X) * M) (toMatrix_coordinates_spaceGL φ)
  have h0 := map_transpose_mul_mul_sub (algHomOfHom R φ) (gram b) (coordX n)
  rw [rel_space_iff]
  constructor
  · intro h
    rintro a ⟨i, j, rfl⟩
    exact (congrFun (congrFun h0 i) j).trans
      (congrFun (congrFun (sub_eq_zero.2 (e.symm.trans h)) i) j)
  · intro h
    refine e.trans (sub_eq_zero.1 (h0.symm.trans ?_))
    funext i j
    exact h _ ⟨i, j, rfl⟩

/-- The subscheme of isometries of the space `ℚⁿ` with an isomorphism `B` to its dual exists
over the general linear group scheme `spaceGL n`: its algebra of functions is the quotient
`IsometryAlgebra J` of the algebra of functions of `spaceGL n` by the ideal generated by the
entries of `Xᵀ * J * X - J`, for the matrix of coordinates `X` and the Gram matrix `J` of the
pairing of `B`. -/
theorem subscheme_space {n : ℕ} (B : space n ≅ (space n)ᘁ) :
    Subscheme (spaceGL n) B (ofAlgebra (IsometryAlgebra (gram (pairing B.hom))))
      (mapOfAlgHom (isometryMk (gram (pairing B.hom)))) :=
  ⟨(rel_spaceGL_iff _ _ _).2 fun _ ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ha),
    fun R φ h => existsUnique_quotient_lift _ R φ ((rel_spaceGL_iff _ R φ).1 h)⟩

/-- The points of a subscheme of isometries of `ℚⁿ` are the invertible matrices
that preserve the pairing: for a commutative algebra `R`, a morphism of commutative algebras
from the algebra of functions to `R` sends the two matrices of coordinates to matrices `X`, `Y`
of values at the `eⁱ ⊗ eⱼ` with `X * Y = 1 = Y * X` and `Xᵀ * J * X = J`, for the Gram matrix `J`
of the pairing, and every such pair of matrices comes from exactly one morphism. -/
theorem Subscheme.existsUnique_hom_space_iff {n : ℕ}
    {G : GeneralLinearGroupScheme vecι (space n) isIndCompletion_vecι}
    {B : space n ≅ (space n)ᘁ} {F : CommMon (ModuleCat.{0} ℚ)} {p : G.functions ⟶ F}
    (O : Subscheme G B F p) (R : CommMon (ModuleCat.{0} ℚ))
    (X Y : Matrix (Fin n) (Fin n) R.X) :
    (∃! ψ : F ⟶ R, toMatrix (G.coordinates (p ≫ ψ)) = X ∧
      toMatrix (G.y ≫ (p ≫ ψ).hom.hom) = Y) ↔
      X * Y = 1 ∧ Y * X = 1 ∧
        X.transpose * (gram (pairing B.hom)).map (algebraMap ℚ R.X) * X =
          (gram (pairing B.hom)).map (algebraMap ℚ R.X) := by
  constructor
  · rintro ⟨ψ, ⟨rfl, rfl⟩, -⟩
    obtain ⟨h1, h2⟩ := (GeneralLinearGroupScheme.rel_space_iff R _ _).1
      (G.rel_comp_hom (p ≫ ψ))
    exact ⟨h1, h2, (rel_space_iff _ R _).1 (O.rel_proj_comp ψ)⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨φ, ⟨hx, hy⟩, hu⟩ := (existsUnique_hom_iff_mul_eq_one_space G R X Y).2 ⟨h1, h2⟩
    obtain ⟨ψ, rfl⟩ := (O.exists_proj_comp_eq_iff φ).2 ((rel_space_iff _ R _).2 (hx ▸ h3))
    exact ⟨ψ, ⟨hx, hy⟩, fun ψ' hψ' => O.hom_ext (hu (p ≫ ψ') hψ')⟩

/-- The isomorphism from the plane `ℚ²` to its dual of the standard symplectic pairing
`b (e₀ ⊗ e₁) = 1 = -b (e₁ ⊗ e₀)`. -/
def symplecticForm : space 2 ≅ (space 2)ᘁ :=
  formIso symplecticMatrix det_symplecticMatrix

/-- The standard symplectic pairing of the plane is skew-symmetric. -/
theorem skew_symplecticForm :
    (β_ (space 2) (space 2)).hom ≫ pairing symplecticForm.hom = -pairing symplecticForm.hom :=
  (braiding_comp_eq_neg_iff _).2
    ((congrArg Matrix.transpose (gram_formIso _ _)).trans
      (transpose_symplecticMatrix.trans (congrArg Neg.neg (gram_formIso _ _).symm)))

/-- The standard symplectic pairing of the plane is not symmetric: the plane with this pairing
has a symplectic group scheme and no orthogonal one. -/
theorem not_symmetric_symplecticForm :
    (β_ (space 2) (space 2)).hom ≫ pairing symplecticForm.hom ≠ pairing symplecticForm.hom := by
  intro h
  have h1 := (braiding_comp_eq_iff _).1 h
  rw [show gram (pairing symplecticForm.hom) = symplecticMatrix from gram_formIso _ _] at h1
  have h2 := congrFun (congrFun h1 0) 1
  simp [symplecticMatrix] at h2
  norm_num at h2

/-- The symplectic subscheme of the plane is the special linear group: the points of a
subscheme of isometries of `ℚ²` with its standard symplectic pairing, with values in a
commutative algebra `R`, are the pairs of inverse `2 × 2` matrices `X`, `Y` such that the
determinant `X₀₀ X₁₁ - X₀₁ X₁₀` is `1`. -/
theorem Subscheme.existsUnique_hom_symplecticPlane_iff
    {G : GeneralLinearGroupScheme vecι (space 2) isIndCompletion_vecι}
    {F : CommMon (ModuleCat.{0} ℚ)} {p : G.functions ⟶ F}
    (O : Subscheme G symplecticForm F p) (R : CommMon (ModuleCat.{0} ℚ))
    (X Y : Matrix (Fin 2) (Fin 2) R.X) :
    (∃! ψ : F ⟶ R, toMatrix (G.coordinates (p ≫ ψ)) = X ∧
      toMatrix (G.y ≫ (p ≫ ψ).hom.hom) = Y) ↔
      X * Y = 1 ∧ Y * X = 1 ∧ X 0 0 * X 1 1 - X 0 1 * X 1 0 = 1 := by
  rw [O.existsUnique_hom_space_iff R X Y,
    show gram (pairing symplecticForm.hom) = symplecticMatrix from gram_formIso _ _]
  let _ := commRingOfCommMon R
  exact and_congr_right fun _ => and_congr_right fun _ =>
    transpose_mul_symplecticMatrix_mul_eq_iff X

/-- The isomorphism from `ℚⁿ` to its dual of the standard pairing `b (eᵢ ⊗ eⱼ) = δᵢⱼ`. -/
def euclideanForm (n : ℕ) : space n ≅ (space n)ᘁ :=
  formIso 1 (by rw [Matrix.det_one]; exact one_ne_zero)

/-- The standard pairing of `ℚⁿ` is symmetric. -/
theorem symmetric_euclideanForm (n : ℕ) :
    (β_ (space n) (space n)).hom ≫ pairing (euclideanForm n).hom =
      pairing (euclideanForm n).hom :=
  (braiding_comp_eq_iff _).2
    ((congrArg Matrix.transpose (gram_formIso _ _)).trans
      (Matrix.transpose_one.trans (gram_formIso _ _).symm))

/-- The points of a subscheme of isometries of `ℚⁿ` with its standard pairing, with values in
a commutative algebra `R`, are the orthogonal matrices: the pairs of inverse matrices `X`, `Y`
with `Xᵀ * X = 1`. -/
theorem Subscheme.existsUnique_hom_orthogonalSpace_iff {n : ℕ}
    {G : GeneralLinearGroupScheme vecι (space n) isIndCompletion_vecι}
    {F : CommMon (ModuleCat.{0} ℚ)} {p : G.functions ⟶ F}
    (O : Subscheme G (euclideanForm n) F p) (R : CommMon (ModuleCat.{0} ℚ))
    (X Y : Matrix (Fin n) (Fin n) R.X) :
    (∃! ψ : F ⟶ R, toMatrix (G.coordinates (p ≫ ψ)) = X ∧
      toMatrix (G.y ≫ (p ≫ ψ).hom.hom) = Y) ↔
      X * Y = 1 ∧ Y * X = 1 ∧ X.transpose * X = 1 := by
  rw [O.existsUnique_hom_space_iff R X Y,
    show gram (pairing (euclideanForm n).hom) = 1 from gram_formIso _ _,
    Matrix.map_one _ (map_zero _) (map_one _), mul_one]

end Space

section Group

open GeneralLinearLine GeneralLinearCoordinate IsometryLine IsometryCoordinate
  GeneralLinearGroupScheme
open scoped ModuleCat.MonModuleEquivalenceAlgebra

/-- The group law for the rational line: the algebra of the Hopf algebra is `R`, the value `r`
of the matrix of coordinates at `id ⊗ 1` is a group-like element, `Δ r = r ⊗ r`, and the counit
sends it to `1`. -/
theorem groupRel_line_iff (R : CommMon (ModuleCat.{0} ℚ)) (x : vecι.obj (lineᘁ ⊗ line) ⟶ R.X)
    (h : HopfObj R.X) :
    GroupRel vecι line R x h ↔ h.toMonObj = R.mon ∧
      h.comul.hom (x.hom idTmulOne) = x.hom idTmulOne ⊗ₜ[ℚ] x.hom idTmulOne ∧
      h.counit.hom (x.hom idTmulOne) = (1 : ℚ) := by
  refine and_congr_right fun _ => and_congr ⟨fun e => ?_, fun e => hom_ext_line ?_⟩
    ⟨fun e => ?_, fun e => hom_ext_line ?_⟩
  · exact (congrArg (fun f => f.hom idTmulOne) e).trans (comul_tensor_apply x x)
  · exact e.trans (comul_tensor_apply x x).symm
  · exact (congrArg (fun f => f.hom idTmulOne) e).trans evaluation_apply
  · exact e.trans evaluation_apply.symm

/-- The group law for the space `ℚⁿ`: the algebra of the Hopf algebra is `R`, the
comultiplication is the product of matrices, `Δ Xᵢⱼ = ∑ Xᵢₖ ⊗ Xₖⱼ` for the matrix `X` of values
of `x` at the `eⁱ ⊗ eⱼ`, and the counit sends `X` to the identity matrix. -/
theorem groupRel_space_iff {n : ℕ} (R : CommMon (ModuleCat.{0} ℚ))
    (x : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ R.X) (h : HopfObj R.X) :
    GroupRel vecι (space n) R x h ↔ h.toMonObj = R.mon ∧
      (∀ i j, h.comul.hom (toMatrix x i j) = ∑ k, toMatrix x i k ⊗ₜ[ℚ] toMatrix x k j) ∧
      ∀ i j, h.counit.hom (toMatrix x i j) = if i = j then (1 : ℚ) else 0 := by
  refine and_congr_right fun _ => and_congr ⟨fun e i j => ?_, fun e => hom_ext_space fun i j => ?_⟩
    ⟨fun e i j => ?_, fun e => hom_ext_space fun i j => ?_⟩
  · exact (congrArg (fun f => f.hom (coordTmul i j)) e).trans (comul_tensor_coordTmul x x i j)
  · exact (e i j).trans (comul_tensor_coordTmul x x i j).symm
  · exact (congrArg (fun f => f.hom (coordTmul i j)) e).trans (evaluation_coordTmul i j)
  · exact (e i j).trans (evaluation_coordTmul i j).symm

/-- The orthogonal group scheme of the rational line, with the pairing `s ⊗ t ↦ s * t`, is the
group `μ₂`: its Hopf algebra of functions is the group algebra `ℚ[ℤ/2]`. -/
def lineO : IsometryGroupScheme lineGL lineDualIso (Or.inl symmetric_lineDualIso) where
  functions := ofAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
  proj := mapOfAlgHom laurentToSign
  subscheme := subscheme_line
  hopf := hopfObjOfHopfAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
  groupRel := by
    have h : (lineGL.coordinates (mapOfAlgHom laurentToSign)).hom idTmulOne = signGen :=
      (congrArg laurentToSign lineGL_x_apply).trans laurentToSign_T
    exact (groupRel_line_iff _ _ _).2 ⟨rfl,
      (congrArg _ h).trans (comul_signGen.trans (congrArg₂ (· ⊗ₜ[ℚ] ·) h.symm h.symm)),
      (congrArg _ h).trans counit_signGen⟩

/-- The orthogonal group scheme of the rational line exists and is the group `μ₂`: over some
general linear group scheme of the line there is one, and the algebra of functions of each is
the group algebra `ℚ[ℤ/2]`, the matrix of coordinates having the generator as its value at
`id ⊗ 1`. -/
theorem exists_isometryGroupScheme_line :
    ∃ G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι,
      Nonempty (IsometryGroupScheme G lineDualIso (Or.inl braiding_pairing_lineDualIso)) ∧
      ∀ O : IsometryGroupScheme G lineDualIso (Or.inl braiding_pairing_lineDualIso),
        ∃ e : O.functions ≅ ofAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2))),
          e.hom.hom.hom.hom ((G.coordinates O.proj).hom idTmulOne) = signGen :=
  ⟨lineGL, ⟨lineO⟩, fun O => O.subscheme.exists_iso_sign⟩

/-- In an orthogonal group scheme of the rational line, the value `r` at `id ⊗ 1` of the
matrix of coordinates is a group-like element of the Hopf algebra of functions, `Δ r = r ⊗ r`,
which the counit sends to `1`: the group law of the points is the product of the square roots
of `1`. -/
theorem comul_coordinates_line {G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι}
    {hB : (β_ line line).hom ≫ pairing lineDualIso.hom = pairing lineDualIso.hom ∨
      (β_ line line).hom ≫ pairing lineDualIso.hom = -pairing lineDualIso.hom}
    (O : IsometryGroupScheme G lineDualIso hB) :
    O.hopf.comul.hom ((G.coordinates O.proj).hom idTmulOne) =
        (G.coordinates O.proj).hom idTmulOne ⊗ₜ[ℚ] (G.coordinates O.proj).hom idTmulOne ∧
      O.hopf.counit.hom ((G.coordinates O.proj).hom idTmulOne) = (1 : ℚ) :=
  ((groupRel_line_iff _ _ _).1 O.groupRel).2

/-- In an orthogonal group scheme of the rational line the antipode fixes the value at
`id ⊗ 1` of the matrix of coordinates: a square root of `1` is its own inverse. -/
theorem antipode_coordinates_line {G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι}
    {hB : (β_ line line).hom ≫ pairing lineDualIso.hom = pairing lineDualIso.hom ∨
      (β_ line line).hom ≫ pairing lineDualIso.hom = -pairing lineDualIso.hom}
    (O : IsometryGroupScheme G lineDualIso hB) :
    O.hopf.antipode.hom ((G.coordinates O.proj).hom idTmulOne) =
      (G.coordinates O.proj).hom idTmulOne := by
  obtain ⟨hΔ, hε⟩ := O.comul_coordinates_line
  have hrr := (rel_line_iff _ _).1 O.subscheme.1
  have hμ : @MonObj.mul _ _ _ O.functions.X O.hopf.toMonObj = μ[O.functions.X] :=
    congrArg (fun m => @MonObj.mul _ _ _ O.functions.X m) O.groupRel.1
  have hη : @MonObj.one _ _ _ O.functions.X O.hopf.toMonObj = η[O.functions.X] :=
    congrArg (fun m => @MonObj.one _ _ _ O.functions.X m) O.groupRel.1
  have h1 := congrArg (fun f => f.hom ((G.coordinates O.proj).hom idTmulOne))
    (@HopfObj.antipode_left _ _ _ _ O.functions.X O.hopf)
  have h2 : (@MonObj.mul _ _ _ O.functions.X O.hopf.toMonObj).hom
      (O.hopf.antipode.hom ((G.coordinates O.proj).hom idTmulOne) ⊗ₜ[ℚ]
        (G.coordinates O.proj).hom idTmulOne) =
      (@MonObj.one _ _ _ O.functions.X O.hopf.toMonObj).hom (1 : ℚ) :=
    ((congrArg (fun t => (@MonObj.mul _ _ _ O.functions.X O.hopf.toMonObj).hom
      ((O.hopf.antipode ▷ O.functions.X).hom t)) hΔ).symm.trans h1).trans
        (congrArg (@MonObj.one _ _ _ O.functions.X O.hopf.toMonObj).hom hε)
  rw [hμ, hη] at h2
  have h3 : O.hopf.antipode.hom ((G.coordinates O.proj).hom idTmulOne) *
      (G.coordinates O.proj).hom idTmulOne = 1 := h2
  have h4 := congrArg (· * (G.coordinates O.proj).hom idTmulOne) h3
  simp only [mul_assoc, hrr, mul_one, one_mul] at h4
  exact h4

/-- The group structure of an orthogonal group scheme of the rational line is that of the group
`μ₂`: an isomorphism of its algebra of functions with the group algebra `ℚ[ℤ/2]` that carries
the value at `id ⊗ 1` of the matrix of coordinates to the generator carries the
comultiplication to that of the group algebra. -/
theorem comul_comp_iso_sign {G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι}
    {hB : (β_ line line).hom ≫ pairing lineDualIso.hom = pairing lineDualIso.hom ∨
      (β_ line line).hom ≫ pairing lineDualIso.hom = -pairing lineDualIso.hom}
    (O : IsometryGroupScheme G lineDualIso hB)
    (e : O.functions ≅ ofAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
    (he : e.hom.hom.hom.hom ((G.coordinates O.proj).hom idTmulOne) = signGen) :
    O.hopf.comul ≫ (e.hom.hom.hom ⊗ₘ e.hom.hom.hom) =
        e.hom.hom.hom ≫
          (hopfObjOfHopfAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).comul ∧
      O.hopf.counit = e.hom.hom.hom ≫
        (hopfObjOfHopfAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).counit := by
  obtain ⟨hΔ, hε⟩ := O.comul_coordinates_line
  have hη : @MonObj.one _ _ _ O.functions.X O.hopf.toMonObj = η[O.functions.X] :=
    congrArg (fun m => @MonObj.one _ _ _ O.functions.X m) O.groupRel.1
  have hinv : e.inv.hom.hom.hom signGen = (G.coordinates O.proj).hom idTmulOne :=
    (congrArg e.inv.hom.hom.hom he).symm.trans
      (congrArg (fun f => f.hom.hom.hom ((G.coordinates O.proj).hom idTmulOne)) e.hom_inv_id)
  have hone : O.hopf.comul.hom (1 : O.functions.X) =
      (1 : O.functions.X) ⊗ₜ[ℚ] (1 : O.functions.X) := by
    have h1 : O.hopf.comul.hom ((@MonObj.one _ _ _ O.functions.X O.hopf.toMonObj).hom (1 : ℚ)) =
        (@MonObj.one _ _ _ O.functions.X O.hopf.toMonObj).hom (1 : ℚ) ⊗ₜ[ℚ]
          (@MonObj.one _ _ _ O.functions.X O.hopf.toMonObj).hom (1 : ℚ) :=
      congrArg (fun f => f.hom (1 : ℚ))
        (@BimonObj.one_comul _ _ _ _ O.functions.X O.hopf.toBimonObj)
    rw [hη] at h1
    exact h1
  have key : e.inv.hom.hom ≫ O.hopf.comul ≫ (e.hom.hom.hom ⊗ₘ e.hom.hom.hom) =
      (hopfObjOfHopfAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).comul := by
    refine ModuleCat.hom_ext (sign_linearMap_ext ?_ ?_)
    · have a1 : e.inv.hom.hom.hom (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) =
          (1 : O.functions.X) := hom_one e.inv
      have a2 : (e.hom.hom.hom ⊗ₘ e.hom.hom.hom).hom
          ((1 : O.functions.X) ⊗ₜ[ℚ] (1 : O.functions.X)) =
          (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ⊗ₜ[ℚ]
            (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
        congrArg₂ (· ⊗ₜ[ℚ] ·) (hom_one e.hom) (hom_one e.hom)
      have a3 : Coalgebra.comul (R := ℚ) (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) =
          1 ⊗ₜ[ℚ] 1 := by
        rw [Bialgebra.comul_one]
        rfl
      exact ((congrArg (fun t => (e.hom.hom.hom ⊗ₘ e.hom.hom.hom).hom (O.hopf.comul.hom t))
        a1).trans ((congrArg (e.hom.hom.hom ⊗ₘ e.hom.hom.hom).hom hone).trans a2)).trans a3.symm
    · exact ((congrArg (fun t => (e.hom.hom.hom ⊗ₘ e.hom.hom.hom).hom (O.hopf.comul.hom t))
        hinv).trans ((congrArg (e.hom.hom.hom ⊗ₘ e.hom.hom.hom).hom hΔ).trans
          (congrArg₂ (· ⊗ₜ[ℚ] ·) he he))).trans comul_signGen.symm
  have hcounit : O.hopf.counit.hom (1 : O.functions.X) = (1 : ℚ) := by
    have h1 : O.hopf.counit.hom
        ((@MonObj.one _ _ _ O.functions.X O.hopf.toMonObj).hom (1 : ℚ)) = (1 : ℚ) :=
      congrArg (fun f => f.hom (1 : ℚ))
        (@BimonObj.one_counit _ _ _ _ O.functions.X O.hopf.toBimonObj)
    rw [hη] at h1
    exact h1
  have key' : e.inv.hom.hom ≫ O.hopf.counit =
      (hopfObjOfHopfAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).counit := by
    refine ModuleCat.hom_ext (sign_linearMap_ext ?_ ?_)
    · have a3 : Coalgebra.counit (R := ℚ) (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) =
          (1 : ℚ) := Bialgebra.counit_one
      exact ((congrArg O.hopf.counit.hom (hom_one e.inv)).trans hcounit).trans a3.symm
    · exact ((congrArg O.hopf.counit.hom hinv).trans hε).trans counit_signGen.symm
  have hid : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congrArg (fun f => f.hom.hom) e.hom_inv_id
  exact ⟨((congrArg (· ≫ O.hopf.comul ≫ (e.hom.hom.hom ⊗ₘ e.hom.hom.hom)) hid).trans
    (Category.id_comp _)).symm.trans ((Category.assoc _ _ _).trans
      (congrArg (e.hom.hom.hom ≫ ·) key)),
    ((congrArg (· ≫ O.hopf.counit) hid).trans (Category.id_comp _)).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (e.hom.hom.hom ≫ ·) key'))⟩

/-- The matrix of values of the matrix of coordinates of the quotient map to the functions on
the isometries of `ℚⁿ` is the matrix of coordinates `X`. -/
theorem toMatrix_coordinates_isometryMk {n : ℕ} (J : Matrix (Fin n) (Fin n) ℚ) :
    toMatrix ((spaceGL n).coordinates (mapOfAlgHom (isometryMk J))) = isometryX J :=
  toMatrix_coordinates_spaceGL (mapOfAlgHom (isometryMk J))

/-- The group scheme of the isometries of the space `ℚⁿ` with an isomorphism `B` to its dual
that is symmetric or skew-symmetric. -/
def spaceIsometry {n : ℕ} (B : space n ≅ (space n)ᘁ)
    (hB : (β_ (space n) (space n)).hom ≫ pairing B.hom = pairing B.hom ∨
      (β_ (space n) (space n)).hom ≫ pairing B.hom = -pairing B.hom) :
    IsometryGroupScheme (spaceGL n) B hB where
  functions := ofAlgebra (IsometryAlgebra (gram (pairing B.hom)))
  proj := mapOfAlgHom (isometryMk (gram (pairing B.hom)))
  subscheme := subscheme_space B
  hopf := hopfObjOfHopfAlgebra (IsometryAlgebra (gram (pairing B.hom)))
  groupRel := by
    have hX := toMatrix_coordinates_isometryMk (gram (pairing B.hom))
    refine (groupRel_space_iff _ _ _).2 ⟨rfl, fun i j => ?_, fun i j => ?_⟩
    · rw [hX]
      exact isometryComul_apply (gram (pairing B.hom)) i j
    · rw [hX]
      exact isometryCounit_apply (gram (pairing B.hom)) i j

/-- The symplectic group scheme `Sp(ℚ²)` of the plane with its standard symplectic pairing. -/
def symplecticPlane : IsometryGroupScheme (spaceGL 2) symplecticForm (Or.inr skew_symplecticForm) :=
  spaceIsometry _ _

/-- The orthogonal group scheme `O(ℚⁿ)` of `ℚⁿ` with its standard pairing. -/
def orthogonalSpace (n : ℕ) :
    IsometryGroupScheme (spaceGL n) (euclideanForm n) (Or.inl (symmetric_euclideanForm n)) :=
  spaceIsometry _ _

/-- In a group scheme of isometries of `ℚⁿ` the comultiplication is the product of matrices,
`Δ Xᵢⱼ = ∑ Xᵢₖ ⊗ Xₖⱼ` for the matrix `X` of values of the matrix of coordinates, and the counit
sends `X` to the identity matrix. -/
theorem comul_coordinates_space {n : ℕ}
    {G : GeneralLinearGroupScheme vecι (space n) isIndCompletion_vecι} {B : space n ≅ (space n)ᘁ}
    {hB : (β_ (space n) (space n)).hom ≫ pairing B.hom = pairing B.hom ∨
      (β_ (space n) (space n)).hom ≫ pairing B.hom = -pairing B.hom}
    (O : IsometryGroupScheme G B hB) (i j : Fin n) :
    O.hopf.comul.hom (toMatrix (G.coordinates O.proj) i j) =
        ∑ k, toMatrix (G.coordinates O.proj) i k ⊗ₜ[ℚ] toMatrix (G.coordinates O.proj) k j ∧
      O.hopf.counit.hom (toMatrix (G.coordinates O.proj) i j) = if i = j then (1 : ℚ) else 0 :=
  ⟨((groupRel_space_iff _ _ _).1 O.groupRel).2.1 i j,
    ((groupRel_space_iff _ _ _).1 O.groupRel).2.2 i j⟩

/-- In a group scheme of isometries of `ℚⁿ` the antipode is the inverse: it sends the matrix
`X` of values of the matrix of coordinates to a matrix `S X` with `S X * X = 1`. -/
theorem antipode_mul_coordinates_space {n : ℕ}
    {G : GeneralLinearGroupScheme vecι (space n) isIndCompletion_vecι} {B : space n ≅ (space n)ᘁ}
    {hB : (β_ (space n) (space n)).hom ≫ pairing B.hom = pairing B.hom ∨
      (β_ (space n) (space n)).hom ≫ pairing B.hom = -pairing B.hom}
    (O : IsometryGroupScheme G B hB) :
    toMatrix (G.coordinates O.proj ≫ O.hopf.antipode) * toMatrix (G.coordinates O.proj) = 1 := by
  have hμ : @MonObj.mul _ _ _ O.functions.X O.hopf.toMonObj = μ[O.functions.X] :=
    congrArg (fun m => @MonObj.mul _ _ _ O.functions.X m) O.groupRel.1
  have hη : @MonObj.one _ _ _ O.functions.X O.hopf.toMonObj = η[O.functions.X] :=
    congrArg (fun m => @MonObj.one _ _ _ O.functions.X m) O.groupRel.1
  funext i j
  obtain ⟨hΔ, hε⟩ := O.comul_coordinates_space i j
  have h1 := congrArg (fun f => f.hom (toMatrix (G.coordinates O.proj) i j))
    (@HopfObj.antipode_left _ _ _ _ O.functions.X O.hopf)
  have h2 : (@MonObj.mul _ _ _ O.functions.X O.hopf.toMonObj).hom
      ((O.hopf.antipode ▷ O.functions.X).hom
        (∑ k, toMatrix (G.coordinates O.proj) i k ⊗ₜ[ℚ] toMatrix (G.coordinates O.proj) k j)) =
      (@MonObj.one _ _ _ O.functions.X O.hopf.toMonObj).hom (if i = j then (1 : ℚ) else 0) :=
    ((congrArg (fun t => (@MonObj.mul _ _ _ O.functions.X O.hopf.toMonObj).hom
      ((O.hopf.antipode ▷ O.functions.X).hom t)) hΔ).symm.trans h1).trans
        (congrArg (@MonObj.one _ _ _ O.functions.X O.hopf.toMonObj).hom hε)
  rw [hμ, hη, map_sum, map_sum] at h2
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => rfl) (h2.trans ?_)
  split_ifs
  · rfl
  · exact map_zero _

/-- The matrix of coordinates with value `2` is not multiplicative for the Hopf algebra `ℚ` of
functions of the trivial group: the counit does not send it to the identity matrix. -/
theorem not_groupRel_entry_two :
    ¬ GroupRel vecι line (ofAlgebra ℚ) (entry (M := (ofAlgebra ℚ).X) (2 : ℚ))
      (hopfObjOfHopfAlgebra ℚ) := fun h => by
  have h1 := ((groupRel_line_iff _ _ _).1 h).2.2
  rw [entry_apply] at h1
  have h2 : (2 : ℚ) = 1 := h1
  norm_num at h2

end Group

section Unique

open GeneralLinearGroupScheme IsometryUnique

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D]
  {I : C ⥤ D} [I.Braided] {V : C} [HasRightDual V]
  [∀ X : D, PreservesFilteredColimitsOfSize.{u, u} (tensorLeft X)]
  {hI : PrTensor.IsIndCompletion I} {G : GeneralLinearGroupScheme I V hI} {B : V ≅ Vᘁ}

/-- A point of the subscheme is determined by its matrix of coordinates: two morphisms of
commutative algebras out of the algebra of functions that agree on the matrix of coordinates
are equal, because the inverse of a matrix is unique. -/
theorem Subscheme.hom_ext_coordinates {F : CommMon D} {p : G.functions ⟶ F}
    (O : Subscheme G B F p) {R : CommMon D} {f g : F ⟶ R}
    (h : G.coordinates p ≫ f.hom.hom = G.coordinates p ≫ g.hom.hom) : f = g := by
  have e : G.x ≫ (p ≫ f).hom.hom = G.x ≫ (p ≫ g).hom.hom :=
    ((G.coordinates_eq (p ≫ f)).1.symm.trans ((G.coordinates_comp p f).trans h)).trans
      ((G.coordinates_comp p g).symm.trans (G.coordinates_eq (p ≫ g)).1)
  exact O.hom_ext (G.hom_ext e (rel_eq (G.rel_comp_hom (p ≫ f))
    ((congrArg (fun t => GeneralLinearGroupScheme.Rel I V R t (G.y ≫ (p ≫ g).hom.hom)) e).mpr
      (G.rel_comp_hom (p ≫ g)))))

/-- The group structure of a group scheme of isometries is unique: a Hopf algebra structure on
its algebra of functions for which the matrix of coordinates is multiplicative is the Hopf
algebra structure of the group scheme, with the same comultiplication, counit and antipode. -/
theorem eq_hopf_of_groupRel [Preadditive C]
    {hB : (β_ V V).hom ≫ pairing B.hom = pairing B.hom ∨
      (β_ V V).hom ≫ pairing B.hom = -pairing B.hom}
    (O : IsometryGroupScheme G B hB) (h : HopfObj O.functions.X)
    (hh : GroupRel I V O.functions (G.coordinates O.proj) h) : h = O.hopf := by
  obtain ⟨hm, hΔ, hε⟩ := hh
  obtain ⟨hm', hΔ', hε'⟩ := O.groupRel
  exact hopfObj_ext (hm.trans hm'.symm)
    (congrArg (fun f => f.hom.hom) (O.subscheme.hom_ext_coordinates
      (f := comulHom _ h hm) (g := comulHom _ O.hopf hm') (hΔ.trans hΔ'.symm)))
    (congrArg (fun f => f.hom.hom) (O.subscheme.hom_ext_coordinates
      (f := counitHom _ h hm) (g := counitHom _ O.hopf hm') (hε.trans hε'.symm)))

end Unique

section Exists

open GeneralLinearLine GeneralLinearCoordinate IsometryCoordinate GeneralLinearGroupScheme

/-- The group schemes of isometries of the spaces `ℚⁿ` exist: for every isomorphism `B` of `ℚⁿ`
with its dual that is symmetric or skew-symmetric there is a group scheme of isometries over
the general linear group scheme `spaceGL n`. -/
theorem nonempty_isometryGroupScheme_space {n : ℕ} (B : space n ≅ (space n)ᘁ)
    (hB : (β_ (space n) (space n)).hom ≫ pairing B.hom = pairing B.hom ∨
      (β_ (space n) (space n)).hom ≫ pairing B.hom = -pairing B.hom) :
    Nonempty (IsometryGroupScheme (spaceGL n) B hB) :=
  ⟨spaceIsometry B hB⟩

/-- The symplectic group scheme `Sp(ℚ²)` of the plane with its standard symplectic pairing,
a skew-symmetric pairing, exists. -/
theorem nonempty_isometryGroupScheme_symplecticForm :
    Nonempty (IsometryGroupScheme (spaceGL 2) symplecticForm (Or.inr skew_symplecticForm)) :=
  ⟨symplecticPlane⟩

/-- The orthogonal group scheme `O(ℚⁿ)` of `ℚⁿ` with its standard pairing, a symmetric
pairing, exists. -/
theorem nonempty_isometryGroupScheme_euclideanForm (n : ℕ) :
    Nonempty (IsometryGroupScheme (spaceGL n) (euclideanForm n)
      (Or.inl (symmetric_euclideanForm n))) :=
  ⟨orthogonalSpace n⟩

end Exists

end CategoryTheory.IsometryGroupScheme

end
