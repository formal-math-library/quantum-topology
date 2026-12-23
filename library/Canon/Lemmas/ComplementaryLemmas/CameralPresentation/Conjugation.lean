import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.MatrixForms

/-!
# The action of `GL₂` on `2 × 2` matrices

The scheme of `2 × 2` matrices is an additive group scheme on which `GL₂` acts by conjugation and
the affine line by scalars: a coefficient scheme of Higgs fields for `GL₂`.
-/

noncomputable section

universe v u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj MatrixGroups

namespace ComplementaryLemmas.CameralPresentation

/-- An action of a monoid object, from its laws on points. -/
@[reducible]
def modObjOfPoints {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {M X : C} [MonObj M]
    (act : M ⊗ X ⟶ X) (one : ∀ {T : C} (x : T ⟶ X), lift 1 x ≫ act = x)
    (mul : ∀ {T : C} (a b : T ⟶ M) (x : T ⟶ X),
      lift (a * b) x ≫ act = lift a (lift b x ≫ act) ≫ act) : ModObj M X where
  smul := act
  one_smul := by
    change η[M] ▷ X ≫ act = (λ_ X).hom
    have e : η[M] ▷ X = lift 1 (snd (𝟙_ C) X) := by
      ext
      · simp [Hom.one_def, toUnit_unique (fst (𝟙_ C) X) (toUnit _)]
      · simp
    rw [e, one, leftUnitor_hom]
  mul_smul := by
    change μ[M] ▷ X ≫ act = (α_ M M X).hom ≫ M ◁ act ≫ act
    have e : μ[M] ▷ X = lift ((fst (M ⊗ M) X ≫ fst M M) * (fst (M ⊗ M) X ≫ snd M M))
        (snd (M ⊗ M) X) := by
      ext
      · simp [Hom.mul_def, ← comp_lift]
      · simp
    have e' : (α_ M M X).hom ≫ M ◁ act = lift (fst (M ⊗ M) X ≫ fst M M)
        (lift (fst (M ⊗ M) X ≫ snd M M) (snd (M ⊗ M) X) ≫ act) := by
      ext
      · simp
      · rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc]
        congr 1
        ext <;> simp
    rw [e, mul, ← Category.assoc, e']

variable {k : Type u} [CommRing k] {T T' : Over (Spec (.of k))}

section Addition

variable (k) in
/-- The functor of points of the scheme of matrices, as a functor to additive groups. -/
def matrixFunctor : (Over (Spec (.of k)))ᵒᵖ ⥤ AddGrpCat.{u} where
  obj T := AddGrpCat.of (Matrix (Fin 2) (Fin 2) Γ(T.unop.left, ⊤))
  map t := AddGrpCat.ofHom (pullFunctions t.unop).toAddMonoidHom.mapMatrix
  map_id _ := rfl
  map_comp s t := AddGrpCat.hom_ext <| AddMonoidHom.ext fun g => by
    ext i j
    exact congrArg (fun φ => φ (g i j)) (pullFunctions_comp t.unop s.unop)

variable (k) in
/-- The scheme of matrices represents its functor of points. -/
def matrixRepresentable :
    (matrixFunctor k ⋙ forget AddGrpCat).RepresentableBy (matrices k) where
  homEquiv := ⟨toMatrix, ofMatrix, fun _ => toMatrix_injective (toMatrix_ofMatrix _),
    toMatrix_ofMatrix⟩
  homEquiv_comp t f := toMatrix_comp t f

instance : AddGrpObj (matrices k) :=
  AddGrpObj.ofRepresentableBy _ (matrixFunctor k) (matrixRepresentable k)

theorem toMatrix_add (f g : T ⟶ matrices k) : toMatrix (f + g) = toMatrix f + toMatrix g :=
  ((yonedaAddGrpObjIsoOfRepresentableBy _ (matrixFunctor k)
    (matrixRepresentable k)).hom.app (.op T)).hom.map_add f g

theorem toMatrix_zero : toMatrix (0 : T ⟶ matrices k) = 0 :=
  ((yonedaAddGrpObjIsoOfRepresentableBy _ (matrixFunctor k)
    (matrixRepresentable k)).hom.app (.op T)).hom.map_zero

theorem toMatrix_comp_add (f : T ⟶ matrices k ⊗ matrices k) :
    toMatrix (f ≫ σ[matrices k]) = toMatrix (f ≫ fst _ _) + toMatrix (f ≫ snd _ _) := by
  rw [← toMatrix_add, Hom.add_def, ← comp_lift, lift_fst_snd, Category.comp_id]

instance : IsCommAddMonObj (matrices k) where
  add_comm := toMatrix_injective (by
    rw [toMatrix_comp_add, ← Category.id_comp σ[matrices k], toMatrix_comp_add, add_comm]
    simp)

end Addition

section Conjugation

/-- The matrix `g m g⁻¹`. -/
def conj {R : Type*} [CommRing R] (g : GL (Fin 2) R) (m : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  g.1 * m * (g⁻¹).1

theorem conj_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : GL (Fin 2) R)
    (m : Matrix (Fin 2) (Fin 2) R) :
    (conj g m).map φ = conj (Matrix.GeneralLinearGroup.map φ g) (m.map φ) := by
  rw [conj, conj, Matrix.map_mul, Matrix.map_mul, ← map_inv]
  rfl

variable (k) in
/-- The action of `GL₂` on matrices by conjugation. -/
def conjugation : generalLinear k ⊗ matrices k ⟶ matrices k :=
  ofMatrix (conj (toGL (fst _ _)) (toMatrix (snd _ _)))

theorem toMatrix_comp_conjugation (f : T ⟶ generalLinear k ⊗ matrices k) :
    toMatrix (f ≫ conjugation k) = conj (toGL (f ≫ fst _ _)) (toMatrix (f ≫ snd _ _)) := by
  rw [toMatrix_comp, conjugation, toMatrix_ofMatrix, conj_map, ← toGL_comp, ← toMatrix_comp]

instance : ModObj (generalLinear k) (matrices k) :=
  modObjOfPoints (conjugation k)
    (fun x => toMatrix_injective (by
      rw [toMatrix_comp_conjugation, lift_fst, lift_snd, toGL_one]
      simp [conj]))
    (fun a b x => toMatrix_injective (by
      rw [toMatrix_comp_conjugation, toMatrix_comp_conjugation, lift_fst, lift_snd, lift_fst,
        lift_snd, toMatrix_comp_conjugation, lift_fst, lift_snd, toGL_mul]
      simp [conj, mul_assoc]))

end Conjugation

section Scalars

variable {X : Scheme.{u}} {U V : Over X}

/-- The function given by a point of the affine line. -/
def lineCoord (f : U ⟶ affineLineOver X) : Γ(U.left, ⊤) :=
  f.left.appTop (AffineSpace.coord X PUnit.unit)

theorem lineCoord_comp (t : V ⟶ U) (f : U ⟶ affineLineOver X) :
    lineCoord (t ≫ f) = t.left.appTop (lineCoord f) :=
  congrArg (fun φ => φ.hom (AffineSpace.coord X PUnit.unit)) (Scheme.Hom.comp_appTop t.left f.left)

theorem lineCoord_mul (f g : U ⟶ affineLineOver X) :
    lineCoord (f * g) = lineCoord f * lineCoord g := by
  have h : lineCoord μ[affineLineOver X] =
      lineCoord (fst (affineLineOver X) _) * lineCoord (snd (affineLineOver X) _) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  rw [Hom.mul_def, lineCoord_comp, h, map_mul, ← lineCoord_comp, ← lineCoord_comp, lift_fst,
    lift_snd]

theorem lineCoord_one : lineCoord (1 : U ⟶ affineLineOver X) = 1 := by
  have h : lineCoord η[affineLineOver X] = 1 := AffineSpace.homOfVector_appTop_coord _ _ _
  rw [Hom.one_def, lineCoord_comp, h, map_one]

theorem lineCoord_add (f g : U ⟶ affineLineOver X) :
    lineCoord (f + g) = lineCoord f + lineCoord g := by
  have h : lineCoord σ[affineLineOver X] =
      lineCoord (fst (affineLineOver X) _) + lineCoord (snd (affineLineOver X) _) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  rw [Hom.add_def, lineCoord_comp, h, map_add, ← lineCoord_comp, ← lineCoord_comp, lift_fst,
    lift_snd]

variable (k) in
/-- The scalar multiplication of matrices. -/
def scaling : affineLineOver (Spec (.of k)) ⊗ matrices k ⟶ matrices k :=
  ofMatrix (lineCoord (fst _ (matrices k)) • toMatrix (snd _ (matrices k)))

theorem toMatrix_comp_scaling (f : T ⟶ affineLineOver (Spec (.of k)) ⊗ matrices k) :
    toMatrix (f ≫ scaling k) = lineCoord (f ≫ fst _ _) • toMatrix (f ≫ snd _ _) := by
  rw [toMatrix_comp, scaling, toMatrix_ofMatrix, lineCoord_comp, toMatrix_comp]
  ext i j
  exact map_mul (pullFunctions f) _ _

instance : ModObj (affineLineOver (Spec (.of k))) (matrices k) :=
  modObjOfPoints (scaling k)
    (fun x => toMatrix_injective (by
      rw [toMatrix_comp_scaling, lift_fst, lift_snd, lineCoord_one, one_smul]))
    (fun a b x => toMatrix_injective (by
      rw [toMatrix_comp_scaling, toMatrix_comp_scaling, lift_fst, lift_snd, lift_fst,
        lift_snd, toMatrix_comp_scaling, lift_fst, lift_snd, lineCoord_mul, mul_smul]))

end Scalars

/-- For a coordinate `x` of `Spec k` over `S`, the coefficient scheme of Higgs fields for `GL₂` is the
scheme of `2 × 2` matrices: the matrix `m` is the form `m dx`. -/
def higgsCoefficient {S : Scheme.{u}} {p : Spec (.of k) ⟶ S} {x : Γ(Spec (.of k), ⊤)}
    (hx : HiggsForms.IsCoordinate p x) : HiggsCoefficient p (generalLinear k) where
  tot := matrices k
  smul_add := toMatrix_injective (by
    change toMatrix (k := k) (_ ≫ conjugation k) =
      toMatrix (k := k) (lift (_ ≫ conjugation k) (_ ≫ conjugation k) ≫ _)
    rw [toMatrix_comp_conjugation, toMatrix_comp_add, lift_fst, lift_snd,
      toMatrix_comp_conjugation, toMatrix_comp_conjugation, whiskerLeft_fst, whiskerLeft_fst,
      whiskerLeft_fst, whiskerLeft_snd, whiskerLeft_snd, whiskerLeft_snd, toMatrix_comp_add]
    simp [conj, mul_add, add_mul])
  smul_zero := toMatrix_injective (by
    change toMatrix (k := k) (_ ≫ conjugation k) = toMatrix (k := k) _
    rw [toMatrix_comp_conjugation, whiskerLeft_snd, ← Hom.zero_def, toMatrix_zero,
      toUnit_unique (snd _ (𝟙_ _)) (toUnit _), ← Hom.zero_def, toMatrix_zero]
    simp [conj])
  scalar_smul_add := toMatrix_injective (by
    change toMatrix (k := k) (_ ≫ scaling k) =
      toMatrix (k := k) (lift (_ ≫ scaling k) (_ ≫ scaling k) ≫ _)
    rw [toMatrix_comp_scaling, toMatrix_comp_add, lift_fst, lift_snd,
      toMatrix_comp_scaling, toMatrix_comp_scaling, whiskerLeft_fst, whiskerLeft_fst,
      whiskerLeft_fst, whiskerLeft_snd, whiskerLeft_snd, whiskerLeft_snd, toMatrix_comp_add,
      smul_add])
  scalar_smul_comm := toMatrix_injective (by
    change toMatrix (k := k) (_ ◁ scaling k ≫ conjugation k) =
      toMatrix (k := k) (lift _ (_ ≫ conjugation k) ≫ scaling k)
    rw [toMatrix_comp_conjugation, toMatrix_comp_scaling, lift_fst, lift_snd,
      toMatrix_comp_conjugation, lift_fst, lift_snd, whiskerLeft_fst, whiskerLeft_snd,
      toMatrix_comp_scaling]
    simp [conj])
  add_smul := toMatrix_injective (by
    change toMatrix (k := k) (_ ≫ scaling k) =
      toMatrix (k := k) (lift (_ ≫ scaling k) (_ ≫ scaling k) ≫ _)
    rw [toMatrix_comp_scaling, toMatrix_comp_add, lift_fst, lift_snd, toMatrix_comp_scaling,
      toMatrix_comp_scaling, lift_fst, lift_snd, lift_fst, lift_snd, whiskerRight_fst,
      whiskerRight_snd, ← add_smul, ← lineCoord_add, Hom.add_def, ← comp_lift, lift_fst_snd,
      Category.comp_id])
  form T := (Equiv.mk toMatrix ofMatrix (fun _ => toMatrix_injective (toMatrix_ofMatrix _))
    toMatrix_ofMatrix).trans (Equiv.ofBijective _ (bijective_matrixForm T hx))
  form_comp h θ := (congrArg (matrixForm hx) (toMatrix_comp h θ)).trans
    (whiskerRight_matrixForm hx h _).symm
  form_add θ θ' := Subtype.ext ((congrArg (matrixForm hx) (toMatrix_add θ θ')).trans
    (matrixForm_add hx _ _))
  form_smul g θ := by
    refine Eq.trans (congrArg (matrixForm hx) ?_) (mul_matrixForm_mul_inv hx g _).symm
    exact (toMatrix_comp_conjugation (lift g θ)).trans (by rw [lift_fst, lift_snd]; rfl)
  form_scalar l θ m hm := by
    refine Eq.trans (congrArg (matrixForm hx) ?_) (lift_scaling_matrixForm hx hm _).symm
    exact (toMatrix_comp_scaling (lift l θ)).trans (by rw [lift_fst, lift_snd]; rfl)

end ComplementaryLemmas.CameralPresentation
