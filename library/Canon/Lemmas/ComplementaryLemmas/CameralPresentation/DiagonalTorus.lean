import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.MatrixPoints
import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.SplitTorus
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The diagonal torus of `GL₂`

The invertible diagonal matrices form a closed subgroup scheme of `GL₂`, which is a split torus.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj MatrixGroups

namespace ComplementaryLemmas.CameralPresentation

/-- The diagonal matrix with invertible entries. -/
def diagonalGL {R : Type*} [CommRing R] : (Fin 2 → Rˣ) →* GL (Fin 2) R :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) R).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

theorem diagonalGL_apply {R : Type*} [CommRing R] (t : Fin 2 → Rˣ) (i j : Fin 2) :
    diagonalGL t i j = Matrix.diagonal (fun i => (t i : R)) i j := rfl

theorem diagonalGL_injective {R : Type*} [CommRing R] :
    Function.Injective (diagonalGL (R := R)) := fun s t h => funext fun i => Units.ext (by
  have := congrArg (fun g : GL (Fin 2) R => g i i) h
  simpa [diagonalGL_apply] using this)

variable {k : Type u} [CommRing k] {T T' : Over (Spec (.of k))}

variable (k) in
/-- The split torus as the diagonal matrices of `GL₂`. -/
def torusIncl : (splitTorus (Spec (.of k)) 2).X ⟶ generalLinear k :=
  ofGL (diagonalGL (torusCoords (𝟙 _)))

theorem toGL_comp_torusIncl (y : T ⟶ (splitTorus (Spec (.of k)) 2).X) :
    toGL (y ≫ torusIncl k) = diagonalGL (torusCoords y) := by
  have h (i) : (torusCoords y i).val =
      pullFunctions y (torusCoords (𝟙 (splitTorus (Spec (.of k)) 2).X) i).val := by
    conv_lhs => rw [← Category.comp_id y, torusCoords_comp]
    rfl
  rw [toGL_comp, torusIncl, toGL_ofGL]
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, diagonalGL_apply, diagonalGL_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, h]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]

instance : Mono (torusIncl k) where
  right_cancellation y z h := torusCoords_injective (diagonalGL_injective (by
    rw [← toGL_comp_torusIncl, ← toGL_comp_torusIncl, h]))

/-- A morphism of group objects that is multiplicative on points is a homomorphism. -/
theorem isMonHom_of_points {C : Type*} [Category C] [CartesianMonoidalCategory C] {G H : C}
    [GrpObj G] [GrpObj H] (f : G ⟶ H)
    (h : ∀ {T : C} (y z : T ⟶ G), (y * z) ≫ f = (y ≫ f) * (z ≫ f)) : IsMonHom f where
  one_hom := by
    have e : (1 : 𝟙_ C ⟶ G) ≫ f = 1 := by
      have := h (1 : 𝟙_ C ⟶ G) 1
      rwa [mul_one, left_eq_mul] at this
    rwa [Hom.one_def, Hom.one_def, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp,
      Category.id_comp] at e
  mul_hom := by
    have e := h (fst G G) (snd G G)
    rw [Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp] at e
    rw [e]
    congr 1
    ext <;> simp

instance : IsMonHom (torusIncl k) :=
  isMonHom_of_points _ fun y z => toGL_injective (by
    rw [toGL_mul, toGL_comp_torusIncl, toGL_comp_torusIncl, toGL_comp_torusIncl, torusCoords_mul,
      map_mul])

/-- An invertible matrix lies in the torus if it is diagonal. -/
theorem exists_comp_torusIncl (g : T ⟶ generalLinear k) (h01 : toGL g 0 1 = 0)
    (h10 : toGL g 1 0 = 0) : ∃ y, y ≫ torusIncl k = g := by
  have hd : IsUnit (toGL g 0 0 * toGL g 1 1) := by
    have := (Matrix.GeneralLinearGroup.det (toGL g)).isUnit
    rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h01, zero_mul, sub_zero]
      at this
  refine ⟨ofTorusCoords ![(isUnit_of_mul_isUnit_left hd).unit,
    (isUnit_of_mul_isUnit_right hd).unit], toGL_injective ?_⟩
  rw [toGL_comp_torusIncl, torusCoords_ofTorusCoords]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalGL_apply, h01, h10]

/-- A monomorphism onto the points at which two morphisms to a separated scheme agree is a closed
immersion. -/
theorem isClosedImmersion_of_equalizes {S : Scheme.{u}} {Y Z W : Over S} (i : Y ⟶ Z) [Mono i]
    (a b : Z ⟶ W) [IsSeparated W.hom] (h : i ≫ a = i ≫ b)
    (h' : ∀ {T : Over S} (f : T ⟶ Z), f ≫ a = f ≫ b → ∃ g, g ≫ i = f) :
    IsClosedImmersion i.left := by
  obtain ⟨g, hg⟩ := h' (equalizer.ι a b) (equalizer.condition a b)
  let e : Y ≅ equalizer a b :=
    ⟨equalizer.lift i h, g, by rw [← cancel_mono i, Category.assoc, hg]; simp,
      by rw [← cancel_mono (equalizer.ι a b), Category.assoc, equalizer.lift_ι, hg]; simp⟩
  have hi : i = e.hom ≫ equalizer.ι a b := (equalizer.lift_ι _ _).symm
  have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
  rw [hi, Over.comp_left]
  exact IsClosedImmersion.comp _ _

variable (k) in
/-- The diagonal torus of `GL₂`, as a closed subgroup scheme. -/
def diagonalTorus : GroupScheme.ClosedSubgroup (generalLinear k) where
  X := (splitTorus (Spec (.of k)) 2).X
  incl := torusIncl k
  isClosedImmersion := by
    let a : generalLinear k ⟶ specOver k (MvPolynomial (Fin 2) k) :=
      ofCoords ![toGL (𝟙 _) 0 1, toGL (𝟙 _) 1 0]
    let b : generalLinear k ⟶ specOver k (MvPolynomial (Fin 2) k) := ofCoords 0
    have ha {T : Over (Spec (.of k))} (f : T ⟶ generalLinear k) :
        coords (f ≫ a) = ![toGL f 0 1, toGL f 1 0] := by
      have h (i j) : toGL f i j = pullFunctions f (toGL (𝟙 _) i j) := by
        conv_lhs => rw [← Category.comp_id f, toGL_comp]
        rfl
      funext i
      rw [coords_comp, coords_ofCoords, h, h]
      fin_cases i <;> rfl
    have hb {T : Over (Spec (.of k))} (f : T ⟶ generalLinear k) : coords (f ≫ b) = 0 := by
      funext i
      rw [coords_comp, coords_ofCoords]
      exact map_zero _
    have hs : IsSeparated (specOver k (MvPolynomial (Fin 2) k)).hom :=
      inferInstanceAs (IsSeparated (Spec.map _))
    refine isClosedImmersion_of_equalizes (torusIncl k) a b (coords_injective ?_) fun f hf => ?_
    · rw [ha, hb, ← Category.id_comp (torusIncl k), toGL_comp_torusIncl]
      funext i
      fin_cases i <;> simp [diagonalGL_apply]
    · have h := congrArg coords hf
      rw [ha, hb] at h
      exact exists_comp_torusIncl f (congrFun h 0) (congrFun h 1)

end ComplementaryLemmas.CameralPresentation
