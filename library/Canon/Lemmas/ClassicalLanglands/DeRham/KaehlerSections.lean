import Canon.Lemmas.ComplementaryLemmas.DeRham.Unique
import Canon.Lemmas.ClassicalLanglands.DeRham.KaehlerChart
import Canon.Lemmas.ClassicalLanglands.DeRham.SheafFunctor

/-!
# The algebraic de Rham complex over opens with coordinates

Over an affine open with coordinates the sections of the algebraic de Rham complex of a scheme are
the alternating forms on vector fields with values in functions, compatibly with restriction and
with the differentials. So every form on vector fields with values in the structure module gives a
section.

## Main results

* `ClassicalLanglands.AlgebraicDeRham.forms`: the sections as alternating forms.
* `ClassicalLanglands.AlgebraicDeRham.eval_forms_restrict`.
* `ClassicalLanglands.AlgebraicDeRham.forms_d`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open KaehlerDifferential (D)

namespace ClassicalLanglands.AlgebraicDeRham

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- The affine opens with coordinates. -/
abbrev Chart : Type u :=
  {B : X.left.affineOpens // ∃ n, Nonempty (CoordinateSystem k Γ(X.left, B.1) (Fin n))}

theorem Chart.isAffineOpen (B : Chart X) : IsAffineOpen B.1.1 :=
  B.1.2

/-- The coordinates of a chart. -/
def Chart.coordinates (B : Chart X) : CoordinateSystem k Γ(X.left, B.1.1) (Fin B.2.choose) :=
  B.2.choose_spec.some

/-- On a smooth scheme the charts are a basis of the topology. -/
theorem isBasis_chart [Smooth X.hom] :
    Opens.IsBasis (Set.range fun B : Chart X => (B.1.1 : X.left.Opens)) := by
  refine Opens.isBasis_iff_nbhd.2 fun {U x} hx => ?_
  obtain ⟨m, V, hVU, hxV, hV, hc⟩ := exists_coordinateChart (X := X) hx
  exact ⟨V, ⟨⟨⟨V, hV⟩, m, hc⟩, rfl⟩, hxV, hVU.trans inf_le_left⟩

variable [CharZero k] (K : Scheme.DeRhamComplex (E := k) X.hom) {p : ℕ} {B B' : Chart X}

variable (B) in
/-- The sections of the de Rham complex over a chart, as alternating forms on vector fields. -/
def forms : (K.complex.X (p : ℤ)).obj.obj (op B.1.1) ≃+ FieldForm X B.1.1 p :=
  (K.sectionsEquiv B.1 p).trans (FieldForm.ofKaehler B.isAffineOpen B.coordinates p).toAddEquiv

/-- The form of `a db₁ ∧ ⋯ ∧ db_p`. -/
theorem forms_symm (a : Γ(X.left, B.1.1)) (b : Fin p → Γ(X.left, B.1.1)) :
    forms K B ((K.sectionsEquiv B.1 p).symm
      (a • exteriorPower.ιMulti _ p fun j => D k _ (b j))) = a • FieldForm.ofFunctions b :=
  (congrArg (FieldForm.ofKaehler B.isAffineOpen B.coordinates p)
    ((K.sectionsEquiv B.1 p).apply_symm_apply _)).trans
      (FieldForm.ofKaehler_smul_ιMulti B.isAffineOpen B.coordinates a b)

/-- The form of a multiple by a constant. -/
theorem forms_smul (r : k) (x : (K.complex.X (p : ℤ)).obj.obj (op B.1.1)) :
    forms K B (r • x) = algebraMap k Γ(X.left, B.1.1) r • forms K B x :=
  (congrArg (FieldForm.ofKaehler B.isAffineOpen B.coordinates p)
    (K.sectionsEquiv_smul B.1 p r x)).trans
      ((FieldForm.ofKaehler B.isAffineOpen B.coordinates p).map_smul _ _)

omit [CharZero k] in
/-- The restriction of `a db₁ ∧ ⋯ ∧ db_p`. -/
theorem map_symm {U U' : X.left.affineOpens} (h : U'.1 ≤ U.1) (a : Γ(X.left, U.1))
    (b : Fin p → Γ(X.left, U.1)) :
    ((K.complex.X (p : ℤ)).obj.map (homOfLE h).op).hom ((K.sectionsEquiv U p).symm
      (a • exteriorPower.ιMulti _ p fun j => D k _ (b j))) =
    (K.sectionsEquiv U' p).symm (restrictSections X h a •
      exteriorPower.ιMulti _ p fun j => D k _ (restrictSections X h (b j))) :=
  (AddEquiv.eq_symm_apply _).2 (K.sectionsEquiv_restrict U U' h p a b)

/-- **The forms commute with restriction.** -/
theorem eval_forms_restrict (h : B'.1.1 ≤ B.1.1)
    (x : (K.complex.X (p : ℤ)).obj.obj (op B.1.1)) (v : Fin p → vectorFields X B.1.1) :
    FieldForm.eval (fun i => restrictVectorField h (v i))
      (forms K B' (((K.complex.X (p : ℤ)).obj.map (homOfLE h).op).hom x)) =
        restrictSections X h (FieldForm.eval v (forms K B x)) := by
  let f : (K.complex.X (p : ℤ)).obj.obj (op B.1.1) →+ Γ(X.left, B'.1.1) :=
    (FieldForm.eval fun i => restrictVectorField h (v i)).toAddMonoidHom.comp
      ((forms K B').toAddMonoidHom.comp
        ((K.complex.X (p : ℤ)).obj.map (homOfLE h).op).hom.toAddMonoidHom)
  let g : (K.complex.X (p : ℤ)).obj.obj (op B.1.1) →+ Γ(X.left, B'.1.1) :=
    (restrictSections X h).toRingHom.toAddMonoidHom.comp
      ((FieldForm.eval v).toAddMonoidHom.comp (forms K B).toAddMonoidHom)
  suffices hfg : f = g from DFunLike.congr_fun hfg x
  refine ComplementaryLemmas.DeRham.sections_hom_ext K fun a b => ?_
  have h₁ := (congrArg (forms K B') (map_symm K h a b)).trans (forms_symm K _ _)
  refine (congrArg (FieldForm.eval _) h₁).trans
    (Eq.trans ?_ (congrArg (fun θ => restrictSections X h (FieldForm.eval v θ))
      (forms_symm K a b)).symm)
  rw [map_smul, map_smul, FieldForm.eval_ofFunctions_restrict, smul_eq_mul, smul_eq_mul, map_mul]

/-- Additive maps on an exterior power agree if they agree on the multiples of the products of basis
vectors. -/
theorem exteriorPower_hom_ext {A M G : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup G] {n : ℕ} (b : Module.Basis (Fin n) A M) {f g : ⋀[A]^p M →+ G}
    (h : ∀ (a : A) (t : Fin p → Fin n), f (a • exteriorPower.ιMulti A p fun i => b (t i)) =
      g (a • exteriorPower.ιMulti A p fun i => b (t i))) : f = g := by
  ext x
  rw [← (b.exteriorPower p).sum_repr x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [exteriorPower.basis_apply]
  exact h _ _

/-- The differential of a multiple of a product of differentials of coordinates. -/
theorem forms_d_symm (a : Γ(X.left, B.1.1)) (t : Fin p → Fin B.2.choose) :
    forms K B (((K.complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ)).hom.app (op B.1.1)).hom
      ((K.sectionsEquiv B.1 p).symm (a • exteriorPower.ιMulti _ p fun j =>
        D k _ (B.coordinates.coord (t j))))) =
    FieldForm.differential p (a • FieldForm.ofFunctions fun j => B.coordinates.coord (t j)) := by
  refine (congrArg (FieldForm.ofKaehler B.isAffineOpen B.coordinates (p + 1))
    (K.sectionsEquiv_d B.1 p a fun j => B.coordinates.coord (t j))).trans ?_
  refine Eq.trans ?_
    (FieldForm.differential_smul_ofFunctions B.isAffineOpen B.coordinates a t).symm
  refine Eq.trans (congrArg _ (congrArg _ (funext fun i => ?_)))
    (FieldForm.ofKaehler_ιMulti B.isAffineOpen B.coordinates _)
  exact Fin.cases rfl (fun _ => rfl) i

/-- **The differential of the de Rham complex is that of alternating forms on vector fields.** -/
theorem forms_d (x : (K.complex.X (p : ℤ)).obj.obj (op B.1.1)) :
    forms K B (((K.complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ)).hom.app (op B.1.1)).hom x) =
      FieldForm.differential p (forms K B x) := by
  let e := (K.sectionsEquiv B.1 p).symm.toAddMonoidHom
  let f := (forms K B).toAddMonoidHom.comp (((K.complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ)).hom.app
    (op B.1.1)).hom.toAddMonoidHom.comp e)
  let g := (FieldForm.differential p).comp ((forms K B).toAddMonoidHom.comp e)
  have hfg : f = g := exteriorPower_hom_ext B.coordinates.basis fun a t => by
    simp only [B.coordinates.basis_apply]
    exact (forms_d_symm K a t).trans (congrArg (FieldForm.differential p) (forms_symm K a _)).symm
  have h := DFunLike.congr_fun hfg (K.sectionsEquiv B.1 p x)
  have hx : e (K.sectionsEquiv B.1 p x) = x := (K.sectionsEquiv B.1 p).symm_apply_apply x
  exact (congrArg (fun y => forms K B (((K.complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ)).hom.app
    (op B.1.1)).hom y)) hx).symm.trans
      (h.trans (congrArg (fun y => FieldForm.differential p (forms K B y)) hx))

variable (B) in
/-- A form with values in the structure module as a section of the de Rham complex. -/
def sectionsLinear : ((formsSheaf X p).obj (structureModule X)).obj.obj (op B.1.1)
    →ₗ[CommRingCat.of k] (K.complex.X (p : ℤ)).obj.obj (op B.1.1) where
  toFun η := (forms K B).symm (FieldForm.ofForm η)
  map_add' η η' := (congrArg (forms K B).symm (map_add FieldForm.ofForm η η')).trans
    (map_add (forms K B).symm _ _)
  map_smul' r η := (AddEquiv.symm_apply_eq _).2
    ((FieldForm.ofForm_smul (algebraMap k Γ(X.left, B.1.1) r) η).trans
      ((congrArg (_ • ·) ((forms K B).apply_symm_apply (FieldForm.ofForm η)).symm).trans
        (forms_smul K r _).symm))

variable (B) in
theorem forms_sectionsLinear (η : RelativeForm (𝟙 X) (structureValues X) p B.1.1) :
    forms K B (sectionsLinear K B η) = FieldForm.ofForm η :=
  (forms K B).apply_symm_apply _

/-- The sections commute with restriction. -/
theorem sectionsLinear_restrict (h : B'.1.1 ≤ B.1.1)
    (η : RelativeForm (𝟙 X) (structureValues X) p B.1.1) :
    sectionsLinear K B' (RelativeForm.restrict h η) =
      ((K.complex.X (p : ℤ)).obj.map (homOfLE h).op).hom (sectionsLinear K B η) := by
  refine (forms K B').injective ((forms_sectionsLinear K B' _).trans
    (FieldForm.ext_restrict B.isAffineOpen B.coordinates h fun v => ?_))
  refine (FieldForm.eval_ofForm_restrict h η v).trans
    (Eq.trans ?_ (eval_forms_restrict K h _ v).symm)
  exact congrArg (fun θ => restrictSections X h (FieldForm.eval v θ))
    (forms_sectionsLinear K B η).symm

end ClassicalLanglands.AlgebraicDeRham

end
