import Canon.CategoryTheory.Presentable.DGCategory.E2Algebra.Support

universe w v u

open CategoryTheory

open scoped TensorProduct

namespace PrimeSpectrum

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- For the multiplication `R ⊗ R → R` (`Spec R → Spec R × Spec R` the diagonal), the
support `Y` of `Y₁`, `Y₂` is `Y₁ ∩ Y₂`.
Catalogue: rt-con-support-data-tensor-product-two-e2-actions. -/
theorem tensorSupport_lmul' (Y₁ Y₂ : Set (PrimeSpectrum R)) :
    tensorSupport (Algebra.TensorProduct.lmul' k : R ⊗[k] R →ₐ[k] R) Y₁ Y₂ = Y₁ ∩ Y₂ := by
  ext x
  show (_ ∈ Y₁ ∧ _ ∈ Y₂) ↔ (x ∈ Y₁ ∧ x ∈ Y₂)
  rw [Algebra.TensorProduct.lmul'_comp_includeLeft, Algebra.TensorProduct.lmul'_comp_includeRight]
  exact Iff.rfl

/-- `Y` is the preimage of `Y₁ × Y₂` under `(p₁, p₂) : Spec(Ā) → Spec(Ā₁) × Spec(Ā₂)`.
Catalogue: rt-con-support-data-tensor-product-two-e2-actions. -/
theorem tensorSupport_eq_preimage {A₁ A₂ A : Type u} [CommRing A₁] [Algebra k A₁] [CommRing A₂]
    [Algebra k A₂] [CommRing A] [Algebra k A] (φ : A₁ ⊗[k] A₂ →ₐ[k] A)
    (Y₁ : Set (PrimeSpectrum A₁)) (Y₂ : Set (PrimeSpectrum A₂)) :
    tensorSupport φ Y₁ Y₂ = tensorComponents φ ⁻¹' (Y₁ ×ˢ Y₂) :=
  rfl

/-- Degenerate: an empty support on the first factor gives an empty support.
Catalogue: rt-con-support-data-tensor-product-two-e2-actions. -/
theorem tensorSupport_empty_left {A₁ A₂ A : Type u} [CommRing A₁] [Algebra k A₁] [CommRing A₂]
    [Algebra k A₂] [CommRing A] [Algebra k A] (φ : A₁ ⊗[k] A₂ →ₐ[k] A)
    (Y₂ : Set (PrimeSpectrum A₂)) : tensorSupport φ ∅ Y₂ = ∅ :=
  Set.subset_empty_iff.1 fun _ hx => (show False from hx.1).elim

/-- For the multiplication `R ⊗ R → R`, `(p₁, p₂)` is the diagonal `x ↦ (x, x)`.
Catalogue: rt-con-support-data-continuous-functor-via-dual-category. -/
theorem tensorComponents_lmul' (x : PrimeSpectrum R) :
    tensorComponents (Algebra.TensorProduct.lmul' k : R ⊗[k] R →ₐ[k] R) x = (x, x) := by
  unfold tensorComponents
  rw [Algebra.TensorProduct.lmul'_comp_includeLeft, Algebra.TensorProduct.lmul'_comp_includeRight]
  rfl

/-- For the unit isomorphism `k ⊗ R ≃ R`, the second component `p₂` is the identity of `Spec R`.
Catalogue: rt-con-support-data-continuous-functor-via-dual-category. -/
theorem tensorComponents_lid_snd (x : PrimeSpectrum R) :
    (tensorComponents (Algebra.TensorProduct.lid k R).toAlgHom x).2 = x := by
  have h : (Algebra.TensorProduct.lid k R).toAlgHom.comp
      (Algebra.TensorProduct.includeRight : R →ₐ[k] k ⊗[k] R) = AlgHom.id k R :=
    AlgHom.ext fun a => by
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lid_tmul, one_smul,
        AlgHom.coe_id, id_eq]
  show comap (AlgHom.comp _ _).toRingHom x = x
  rw [h]
  rfl

end PrimeSpectrum

namespace CategoryTheory.GmCategory

variable {k : Type w} [Field k] (C : GmCategory.{w, v, u} k)

/-- Test (A.5): on the invariants of `C^shift`, the weight-one line `k(1)` acts as `k(1)[2]`
acts on `C^{𝔾_m}`.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
theorem shift_invariants_weight_one :
    Nonempty (shiftFunctor C.shift.invariants.carrier ((0 : ℤ), (1 : ℤ)) ≅
      shiftFunctor C.invariants.carrier ((2 : ℤ), (1 : ℤ))) :=
  ⟨pullbackShiftIso C.invariants.carrier GmGradedCategory.gradingShiftAddEquiv.toAddMonoidHom
    ((0 : ℤ), (1 : ℤ)) ((2 : ℤ), (1 : ℤ)) (by simp)⟩

/-- The forgetful functor of `C^shift` kills `k(n)[2n]` (read on `C^{𝔾_m}`).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
theorem shift_oblv_twist (n : ℤ) :
    Nonempty (shiftFunctor C.invariants.carrier (2 * n, n) ⋙ C.shift.underlying.oblv ≅
      C.shift.underlying.oblv) :=
  ⟨Functor.isoWhiskerRight (pullbackShiftIso C.invariants.carrier
      GmGradedCategory.gradingShiftAddEquiv.toAddMonoidHom ((0 : ℤ), n) (2 * n, n)
      (by simp)).symm C.shift.underlying.oblv ≪≫ C.shift.underlying.twist n⟩

end CategoryTheory.GmCategory

namespace CategoryTheory.GmCategory.RatLines

/-- The line `ℚ(n)[m]` of `Rep(𝔾_m)`, by its degree `(m, n)`.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
structure Line where
  /-- The degree `(m, n)`. -/
  deg : ℤ × ℤ

/-- `Hom(ℚ⟨a⟩, ℚ⟨b⟩) ⊆ ℚ`, all of `ℚ` if `a = b` and `0` otherwise.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
def lineHom (a b : ℤ × ℤ) : Submodule ℚ ℚ where
  carrier := {f | a ≠ b → f = 0}
  add_mem' {f g} hf hg h := by
    simp only [Set.mem_ofPred_eq] at hf hg
    rw [hf h, hg h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c f hf h := by
    simp only [Set.mem_ofPred_eq] at hf
    simp only [hf h, smul_eq_mul, mul_zero]

/-- Scalars of composable morphisms of lines multiply.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
lemma mul_mem_lineHom {a b c : ℤ × ℤ} {f g : ℚ} (hf : f ∈ lineHom a b) (hg : g ∈ lineHom b c) :
    f * g ∈ lineHom a c := by
  intro h
  by_cases hab : a = b
  · subst hab
    rw [hg h, mul_zero]
  · rw [hf hab, zero_mul]

/-- Between lines of equal degree every scalar is a morphism.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
lemma mem_lineHom_of_eq {a b : ℤ × ℤ} (h : a = b) (f : ℚ) : f ∈ lineHom a b :=
  fun h' => (h' h).elim

/-- The lines, composition the product of scalars.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
instance : Category Line where
  Hom a b := lineHom a.deg b.deg
  id _ := ⟨1, mem_lineHom_of_eq rfl 1⟩
  comp f g := ⟨f.1 * g.1, mul_mem_lineHom f.2 g.2⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism of lines.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
def val {a b : Line} (f : a ⟶ b) : ℚ :=
  Subtype.val (p := fun f => f ∈ lineHom a.deg b.deg) f

/-- A morphism between lines of different degrees is `0`.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
lemma val_eq_zero {a b : Line} (f : a ⟶ b) (h : a.deg ≠ b.deg) : val f = 0 :=
  Subtype.property (p := fun f => f ∈ lineHom a.deg b.deg) f h

/-- Morphisms of lines are determined by their scalars.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
lemma hom_ext {a b : Line} {f g : a ⟶ b} (h : val f = val g) : f = g :=
  Subtype.ext h

/-- The scalar of a composite is the product of the scalars.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
@[simp]
lemma val_comp {a b c : Line} (f : a ⟶ b) (g : b ⟶ c) : val (f ≫ g) = val f * val g :=
  rfl

/-- `eqToHom` has scalar `1`.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
@[simp]
lemma val_eqToHom {a b : Line} (h : a = b) : val (eqToHom h) = 1 := by
  subst h
  rfl

/-- The isomorphism between two lines of the same degree.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
def eqIso {a b : Line} (h : a.deg = b.deg) : a ≅ b where
  hom := ⟨1, mem_lineHom_of_eq h 1⟩
  inv := ⟨1, mem_lineHom_of_eq h.symm 1⟩
  hom_inv_id := hom_ext (mul_one 1)
  inv_hom_id := hom_ext (mul_one 1)

/-- The lines are preadditive, with the sum of scalars.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
instance : Preadditive Line where
  homGroup a b := inferInstanceAs (AddCommGroup (lineHom a.deg b.deg))
  add_comp _ _ _ f f' g := hom_ext (add_mul (val f) (val f') (val g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (val f) (val g) (val g'))

/-- The lines are `ℚ`-linear.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
instance : Linear ℚ Line where
  homModule a b := inferInstanceAs (Module ℚ (lineHom a.deg b.deg))
  smul_comp _ _ _ r f g := hom_ext (show r * val f * val g = r * (val f * val g) from
    mul_assoc _ _ _)
  comp_smul _ _ _ f r g := hom_ext (show val f * (r * val g) = r * (val f * val g) from
    mul_left_comm _ _ _)

/-- The action of `ℚ(n)[m]`, `ℚ⟨a⟩ ↦ ℚ⟨a + (m, n)⟩`, the identity on scalars.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
def shiftBy (c : ℤ × ℤ) : Line ⥤ Line where
  obj a := ⟨a.deg + c⟩
  map {a b} f := ⟨val f, fun h => val_eq_zero f fun e => h (by rw [e])⟩

/-- `ℚ(n)[m]` acts by degree translation.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
instance : HasShift Line (ℤ × ℤ) :=
  hasShiftMk _ _
    { F := shiftBy
      zero := NatIso.ofComponents (fun a => eqIso (add_zero a.deg))
        fun f => hom_ext (show val f * 1 = 1 * val f by rw [mul_one, one_mul])
      add := fun c d => NatIso.ofComponents (fun a => eqIso (add_assoc a.deg c d).symm)
        fun f => hom_ext (show val f * 1 = 1 * val f by rw [mul_one, one_mul])
      assoc_hom_app := fun _ _ _ _ => hom_ext (by
        simp only [val_comp, val_eqToHom]
        change (1 : ℚ) * 1 = 1 * (1 * 1)
        simp)
      zero_add_hom_app := fun _ _ => hom_ext (by
        simp only [val_comp, val_eqToHom]
        change (1 : ℚ) = 1 * 1
        simp)
      add_zero_hom_app := fun _ _ => hom_ext (by
        simp only [val_comp, val_eqToHom]
        change (1 : ℚ) = 1 * 1
        simp) }

/-- The lines of `Rep(𝔾_m)` over `ℚ` as a graded category.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
abbrev linesGraded : GmGradedCategory.{0, 0, 0} ℚ where
  carrier := Line
  shift_additive _ := ⟨fun {_ _ _ _} => rfl⟩
  shift_linear _ := ⟨fun {_ _} _ _ => rfl⟩

/-- The `𝔾_m`-category `Vect_ℚ` (`Rep(𝔾_m)` acting on itself), on lines: invariants the
lines of `Rep(𝔾_m)`, underlying category their orbit category.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable def ratGmCategory : GmCategory.{0, 0, 0} ℚ :=
  ⟨linesGraded, GmGradedCategory.orbit linesGraded⟩

/-- The de-equivariantization `Vect_ℚ = Vect ⊗_{Rep(𝔾_m)} Rep(𝔾_m)` of the lines of `Rep(𝔾_m)`
over `ℚ`: their orbit category, `Hom(ℚ⟨a⟩, ℚ⟨b⟩) = ⊕ₙ Hom(ℚ⟨a⟩, ℚ⟨b + (0, n)⟩)`, with
`oblv` forgetting the weight.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable def ratDeequivariantization :
    GmGradedCategory.Deequivariantization linesGraded :=
  GmGradedCategory.orbit linesGraded

/-- The object `ℚ(1)[0]` of the orbit category of the lines of `Rep(𝔾_m)` over `ℚ`, which is the
line `ℚ[0]` of `Vect_ℚ`.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
def ratOrbitLine : GmGradedCategory.Orbit linesGraded :=
  ⟨(⟨((0 : ℤ), (1 : ℤ))⟩ : Line)⟩

/-- In the orbit category, `ratOrbitLine` has a nonzero endomorphism ring: its identity is not
`0`, so it is not the zero object.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
theorem ratOrbitLine_id_ne_zero : 𝟙 ratOrbitLine ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : DirectSum ℤ
    (fun n => ShiftedHom ratOrbitLine.obj ratOrbitLine.obj ((0 : ℤ), n)) => v 0) h
  change (DirectSum.lof ℚ ℤ (fun n => ShiftedHom ratOrbitLine.obj ratOrbitLine.obj ((0 : ℤ), n))
      0 (ShiftedHom.mk₀ ((0 : ℤ), (0 : ℤ)) rfl (𝟙 ratOrbitLine.obj)) : DirectSum ℤ _) 0 =
    (0 : DirectSum ℤ (fun n => ShiftedHom ratOrbitLine.obj ratOrbitLine.obj ((0 : ℤ), n))) 0
    at h0
  rw [DirectSum.zero_apply, DirectSum.lof_apply, ← ShiftedHom.mk₀_zero
    (C := linesGraded.carrier) ratOrbitLine.obj ratOrbitLine.obj ((0 : ℤ), (0 : ℤ)) rfl] at h0
  have h1 := congrArg val ((ShiftedHom.homEquiv (C := linesGraded.carrier)
    (X := ratOrbitLine.obj) (Y := ratOrbitLine.obj) ((0 : ℤ), (0 : ℤ)) rfl).injective h0)
  exact one_ne_zero h1

/-- In the underlying category of `Vect`, `oblv(ℚ(1)[0]) ≅ oblv(ℚ(0)[0])`: `oblv` forgets the
weight.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
theorem ratGmCategory_oblv_iso :
    Nonempty (ratGmCategory.underlying.oblv.obj (⟨((0 : ℤ), (1 : ℤ))⟩ : Line) ≅
      ratGmCategory.underlying.oblv.obj (⟨((0 : ℤ), (0 : ℤ))⟩ : Line)) :=
  ⟨(ratGmCategory.underlying.twist 1).app (⟨((0 : ℤ), (0 : ℤ))⟩ : Line)⟩

/-- (A.5) does not commute with the forgetful functor: in the underlying category of `Vect^shift`,
`oblv(ℚ(1)[0])` and `oblv(ℚ(0)[0])` are not isomorphic, since every summand
`Hom(ℚ(1)[0], ℚ(n)[2n])` of `Hom(oblv ℚ(1)[0], oblv ℚ(0)[0])` is `0`.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
theorem ratGmCategory_shift_oblv_not_iso :
    ¬ Nonempty (ratGmCategory.shift.underlying.oblv.obj (⟨((0 : ℤ), (1 : ℤ))⟩ : Line) ≅
      ratGmCategory.shift.underlying.oblv.obj (⟨((0 : ℤ), (0 : ℤ))⟩ : Line)) := by
  rintro ⟨e⟩
  have hzero : e.hom = 0 := DFinsupp.ext fun n => hom_ext (by
    refine (val_eq_zero _ fun h => ?_).trans (val_eq_zero _ fun h => ?_).symm <;>
    · have h1 := congrArg (fun p : ℤ × ℤ => p.1) h
      have h2 := congrArg (fun p : ℤ × ℤ => p.2) h
      change (0 : ℤ) = 0 + (0 + 2 * n) at h1
      change (1 : ℤ) = 0 + n at h2
      omega)
  have hid := e.hom_inv_id
  rw [hzero, Limits.zero_comp] at hid
  let X : linesGraded.shift.carrier := (⟨((0 : ℤ), (1 : ℤ))⟩ : Line)
  have h0 := congrArg (fun v : DirectSum ℤ (fun n => ShiftedHom X X ((0 : ℤ), n)) => v 0) hid
  change (0 : DirectSum ℤ (fun n => ShiftedHom X X ((0 : ℤ), n))) 0 =
    (DirectSum.lof ℚ ℤ (fun n => ShiftedHom X X ((0 : ℤ), n)) 0
      (ShiftedHom.mk₀ ((0 : ℤ), (0 : ℤ)) rfl (𝟙 X)) : DirectSum ℤ _) 0 at h0
  rw [DirectSum.zero_apply, DirectSum.lof_apply,
    ← ShiftedHom.mk₀_zero (C := linesGraded.shift.carrier) X X ((0 : ℤ), (0 : ℤ)) rfl] at h0
  have h1 := congrArg val ((ShiftedHom.homEquiv (C := linesGraded.shift.carrier) (X := X)
    (Y := X) ((0 : ℤ), (0 : ℤ)) rfl).injective h0)
  exact zero_ne_one h1

/-- `C ↦ C^unshift` inverts (A.5) on the underlying category: in that of `(Vect^shift)^unshift`,
`oblv(ℚ(1)[0]) ≅ oblv(ℚ(0)[0])` again.
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
theorem ratGmCategory_shift_unshift_oblv_iso :
    Nonempty (ratGmCategory.shift.unshift.underlying.oblv.obj (⟨((0 : ℤ), (1 : ℤ))⟩ : Line) ≅
      ratGmCategory.shift.unshift.underlying.oblv.obj (⟨((0 : ℤ), (0 : ℤ))⟩ : Line)) :=
  ⟨(ratGmCategory.shift.unshift.underlying.twist 1).app (⟨((0 : ℤ), (0 : ℤ))⟩ : Line)⟩

end CategoryTheory.GmCategory.RatLines
