import Canon.AlgebraicTopology.TQFT.ModularFunctor.Unitary
import Canon.Lemmas.TensorCat.Vec

/-!
# Tests of unitary topological modular functors and unitary TQFTs

The values of the axioms, the dimensions for disjoint unions and reversed surfaces, and an example:
for a fusion category with one class of simple objects there is a theory that gives every surface a
line, and its mapping classes act by arbitrary phases.
-/

noncomputable section

open CategoryTheory Module ColoredSurface MonoidalCategory
open scoped InnerProductSpace TensorProduct

namespace UnitarySanity

/-- In `H_p` the identity and `-id` are the same morphism (phases are forgotten). -/
theorem projFdHilb_id_eq_neg (V : FdHilb) :
    (𝟙 (ProjFdHilb.of V) : ProjFdHilb.of V ⟶ ProjFdHilb.of V) =
      Quot.mk _ (LinearIsometryEquiv.neg ℂ) :=
  Quot.sound ⟨Circle.exp Real.pi, fun x => by
    simp only [LinearIsometryEquiv.coe_neg, Circle.coe_exp, Complex.exp_pi_mul_I,
      LinearIsometryEquiv.coe_refl, id_eq, neg_smul, one_smul]⟩

/-- `H_p` has no morphism `ℂ → 0`: its morphisms are unitaries, not arbitrary linear maps. -/
theorem isEmpty_hom_line_zero :
    IsEmpty (ProjFdHilb.of (FdHilb.mk ℂ) ⟶
      ProjFdHilb.of (FdHilb.mk (EuclideanSpace ℂ (Fin 0)))) :=
  ⟨fun f => Quot.ind (β := fun _ => False) (fun u => by
    have := u.toLinearEquiv.finrank_eq
    simp only [finrank_self, finrank_euclideanSpace, Fintype.card_eq_zero, one_ne_zero]
      at this) f⟩

/-- Every functor is a projective functor, with all phases `1`. -/
theorem exists_projectiveFunctor_of_functor {C D : Type*} [Category C] [Category D]
    [Preadditive D] [Linear ℂ D] (F : C ⥤ D) :
    ∃ P : ProjectiveFunctor C D, P.toPrefunctor = F.toPrefunctor :=
  ⟨⟨F.toPrefunctor, F.map_id, fun f g =>
    ⟨1, by rw [Circle.coe_one, one_smul]; exact F.map_comp f g⟩⟩, rfl⟩

/-- The composition defect of a projective functor into `FdHilb` is a phase: a scalar `c` with
`P(f ≫ g) = c P(f) P(g) ≠ 0` has `|c| = 1`. -/
theorem norm_eq_one_of_map_comp {C : Type*} [Category C] (P : ProjectiveFunctor C FdHilb)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (c : ℂ)
    (hc : P.map (f ≫ g) = c • (P.map f ≫ P.map g))
    (hne : P.map f ≫ P.map g ≠ 0) : ‖c‖ = 1 := by
  obtain ⟨ξ, hξ⟩ := P.exists_map_comp f g
  have h0 : (c - ξ) • (P.map f ≫ P.map g) = 0 := by rw [sub_smul, ← hc, ← hξ, sub_self]
  by_cases hcξ : c = ξ
  · subst hcξ; exact Circle.norm_coe ξ
  · exfalso
    apply hne
    have h1 := congrArg (fun h => (c - ξ)⁻¹ • h) h0
    simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcξ), one_smul, smul_zero] using h1

section Surfaces

variable {C : Type*} [Category C] [Limits.HasZeroMorphisms C]

/-- Data-preserving diffeomorphisms joined by a data-preserving isotopy are the same morphism of
`Bord(2,C)`. -/
theorem quot_eq_of_isotopy {Y Y' : ColoredSurface C} (f g : DataDiffeo Y Y')
    (H : ContinuousMap (unitInterval × Y.carrier) Y'.carrier)
    (hH : ∀ t, ∃ φ : DataDiffeo Y Y', ∀ y, H (t, y) = φ.1 y)
    (h₀ : ∀ y, H (0, y) = f.1 y) (h₁ : ∀ y, H (1, y) = g.1 y) :
    (Quot.mk _ f : Y ⟶ Y') = Quot.mk _ g :=
  Quot.sound ⟨H, hH, h₀, h₁⟩

/-- The empty surface has only the identity mapping class: `End(∅)` is trivial. -/
theorem subsingleton_end_of_isEmpty (Y : ColoredSurface C) [IsEmpty Y.carrier] :
    Subsingleton (Y ⟶ Y) :=
  ⟨fun f g => by
    induction f using Quot.ind; induction g using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext isEmptyElim))⟩

/-- There is no morphism `Y ⟶ Y'` when a colour of `Y` occurs on no circle of `Y'`. -/
theorem isEmpty_hom_of_color {Y Y' : ColoredSurface C} (c : Y.circle)
    (hc : ∀ c', Y'.color c' ≠ Y.color c) : IsEmpty (Y ⟶ Y') :=
  ⟨fun f => Quot.ind (β := fun _ => False)
    (fun g => let ⟨c', _, _, h⟩ := g.2.2 c; hc c' h) f⟩

/-- The empty surface is not a disk. -/
theorem nonempty_of_isDisk {Y : ColoredSurface C} (hY : Y.IsDisk) : Nonempty Y.carrier :=
  let ⟨e⟩ := hY; ⟨e.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

section Disk

variable [MonoidalCategory C] [Simple (𝟙_ C)] {V : ColoredSurface C → FdHilb}

/-- Disk axiom, vacuum: `dim V(D²; 1) = 1`. -/
theorem finrank_disk_unit (hV : DiskAxiom V) (Y : ColoredSurface C) (hY : Y.IsDisk)
    (c : Y.circle) (hc : Y.color c = SimpleClass.unit) : finrank ℂ (V Y) = 1 := by
  rw [hV Y hY c, if_pos hc]

/-- Disk axiom, non-vacuum: `dim V(D²; X_i) = 0` for `X_i ≠ 1`. -/
theorem finrank_disk_ne_unit (hV : DiskAxiom V) (Y : ColoredSurface C) (hY : Y.IsDisk)
    (c : Y.circle) (hc : Y.color c ≠ SimpleClass.unit) : finrank ℂ (V Y) = 0 := by
  rw [hV Y hY c, if_neg hc]

end Disk

section Annulus

variable [MonoidalCategory C] [RightRigidCategory C] {V : ColoredSurface C → FdHilb}

/-- Annulus axiom, induced orientations: `dim V(A; X_i, X_j) = 1` when `i = ĵ`. -/
theorem finrank_annulus_dual (hV : AnnulusAxiom V) (Y : ColoredSurface C) (hY : Y.IsAnnulus)
    (c₀ c₁ : Y.circle) (hne : c₀ ≠ c₁) (h₀ : Y.sign c₀ = 1) (h₁ : Y.sign c₁ = 1)
    (hd : (Y.color c₀).1 = dualClass (Y.color c₁).1) : finrank ℂ (V Y) = 1 := by
  rw [hV Y hY c₀ c₁ hne, if_pos]
  unfold ColoredSurface.label
  rw [if_pos h₀, if_pos h₁]
  exact hd

/-- Annulus axiom, induced orientations: `dim V(A; X_i, X_j) = 0` when `i ≠ ĵ`. -/
theorem finrank_annulus_not_dual (hV : AnnulusAxiom V) (Y : ColoredSurface C)
    (hY : Y.IsAnnulus) (c₀ c₁ : Y.circle) (hne : c₀ ≠ c₁) (h₀ : Y.sign c₀ = 1)
    (h₁ : Y.sign c₁ = 1) (hd : (Y.color c₀).1 ≠ dualClass (Y.color c₁).1) :
    finrank ℂ (V Y) = 0 := by
  rw [hV Y hY c₀ c₁ hne, if_neg]
  unfold ColoredSurface.label
  rw [if_pos h₀, if_pos h₁]
  exact hd

/-- Reversing the orientation of one circle dualises its anyon: with signs `(1, -1)` the annulus
space is a line when `i = (ĵ)^`. -/
theorem finrank_annulus_sign_flip (hV : AnnulusAxiom V) (Y : ColoredSurface C)
    (hY : Y.IsAnnulus) (c₀ c₁ : Y.circle) (hne : c₀ ≠ c₁) (h₀ : Y.sign c₀ = 1)
    (h₁ : Y.sign c₁ = -1) (hd : (Y.color c₀).1 = dualClass (dualClass (Y.color c₁).1)) :
    finrank ℂ (V Y) = 1 := by
  rw [hV Y hY c₀ c₁ hne, if_pos]
  unfold ColoredSurface.label
  rw [if_pos h₀, if_neg (by rw [h₁]; decide)]
  exact hd

end Annulus

end Surfaces

variable (C : Type*) [Category C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  [Simple (𝟙_ C)]

/-- Empty surface axiom: `V(∅)` is a line. -/
theorem finrank_empty (V : ColoredSurface.UnitaryModularFunctor C) (Y : ColoredSurface C)
    (h : IsEmpty Y.carrier) : finrank ℂ (V.obj Y) = 1 :=
  V.finrank_empty Y h

/-- A UTMF represents each mapping class by an injective (unitary) map. -/
theorem map_injective (V : ColoredSurface.UnitaryModularFunctor C) {Y Y' : ColoredSurface C}
    (f : Y ⟶ Y') : Function.Injective (V.map f) := by
  intro x y hxy
  have := V.norm_map f (x - y)
  rw [map_sub, hxy, sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)

/-- Duality: `dim V(-Y) = dim V(Y)`. -/
theorem finrank_reverse (V : ColoredSurface.UnitaryModularFunctor C)
    (Y : ColoredSurface C) : finrank ℂ (V.obj Y.reverse) = finrank ℂ (V.obj Y) := by
  rw [(LinearEquiv.ofBijective (V.pairing Y) (V.pairing_bijective Y)).finrank_eq,
    Subspace.dual_finrank_eq]

/-- Disjoint union: `dim V(Y₁ ⊔ Y₂) = dim V(Y₁) · dim V(Y₂)`. -/
theorem finrank_sum (V : ColoredSurface.UnitaryModularFunctor C) (Y₁ Y₂ : ColoredSurface C) :
    finrank ℂ (V.obj (Y₁.sum Y₂)) = finrank ℂ (V.obj Y₁) * finrank ℂ (V.obj Y₂) := by
  rw [(V.sumIso Y₁ Y₂).toLinearEquiv.finrank_eq, finrank_tensorProduct]

/-- The partition functor of a unitary TQFT assigns a line to the empty surface. -/
theorem finrank_partition_empty (T : ColoredSurface.UnitaryTQFT C) (S : SmoothCob.{0} 2)
    (h : IsEmpty S.toManifold.carrier) : finrank ℂ (T.partition.obj S) = 1 :=
  T.finrank_partition_empty S h

/-- The partition functor is monoidal: `dim Z(S ⊔ T) = dim Z(S) · dim Z(T)`. -/
theorem finrank_partition_tensor (T : ColoredSurface.UnitaryTQFT C) (S S' : SmoothCob.{0} 2) :
    finrank ℂ (T.partition.obj (S ⊗ S')) =
      finrank ℂ (T.partition.obj S) * finrank ℂ (T.partition.obj S') := by
  rw [(T.tensorIso S S').toLinearEquiv.finrank_eq, finrank_tensorProduct]

/-- Unitarity of `Z`: `Z(W̄)` is orthogonal to the kernel of `Z(W)`. -/
theorem inner_dual_eq_zero (T : ColoredSurface.UnitaryTQFT C) {S₀ S₁ : SmoothCob.{0} 2}
    (W : S₀ ⟶ S₁) (x : T.partition.obj S₀) (hx : T.partition.map W x = 0)
    (y : T.partition.obj S₁) :
    ⟪T.partition.map (X := S₁) (Y := S₀) (ClosedOrientedManifold.CobordismClass.dual W) y, x⟫_ℂ =
      0 := by
  obtain ⟨ξ, hξ⟩ := T.inner_dual W
  rw [hξ, hx, inner_zero_right, mul_zero]

/-- Compatibility: `dim Z(S) = dim V(Y)` for a closed coloured surface `Y` modelling `S`. -/
theorem finrank_partition_eq_of_isModelOf (T : ColoredSurface.UnitaryTQFT C) (S : SmoothCob.{0} 2)
    (Y : ColoredSurface C) (e : S.toManifold.carrier ≃ₜ Y.carrier)
    (h : Y.IsModelOf S.toManifold e) :
    finrank ℂ (T.partition.obj S) = finrank ℂ (T.obj Y) :=
  let ⟨u, _⟩ := T.compat; (u S Y e h).toLinearEquiv.finrank_eq

section Line

/-- The class of the unit object is its own dual. -/
theorem dualClass_unit {C : Type*} [Category C] [Limits.HasZeroMorphisms C] [MonoidalCategory C]
    [RightRigidCategory C] [Simple (𝟙_ C)] :
    dualClass (SimpleClass.unit (C := C)).1 = (SimpleClass.unit (C := C)).1 :=
  _root_.Quotient.sound
    (show IsIsomorphic (HasRightDual.rightDual (self := RightRigidCategory.rightDual (𝟙_ C)))
        (𝟙_ C) from
      ⟨rightDualIso (HasRightDual.exact (self := RightRigidCategory.rightDual (𝟙_ C)))
        exactPairingUnit⟩)

/-- The number `x`, as an element of the direct sum of copies of `ℂ` over a set with one element,
has all its coordinates equal to `x`. -/
theorem lid_symm_apply {I : Type*} [Unique I] (x : ℂ) (a : I) :
    (DirectSum.lid ℂ ℂ I).symm x a = x := by
  obtain rfl := Unique.eq_default a
  exact DirectSum.of_eq_same (β := fun _ : I => ℂ) default x

variable {C}

/-- Phases `ξ f` of the mapping classes that are `1` on the identities and on the canonical
diffeomorphisms of disjoint unions; the others are arbitrary. -/
structure IsNormalized (ξ : ∀ {Y Y' : ColoredSurface C}, (Y ⟶ Y') → Circle) : Prop where
  id : ∀ Y : ColoredSurface C, ξ (𝟙 Y) = 1
  sumComm : ∀ Y₁ Y₂ : ColoredSurface C, ξ (Quot.mk _ (Y₁.sumComm Y₂)) = 1
  sumAssoc : ∀ Y₁ Y₂ Y₃ : ColoredSurface C, ξ (Quot.mk _ (Y₁.sumAssoc Y₂ Y₃)) = 1
  sumEmpty : ∀ (Y Y₀ : ColoredSurface C) [IsEmpty Y₀.carrier], ξ (Quot.mk _ (Y.sumEmpty Y₀)) = 1
  reverseSum : ∀ Y₁ Y₂ : ColoredSurface C, ξ (Quot.mk _ (Y₁.reverseSum Y₂)) = 1

variable [Unique (SimpleClass C)] {ξ : ∀ {Y Y' : ColoredSurface C}, (Y ⟶ Y') → Circle}

/-- **The theory with one label.** Every surface gets the line `ℂ`, and a mapping class `f` acts by
the phase `ξ f`. -/
def lineTheory (hξ : IsNormalized ξ) : ColoredSurface.UnitaryModularFunctor C where
  obj _ := FdHilb.mk ℂ
  map f := (ξ f : ℂ) • LinearMap.id
  map_id Y := by
    rw [hξ.id]
    exact one_smul ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  exists_map_comp f g := ⟨ξ (f ≫ g) / (ξ f * ξ g), LinearMap.ext fun x => by
    show (ξ (f ≫ g) : ℂ) * x = _ * ((ξ g : ℂ) * ((ξ f : ℂ) * x))
    have := Circle.coe_ne_zero (ξ f)
    have := Circle.coe_ne_zero (ξ g)
    rw [Circle.coe_div, Circle.coe_mul]
    field_simp⟩
  norm_map f x := by
    show ‖(ξ f : ℂ) * x‖ = ‖x‖
    rw [norm_mul, Circle.norm_coe, one_mul]
  finrank_empty _ _ := finrank_self ℂ
  disk Y _ c := by
    rw [if_pos (Subsingleton.elim _ _)]
    exact finrank_self ℂ
  annulus Y _ c₀ c₁ _ := by
    have h : ∀ c, Y.label c = (SimpleClass.unit (C := C)).1 := fun c => by
      unfold ColoredSurface.label
      rw [Subsingleton.elim (Y.color c) SimpleClass.unit, dualClass_unit, ite_self]
    rw [h, h, dualClass_unit, if_pos rfl]
    exact finrank_self ℂ
  sumIso _ _ := (TensorProduct.lidIsometry ℂ ℂ).symm
  sumIso_map f₁ f₂ := ⟨ξ (Quot.mk _ (f₁.sum f₂)) / (ξ (Quot.mk _ f₁) * ξ (Quot.mk _ f₂)),
    fun x => by
    show (1 : ℂ) ⊗ₜ[ℂ] ((ξ (Quot.mk _ (f₁.sum f₂)) : ℂ) * x) =
      (_ : ℂ) • (((ξ (Quot.mk _ f₁) : ℂ) * 1) ⊗ₜ[ℂ] ((ξ (Quot.mk _ f₂) : ℂ) * x))
    have := Circle.coe_ne_zero (ξ (Quot.mk _ f₁))
    have := Circle.coe_ne_zero (ξ (Quot.mk _ f₂))
    rw [← smul_eq_mul (ξ (Quot.mk _ f₁) : ℂ), TensorProduct.smul_tmul, ← TensorProduct.tmul_smul,
      Circle.coe_div, Circle.coe_mul]
    congr 1
    simp only [smul_eq_mul]
    field_simp⟩
  sumIso_comm Y₁ Y₂ x := by
    show (1 : ℂ) ⊗ₜ[ℂ] ((ξ (Quot.mk _ (sumComm Y₁ Y₂)) : ℂ) * x) = x ⊗ₜ[ℂ] (1 : ℂ)
    rw [hξ.sumComm, Circle.coe_one, one_mul, ← mul_one x, ← smul_eq_mul, TensorProduct.smul_tmul]
  sumIso_assoc Y₁ Y₂ Y₃ x := by
    show (1 : ℂ) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℂ] x) =
      (1 : ℂ) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℂ] ((ξ (Quot.mk _ (sumAssoc Y₁ Y₂ Y₃)) : ℂ) * x))
    rw [hξ.sumAssoc, Circle.coe_one, one_mul]
  sumIso_empty Y₀ _ := ⟨(1 : ℂ), fun Y x => by
    show (1 : ℂ) ⊗ₜ[ℂ] x = ((ξ (Quot.mk _ (sumEmpty Y Y₀)) : ℂ) * x) ⊗ₜ[ℂ] (1 : ℂ)
    rw [hξ.sumEmpty, Circle.coe_one, one_mul]
    conv_rhs => rw [← mul_one x, ← smul_eq_mul, TensorProduct.smul_tmul]
    simp⟩
  pairing _ := LinearMap.mul ℂ ℂ
  pairing_bijective Y := by
    refine ⟨fun x y h => ?_, fun φ => ⟨φ (1 : ℂ), LinearMap.ext fun (x : ℂ) => ?_⟩⟩
    · have h' : x * (1 : ℂ) = y * (1 : ℂ) := LinearMap.congr_fun h (1 : ℂ)
      simpa using h'
    · show φ (1 : ℂ) * x = φ x
      rw [mul_comm, ← smul_eq_mul, ← map_smul]
      exact congrArg φ (mul_one x)
  pairing_reverse Y r _ := ⟨ξ (Quot.mk _ r), fun x y => by
    show (ξ (Quot.mk _ r) : ℂ) * x * y = ξ (Quot.mk _ r) * (y * x)
    ring⟩
  pairing_map f f' _ := ⟨ξ (Quot.mk _ f) * ξ (Quot.mk _ f'), fun x y => by
    show (ξ (Quot.mk _ f) : ℂ) * x * ((ξ (Quot.mk _ f') : ℂ) * y) = _ * (x * y)
    rw [Circle.coe_mul]
    ring⟩
  pairing_sum Y₁ Y₂ a₁ a₂ b₁ b₂ := by
    show (a₁ * a₂ : ℂ) * ((ξ (Quot.mk _ (reverseSum Y₁ Y₂)) : ℂ) * (b₁ * b₂)) =
      a₁ * b₁ * (a₂ * b₂)
    rw [hξ.reverseSum, Circle.coe_one]
    ring
  gluing _ := (DirectSum.lid ℂ ℂ _).symm
  gluing_map h h' f a F _ := ⟨ξ (Quot.mk _ f) / ξ (Quot.mk _ F), fun x => by
    show (DirectSum.lid ℂ ℂ _).symm ((ξ (Quot.mk _ f) : ℂ) * x) a =
      _ • ((ξ (Quot.mk _ F) : ℂ) * (DirectSum.lid ℂ ℂ _).symm x a)
    have := Circle.coe_ne_zero (ξ (Quot.mk _ F))
    rw [lid_symm_apply, lid_symm_apply, Circle.coe_div, smul_eq_mul]
    field_simp⟩
  gluing_comm hd' hc' hc hd F _ _ := ⟨fun a b => (ξ (Quot.mk _ (F a b)))⁻¹, fun x a b => by
    show (DirectSum.lid ℂ ℂ _).symm ((DirectSum.lid ℂ ℂ _).symm x a) b =
      _ • ((ξ (Quot.mk _ (F a b)) : ℂ) *
        (DirectSum.lid ℂ ℂ _).symm ((DirectSum.lid ℂ ℂ _).symm x b) a)
    have := Circle.coe_ne_zero (ξ (Quot.mk _ (F a b)))
    simp only [lid_symm_apply, Circle.coe_inv, smul_eq_mul]
    field_simp⟩
  pairing_gluing := ⟨fun _ => 1, fun _ => one_ne_zero, fun h h' R _ =>
    ⟨fun a => (ξ (Quot.mk _ (R a)))⁻¹, fun x y => by
      rw [finsum_eq_single _ default fun a ha => absurd (Unique.eq_default a) ha]
      show (x * y : ℂ) = ((1 : ℝ) : ℂ) * _ *
        ((DirectSum.lid ℂ ℂ _).symm x default *
          ((ξ (Quot.mk _ (R default)) : ℂ) * (DirectSum.lid ℂ ℂ _).symm y default))
      have := Circle.coe_ne_zero (ξ (Quot.mk _ (R default)))
      simp only [lid_symm_apply, Circle.coe_inv, Complex.ofReal_one]
      field_simp⟩⟩
  inner_gluing := ⟨fun _ => 1, fun _ => one_pos, fun h x y => by
    rw [finsum_eq_single _ default fun a ha => absurd (Unique.eq_default a) ha]
    show ⟪(x : ℂ), (y : ℂ)⟫_ℂ = ((1 : ℝ) : ℂ) *
      ⟪(DirectSum.lid ℂ ℂ _).symm x default, (DirectSum.lid ℂ ℂ _).symm y default⟫_ℂ
    simp only [lid_symm_apply, Complex.ofReal_one, one_mul]⟩
  inner_pairing Y x z h y := by
    have h1 : (1 : ℂ) * z = ⟪(x : ℂ), (1 : ℂ)⟫_ℂ := h (1 : ℂ)
    show ⟪(z : ℂ), (y : ℂ)⟫_ℂ = x * y
    rw [one_mul] at h1
    rw [h1]
    simp [mul_comm]
  algebraic Y := ⟨finBasis ℂ ℂ, fun f => ⟨(ξ f)⁻¹, fun i j => by
    have h : ((ξ f)⁻¹ : ℂ) • ((ξ f : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = LinearMap.id := by
      rw [smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]
    rw [Circle.coe_inv]
    erw [h]
    rw [LinearMap.toMatrix_id, Matrix.one_apply]
    split_ifs
    exacts [isAlgebraic_one, isAlgebraic_zero]⟩⟩

/-- **The trivial unitary TQFT**: the line theory, with the partition functor that sends every
closed surface to `ℂ` and every bordism to the identity. -/
def lineTQFT (hξ : IsNormalized ξ) : ColoredSurface.UnitaryTQFT C where
  toUnitaryModularFunctor := lineTheory hξ
  partition :=
    { obj := fun _ => FdHilb.mk ℂ
      map := fun _ => LinearMap.id
      map_id := fun _ => rfl
      exists_map_comp := fun _ _ => ⟨1, (one_smul ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).symm⟩ }
  inner_dual _ := ⟨1, fun x y => (one_mul (⟪(y : ℂ), (x : ℂ)⟫_ℂ)).symm⟩
  finrank_partition_empty _ _ := finrank_self ℂ
  tensorIso _ _ := (TensorProduct.lidIsometry ℂ ℂ).symm
  tensorIso_map _ _ := ⟨1, fun x => by
    rw [Circle.coe_one, one_smul]
    exact (LinearMap.congr_fun TensorProduct.map_id _).symm⟩
  tensorIso_braiding _ _ x := by
    show (1 : ℂ) ⊗ₜ[ℂ] x = x ⊗ₜ[ℂ] (1 : ℂ)
    conv_rhs => rw [← mul_one x, ← smul_eq_mul, TensorProduct.smul_tmul]
    simp
  tensorIso_associator _ _ _ _ := rfl
  tensorIso_rightUnitor := ⟨(1 : ℂ), fun S x => by
    show (1 : ℂ) ⊗ₜ[ℂ] x = x ⊗ₜ[ℂ] (1 : ℂ)
    conv_rhs => rw [← mul_one x, ← smul_eq_mul, TensorProduct.smul_tmul]
    simp⟩
  compat := ⟨fun _ _ _ _ => LinearIsometryEquiv.refl ℂ ℂ, fun _ _ _ _ _ _ _ _ f _ _ =>
    ⟨(ξ (Quot.mk _ f))⁻¹, fun x => by
      show x = (((ξ (Quot.mk _ f))⁻¹ : Circle) : ℂ) • ((ξ (Quot.mk _ f) : ℂ) • x)
      rw [smul_smul, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]⟩⟩

end Line

attribute [local instance] Abelian.hasFiniteBiproducts
  BraidedCategory.rigidCategoryOfRightRigidCategory in
/-- There is a unitary TQFT for the fusion category of finite-dimensional vector spaces. -/
theorem exists_unitaryTQFT_vec :
    ∃ (_ : IsFusionCategory ℂ (FGModuleCat.{0} ℂ)) (_ : Simple (𝟙_ (FGModuleCat.{0} ℂ))),
      Nonempty (ColoredSurface.UnitaryTQFT (FGModuleCat.{0} ℂ)) := by
  have hs : Simple (𝟙_ (FGModuleCat.{0} ℂ)) := TensorCat.fgModuleCat_simple_field
  have hf : IsFusionCategory ℂ (FGModuleCat.{0} ℂ) :=
    { finiteDimensional_hom := fun X Y => inferInstance
      exists_iso_biproduct_simple := fun X =>
        let ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.fgModuleCat_exists_bicone_simple X
        ⟨n, S, hS, ⟨e ≪≫ Limits.biproduct.uniqueUpToIso S hb⟩⟩
      exists_simple_representatives :=
        let ⟨n, S, _, h⟩ := TensorCat.fgModuleCat_finite_simples (k := ℂ)
        ⟨n, S, h⟩
      finrank_end_tensorUnit := by
        let e : (𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ (FGModuleCat.{0} ℂ)) ≃ₗ[ℂ] (ℂ →ₗ[ℂ] ℂ) :=
          InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv
        rw [e.finrank_eq, Module.finrank_linearMap_self]
        exact finrank_self ℂ }
  refine ⟨hf, hs, ?_⟩
  let _ : Unique (SimpleClass (FGModuleCat.{0} ℂ)) :=
    { default := SimpleClass.unit
      uniq := fun a => Subtype.ext (by
        have := a.2
        obtain ⟨e⟩ := TensorCat.fgModuleCat_simple_iso a.1.out
        exact (Quotient.out_eq a.1).symm.trans (Quotient.sound ⟨e⟩)) }
  exact ⟨lineTQFT (ξ := fun _ => 1)
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The qubit `ℂ²`, a two-dimensional finite-dimensional Hilbert space (the space of a single
qubit in Rowell–Wang §2.4.1; `dim = 2`, so not a line). -/
def qubit : FdHilb := FdHilb.mk (EuclideanSpace ℂ (Fin 2))

/-- `dim ℂ² = 2`. -/
theorem finrank_qubit : finrank ℂ qubit = 2 := finrank_euclideanSpace_fin

/-- The qubit as an object of `H_p` (unitaries up to phase). -/
def projQubit : ProjFdHilb := ProjFdHilb.of qubit

/-- In `H_p`, `X` and `-X` (both unitary) are the same morphism of the qubit: phases are
forgotten, so `H_p` is a genuinely projective category on `ℂ²`. -/
theorem projQubit_neg_eq (u : qubit ≃ₗᵢ[ℂ] qubit) :
    (Quot.mk _ u : projQubit ⟶ projQubit) = Quot.mk _ (u.trans (LinearIsometryEquiv.neg ℂ)) :=
  Quot.sound ⟨Circle.exp Real.pi, fun x => by
    simp only [Circle.coe_exp, Complex.exp_pi_mul_I, neg_smul, one_smul]
    rfl⟩

/-- Multiplication by a phase. -/
def phase (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ξ : Circle) : E ≃ₗᵢ[ℂ] E where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℂ E (ξ : ℂ) ξ.coe_ne_zero
  norm_map' x := by
    change ‖(ξ : ℂ) • x‖ = ‖x‖
    rw [norm_smul, Circle.norm_coe, one_mul]

/-- The phase multiplies. -/
theorem phase_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ξ : Circle)
    (x : E) : phase E ξ x = (ξ : ℂ) • x := rfl

/-- The inverse of an isometry changed by a phase. -/
theorem trans_phase_symm_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (ξ : Circle) (y : F) :
    (e.trans (phase F ξ)).symm y = ((ξ⁻¹ : Circle) : ℂ) • e.symm y := by
  rw [LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.trans_apply, phase_apply,
    LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
    ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]

/-- The linear map of an isometry changed by a phase. -/
theorem trans_phase_toLinearMap {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (ξ : Circle) :
    (e.trans (phase F ξ)).toLinearEquiv.toLinearMap = (ξ : ℂ) • e.toLinearEquiv.toLinearMap :=
  rfl

variable {C}

/-- Phases `θ Y₁ Y₂` of the disjoint unions that are compatible with the symmetry, the associativity,
the empty surface and the reversal of orientations. -/
structure IsCoherent (θ : ColoredSurface C → ColoredSurface C → Circle) : Prop where
  comm : ∀ Y₁ Y₂ : ColoredSurface C, θ Y₂ Y₁ = θ Y₁ Y₂
  assoc : ∀ Y₁ Y₂ Y₃ : ColoredSurface C,
    θ Y₁ Y₂ * θ (Y₁.sum Y₂) Y₃ = θ Y₂ Y₃ * θ Y₁ (Y₂.sum Y₃)
  empty : ∀ (Y Y₀ : ColoredSurface C) [IsEmpty Y₀.carrier], θ Y Y₀ = θ Y₀ Y₀
  reverse : ∀ Y₁ Y₂ : ColoredSurface C, θ Y₁.reverse Y₂.reverse = (θ Y₁ Y₂)⁻¹

/-- **Only phases matter**: the isometries of the disjoint unions may be changed by any phases, one
for every pair of embeddings.  So no axiom makes the phases of the operators cancel. -/
def changePhases (V : ColoredSurface.UnitaryModularFunctor C)
    {θ : ColoredSurface C → ColoredSurface C → Circle} (hθ : IsCoherent θ) :
    ColoredSurface.UnitaryModularFunctor C where
  __ := V
  sumIso Y₁ Y₂ := (V.sumIso Y₁ Y₂).trans (phase _ (θ Y₁ Y₂))
  sumIso_map f₁ f₂ := by
    have h : ∀ A A' B B' : ColoredSurface C, DataDiffeo A A' → DataDiffeo B B' →
        ∃ η : Circle, η * θ A B = θ A' B' := fun A A' B B' _ _ =>
      ⟨θ A' B' * (θ A B)⁻¹, inv_mul_cancel_right _ _⟩
    obtain ⟨η, hη⟩ := h _ _ _ _ f₁ f₂
    obtain ⟨ξ, hξ⟩ := V.sumIso_map f₁ f₂
    refine ⟨η * ξ, fun x => ?_⟩
    simp only [LinearIsometryEquiv.trans_apply, phase_apply, hξ, map_smul, smul_smul, ← hη,
      Circle.coe_mul]
    congr 1
    ring
  sumIso_comm Y₁ Y₂ x := by
    have h := V.sumIso_comm Y₁ Y₂ x
    have hc := hθ.comm Y₁ Y₂
    simp only [LinearIsometryEquiv.trans_apply, phase_apply, h, map_smul, hc]
  sumIso_assoc Y₁ Y₂ Y₃ x := by
    have h := V.sumIso_assoc Y₁ Y₂ Y₃ x
    have hc : (θ Y₁ Y₂ : ℂ) * (θ (Y₁.sum Y₂) Y₃ : ℂ) =
        (θ Y₂ Y₃ : ℂ) * (θ Y₁ (Y₂.sum Y₃) : ℂ) := by
      rw [← Circle.coe_mul, ← Circle.coe_mul, hθ.assoc]
    simp only [trans_phase_toLinearMap, LinearIsometryEquiv.trans_apply, phase_apply,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, h,
      smul_smul]
    congr 1
    linear_combination hc
  sumIso_empty Y₀ hY₀ := by
    have h := V.sumIso_empty
    obtain ⟨v, hv⟩ := @h Y₀ hY₀
    exact ⟨(θ Y₀ Y₀ : ℂ) • v, fun Y x => by
      have he := hθ.empty
      have hc := @he Y Y₀ hY₀
      simp only [LinearIsometryEquiv.trans_apply, phase_apply, hv, hc,
        TensorProduct.tmul_smul]⟩
  pairing_sum Y₁ Y₂ a₁ a₂ b₁ b₂ := by
    have h := V.pairing_sum Y₁ Y₂ a₁ a₂ b₁ b₂
    have hne := Circle.coe_ne_zero (θ Y₁ Y₂)
    simp only [trans_phase_symm_apply, map_smul, LinearMap.smul_apply, h, smul_eq_mul,
      hθ.reverse Y₁ Y₂, inv_inv, Circle.coe_inv]
    field_simp

/-- The isometries of the changed functor. -/
theorem changePhases_disjointUnion (V : ColoredSurface.UnitaryModularFunctor C)
    {θ : ColoredSurface C → ColoredSurface C → Circle} (hθ : IsCoherent θ)
    (Y₁ Y₂ : ColoredSurface C) (x : V.obj (Y₁.sum Y₂)) :
    (changePhases V hθ).sumIso Y₁ Y₂ x = (θ Y₁ Y₂ : ℂ) • V.sumIso Y₁ Y₂ x :=
  rfl

end UnitarySanity

end
