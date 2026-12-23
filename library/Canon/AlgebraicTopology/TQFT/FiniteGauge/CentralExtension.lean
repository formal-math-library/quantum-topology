import Canon.AlgebraicTopology.TQFT.FiniteGauge.BasedBundle
import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidLineBundle
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.GroupTheory.GroupExtension.Defs


open CategoryTheory

universe u₁ u₂ v₁ v₂ u v w

noncomputable section

namespace CategoryTheory.Functor

variable {E : Type u₁} {N : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} N]

structure GroupoidCentralExtension (A : Type w) [CommGroup A] (j : E ⥤ N) where
  act : ∀ X : E, A →* (X ⟶ X)
  act_comm : ∀ {X Y : E} (z : A) (f : X ⟶ Y), act X z ≫ f = f ≫ act Y z
  map_act : ∀ (X : E) (z : A), j.map (act X z) = 𝟙 _
  bijective_obj : Function.Bijective j.obj
  map_surjective : ∀ {X Y : E}, Function.Surjective (j.map : (X ⟶ Y) → _)
  exists_act : ∀ {X Y : E} (f g : X ⟶ Y), j.map f = j.map g → ∃ z, g = act X z ≫ f
  act_comp_eq : ∀ {X Y : E} (z : A) (f : X ⟶ Y), act X z ≫ f = f → z = 1

end CategoryTheory.Functor

namespace CategoryTheory.Groupoid

open TensorProduct Metric

namespace MultiplicativeLineBundle

variable {N : Type u₂} [Groupoid.{v₂} N] (K : MultiplicativeLineBundle.{u₂, v₂, w} N)

def unitVec (X : N) : sphere (0 : K.line (𝟙 X)) 1 :=
  ⟨K.unit X, by
    have : Nontrivial (K.line (𝟙 X)) :=
      Module.nontrivial_of_finrank_eq_succ (K.line (𝟙 X)).finrank_eq_one
    have h := congrArg norm (K.mul_unit_left (𝟙 X) (K.unit X))
    rw [K.norm_mul] at h
    have h0 : K.unit X ≠ 0 := by
      intro h0
      obtain ⟨a, ha⟩ := exists_ne (0 : K.line (𝟙 X))
      exact ha (by rw [← K.mul_unit_left (𝟙 X) a, h0, zero_tmul, map_zero])
    have hpos := norm_pos_iff.2 h0
    rw [mem_sphere_zero_iff_norm]
    nlinarith⟩

def unitMul {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (a : sphere (0 : K.line f) 1) (b : sphere (0 : K.line g) 1) : sphere (0 : K.line h) 1 :=
  ⟨K.mul e (a.1 ⊗ₜ b.1), by
    rw [mem_sphere_zero_iff_norm, K.norm_mul, mem_sphere_zero_iff_norm.1 a.2,
      mem_sphere_zero_iff_norm.1 b.2, one_mul]⟩

def circleSmul {L : MetrizedLine.{w}} (z : Circle) (a : sphere (0 : L) 1) : sphere (0 : L) 1 :=
  ⟨(z : ℂ) • a.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, mem_sphere_zero_iff_norm.1 a.2,
      one_mul]⟩

/-- The unit of the circle fixes every unit vector. -/
theorem circleSmul_one {L : MetrizedLine.{w}} (a : sphere (0 : L) 1) : circleSmul 1 a = a :=
  Subtype.ext (one_smul ℂ _)

/-- Scalar multiplication of unit vectors is an action of the circle. -/
theorem circleSmul_mul {L : MetrizedLine.{w}} (z z' : Circle) (a : sphere (0 : L) 1) :
    circleSmul (z * z') a = circleSmul z (circleSmul z' a) :=
  Subtype.ext (mul_smul (z : ℂ) z' _)

/-- The circle is transitive on the unit vectors of a line. -/
theorem exists_circleSmul_eq {L : MetrizedLine.{w}} (a b : sphere (0 : L) 1) :
    ∃ z, b = circleSmul z a := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have ha' := mem_sphere_zero_iff_norm.1 ha
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha']; exact one_ne_zero)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' a ha0).1 L.finrank_eq_one b
  have hc : ‖c‖ = 1 := by rwa [mem_sphere_zero_iff_norm, norm_smul, ha', mul_one] at hb
  exact ⟨⟨c, mem_sphere_zero_iff_norm.2 hc⟩, rfl⟩

/-- The circle acts freely on the unit vectors of a line. -/
theorem eq_one_of_circleSmul_eq {L : MetrizedLine.{w}} {z : Circle} {a : sphere (0 : L) 1}
    (h : circleSmul z a = a) : z = 1 :=
  Circle.coe_eq_one.1 (smul_left_injective ℂ (ne_zero_of_mem_unit_sphere a)
    ((congrArg Subtype.val h).trans (one_smul ℂ _).symm))

/-- The product of unit vectors does not depend on the name given to the composite morphism. -/
theorem mk_unitMul {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (a : sphere (0 : K.line f) 1) (b : sphere (0 : K.line g) 1) :
    (⟨f ≫ g, K.unitMul rfl a b⟩ : Σ k : X ⟶ Z, sphere (0 : K.line k) 1) =
      ⟨h, K.unitMul e a b⟩ := by
  subst e
  rfl

/-- The unit vector of the source is a left unit for the product of unit vectors. -/
theorem unitMul_unitVec_left {X Y : N} (f : X ⟶ Y) (a : sphere (0 : K.line f) 1) :
    K.unitMul (Category.id_comp f) (K.unitVec X) a = a :=
  Subtype.ext (K.mul_unit_left f a.1)

/-- The unit vector of the target is a right unit for the product of unit vectors. -/
theorem unitMul_unitVec_right {X Y : N} (f : X ⟶ Y) (a : sphere (0 : K.line f) 1) :
    K.unitMul (Category.comp_id f) a (K.unitVec Y) = a :=
  Subtype.ext (K.mul_unit_right f a.1)

/-- The product of unit vectors is associative. -/
theorem unitMul_assoc {W X Y Z : N} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (a : sphere (0 : K.line f) 1) (b : sphere (0 : K.line g) 1) (c : sphere (0 : K.line h) 1) :
    K.unitMul (Category.assoc f g h) (K.unitMul rfl a b) c =
      K.unitMul rfl a (K.unitMul rfl b c) :=
  Subtype.ext (K.mul_assoc rfl rfl _ rfl a.1 b.1 c.1)

/-- The product of unit vectors commutes with scalars in the first factor. -/
theorem unitMul_circleSmul_left {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (z : Circle) (a : sphere (0 : K.line f) 1) (b : sphere (0 : K.line g) 1) :
    K.unitMul e (circleSmul z a) b = circleSmul z (K.unitMul e a b) :=
  Subtype.ext ((congrArg (K.mul e) (smul_tmul' (z : ℂ) _ _).symm).trans (map_smul (K.mul e) _ _))

/-- The product of unit vectors commutes with scalars in the second factor. -/
theorem unitMul_circleSmul_right {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (z : Circle) (a : sphere (0 : K.line f) 1) (b : sphere (0 : K.line g) 1) :
    K.unitMul e a (circleSmul z b) = circleSmul z (K.unitMul e a b) :=
  Subtype.ext ((congrArg (K.mul e) (tmul_smul (z : ℂ) _ _)).trans (map_smul (K.mul e) _ _))

/-- Every unit vector over `f` has a two-sided inverse over `f⁻¹`. -/
theorem exists_unitMul_eq_unitVec {X Y : N} (f : X ⟶ Y) (a : sphere (0 : K.line f) 1) :
    ∃ b, K.unitMul (Groupoid.comp_inv f) a b = K.unitVec X ∧
      K.unitMul (Groupoid.inv_comp f) b a = K.unitVec Y := by
  have hinj : ∀ {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
      {a : K.line f}, ‖a‖ = 1 → Function.Injective fun b : K.line g => K.mul e (a ⊗ₜ b) := by
    intro _ _ _ _ _ _ e a ha b b' hb
    have h0 : ‖K.mul e (a ⊗ₜ (b - b'))‖ = 0 := by
      rw [tmul_sub, map_sub]
      exact norm_eq_zero.2 (sub_eq_zero.2 hb)
    rw [K.norm_mul, ha, one_mul] at h0
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hu : ‖K.unit X‖ = 1 := mem_sphere_zero_iff_norm.1 (K.unitVec X).2
  obtain ⟨a, ha⟩ := a
  rw [mem_sphere_zero_iff_norm] at ha
  let φ : K.line (Groupoid.inv f) →ₗ[ℂ] K.line (𝟙 X) :=
    (K.mul (Groupoid.comp_inv f)).toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ a
  have : FiniteDimensional ℂ (K.line (Groupoid.inv f)) :=
    Module.finite_of_finrank_eq_succ (K.line _).finrank_eq_one
  have : FiniteDimensional ℂ (K.line (𝟙 X)) :=
    Module.finite_of_finrank_eq_succ (K.line _).finrank_eq_one
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ)
    (((K.line _).finrank_eq_one).trans (K.line _).finrank_eq_one.symm)).1
    (hinj (Groupoid.comp_inv f) ha) (K.unit X)
  change K.mul (Groupoid.comp_inv f) (a ⊗ₜ b) = K.unit X at hb
  have hb1 : ‖b‖ = 1 := by
    rw [← hu, ← hb, K.norm_mul, ha, one_mul]
  refine ⟨⟨b, mem_sphere_zero_iff_norm.2 hb1⟩, Subtype.ext hb, Subtype.ext ?_⟩
  apply hinj (Category.comp_id f) ha
  change K.mul _ (a ⊗ₜ K.mul _ (b ⊗ₜ a)) = K.mul _ (a ⊗ₜ K.unit Y)
  rw [K.mul_unit_right, ← K.mul_assoc (Groupoid.comp_inv f) _ (Category.id_comp f), hb,
    K.mul_unit_left]

def UnitVectors (_K : MultiplicativeLineBundle.{u₂, v₂, w} N) : Type u₂ := N

variable {K} in
def UnitVectors.as (X : UnitVectors K) : N := X

instance category : Category (UnitVectors K) where
  Hom X Y := Σ f : X.as ⟶ Y.as, sphere (0 : K.line f) 1
  id X := ⟨𝟙 X.as, K.unitVec X.as⟩
  comp a b := ⟨a.1 ≫ b.1, K.unitMul rfl a.2 b.2⟩
  id_comp a := (K.mk_unitMul (Category.id_comp a.1) _ _).trans
    (congrArg (Sigma.mk a.1) (K.unitMul_unitVec_left a.1 a.2))
  comp_id a := (K.mk_unitMul (Category.comp_id a.1) _ _).trans
    (congrArg (Sigma.mk a.1) (K.unitMul_unitVec_right a.1 a.2))
  assoc a b c := (K.mk_unitMul (Category.assoc a.1 b.1 c.1) _ _).trans
    (congrArg (Sigma.mk _) (K.unitMul_assoc a.1 b.1 c.1 a.2 b.2 c.2))

/-- Every morphism of the category of unit vectors is invertible. -/
theorem isIso_unitVectors {X Y : UnitVectors K} (a : X ⟶ Y) : IsIso a := by
  obtain ⟨b, hb, hb'⟩ := K.exists_unitMul_eq_unitVec a.1 a.2
  exact ⟨⟨⟨Groupoid.inv a.1, b⟩,
    (K.mk_unitMul (Groupoid.comp_inv a.1) _ _).trans (congrArg (Sigma.mk _) hb),
    (K.mk_unitMul (Groupoid.inv_comp a.1) _ _).trans (congrArg (Sigma.mk _) hb')⟩⟩

instance groupoid : Groupoid (UnitVectors K) :=
  Groupoid.ofIsIso fun a => K.isIso_unitVectors a

/-- Composing with a multiple of the identity on the left multiplies a morphism by the scalar. -/
theorem circleSmul_unitVec_comp {X Y : UnitVectors K} (z : Circle) (a : X ⟶ Y) :
    (⟨𝟙 X.as, circleSmul z (K.unitVec X.as)⟩ : X ⟶ X) ≫ a = ⟨a.1, circleSmul z a.2⟩ :=
  (K.mk_unitMul (Category.id_comp a.1) _ _).trans (congrArg (Sigma.mk a.1)
    ((K.unitMul_circleSmul_left _ z _ _).trans
      (congrArg (circleSmul z) (K.unitMul_unitVec_left a.1 a.2))))

/-- Composing with a multiple of the identity on the right multiplies a morphism by the scalar. -/
theorem comp_circleSmul_unitVec {X Y : UnitVectors K} (z : Circle) (a : X ⟶ Y) :
    a ≫ (⟨𝟙 Y.as, circleSmul z (K.unitVec Y.as)⟩ : Y ⟶ Y) = ⟨a.1, circleSmul z a.2⟩ :=
  (K.mk_unitMul (Category.comp_id a.1) _ _).trans (congrArg (Sigma.mk a.1)
    ((K.unitMul_circleSmul_right _ z _ _).trans
      (congrArg (circleSmul z) (K.unitMul_unitVec_right a.1 a.2))))

def proj : UnitVectors K ⥤ N where
  obj X := X.as
  map a := a.1
  map_id _ := rfl
  map_comp _ _ := rfl

def unitExtension : K.proj.GroupoidCentralExtension Circle where
  act X :=
    { toFun z := ⟨𝟙 X.as, circleSmul z (K.unitVec X.as)⟩
      map_one' := congrArg (Sigma.mk _) (circleSmul_one _)
      map_mul' z z' := (congrArg (Sigma.mk (β := fun k => sphere (0 : K.line k) 1) (𝟙 X.as))
        (circleSmul_mul z z' (K.unitVec X.as))).trans
        (K.circleSmul_unitVec_comp z ⟨𝟙 X.as, circleSmul z' (K.unitVec X.as)⟩).symm }
  act_comm z f := (K.circleSmul_unitVec_comp z f).trans (K.comp_circleSmul_unitVec z f).symm
  map_act _ _ := rfl
  bijective_obj := ⟨fun _ _ h => h, fun X => ⟨X, rfl⟩⟩
  map_surjective {X Y} f := by
    have : Nontrivial (K.line f) := Module.nontrivial_of_finrank_eq_succ (K.line f).finrank_eq_one
    obtain ⟨a, ha⟩ := exists_norm_eq (K.line f) zero_le_one
    exact ⟨⟨f, a, mem_sphere_zero_iff_norm.2 ha⟩, rfl⟩
  exists_act {X Y} f g h := by
    obtain ⟨k, a⟩ := f
    obtain ⟨k', b⟩ := g
    change k = k' at h
    subst h
    obtain ⟨z, hz⟩ := exists_circleSmul_eq a b
    exact ⟨z, (congrArg (Sigma.mk k) hz).trans (K.circleSmul_unitVec_comp z ⟨k, a⟩).symm⟩
  act_comp_eq z f h :=
    eq_one_of_circleSmul_eq (sigma_mk_injective (β := fun k => sphere (0 : K.line k) 1) (i := f.1)
      ((K.circleSmul_unitVec_comp z f).symm.trans h))

end MultiplicativeLineBundle

end CategoryTheory.Groupoid

namespace GroupExtension

variable {N E G : Type*} [Group N] [Group E] [Group G]

/-- The extension `S` of `G` by `N` is central: the image of `N` lies in the centre of `E`. -/
def IsCentral (S : GroupExtension N E G) : Prop :=
  S.inl.range ≤ Subgroup.center E

/-- The cocycle `c (g, h) = σ (g h) σ(h)⁻¹ σ(g)⁻¹` of a section `σ` of a central extension, with the
sign of equation (3.15) of Freed and Quinn, *Chern-Simons theory with finite gauge group*. It is the
inverse of the factor set `f` with `σ(g) σ(h) = f (g, h) σ (g h)`, which other authors use. -/
def Section.centralCocycle {S : GroupExtension N E G} (σ : S.Section) (p : G × G) : N :=
  (MonoidHom.ofInjective S.inl_injective).symm
    ⟨σ (p.1 * p.2) * (σ p.2)⁻¹ * (σ p.1)⁻¹, by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      simp only [map_mul, Section.rightHom_section, map_inv, mul_inv_cancel_right, mul_inv_cancel]⟩

end GroupExtension

namespace CategoryTheory.Functor

def invariantL2Sections {C : Type u} [Category.{v} C] (L : C ⥤ MetrizedLine.{w}) :
    Submodule ℂ (∀ X, L.obj X) where
  carrier := {s | (∀ ⦃X X' : C⦄ (f : X ⟶ X'),
      (show L.obj X ≃ₗᵢ[ℂ] L.obj X' from L.map f) (s X) = s X') ∧
    Summable fun c : _root_.Quotient (isIsomorphicSetoid C) =>
      (isoClassMass c).toReal * ‖s c.out‖ ^ 2}
  add_mem' {s s'} hs hs' := by
    refine ⟨fun X X' f => (_root_.map_add (show L.obj X ≃ₗᵢ[ℂ] L.obj X' from L.map f) _ _).trans
      (congrArg₂ (· + ·) (hs.1 f) (hs'.1 f)), ?_⟩
    refine Summable.of_nonneg_of_le (fun c => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (fun c => ?_) ((hs.2.add hs'.2).mul_left 2)
    have h : ‖s c.out + s' c.out‖ ^ 2 ≤ 2 * (‖s c.out‖ ^ 2 + ‖s' c.out‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left h (ENNReal.toReal_nonneg (a := isoClassMass c))]
  zero_mem' := ⟨fun _ _ _ => _root_.map_zero _, by
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, summable_zero]⟩
  smul_mem' a s hs := by
    refine ⟨fun X X' f => (_root_.map_smul (show L.obj X ≃ₗᵢ[ℂ] L.obj X' from L.map f) a _).trans
      (congrArg (a • ·) (hs.1 f)), ?_⟩
    simpa only [Pi.smul_apply, norm_smul, mul_pow, mul_left_comm] using hs.2.mul_left (‖a‖ ^ 2)

end CategoryTheory.Functor
