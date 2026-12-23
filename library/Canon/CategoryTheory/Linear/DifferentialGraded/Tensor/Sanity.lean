import Canon.CategoryTheory.Linear.DifferentialGraded.Tensor
import Canon.CategoryTheory.Linear.DifferentialGraded.Simpson.Sanity

namespace CategoryTheory

open DGCategory TensorProduct

section General

variable {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [DGCategory k C]

/-- Super interchange law: for `a ∈ Hom^i`, `b ∈ Hom^j`,
`(a ⊗ 𝟙) ≫ (𝟙 ⊗ b) = (-1)^{ij} (a ⊗ b)`. -/
theorem DGTensorConstraints.tensorHom_whisker_exchange (T : DGTensorConstraints k C)
    {U U' V V' : C} {i j : ℕ} {a : U ⟶ U'} {b : V ⟶ V'} (ha : a ∈ homDeg U U' i)
    (hb : b ∈ homDeg V V' j) :
    T.tensorHom (a ⊗ₜ[k] 𝟙 V) ≫ T.tensorHom (𝟙 U' ⊗ₜ[k] b) =
      (-1 : k) ^ (i * j) • T.tensorHom (a ⊗ₜ[k] b) := by
  rw [← T.tensorHom_comp, extTensorComp_tmul _ _ ha hb, map_smul, Category.comp_id,
    Category.id_comp]

/-- The Koszul swap on homogeneous tensors: `a ⊠ b ↦ (-1)^{|a||b|} b ⊠ a`. -/
theorem DGCategory.extTensorSwap_tmul {U U' V V' : C} {i j : ℕ} {a : U ⟶ V} {b : U' ⟶ V'}
    (ha : a ∈ homDeg U V i) (hb : b ∈ homDeg U' V' j) :
    extTensorSwap U U' V V' (a ⊗ₜ[k] b) = (-1 : k) ^ (i * j) • (b ⊗ₜ[k] a) := by
  rcases Nat.even_or_odd i with hi | hi
  · simp [extTensorSwap, gradedScale_of_mem _ ha, hi, Even.mul_right hi j]
  · simp [extTensorSwap, gradedScale_of_mem _ ha, gradedScale_of_mem _ hb,
      Nat.not_even_iff_odd.2 hi, pow_mul, Odd.neg_one_pow hi, TensorProduct.smul_tmul']

/-- Koszul naturality of `φ` on homogeneous morphisms:
`(a ⊗ b) ≫ φ = (-1)^{|a||b|} φ ≫ (b ⊗ a)`. -/
theorem DGTensorConstraints.comm_naturality_of_mem (T : DGTensorConstraints k C)
    {U U' V V' : C} {i j : ℕ} {a : U ⟶ V} {b : U' ⟶ V'} (ha : a ∈ homDeg U V i)
    (hb : b ∈ homDeg U' V' j) :
    T.tensorHom (a ⊗ₜ[k] b) ≫ (T.comm V V').hom =
      (-1 : k) ^ (i * j) • ((T.comm U U').hom ≫ T.tensorHom (b ⊗ₜ[k] a)) := by
  rw [T.comm_naturality, extTensorSwap_tmul ha hb, map_smul, Linear.comp_smul]

/-- Symmetry: the commutativity constraint is its own inverse, `φ_{U,V}⁻¹ = φ_{V,U}`. -/
theorem DGTensorConstraints.CoherenceAxioms.comm_inv {T : DGTensorConstraints k C}
    (h : T.CoherenceAxioms) (U V : C) : (T.comm U V).inv = (T.comm V U).hom :=
  ((Iso.hom_comp_eq_id _).1 (h.symmetry U V)).symm

/-- In a d.g.t.c. the commutativity constraint is its own inverse: `φ_{U,V}⁻¹ = φ_{V,U}`. -/
theorem DGTensorCategory.comm_inv [T : DGTensorCategory k C] (U V : C) :
    (T.comm U V).inv = (T.comm V U).hom :=
  T.coherence.comm_inv U V

/-- `λ_{1 ⊗ U} = 𝟙 ⊗ λ_U` (from naturality of `λ` at `λ_U`). -/
theorem DGTensorConstraints.Unit.leftUnitor_tensor {T : DGTensorConstraints k C}
    (e : T.Unit) (U : C) :
    T.tensorHom (𝟙 e.obj ⊗ₜ[k] (e.leftUnitor U).hom) = (e.leftUnitor (T.tensorObj e.obj U)).hom :=
  (cancel_mono (e.leftUnitor U).hom).1 (e.leftUnitor_naturality _)

variable (k C) in
/-- The identity functor of a d.g.t.c., with `τ = 𝟙` and `F(1) ≅ 1` the identity, is a tensor
functor. -/
def DGTensorFunctor.identity [T : DGTensorCategory k C] : DGTensorFunctor k C C where
  toDGFunctor := DGFunctor.identity k C
  tensorIso _ _ := Iso.refl _
  tensorIso_mem _ _ := Submodule.mem_inf.2 ⟨id_mem _, LinearMap.mem_ker.2 (d_id _)⟩
  tensorIso_naturality _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  map_assoc U V W := by
    change (T.assoc U V W).hom ≫ 𝟙 _ ≫ T.tensorHom (𝟙 U ⊗ₜ[k] 𝟙 (T.tensorObj V W)) =
      𝟙 _ ≫ T.tensorHom (𝟙 (T.tensorObj U V) ⊗ₜ[k] 𝟙 W) ≫ (T.assoc U V W).hom
    simp only [T.tensorHom_id, Category.id_comp, Category.comp_id]
  map_comm _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  unitIso := Iso.refl _
  unitIso_mem := Submodule.mem_inf.2 ⟨id_mem _, LinearMap.mem_ker.2 (d_id _)⟩
  map_leftUnitor U := by
    change (T.unit.leftUnitor U).hom =
      𝟙 _ ≫ T.tensorHom (𝟙 T.unit.obj ⊗ₜ[k] 𝟙 U) ≫ (T.unit.leftUnitor U).hom
    simp only [T.tensorHom_id, Category.id_comp]

/-- Every d.g.t.c. has a tensor functor to itself (the identity, `τ = 𝟙`, `F(1) ≅ 1` the
identity). -/
theorem DGTensorFunctor.nonempty_self [DGTensorCategory k C] : Nonempty (DGTensorFunctor k C C) :=
  ⟨DGTensorFunctor.identity k C⟩

end General

local notation "⋆" => SingleObj.star ℚ

/-- The scalar `s` with `s² = 1` as an isomorphism `⋆ ≅ ⋆`. -/
def sIso (s : ℚ) (hs : s * s = 1) : ⋆ ≅ ⋆ where
  hom := s
  inv := s
  hom_inv_id := hs
  inv_hom_id := hs

/-- The grading of `ℚ`: concentrated in degree `0`. -/
theorem ratDeg (U V : SingleObj ℚ) (n : ℕ) : homDeg U V n = if n = 0 then ⊤ else ⊥ := rfl

/-- Every morphism of `ℚ` has degree `0`. -/
theorem ratMem0 {U V : SingleObj ℚ} (x : U ⟶ V) : x ∈ homDeg U V 0 := by
  rw [ratDeg, if_pos rfl]; exact Submodule.mem_top

/-- Every morphism of `ℚ` is a degree-`0` cycle. -/
theorem ratCycle {U V : SingleObj ℚ} (x : U ⟶ V) : x ∈ cycles 0 U V :=
  Submodule.mem_inf.2 ⟨ratMem0 x, LinearMap.mem_ker.2 rfl⟩

/-- `ℚ` with `a ⊗ b = ab`, `α = 1`, `φ = s`. -/
noncomputable def ratConstraints (s : ℚ) (hs : s * s = 1) :
    DGTensorConstraints ℚ (SingleObj ℚ) where
  tensorObj _ _ := ⋆
  tensorHom := LinearMap.mul' ℚ ℚ
  tensorHom_mem := by
    intro U U' V V' n x hx
    by_cases hn : n = 0
    · subst hn; exact ratMem0 _
    · have : x = 0 := by
        have hle : extTensorHomDeg U U' V V' n ≤ ⊥ := by
          unfold extTensorHomDeg
          refine iSup₂_le fun p hp => ?_
          rcases Nat.eq_zero_or_pos p.1 with h1 | h1
          · rw [ratDeg U' V' p.2, if_neg (by omega), Submodule.map₂_bot_right]
          · rw [ratDeg U V p.1, if_neg (by omega), Submodule.map₂_bot_left]
        exact (Submodule.mem_bot ℚ).1 (hle hx)
      subst this; rw [map_zero]; exact Submodule.zero_mem _
  tensorHom_d := by
    intro U U' V V' x
    change _ = (0 : ℚ)
    have hd : ∀ X Y : SingleObj ℚ, d (k := ℚ) X Y = 0 := fun _ _ => rfl
    have : extTensorD U U' V V' x = 0 := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a a' => simp [extTensorD, hd]
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    rw [this, map_zero]
  tensorHom_id _ _ := by
    change LinearMap.mul' ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (1 : ℚ)
    rw [LinearMap.mul'_apply, one_mul]
  tensorHom_comp := by
    intro U U' V V' W W' x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', Preadditive.add_comp]
    | tmul b b' =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy', Preadditive.comp_add]
      | tmul a a' =>
        rw [extTensorComp_tmul _ _ (ratMem0 b) (ratMem0 a')]
        change LinearMap.mul' ℚ ℚ ((-1 : ℚ) ^ (0 * 0) •
            ((@id ℚ a * @id ℚ b) ⊗ₜ[ℚ] (@id ℚ a' * @id ℚ b'))) =
          LinearMap.mul' ℚ ℚ (@id ℚ a ⊗ₜ[ℚ] @id ℚ a') * LinearMap.mul' ℚ ℚ (@id ℚ b ⊗ₜ[ℚ] @id ℚ b')
        simp only [LinearMap.mul'_apply, mul_zero, pow_zero, one_smul]
        ring
  assoc _ _ _ := Iso.refl _
  assoc_mem _ _ _ := ratCycle _
  assoc_naturality a b c := by
    change (1 : ℚ) * LinearMap.mul' ℚ ℚ (LinearMap.mul' ℚ ℚ (@id ℚ a ⊗ₜ[ℚ] @id ℚ b) ⊗ₜ[ℚ] @id ℚ c) =
      LinearMap.mul' ℚ ℚ (@id ℚ a ⊗ₜ[ℚ] LinearMap.mul' ℚ ℚ (@id ℚ b ⊗ₜ[ℚ] @id ℚ c)) * 1
    simp only [LinearMap.mul'_apply]
    ring
  comm _ _ := sIso s hs
  comm_mem _ _ := ratCycle _
  comm_naturality := by
    intro U U' V V' x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx', Preadditive.add_comp, Preadditive.comp_add]
    | tmul a b =>
      rw [extTensorSwap_tmul (ratMem0 a) (ratMem0 b)]
      change s * LinearMap.mul' ℚ ℚ (@id ℚ a ⊗ₜ[ℚ] @id ℚ b) =
        LinearMap.mul' ℚ ℚ ((-1 : ℚ) ^ (0 * 0) • (@id ℚ b ⊗ₜ[ℚ] @id ℚ a)) * s
      simp only [LinearMap.mul'_apply, mul_zero, pow_zero, one_smul]
      ring

/-- Agreement: with `φ = 1` the canonical axioms hold. -/
theorem ratConstraints_one_coherence : (ratConstraints 1 (by norm_num)).CoherenceAxioms where
  pentagon _ _ _ _ := by
    change LinearMap.mul' ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) * 1 *
      LinearMap.mul' ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (1 : ℚ) * 1
    simp [LinearMap.mul'_apply]
  hexagon _ _ _ := by
    change (1 : ℚ) * 1 * 1 = LinearMap.mul' ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) * 1 *
      LinearMap.mul' ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
    simp [LinearMap.mul'_apply]
  symmetry _ _ := (sIso 1 (by norm_num)).hom_inv_id

/-- Non-instance: the sign-twisted constraint `φ = -1` (natural, Koszul-signed, with `φ² = 1`)
violates the hexagon. -/
theorem ratConstraints_neg_one_not_coherence :
    ¬ (ratConstraints (-1) (by norm_num)).CoherenceAxioms := by
  intro h
  have := h.hexagon ⋆ ⋆ ⋆
  change (1 : ℚ) * (-1) * 1 = LinearMap.mul' ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (-1 : ℚ)) * 1 *
    LinearMap.mul' ℚ ℚ ((-1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) at this
  norm_num [LinearMap.mul'_apply] at this

/-- Non-instance: the sign-twisted constraint `φ = -1` admits no unit object (the triangle
forces `λ = -λ`, so `λ = 0` is not invertible). -/
theorem ratConstraints_neg_one_isEmpty_unit :
    IsEmpty (ratConstraints (-1) (by norm_num)).Unit := by
  refine ⟨fun e => ?_⟩
  have hi : @id ℚ (e.leftUnitor ⋆).inv * @id ℚ (e.leftUnitor ⋆).hom = 1 :=
    (e.leftUnitor ⋆).hom_inv_id
  have ht := e.triangle ⋆ ⋆
  change LinearMap.mul' ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] @id ℚ (e.leftUnitor ⋆).hom) * 1 =
    LinearMap.mul' ℚ ℚ ((@id ℚ (e.leftUnitor ⋆).hom * (-1)) ⊗ₜ[ℚ] (1 : ℚ)) at ht
  simp only [LinearMap.mul'_apply] at ht
  have h0 : @id ℚ (e.leftUnitor ⋆).hom = 0 := by linarith
  rw [h0, mul_zero] at hi
  exact zero_ne_one hi

/-- The unit object `⋆` of `ℚ` with `φ = 1`, `λ = 1`. -/
noncomputable def ratUnit : (ratConstraints 1 (by norm_num)).Unit where
  obj := ⋆
  leftUnitor _ := Iso.refl _
  leftUnitor_mem _ := ratCycle _
  leftUnitor_naturality a := by
    change (1 : ℚ) * LinearMap.mul' ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] @id ℚ a) = @id ℚ a * 1
    simp [LinearMap.mul'_apply]
  triangle _ _ := by
    change LinearMap.mul' ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) * 1 =
      LinearMap.mul' ℚ ℚ (((1 : ℚ) * 1) ⊗ₜ[ℚ] (1 : ℚ))
    simp [LinearMap.mul'_apply]

/-- `ℚ` concentrated in degree `0`, `a ⊗ b = ab`, trivial constraints: the unit of `Vect_ℚ` as
a d.g.t.c.. -/
noncomputable instance ratDGTensorCategory : DGTensorCategory ℚ (SingleObj ℚ) where
  toDGTensorConstraints := ratConstraints 1 (by norm_num)
  coherence := ratConstraints_one_coherence
  unit := ratUnit

/-- Agreement: `ℚ` (one object, degree `0`, `d = 0`) with multiplication and trivial
constraints is a d.g.t.c. -/
theorem rat_nonempty_dgTensorCategory : Nonempty (DGTensorCategory ℚ (SingleObj ℚ)) :=
  ⟨ratDGTensorCategory⟩

/-- Degenerate: the empty d.g.c. carries no d.g.t.c. structure (a unit object is required). -/
theorem empty_isEmpty_dgTensorCategory : IsEmpty (DGTensorCategory ℚ (Discrete PEmpty.{1})) :=
  ⟨fun T => T.unit.obj.as.elim⟩

/-- Non-instance: a tensor functor `ℚ → ℚ` that is the identity on morphisms with `τ = 1` has
`F(1) ≅ 1` equal to `1` (so `F(1) ≅ 1` given by `2` is part of no tensor functor). -/
theorem ratTensorFunctor_unitIso_eq_one
    (F : DGTensorFunctor ℚ (SingleObj ℚ) (SingleObj ℚ))
    (hF : ∀ f : ⋆ ⟶ ⋆, F.map f = f) (hτ : @id ℚ (F.tensorIso ⋆ ⋆).hom = 1) :
    @id ℚ F.unitIso.hom = 1 := by
  have h := F.map_leftUnitor ⋆
  have h1 := hF (𝟙 ⋆)
  change F.map (𝟙 ⋆) = _ at h
  rw [h1] at h
  change (1 : ℚ) = 1 * LinearMap.mul' ℚ ℚ (@id ℚ F.unitIso.hom ⊗ₜ[ℚ] (1 : ℚ)) *
    @id ℚ (F.tensorIso ⋆ ⋆).hom at h
  rw [hτ] at h
  simp only [LinearMap.mul'_apply] at h
  linarith

end CategoryTheory
