import Canon.AlgebraicTopology.SteenrodAlgebra.Subalgebra
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Steenrod operations on a bigraded vector space

The bigraded vector spaces over `𝔽_p` form a monoidal category with a shift, which moves the first
degree. Each module `B` over the Steenrod algebra gives an object `H` of it: `𝔽_p` in bidegree
`(0, 0)` and `B` in the bidegrees `(n, 1)`. It has the homotopy of an Eilenberg–MacLane spectrum,
and the elements of the Steenrod algebra give maps `H → H⟦n⟧`.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

/-- The category of bigraded vector spaces over `𝔽_p`. -/
abbrev Bigraded (p : ℕ) [Fact p.Prime] : Type 1 :=
  GradedObjectWithShift ((1, 0) : ℤ × ℤ) (ModuleCat.{0} (ZMod p))

namespace Bigraded

variable {p : ℕ} [Fact p.Prime]

instance : MonoidalCategory (Bigraded p) :=
  GradedObject.monoidalCategory (I := ℤ × ℤ) (C := ModuleCat.{0} (ZMod p))

instance : Preadditive (Bigraded p) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f g h := GradedObject.hom_ext _ _ fun t =>
    Preadditive.add_comp _ _ _ (f t) (g t) (h t)
  comp_add _ _ _ f g h := GradedObject.hom_ext _ _ fun t =>
    Preadditive.comp_add _ _ _ (f t) (g t) (h t)

instance (n : ℤ) : (shiftFunctor (Bigraded p) n).Additive :=
  ⟨fun {_ _ _ _} => GradedObject.hom_ext _ _ fun t => by
    rw [GradedObject.shiftFunctor_map_apply]; rfl⟩

theorem add_zsmul_add_zsmul (t : ℤ × ℤ) {a b c : ℤ} (h : a + b = c) :
    t + b • ((1, 0) : ℤ × ℤ) + a • ((1, 0) : ℤ × ℤ) = t + c • ((1, 0) : ℤ × ℤ) := by
  rw [add_assoc, ← add_zsmul, add_comm b, h]

theorem add_zsmul_eq_self (t : ℤ × ℤ) {n : ℤ} (h : n = 0) : t = t + n • ((1, 0) : ℤ × ℤ) := by
  rw [h, zero_zsmul, add_zero]

theorem snd_add_zsmul (t : ℤ × ℤ) (n : ℤ) : (t + n • ((1, 0) : ℤ × ℤ)).2 = t.2 := by simp

theorem shiftFunctorAdd'_inv_app_apply (X : Bigraded p) {a b c : ℤ} (h : a + b = c) (t : ℤ × ℤ) :
    (shiftFunctorAdd' (Bigraded p) a b c h).inv.app X t =
      eqToHom (congrArg X (add_zsmul_add_zsmul t h)) := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  rfl

theorem shiftFunctorZero'_inv_app_apply (X : Bigraded p) {n : ℤ} (h : n = 0) (t : ℤ × ℤ) :
    (shiftFunctorZero' (Bigraded p) n h).inv.app X t =
      eqToHom (congrArg X (add_zsmul_eq_self t h)) := by
  subst h
  rw [shiftFunctorZero']
  simp only [eqToIso_refl, Iso.refl_trans]
  rfl

variable (p) (B : Type) [AddCommGroup B] [Module (ZMod p) B]

/-- The sum of `𝔽_p` in bidegree `(0, 0)` and of `B` in the bidegrees `(n, 1)`. -/
def em : Bigraded p := fun t =>
  ModuleCat.of (ZMod p) ((PLift (t = 0) → ZMod p) × (PLift (t.2 = 1) → B))

variable {p}

theorem eqToHom_em {t t' : ℤ × ℤ} (h : t = t')
    (x : (PLift (t = 0) → ZMod p) × (PLift (t.2 = 1) → B)) :
    (eqToHom (congrArg (em p B) h)).hom x = (fun q => x.1 ⟨h.trans q.down⟩,
      fun q => x.2 ⟨(congrArg Prod.snd h).trans q.down⟩) := by
  subst h
  rfl

/-- Two maps `H → H⟦n⟧` agree if they have the same values. -/
theorem em_hom_ext {n : ℤ} {f g : em p B ⟶ (em p B)⟦n⟧}
    (h₁ : ∀ (t : ℤ × ℤ) (x) (h : PLift (t + n • ((1, 0) : ℤ × ℤ) = 0)),
      ((f t).hom x).1 h = ((g t).hom x).1 h)
    (h₂ : ∀ (t : ℤ × ℤ) (x) (h : PLift ((t + n • ((1, 0) : ℤ × ℤ)).2 = 1)),
      ((f t).hom x).2 h = ((g t).hom x).2 h) : f = g :=
  GradedObject.hom_ext _ _ fun t => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Prod.ext (funext (h₁ t x)) (funext (h₂ t x)))

variable (p) in
/-- The generator of the unit of the tensor product. -/
def one : (𝟙_ (Bigraded p) : Bigraded p) 0 :=
  (GradedObject.Monoidal.tensorUnit₀ (I := ℤ × ℤ) (C := ModuleCat (ZMod p))).inv.hom (1 : ZMod p)

/-- Two maps from the unit agree if they have the same value on the generator. -/
theorem unit_hom_ext {X : Bigraded p} {f g : 𝟙_ (Bigraded p) ⟶ X}
    (h : (f 0).hom (one p) = (g 0).hom (one p)) : f = g := by
  refine GradedObject.hom_ext _ _ fun t => ?_
  by_cases ht : t = 0
  · subst ht
    refine (cancel_epi (GradedObject.Monoidal.tensorUnit₀ (I := ℤ × ℤ)
      (C := ModuleCat (ZMod p))).inv).1 (ModuleCat.hom_ext (LinearMap.ext_ring h))
  · exact (GradedObject.Monoidal.isInitialTensorUnitApply _ ht).hom_ext _ _

/-- The inclusion of `𝔽_p` in `H`. -/
def unit : 𝟙_ (Bigraded p) ⟶ em p B := fun t => if h : t = 0 then
  (GradedObject.singleObjApplyIsoOfEq 0 (𝟙_ (ModuleCat (ZMod p))) t h).hom ≫
    ModuleCat.ofHom (LinearMap.inl (ZMod p) _ _ ∘ₗ LinearMap.pi fun _ => LinearMap.id)
  else (GradedObject.Monoidal.isInitialTensorUnitApply t h).to _

theorem unit_one : (unit B 0).hom (one p) = (fun _ => (1 : ZMod p), 0) := by
  have h : unit B 0 = (GradedObject.Monoidal.tensorUnit₀ (I := ℤ × ℤ)
    (C := ModuleCat (ZMod p))).hom ≫ ModuleCat.ofHom (LinearMap.inl (ZMod p) _ _ ∘ₗ
      LinearMap.pi fun _ => LinearMap.id) := dif_pos rfl
  have h₁ := congrArg (fun f => (ModuleCat.Hom.hom f) (1 : ZMod p)) (Iso.inv_hom_id
    (GradedObject.Monoidal.tensorUnit₀ (I := ℤ × ℤ) (C := ModuleCat (ZMod p))))
  rw [h]
  exact congrArg (fun r : ZMod p => ((fun _ => r, 0) :
    (PLift ((0 : ℤ × ℤ) = 0) → ZMod p) × (PLift ((0 : ℤ × ℤ).2 = 1) → B))) h₁

theorem homotopy_eq_zero {k : ℤ} (hk : k ≠ 0) (f : (𝟙_ (Bigraded p))⟦k⟧ ⟶ em p B) : f = 0 := by
  refine GradedObject.hom_ext _ _ fun t => ?_
  by_cases h : t + k • ((1, 0) : ℤ × ℤ) = 0
  · have h₁ : IsEmpty (PLift (t = 0)) := ⟨fun q => hk (by simpa [q.down] using h)⟩
    have h₂ : IsEmpty (PLift (t.2 = 1)) := ⟨fun q => by
      have := congrArg Prod.snd h
      rw [snd_add_zsmul, q.down] at this
      exact one_ne_zero this⟩
    have : Subsingleton (em p B t) :=
      inferInstanceAs (Subsingleton ((PLift (t = 0) → ZMod p) × (PLift (t.2 = 1) → B)))
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)
  · exact (GradedObject.Monoidal.isInitialTensorUnitApply _ h).hom_ext _ _

theorem nsmul_unit_one (m : ℕ) : ((m • unit B : 𝟙_ (Bigraded p) ⟶ em p B) 0).hom (one p) =
    (fun _ => (m : ZMod p), 0) := by
  have h : ((m • unit B : 𝟙_ (Bigraded p) ⟶ em p B) 0).hom (one p) =
      m • (unit B 0).hom (one p) := rfl
  rw [h, unit_one]
  exact Prod.ext (funext fun _ => nsmul_one m) (smul_zero m)

theorem homotopy_zero (f : 𝟙_ (Bigraded p) ⟶ em p B) : ∃ m : ℕ, f = m • unit B := by
  refine ⟨(((f 0).hom (one p)).1 ⟨rfl⟩).val, unit_hom_ext ?_⟩
  rw [nsmul_unit_one]
  refine Prod.ext (funext fun _ => (ZMod.natCast_zmod_val _).symm) (funext fun q => ?_)
  exact absurd q.down.symm one_ne_zero

theorem p_smul_unit : (p • unit B : 𝟙_ (Bigraded p) ⟶ em p B) = 0 := by
  refine unit_hom_ext ((nsmul_unit_one B p).trans ?_)
  exact Prod.ext (funext fun _ => ZMod.natCast_self p) rfl

theorem unit_ne_zero : (unit B : 𝟙_ (Bigraded p) ⟶ em p B) ≠ 0 := fun h => by
  have h₁ := (unit_one (p := p) B).symm.trans (congrArg (fun f => (f 0).hom (one p)) h)
  exact one_ne_zero (congrFun (congrArg Prod.fst h₁) ⟨rfl⟩)

variable [Module (SteenrodAlgebra p) B] [IsScalarTower (ZMod p) (SteenrodAlgebra p) B]

/-- The map `H → H⟦n⟧` given by an element `a` of the Steenrod algebra. It is the action of `a` on
the copies of `B`. For `n = 0` it multiplies `𝔽_p` with the augmentation of `a`. -/
def operation (n : ℕ) (a : SteenrodAlgebra p) : em p B ⟶ (em p B)⟦(n : ℤ)⟧ := fun t =>
  ModuleCat.ofHom (LinearMap.prodMap
    (LinearMap.pi fun h : PLift (t + (n : ℤ) • ((1, 0) : ℤ × ℤ) = 0) => if hn : n = 0 then
      SteenrodAlgebra.augmentation p a • LinearMap.proj
        ⟨(add_zsmul_eq_self t (Nat.cast_eq_zero.2 hn)).trans h.down⟩ else 0)
    (LinearMap.pi fun h : PLift ((t + (n : ℤ) • ((1, 0) : ℤ × ℤ)).2 = 1) =>
      Algebra.lsmul (ZMod p) (ZMod p) B a ∘ₗ LinearMap.proj
        ⟨(snd_add_zsmul t n).symm.trans h.down⟩))

theorem operation_apply_fst (n : ℕ) (a : SteenrodAlgebra p) (t : ℤ × ℤ)
    (x : (PLift (t = 0) → ZMod p) × (PLift (t.2 = 1) → B))
    (h : PLift (t + (n : ℤ) • ((1, 0) : ℤ × ℤ) = 0)) :
    ((operation B n a t).hom x).1 h = if hn : n = 0 then SteenrodAlgebra.augmentation p a *
      x.1 ⟨(add_zsmul_eq_self t (Nat.cast_eq_zero.2 hn)).trans h.down⟩ else 0 := by
  by_cases hn : n = 0
  · rw [dif_pos hn]
    exact LinearMap.congr_fun (dif_pos hn) x.1
  · rw [dif_neg hn]
    exact LinearMap.congr_fun (dif_neg hn) x.1

theorem operation_apply_snd (n : ℕ) (a : SteenrodAlgebra p) (t : ℤ × ℤ)
    (x : (PLift (t = 0) → ZMod p) × (PLift (t.2 = 1) → B))
    (h : PLift ((t + (n : ℤ) • ((1, 0) : ℤ × ℤ)).2 = 1)) :
    ((operation B n a t).hom x).2 h = a • x.2 ⟨(snd_add_zsmul t n).symm.trans h.down⟩ := rfl

theorem operation_add (n : ℕ) (a b : SteenrodAlgebra p) :
    operation B n (a + b) = operation B n a + operation B n b := by
  refine em_hom_ext B (fun t x h => ?_) fun t x h => add_smul a b _
  refine (operation_apply_fst B n _ t x h).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (operation_apply_fst B n a t x h) (operation_apply_fst B n b t x h)).symm)
  split_ifs
  · rw [map_add, add_mul]
  · exact (add_zero 0).symm

theorem operation_one {n : ℕ} (hn : (n : ℤ) = 0) :
    operation B n 1 = ShiftedHom.mk₀ _ hn (𝟙 (em p B)) := by
  have hm (t : ℤ × ℤ) (x) : ((ShiftedHom.mk₀ _ hn (𝟙 (em p B)) : em p B ⟶ (em p B)⟦(n : ℤ)⟧) t).hom
      x = (eqToHom (congrArg (em p B) (add_zsmul_eq_self t hn))).hom x := by
    rw [ShiftedHom.mk₀, Category.id_comp, shiftFunctorZero'_inv_app_apply]
  have hm' (t : ℤ × ℤ) (x) := (hm t x).trans (eqToHom_em B (add_zsmul_eq_self t hn) x)
  refine em_hom_ext B (fun t x h => ?_) fun t x h => ?_
  · refine (operation_apply_fst B n _ t x h).trans (Eq.trans ?_
      (congrArg (fun y => y.1 h) (hm' t x)).symm)
    rw [dif_pos (Nat.cast_eq_zero.1 hn), map_one, one_mul]
  · exact (one_smul _ _).trans (congrArg (fun y => y.2 h) (hm' t x)).symm

theorem operation_mul {m n k : ℕ} (h : (m + n : ℤ) = k) (a b : SteenrodAlgebra p) :
    operation B k (a * b) = ShiftedHom.comp (operation B n b) (operation B m a) h := by
  have hm (t : ℤ × ℤ) (x) : ((ShiftedHom.comp (operation B n b) (operation B m a) h :
      em p B ⟶ (em p B)⟦(k : ℤ)⟧) t).hom x =
      (eqToHom (congrArg (em p B) (add_zsmul_add_zsmul t h))).hom ((operation B m a
        (t + (n : ℤ) • ((1, 0) : ℤ × ℤ))).hom ((operation B n b t).hom x)) :=
    congrArg (fun f => (ModuleCat.Hom.hom f) ((operation B m a
      (t + (n : ℤ) • ((1, 0) : ℤ × ℤ))).hom ((operation B n b t).hom x)))
      (shiftFunctorAdd'_inv_app_apply (em p B) h t)
  have hm' (t : ℤ × ℤ) (x) := (hm t x).trans (eqToHom_em B (add_zsmul_add_zsmul t h) _)
  refine em_hom_ext B (fun t x q => ?_) fun t x q => ?_
  · refine (operation_apply_fst B k _ t x q).trans (Eq.trans ?_
      (congrArg (fun y => y.1 q) (hm' t x)).symm)
    refine Eq.trans ?_ (operation_apply_fst B m a _ _ _).symm
    have hk : k = m + n := by exact_mod_cast h.symm
    by_cases hm₀ : m = 0
    · rw [dif_pos hm₀]
      refine Eq.trans ?_ (congrArg _ (operation_apply_fst B n b t x _)).symm
      by_cases hn₀ : n = 0
      · rw [dif_pos hn₀, dif_pos (by omega), map_mul, mul_assoc]
      · rw [dif_neg hn₀, dif_neg (by omega), mul_zero]
    · rw [dif_neg hm₀, dif_neg (by omega)]
  · exact (mul_smul a b _).trans (congrArg (fun y => y.2 q) (hm' t x)).symm

/-- If `B` is the Steenrod algebra itself, then different elements give different maps. -/
theorem operation_injective (n : ℕ) :
    Function.Injective (operation (p := p) (SteenrodAlgebra p) n) := fun a b h => by
  have h₁ (c : SteenrodAlgebra p) := operation_apply_snd (SteenrodAlgebra p) n c (0, 1)
    (0, fun _ => 1) ⟨snd_add_zsmul (0, 1) n⟩
  have h₂ := h₁ a
  rw [h] at h₂
  exact (mul_one a).symm.trans (h₂.symm.trans ((h₁ b).trans (mul_one b)))

end Bigraded

end ComplementaryLemmas
