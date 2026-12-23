/-
Left modules over a dg symmetric monoidal category are monoidal functors to complexes.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Module
import Canon.Lemmas.CategoryTheory.Linear.ComplexDG

/-!
# Modules as functors to the dg category of complexes

* `CategoryTheory.DGSymmetricMonoidalCategory.LeftModule.equivFunctor`: the left modules over a dg
  symmetric monoidal category `A` are the monoidal dg functors from `A` to complexes.
* `CategoryTheory.DGSymmetricMonoidalCategory.LeftModule.homEquiv`: their morphisms are the monoidal
  natural transformations.
-/

universe w v v₁ u₁

noncomputable section

namespace CategoryTheory.DGSymmetricMonoidalCategory.LeftModule

open ChainFactorization.DerivedExtension ChainFactorization.DerivedExtension.GComplex
open ChainDGCategory ComplexDG
open scoped TensorProduct

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

section

variable (M : LeftModule.{w, v₁, u₁, v} R A)

/-- The complex at an object. -/
abbrev complex (a : A) : GComplex.{w, v} R := GComplex.ofFamily M.toComplexFamily a

theorem act_mem_homSub {a a' : A} {p : ℤ} {φ : a ⟶ a'} (hφ : φ ∈ homDeg a a' p) :
    M.act φ ∈ homSub (M.complex a) (M.complex a') p := fun _ _ hx => M.act_mem hφ hx

theorem act_mem_hom {a a' : A} (φ : a ⟶ a') : M.act φ ∈ hom (M.complex a) (M.complex a') := by
  refine DirectSum.Decomposition.inductionOn (homDeg a a') ?_ (fun m => ?_) (fun f g hf hg => ?_) φ
  · rw [map_zero]
    exact zero_mem _
  · exact homSub_le_hom _ (M.act_mem_homSub m.2)
  · rw [map_add]
    exact add_mem hf hg

theorem act_d {a a' : A} (φ : a ⟶ a') :
    M.act (ChainDGCategory.d a a' φ) = diff (X := M.complex a) (Y := M.complex a') (M.act φ) := by
  refine DirectSum.Decomposition.inductionOn (homDeg a a') ?_ (fun {n} m => ?_)
    (fun f g hf hg => ?_) φ
  · simp
  · refine LinearMap.ext fun x => ?_
    rw [diff_apply (M.act_mem_homSub m.2)]
    refine (sub_eq_of_eq_add ?_).symm
    rw [← negOnePow_smul]
    exact M.d_act x m.2
  · rw [map_add, map_add, hf, hg, map_add, map_add]

theorem μ_mem_homSub (a a' : A) : M.μ a a' ∈
    homSub ((M.complex a).tensor (M.complex a')) (M.complex (tensorObj a a')) 0 :=
  mem_homSub_tensor fun p q x y hx hy => by
    rw [add_zero]
    exact M.μ_mem hx hy

theorem diff_μ (a a' : A) : diff (X := (M.complex a).tensor (M.complex a'))
    (Y := M.complex (tensorObj a a')) (M.μ a a') = 0 :=
  diff_eq_zero (M.μ_mem_homSub a a') (tensor_ext (X := M.complex a) (Y := M.complex a')
    fun p x hx y => by
      refine (M.d_μ y hx).trans ?_
      rw [negOnePow_smul (R := R), ← map_smul, ← map_add]
      exact congrArg (M.μ a a') (tensorDiff_tmul (M.complex a) (M.complex a') hx y).symm)

theorem μ_natural {a b a' b' : A} (φ : a ⟶ b) (ψ : a' ⟶ b') :
    M.μ b b' ∘ₗ tensorMap (X := M.complex a) (X' := M.complex b) (Y := M.complex a')
      (Y' := M.complex b') (M.act φ) (M.act ψ) = M.act (tensorHom φ ψ) ∘ₗ M.μ a a' := by
  refine DirectSum.Decomposition.inductionOn (homDeg a' b') ?_ (fun {q} m => ?_)
    (fun f g hf hg => ?_) ψ
  · simp
  · refine tensor_ext (X := M.complex a) (Y := M.complex a') fun p x hx y => ?_
    refine (congrArg (M.μ b b') (tensorMap_tmul _ (M.act_mem_homSub m.2) hx y)).trans ?_
    rw [map_smul]
    refine (congrArg (koszul R (q * p) • ·) (M.μ_act φ y hx m.2)).trans ?_
    rw [negOnePow_smul (R := R), smul_smul, mul_comm q p, koszul_self, one_smul]
    rfl
  · rw [map_add, map_add, LinearMap.comp_add, hf, hg, map_add, map_add, LinearMap.add_comp]

theorem μ_associativity (a a' a'' : A) :
    M.act (associator a a' a'').hom ∘ₗ M.μ (tensorObj a a') a'' ∘ₗ
        tensorMap (X := (M.complex a).tensor (M.complex a')) (X' := M.complex (tensorObj a a'))
          (Y := M.complex a'') (Y' := M.complex a'') (M.μ a a') LinearMap.id =
      M.μ a (tensorObj a' a'') ∘ₗ
        tensorMap (X := M.complex a) (X' := M.complex a)
          (Y := (M.complex a').tensor (M.complex a'')) (Y' := M.complex (tensorObj a' a''))
          LinearMap.id (M.μ a' a'') ∘ₗ
        (assoc (M.complex a) (M.complex a') (M.complex a'')).toLinearMap := by
  rw [tensorMap_of_mem_zero _ id_mem_homSub, tensorMap_of_mem_zero _ (M.μ_mem_homSub a' a'')]
  exact TensorProduct.ext_threefold fun x y z => M.μ_assoc x y z

theorem μ_symmetry (a a' : A) : M.μ a' a ∘ₗ exchange (M.complex a) (M.complex a') =
    M.act (braiding a a').hom ∘ₗ M.μ a a' :=
  TensorProduct.ext ((M.complex a).hom_ext fun p x hx => (M.complex a').hom_ext fun q y hy => by
    refine Eq.trans ?_ (M.μ_braiding hx hy).symm
    rw [negOnePow_smul (R := R), ← map_smul]
    exact congrArg (M.μ a' a) (exchange_tmul hx hy))

/-- The monoidal functor to complexes that a left module is. -/
def toFunctor : DGSymmetricMonoidalFunctor R A (ComplexDG.{w, v} R) where
  obj a := ⟨M.complex a⟩
  map φ := ⟨M.act φ, M.act_mem_hom φ⟩
  map_id _ := Subtype.ext (LinearMap.ext M.act_id)
  map_comp φ ψ := Subtype.ext (LinearMap.ext (M.act_comp φ ψ))
  map_add φ ψ := Subtype.ext (map_add M.act φ ψ)
  map_smul c φ := Subtype.ext (map_smul M.act c φ)
  map_mem := M.act_mem_homSub
  map_d φ := Subtype.ext (M.act_d φ)
  μ a a' := ⟨M.μ a a', homSub_le_hom 0 (M.μ_mem_homSub a a')⟩
  μ_mem a a' := ⟨M.μ_mem_homSub a a', Subtype.ext (M.diff_μ a a')⟩
  μ_natural φ ψ := Subtype.ext (M.μ_natural φ ψ)
  associativity a a' a'' := Subtype.ext (M.μ_associativity a a' a'')
  symmetry a a' := Subtype.ext (M.μ_symmetry a a')

end

section

variable (F : DGSymmetricMonoidalFunctor R A (ComplexDG.{w, v} R))

/-- The left module that a monoidal functor to complexes is. -/
def ofFunctor : LeftModule.{w, v₁, u₁, v} R A where
  obj a := (F.obj a).toGComplex.carrier
  deg a := (F.obj a).toGComplex.deg
  decomposition a := (F.obj a).toGComplex.decomposition
  d a := (F.obj a).toGComplex.d
  d_mem := (F.obj _).toGComplex.d_mem
  d_d := (F.obj _).toGComplex.d_d
  act {a a'} :=
    { toFun φ := (F.map φ).1
      map_add' φ ψ := congrArg Subtype.val (F.map_add φ ψ)
      map_smul' c φ := congrArg Subtype.val (F.map_smul c φ) }
  act_mem hφ hx := F.map_mem hφ _ _ hx
  d_act {a a' p φ} x hφ := by
    have h : (F.map (ChainDGCategory.d a a' φ)).1 x = _ :=
      (LinearMap.congr_fun (congrArg Subtype.val (F.map_d φ)) x).trans
        (diff_apply (F.map_mem hφ) x)
    rw [negOnePow_smul (R := R)]
    exact (sub_eq_iff_eq_add.1 h.symm)
  act_id {a} x := LinearMap.congr_fun (congrArg Subtype.val (F.map_id a)) x
  act_comp φ ψ x := LinearMap.congr_fun (congrArg Subtype.val (F.map_comp φ ψ)) x
  μ a a' := (F.μ a a').1
  μ_mem {a a' p q x y} hx hy := by
    have h := (F.μ_mem a a').1 (p + q) (x ⊗ₜ[R] y) (tmul_mem _ _ hx hy rfl)
    rwa [add_zero] at h
  d_μ {a a' p x} y hx := by
    have h := (diff_apply (F.μ_mem a a').1 (x ⊗ₜ[R] y)).symm.trans
      (LinearMap.congr_fun (congrArg Subtype.val (F.μ_mem a a').2) (x ⊗ₜ[R] y))
    rw [negOnePow_smul (R := R), ← map_smul, ← map_add]
    refine (sub_eq_zero.1 h).trans ?_
    simp only [koszul, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    exact congrArg (F.μ a a').1 (tensorDiff_tmul _ _ hx y)
  μ_act {a b a' b' p q} φ {ψ x} y hx hψ := by
    have h := LinearMap.congr_fun (congrArg Subtype.val (F.μ_natural φ ψ)) (x ⊗ₜ[R] y)
    have h' := (congrArg (F.μ b b').1 (tensorMap_tmul (F.map φ).1 (F.map_mem hψ) hx y)).symm.trans h
    rw [map_smul] at h'
    rw [negOnePow_smul (R := R), mul_comm p q]
    refine Eq.trans ?_ (congrArg (koszul R (q * p) • ·) h')
    rw [smul_smul, koszul_self, one_smul]
    rfl
  μ_assoc {a a' a''} x y z := by
    have h := LinearMap.congr_fun (congrArg Subtype.val (F.associativity a a' a''))
      ((x ⊗ₜ[R] y) ⊗ₜ[R] z)
    have h₁ := LinearMap.congr_fun (tensorMap_of_mem_zero (F.μ a a').1
      (id_mem_homSub (X := (F.obj a'').toGComplex))) ((x ⊗ₜ[R] y) ⊗ₜ[R] z)
    have h₂ := LinearMap.congr_fun (tensorMap_of_mem_zero
      (LinearMap.id (M := (F.obj a).toGComplex.carrier)) (F.μ_mem a' a'').1)
        (x ⊗ₜ[R] (y ⊗ₜ[R] z))
    exact (congrArg (fun t => (F.map (associator a a' a'').hom).1 ((F.μ _ a'').1 t)) h₁).symm.trans
      (h.trans (congrArg (F.μ a _).1 h₂))
  μ_braiding {a a' p q x y} hx hy := by
    have h := LinearMap.congr_fun (congrArg Subtype.val (F.symmetry a a')) (x ⊗ₜ[R] y)
    rw [negOnePow_smul (R := R), ← map_smul]
    exact h.symm.trans (congrArg (F.μ a' a).1 (exchange_tmul hx hy))

end

/-- A left module over a dg symmetric monoidal category `A` is a monoidal dg functor from `A` to the
dg symmetric monoidal category of complexes. -/
def equivFunctor : LeftModule.{w, v₁, u₁, v} R A ≃
    DGSymmetricMonoidalFunctor R A (ComplexDG.{w, v} R) where
  toFun := toFunctor
  invFun := ofFunctor
  left_inv _ := rfl
  right_inv _ := rfl

/-- The morphisms of left modules are the monoidal natural transformations. -/
def homEquiv (M N : LeftModule.{w, v₁, u₁, v} R A) :
    (M ⟶ N) ≃ DGSymmetricMonoidalNatTrans M.toFunctor N.toFunctor where
  toFun α :=
    have h (a : A) : α.app a ∈ homSub (M.complex a) (N.complex a) 0 := fun p x hx =>
      (add_zero p).symm ▸ α.app_mem hx
    { app a := ⟨α.app a, homSub_le_hom 0 (h a)⟩
      app_mem a := ⟨h a, Subtype.ext (diff_eq_zero (h a) (LinearMap.ext fun x => (α.d_app x).symm))⟩
      naturality φ := Subtype.ext (LinearMap.ext (α.app_act φ))
      app_μ a a' := Subtype.ext (TensorProduct.ext' fun x y => by
        have h := LinearMap.congr_fun (tensorMap_of_mem_zero (X := M.complex a)
          (X' := N.complex a) (α.app a) (h a')) (x ⊗ₜ[R] y)
        exact (α.app_μ x y).trans (congrArg (N.μ a a') h.symm)) }
  invFun β :=
    { app a := (β.app a).1
      app_mem {a p x} hx := by
        have h := (β.app_mem a).1 p x hx
        rwa [add_zero] at h
      d_app {a} x := by
        have h := (diff_apply (β.app_mem a).1 x).symm.trans
          (LinearMap.congr_fun (congrArg Subtype.val (β.app_mem a).2) x)
        rw [koszul, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul] at h
        exact (sub_eq_zero.1 h).symm
      app_act φ x := LinearMap.congr_fun (congrArg Subtype.val (β.naturality φ)) x
      app_μ {a a'} x y := by
        have h := LinearMap.congr_fun (tensorMap_of_mem_zero (X := M.complex a)
          (X' := N.complex a) (β.app a).1 (β.app_mem a').1) (x ⊗ₜ[R] y)
        exact (LinearMap.congr_fun (congrArg Subtype.val (β.app_μ a a')) (x ⊗ₜ[R] y)).trans
          (congrArg (N.μ a a') h) }
  left_inv _ := rfl
  right_inv _ := rfl

end CategoryTheory.DGSymmetricMonoidalCategory.LeftModule
