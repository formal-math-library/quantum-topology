import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Pullback of discrete modules along ind-finite maps of formal schemes

For a map `f : A ⟶ B` of rings and an ideal `J` of `B`, `formalShriek f J` sends an `A`-module `M`
to the `B`-module of the `A`-linear maps `B → M` that vanish on a power of `J`. It is the pullback
`f^!` of modules along `Spf B → Spec A` when all `B / Jⁿ` are finite over `A`: the union of the
modules `Hom_A(B / Jⁿ, M)`.

## Main definitions

* `ComplementaryLemmas.formalShriek`: the functor `f^!`.
* `ComplementaryLemmas.formalShriek.compIso`: its compatibility with composition.
* `ComplementaryLemmas.formalShriek.project`: the projection map `f^! M ⊗ f^* N ⟶ f^! (M ⊗ N)`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory ChangeOfRings

namespace ComplementaryLemmas

variable {A B C : CommRingCat.{u}}

/-- The `A`-linear maps `B → M` that vanish on a power of the ideal `J`, as a `B`-submodule of
`Hom_A(B, M)`. -/
def nilpotentHoms (f : A ⟶ B) (J : Ideal B) (M : ModuleCat.{u} A) :
    Submodule B ((ModuleCat.coextendScalars f.hom).obj M) where
  carrier := {φ | ∃ n, ∀ b ∈ J ^ n, φ b = 0}
  add_mem' {φ ψ} := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, fun b hb => by
    have h1 : φ b = 0 := hm b (Ideal.pow_le_pow_right (Nat.le_add_right m n) hb)
    have h2 : ψ b = 0 := hn b (Ideal.pow_le_pow_right (Nat.le_add_left n m) hb)
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)⟩
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  smul_mem' c _ := fun ⟨n, hn⟩ => ⟨n, fun b hb => hn (b * c) (Ideal.mul_mem_right _ _ hb)⟩

/-- The pullback `f^!` of modules along an ind-finite map `Spf B → Spec A`, where `B` carries the
`J`-adic topology: `f^! M` consists of the `A`-linear maps `B → M` that vanish on a power of `J`. -/
def formalShriek (f : A ⟶ B) (J : Ideal B) : ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj M := ModuleCat.of B (nilpotentHoms f J M)
  map g := ModuleCat.ofHom (((ModuleCat.coextendScalars f.hom).map g).hom.restrict
    fun _ ⟨n, hn⟩ => ⟨n, fun b hb => (congrArg g (hn b hb)).trans (map_zero g.hom)⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

namespace formalShriek

variable {f : A ⟶ B} {J : Ideal B} {M : ModuleCat.{u} A}

/-- The values of an element of `f^! M`. -/
def eval (φ : (formalShriek f J).obj M) : B →+ M :=
  (ModuleCat.CoextendScalars.equiv f.hom M φ.1).toAddMonoidHom

theorem eval_mul (φ : (formalShriek f J).obj M) (a : A) (b : B) :
    eval φ (f.hom a * b) = a • eval φ b :=
  (ModuleCat.CoextendScalars.equiv f.hom M φ.1).map_smul a b

theorem eval_smul (φ : (formalShriek f J).obj M) (c b : B) : eval (c • φ) b = eval φ (b * c) :=
  rfl

theorem exists_eval_eq_zero (φ : (formalShriek f J).obj M) : ∃ n, ∀ b ∈ J ^ n, eval φ b = 0 :=
  φ.2

theorem ext {φ ψ : (formalShriek f J).obj M} (h : ∀ b, eval φ b = eval ψ b) : φ = ψ :=
  Subtype.ext (ModuleCat.CoextendScalars.ext (LinearMap.ext h))

/-- The element of `f^! M` with given values. -/
def mk (φ : B →+ M) (h : ∀ a b, φ (f.hom a * b) = a • φ b) (h' : ∃ n, ∀ b ∈ J ^ n, φ b = 0) :
    (formalShriek f J).obj M :=
  ⟨(ModuleCat.CoextendScalars.equiv f.hom M).symm { φ with map_smul' := h }, h'⟩

section Comp

variable {g : B ⟶ C} {h : A ⟶ C} {K : Ideal C}

/-- The map `g^! f^! M → h^! M` for `f ≫ g = h`: it sends `Φ` to `c ↦ Φ(c)(1)`. -/
def flatten (w : f ≫ g = h) (Φ : (formalShriek g K).obj ((formalShriek f J).obj M)) :
    (formalShriek h K).obj M :=
  mk { toFun := fun c => eval (eval Φ c) 1
       map_zero' := by rw [map_zero]; rfl
       map_add' := fun c d => by rw [map_add]; rfl }
    (fun a c => by
      have hw : h.hom a = g.hom (f.hom a) := by rw [← w]; rfl
      change eval (eval Φ (h.hom a * c)) 1 = a • eval (eval Φ c) 1
      rw [hw, eval_mul, eval_smul, one_mul, ← mul_one (f.hom a), eval_mul])
    ((exists_eval_eq_zero Φ).imp fun n hn c hc => by
      change eval (eval Φ c) 1 = 0
      rw [hn c hc]; rfl)

/-- The element `b ↦ ψ(g(b) c)` of `f^! M`, for `ψ` in `h^! M` with `f ≫ g = h` and `c` in `C`. -/
def slice (w : f ≫ g = h) (hK : J ≤ K.comap g.hom) (ψ : (formalShriek h K).obj M) (c : C) :
    (formalShriek f J).obj M :=
  mk { toFun := fun b => eval ψ (g.hom b * c)
       map_zero' := by rw [map_zero, zero_mul, map_zero]
       map_add' := fun b b' => by rw [map_add, add_mul, map_add] }
    (fun a b => by
      have hw : h.hom a = g.hom (f.hom a) := by rw [← w]; rfl
      change eval ψ (g.hom (f.hom a * b) * c) = a • eval ψ (g.hom b * c)
      rw [map_mul g.hom, mul_assoc, ← hw, eval_mul])
    ((exists_eval_eq_zero ψ).imp fun n hn b hb => hn _ (Ideal.mul_mem_right _ _ (by
      have := Ideal.mem_map_of_mem g.hom hb
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hK) n this)))

theorem eval_slice (w : f ≫ g = h) (hK : J ≤ K.comap g.hom) (ψ : (formalShriek h K).obj M) (c : C)
    (b : B) : eval (slice w hK ψ c) b = eval ψ (g.hom b * c) :=
  rfl

/-- The map `h^! M → g^! f^! M` for `f ≫ g = h`: it sends `ψ` to `c ↦ (b ↦ ψ(g(b) c))`. -/
def unflatten (w : f ≫ g = h) (hK : J ≤ K.comap g.hom) (ψ : (formalShriek h K).obj M) :
    (formalShriek g K).obj ((formalShriek f J).obj M) :=
  mk { toFun := slice w hK ψ
       map_zero' := ext fun b => by rw [eval_slice, mul_zero, map_zero]; rfl
       map_add' := fun c c' => ext fun b => by
        rw [eval_slice, mul_add, map_add]; rfl }
    (fun b c => ext fun b' => by
      change eval ψ (g.hom b' * (g.hom b * c)) = eval ψ (g.hom (b' * b) * c)
      rw [map_mul g.hom, mul_assoc])
    ((exists_eval_eq_zero ψ).imp fun n hn c hc => ext fun b => hn _ (Ideal.mul_mem_left _ _ hc))

/-- The isomorphism `g^! f^! M ≅ h^! M` for `f ≫ g = h`, natural in `M`. -/
def compIso (w : f ≫ g = h) (hK : J ≤ K.comap g.hom) :
    formalShriek f J ⋙ formalShriek g K ≅ formalShriek h K :=
  NatIso.ofComponents (fun M => LinearEquiv.toModuleIso
    { toFun := flatten w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := unflatten w hK
      left_inv := fun (Φ : (formalShriek g K).obj ((formalShriek f J).obj M)) =>
        ext fun c => ext fun b => by
          change eval (eval Φ (g.hom b * c)) 1 = eval (eval Φ c) b
          rw [eval_mul, eval_smul, one_mul]
      right_inv := fun (ψ : (formalShriek h K).obj M) => ext fun c => by
        change eval ψ (g.hom 1 * c) = eval ψ c
        rw [map_one, one_mul] }) fun _ => rfl

end Comp

/-- The product of an element `φ` of `f^! M` with an element `y` of `N`: it sends `b` to
`φ(b) ⊗ y`. -/
def scale {N : ModuleCat.{u} A} (φ : (formalShriek f J).obj M) (y : N) :
    (formalShriek f J).obj (M ⊗ N) :=
  mk { toFun := fun b => eval φ b ⊗ₜ y
       map_zero' := by rw [map_zero, TensorProduct.zero_tmul]
       map_add' := fun b b' => by rw [map_add, TensorProduct.add_tmul] }
    (fun a b => by
      change eval φ (f.hom a * b) ⊗ₜ y = a • (eval φ b ⊗ₜ y)
      rw [eval_mul]; rfl)
    ((exists_eval_eq_zero φ).imp fun n hn b hb => by
      change eval φ b ⊗ₜ y = 0
      rw [hn b hb, TensorProduct.zero_tmul])

/-- For `φ` in `f^! M`, the map `f^* N ⟶ f^! (M ⊗ N)` that sends `c ⊗ y` to `b ↦ φ(b c) ⊗ y`. -/
def projectAt {N : ModuleCat.{u} A} (φ : (formalShriek f J).obj M) :
    (ModuleCat.extendScalars f.hom).obj N ⟶ (formalShriek f J).obj (M ⊗ N) :=
  ((ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv N _).symm
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f.hom).obj ((formalShriek f J).obj (M ⊗ N)))
      { toFun := fun y => scale φ y
        map_add' := fun y y' => ext fun b => TensorProduct.tmul_add (eval φ b) y y'
        map_smul' := fun a y => ext fun b => by
          change eval φ b ⊗ₜ[A] (a • y) = eval φ (b * f.hom a) ⊗ₜ[A] y
          rw [mul_comm, eval_mul, TensorProduct.smul_tmul] })

/-- The projection map `f^! M ⊗ f^* N ⟶ f^! (M ⊗ N)`: it sends `φ ⊗ (c ⊗ y)` to
`b ↦ φ(b c) ⊗ y`. It is an isomorphism when `N` is a line bundle. -/
def project (f : A ⟶ B) (J : Ideal B) (M N : ModuleCat.{u} A) :
    (formalShriek f J).obj M ⊗ (ModuleCat.extendScalars f.hom).obj N ⟶
      (formalShriek f J).obj (M ⊗ N) :=
  ModuleCat.MonoidalCategory.tensorLift (fun φ x => projectAt φ x)
    (fun φ ψ x => by
      have h : projectAt (N := N) (φ + ψ) = projectAt φ + projectAt ψ :=
        ModuleCat.ExtendScalars.hom_ext fun y => ext fun b => by
          change eval (φ + ψ) (b * 1) ⊗ₜ[A] y = eval φ (b * 1) ⊗ₜ[A] y + eval ψ (b * 1) ⊗ₜ[A] y
          exact TensorProduct.add_tmul _ _ _
      exact congr($h x))
    (fun c φ x => by
      have h : projectAt (N := N) (c • φ) = c • projectAt φ :=
        ModuleCat.ExtendScalars.hom_ext fun y => ext fun b => by
          change eval φ (b * 1 * c) ⊗ₜ[A] y = eval φ (b * c * 1) ⊗ₜ[A] y
          rw [mul_one, mul_one]
      exact congr($h x))
    (fun φ x y => map_add _ x y) (fun c φ x => map_smul _ _ _)

end formalShriek

end ComplementaryLemmas
