import Canon.Lemmas.DerivedGeometry.QuasiIdeal.Transition
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic

/-!
# The bar construction of the derived quotient by one element

For an element `f` of an algebra `B` the bar construction of `B ⊗ k` over the polynomial algebra
in one variable is the simplicial algebra whose `n`-simplices are the polynomials over `B` in the
monotone maps from `[n]` to `[1]` that are not constant; the constant maps stand for `0` and `f`.
It is levelwise polynomial, so maps out of it compute the paths from `f` to `0`. It maps to the
simplicial algebra of the quasi-ideal `f : B → B`.

## Main definitions

* `KoszulBar.bar k f`: the simplicial algebra.
* `KoszulBar.toDerivedQuotient k f`: the map to the model by quasi-ideals.
-/

universe u

open CategoryTheory Opposite MvPolynomial

noncomputable section

namespace KoszulBar

/-- The variables in degree `n`: the monotone maps to `[1]` taking both values. -/
abbrev Var (n : ℕ) : Type :=
  {φ : Fin (n + 1) →o Fin 2 // (∃ a, φ a = 0) ∧ ∃ a, φ a = 1}

variable {B : Type u} [CommRing B] (f : B)

/-- The element attached to a monotone map to `[1]`: `0` and `f` for the constants, and otherwise
the variable. -/
def var {n : ℕ} (φ : Fin (n + 1) →o Fin 2) : MvPolynomial (Var n) B :=
  if h₀ : ∀ a, φ a = 0 then 0
  else if h₁ : ∀ a, φ a = 1 then C f
  else X ⟨φ, by
    constructor
    · obtain ⟨a, ha⟩ := not_forall.mp h₁
      exact ⟨a, by omega⟩
    · obtain ⟨a, ha⟩ := not_forall.mp h₀
      exact ⟨a, by omega⟩⟩

/-- The constant map at `0` stands for `0`. -/
theorem var_eq_zero {n : ℕ} {φ : Fin (n + 1) →o Fin 2} (h : ∀ a, φ a = 0) : var f φ = 0 :=
  dif_pos h

/-- The constant map at `1` stands for `f`. -/
theorem var_eq_C {n : ℕ} {φ : Fin (n + 1) →o Fin 2} (h : ∀ a, φ a = 1) : var f φ = C f := by
  rw [var, dif_neg (fun h₀ => absurd ((h₀ 0).symm.trans (h 0)) (by decide)), dif_pos h]

/-- A map taking both values stands for a variable. -/
theorem var_coe {n : ℕ} (φ : Var n) : var f (φ : Fin (n + 1) →o Fin 2) = X φ := by
  obtain ⟨φ, ⟨a, ha⟩, ⟨b, hb⟩⟩ := φ
  have h₀ : ¬∀ c, φ c = 0 := fun h => absurd ((h b).symm.trans hb) (by decide)
  have h₁ : ¬∀ c, φ c = 1 := fun h => absurd (ha.symm.trans (h a)) (by decide)
  rw [var, dif_neg h₀, dif_neg h₁]

/-- A monotone map to `[1]` is constant at `0`, constant at `1`, or a variable. -/
theorem var_cases {n : ℕ} (φ : Fin (n + 1) →o Fin 2) :
    (∀ a, φ a = 0) ∨ (∀ a, φ a = 1) ∨ ∃ v : Var n, (v : Fin (n + 1) →o Fin 2) = φ := by
  by_cases h₀ : ∀ a, φ a = 0
  · exact Or.inl h₀
  by_cases h₁ : ∀ a, φ a = 1
  · exact Or.inr (Or.inl h₁)
  obtain ⟨a, ha⟩ := not_forall.mp h₀
  obtain ⟨b, hb⟩ := not_forall.mp h₁
  exact Or.inr (Or.inr ⟨⟨φ, ⟨b, by omega⟩, ⟨a, by omega⟩⟩, rfl⟩)

/-- The structure map of the bar construction along a map of vertices. -/
def subst {n m : ℕ} (g : Fin (n + 1) →o Fin (m + 1)) :
    MvPolynomial (Var m) B →ₐ[B] MvPolynomial (Var n) B :=
  aeval fun φ => var f ((φ : Fin (m + 1) →o Fin 2).comp g)

/-- The structure maps send the element of a map to that of its restriction. -/
theorem subst_var {n m : ℕ} (g : Fin (n + 1) →o Fin (m + 1)) (φ : Fin (m + 1) →o Fin 2) :
    subst f g (var f φ) = var f (φ.comp g) := by
  rcases var_cases φ with h | h | ⟨v, rfl⟩
  · rw [var_eq_zero f h, map_zero, var_eq_zero f fun a => h (g a)]
  · rw [var_eq_C f h, subst, aeval_C, var_eq_C f fun a => h (g a), algebraMap_eq]
  · rw [var_coe, subst, aeval_X]

/-- The structure map of an identity is the identity. -/
theorem subst_id (n : ℕ) : subst f (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = AlgHom.id B _ :=
  algHom_ext fun φ => by simp [subst, var_coe]

/-- The structure map of a composite is the composite of the structure maps. -/
theorem subst_comp {n m l : ℕ} (g : Fin (m + 1) →o Fin (l + 1)) (g' : Fin (n + 1) →o Fin (m + 1)) :
    subst f (g.comp g') = (subst f g').comp (subst f g) := by
  refine algHom_ext fun φ => ?_
  rw [AlgHom.comp_apply, ← var_coe f φ, subst_var, subst_var, subst_var]
  rfl

variable (k : Type u) [CommRing k] [Algebra k B]

/-- The bar construction of the derived quotient of `B` by `f`. -/
def bar : SimplicialObject (CommAlgCat.{u} k) where
  obj x := CommAlgCat.of k (MvPolynomial (Var x.unop.len) B)
  map θ := CommAlgCat.ofHom ((subst f θ.unop.toOrderHom).restrictScalars k)
  map_id x := CommAlgCat.hom_ext (AlgHom.ext fun p =>
    DFunLike.congr_fun (subst_id f x.unop.len) p)
  map_comp θ θ' := CommAlgCat.hom_ext (AlgHom.ext fun p =>
    DFunLike.congr_fun (subst_comp f θ.unop.toOrderHom θ'.unop.toOrderHom) p)

/-- The simplex of the quasi-ideal `f` attached to a monotone map to `[1]`: its objects are `0` or
`f`. -/
def pathSimplex {n : ℕ} (φ : Fin (n + 1) →o Fin 2) :
    QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft f) n where
  obj a := f * ((φ a : ℕ) : B)
  arrow a b := ((φ b : ℕ) : B) - ((φ a : ℕ) : B)
  d_arrow a b := by simp only [LinearMap.mulLeft_apply]; ring
  arrow_add a b c := by ring

/-- The levelwise map to the model by quasi-ideals. -/
def toSimplex (n : ℕ) :
    MvPolynomial (Var n) B →+* QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft f) n :=
  eval₂Hom (QuasiIdeal.Simplex.constHom _ n) fun φ => pathSimplex f φ.1

/-- The levelwise map sends the element of a monotone map to its simplex. -/
theorem toSimplex_var {n : ℕ} (φ : Fin (n + 1) →o Fin 2) :
    toSimplex f n (var f φ) = pathSimplex f φ := by
  rcases var_cases φ with h | h | ⟨v, rfl⟩
  · rw [var_eq_zero f h, map_zero]
    ext a
    · simp [pathSimplex, h a]
    · simp [pathSimplex, h]
  · rw [var_eq_C f h, toSimplex, eval₂Hom_C]
    ext a
    · simp [pathSimplex, QuasiIdeal.Simplex.constHom, h a]
    · simp [pathSimplex, QuasiIdeal.Simplex.constHom, h]
  · rw [var_coe, toSimplex, eval₂Hom_X']

/-- The map from the bar construction to the simplicial algebra of the quasi-ideal. -/
def toDerivedQuotient : bar f k ⟶ QuasiIdeal.nerve k (LinearMap.IsQuasiIdeal.mulLeft f) where
  app x := CommAlgCat.ofHom
    { toSimplex f x.unop.len with
      commutes' := fun r => by
        simp [toSimplex, IsScalarTower.algebraMap_apply k B (MvPolynomial _ B), algebraMap_eq,
          QuasiIdeal.Simplex.algebraMap_apply]
        rfl }
  naturality x y θ := by
    refine CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext
      (fun b => ?_) fun φ => ?_))
    · change toSimplex f _ (subst f θ.unop.toOrderHom (C b)) =
        QuasiIdeal.Simplex.precomp k θ.unop.toOrderHom (toSimplex f _ (C b))
      rw [subst, aeval_C, algebraMap_eq]
      simp only [toSimplex, eval₂Hom_C]
      rfl
    · change toSimplex f _ (subst f θ.unop.toOrderHom (X φ)) =
        QuasiIdeal.Simplex.precomp k θ.unop.toOrderHom (toSimplex f _ (X φ))
      rw [← var_coe f φ, subst_var, toSimplex_var, toSimplex_var]
      rfl

end KoszulBar
