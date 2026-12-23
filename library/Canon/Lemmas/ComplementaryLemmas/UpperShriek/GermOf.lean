import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Functor

/-!
# Germs for maps of rings

The exceptional inverse image of a module along a ring map `f` consists of germs. We restate the
calculus of germs for ring maps, so that different maps between the same rings can be compared.
-/

noncomputable section

universe u

open CategoryTheory Filter

namespace ComplementaryLemmas.UpperShriek

variable {A B C : CommRingCat.{u}} {M N : ModuleCat.{u} A}

/-- The neighbourhoods of zero in `B` for a ring map `A ⟶ B`. -/
def nhdZeroOf (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) : Filter B :=
  letI := f.hom.toAlgebra
  haveI : Algebra.QuasiFinite A B := hq
  haveI : Algebra.FiniteType A B := ht
  nhdZero A B

/-- A map `B → M` that is `A`-linear near zero, for a ring map `A ⟶ B`. -/
def IsNearlyLinear (f : A ⟶ B) (φ : B → M) : Prop :=
  letI := f.hom.toAlgebra
  ∃ J : Submodule A B, IsConductor A B J ∧ LinearOn J φ

/-- The germ of a map `B → M`, for a ring map `A ⟶ B`. -/
def germOf (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (φ : B → M) :
    (functor f hq ht).obj M :=
  letI := f.hom.toAlgebra
  haveI : Algebra.QuasiFinite A B := hq
  haveI : Algebra.FiniteType A B := ht
  (germ A φ : Shriek A B M)

section

variable {f : A ⟶ B} {hq : f.hom.QuasiFinite} {ht : f.hom.FiniteType}

theorem exists_germOf (γ : (functor f hq ht).obj M) :
    ∃ φ : B → M, IsNearlyLinear f φ ∧ germOf f hq ht φ = γ := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  exact exists_germ (A := A) (B := B) (M := M) γ

theorem IsNearlyLinear.map_zero {φ : B → M} (h : IsNearlyLinear f φ) : φ 0 = 0 := by
  let := f.hom.toAlgebra
  obtain ⟨J, -, h⟩ := h
  exact h.map_zero

theorem IsNearlyLinear.add {φ ψ : B → M} (hφ : IsNearlyLinear f φ) (hψ : IsNearlyLinear f ψ) :
    IsNearlyLinear f (φ + ψ) := by
  let := f.hom.toAlgebra
  obtain ⟨J, hJ, hφ⟩ := hφ
  obtain ⟨J', hJ', hψ⟩ := hψ
  obtain ⟨J'', h, h₁, h₂⟩ := hJ.exists_le_inf hJ'
  refine ⟨J'', h, fun x hx y hy => ?_, fun a x hx => ?_⟩
  · rw [Pi.add_apply, hφ.map_add x (h₁ hx) y (h₁ hy), hψ.map_add x (h₂ hx) y (h₂ hy),
      add_add_add_comm]
    rfl
  · rw [Pi.add_apply, hφ.map_smul a x (h₁ hx), hψ.map_smul a x (h₂ hx), ← smul_add]
    rfl

theorem IsNearlyLinear.mul {φ : B → M} (h : IsNearlyLinear f φ) (b : B) :
    IsNearlyLinear f fun x => φ (b * x) := by
  let := f.hom.toAlgebra
  obtain ⟨J, hJ, h⟩ := h
  obtain ⟨n, hn⟩ := hJ.exists_mul_mem b
  exact ⟨_, hJ.pow n, fun x hx y hy => by rw [mul_add, h.map_add _ (hn x hx) _ (hn y hy)],
    fun a x hx => by rw [mul_smul_comm, h.map_smul a _ (hn x hx)]⟩

theorem germOf_congr {φ ψ : B → M} (h : ∀ᶠ b in nhdZeroOf f hq ht, φ b = ψ b) :
    germOf f hq ht φ = germOf f hq ht ψ := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  exact germ_congr h

theorem germOf_eq_germOf_iff {φ ψ : B → M} (hφ : IsNearlyLinear f φ) (hψ : IsNearlyLinear f ψ) :
    germOf f hq ht φ = germOf f hq ht ψ ↔ ∀ᶠ b in nhdZeroOf f hq ht, φ b = ψ b := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  exact germ_eq_germ_iff hφ hψ

theorem germOf_add {φ ψ : B → M} (hφ : IsNearlyLinear f φ) (hψ : IsNearlyLinear f ψ) :
    germOf f hq ht (φ + ψ) = germOf f hq ht φ + germOf f hq ht ψ := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  exact germ_add hφ hψ

theorem smul_germOf (b : B) {φ : B → M} (hφ : IsNearlyLinear f φ) :
    b • germOf f hq ht φ = germOf f hq ht fun x => φ (b * x) := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  exact smul_germ b hφ

theorem functor_map_germOf (g : M ⟶ N) {φ : B → M} (hφ : IsNearlyLinear f φ) :
    (functor f hq ht).map g (germOf f hq ht φ) = germOf f hq ht fun x => g (φ x) := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  exact shriekMap_germ g.hom hφ

end

section

variable (f : A ⟶ B) (g : B ⟶ C) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType)
  (hq' : g.hom.QuasiFinite) (ht' : g.hom.FiniteType) {φ : C → M}

include hq ht in
theorem eventually_isNearlyLinear_mul (hφ : IsNearlyLinear (f ≫ g) φ) :
    ∀ᶠ c in nhdZeroOf g hq' ht', IsNearlyLinear f fun b : B => φ (g.hom b * c) := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  have : Algebra.QuasiFinite B C := hq'
  have : Algebra.FiniteType B C := ht'
  have : Algebra.QuasiFinite A C := hq'.comp hq
  have : Algebra.FiniteType A C := ht'.comp ht
  exact eventually_smul_mem_nearlyLinear hφ

include hq' ht' in
theorem isNearlyLinear_germOf_mul (hφ : IsNearlyLinear (f ≫ g) φ) :
    IsNearlyLinear g (M := (functor f hq ht).obj M)
      fun c => germOf f hq ht fun b => φ (g.hom b * c) := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  have : Algebra.QuasiFinite B C := hq'
  have : Algebra.FiniteType B C := ht'
  have : Algebra.QuasiFinite A C := hq'.comp hq
  have : Algebra.FiniteType A C := ht'.comp ht
  exact germ_smul_mem_nearlyLinear hφ

end

theorem compIso_hom_app_germOf [IsNoetherianRing A] (f : A ⟶ B) (g : B ⟶ C)
    (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite)
    (ht' : g.hom.FiniteType) {φ : C → M} (hφ : IsNearlyLinear (f ≫ g) φ) :
    (compIso f g hq ht hq' ht').hom.app M (germOf (f ≫ g) (hq'.comp hq) (ht'.comp ht) φ) =
      germOf g hq' ht' (M := (functor f hq ht).obj M)
        fun c => germOf f hq ht fun b => φ (g.hom b * c) := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  have : Algebra.QuasiFinite B C := hq'
  have : Algebra.FiniteType B C := ht'
  have : Algebra.QuasiFinite A C := hq'.comp hq
  have : Algebra.FiniteType A C := ht'.comp ht
  exact compMap_germ hφ

end ComplementaryLemmas.UpperShriek
