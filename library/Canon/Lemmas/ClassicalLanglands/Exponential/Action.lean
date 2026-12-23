import Canon.ClassicalLanglands.AffineDModule
import Canon.ClassicalLanglands.ExponentialDModule

/-!
# How the generators act on D-modules of connections and on external products

The derivations and the functions act on the D-module of an integrable connection through the
connection and by scalars; on an external product each generator acts on its factor. In
particular this describes the exponential module and the structure sheaf.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace AffineDModule

open MvPolynomial (pderiv)

variable {k : Type u} [CommRing k] {σ τ : Type}

section Connection

variable {N : ModuleCat.{u} (MvPolynomial σ k)} (c : Connection N)

/-- An element of a module with connection, seen in its D-module. -/
abbrev Connection.sectionOf (m : N) : c.toDModule := m

/-- The derivation `∂_i` acts by the covariant derivative. -/
theorem Connection.D_smul_section (i : σ) (m : N) :
    (WeylAlgebra.D i : WeylAlgebra k σ) • c.sectionOf m = c.sectionOf (c.del i m) := by
  let : Module k N := Module.compHom N (algebraMap k (MvPolynomial σ k))
  have : IsScalarTower k (MvPolynomial σ k) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  show c.action (WeylAlgebra.D i) m = c.del i m
  simp only [Connection.action, WeylAlgebra.lift, WeylAlgebra.D,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
  rfl

/-- The functions act by the scalar multiplication of the module. -/
theorem Connection.ofPolynomial_smul_section (p : MvPolynomial σ k) (m : N) :
    WeylAlgebra.ofPolynomial p • c.sectionOf m = c.sectionOf (p • m) := by
  let : Module k N := Module.compHom N (algebraMap k (MvPolynomial σ k))
  have : IsScalarTower k (MvPolynomial σ k) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have h : ∀ p, c.action (WeylAlgebra.ofPolynomial p) = Algebra.lsmul k k N p := by
    intro p
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext
      (f := c.action.comp WeylAlgebra.ofPolynomial) (g := Algebra.lsmul k k N) fun i => ?_) p
    simp [Connection.action, WeylAlgebra.lift, WeylAlgebra.X]
  exact LinearMap.congr_fun (h p) m

end Connection

section Exponential

/-- A polynomial as a section of the exponential module. -/
abbrev expSection (p : MvPolynomial (Fin 1) k) : exponential k := p

/-- On the exponential module `∂ p = dp/dx + p`. -/
theorem D_smul_expSection (i : Fin 1) (p : MvPolynomial (Fin 1) k) :
    (WeylAlgebra.D i : WeylAlgebra k (Fin 1)) • expSection p = expSection (pderiv i p + p) :=
  Connection.D_smul_section (N := ModuleCat.of (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k))
    _ i p

/-- The functions act on the exponential module by multiplication. -/
theorem ofPolynomial_smul_expSection (q p : MvPolynomial (Fin 1) k) :
    WeylAlgebra.ofPolynomial q • expSection p = expSection (q * p) :=
  Connection.ofPolynomial_smul_section
    (N := ModuleCat.of (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) _ q p

/-- The constants act on the exponential module by scalar multiplication of polynomials. -/
theorem algebraMap_smul_expSection (c : k) (p : MvPolynomial (Fin 1) k) :
    algebraMap k (WeylAlgebra k (Fin 1)) c • expSection p = expSection (c • p) := by
  rw [← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)),
    ofPolynomial_smul_expSection, ← Algebra.smul_def]

/-- A polynomial as a section of the structure sheaf. -/
abbrev functionSection (p : MvPolynomial σ k) : structureSheaf k σ := p

/-- On the structure sheaf `∂_i` is the partial derivative. -/
theorem D_smul_functionSection (i : σ) (p : MvPolynomial σ k) :
    (WeylAlgebra.D i : WeylAlgebra k σ) • functionSection p = functionSection (pderiv i p) :=
  Connection.D_smul_section (N := ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) _ i p

end Exponential

section External

variable {M : ModuleCat.{u} (WeylAlgebra k σ)} {N : ModuleCat.{u} (WeylAlgebra k τ)}

/-- On an external product a derivation of the first factor acts on that factor. -/
theorem D_inl_smul_section (i : σ) (m : M) (n : N) :
    (WeylAlgebra.D (.inl i) : WeylAlgebra k (σ ⊕ τ)) • externalProductSection M N m n =
      externalProductSection M N ((WeylAlgebra.D i : WeylAlgebra k σ) • m) n := by
  let : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  let : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  have : IsScalarTower k (WeylAlgebra k σ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k (WeylAlgebra k τ) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  show externalAction M N _ (m ⊗ₜ[k] n) = _
  simp only [externalAction, WeylAlgebra.lift, WeylAlgebra.D,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]
  rfl

/-- On an external product a derivation of the second factor acts on that factor. -/
theorem D_inr_smul_section (j : τ) (m : M) (n : N) :
    (WeylAlgebra.D (.inr j) : WeylAlgebra k (σ ⊕ τ)) • externalProductSection M N m n =
      externalProductSection M N m ((WeylAlgebra.D j : WeylAlgebra k τ) • n) := by
  let : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  let : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  have : IsScalarTower k (WeylAlgebra k σ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k (WeylAlgebra k τ) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  show externalAction M N _ (m ⊗ₜ[k] n) = _
  simp only [externalAction, WeylAlgebra.lift, WeylAlgebra.D,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
  rfl

/-- On an external product a coordinate of the first factor acts on that factor. -/
theorem X_inl_smul_section (i : σ) (m : M) (n : N) :
    (WeylAlgebra.X (.inl i) : WeylAlgebra k (σ ⊕ τ)) • externalProductSection M N m n =
      externalProductSection M N ((WeylAlgebra.X i : WeylAlgebra k σ) • m) n := by
  let : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  let : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  have : IsScalarTower k (WeylAlgebra k σ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k (WeylAlgebra k τ) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  show externalAction M N _ (m ⊗ₜ[k] n) = _
  simp only [externalAction, WeylAlgebra.lift, WeylAlgebra.X,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
  rfl

/-- On an external product a coordinate of the second factor acts on that factor. -/
theorem X_inr_smul_section (j : τ) (m : M) (n : N) :
    (WeylAlgebra.X (.inr j) : WeylAlgebra k (σ ⊕ τ)) • externalProductSection M N m n =
      externalProductSection M N m ((WeylAlgebra.X j : WeylAlgebra k τ) • n) := by
  let : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  let : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  have : IsScalarTower k (WeylAlgebra k σ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k (WeylAlgebra k τ) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  show externalAction M N _ (m ⊗ₜ[k] n) = _
  simp only [externalAction, WeylAlgebra.lift, WeylAlgebra.X,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]
  rfl

end External

end AffineDModule

end
