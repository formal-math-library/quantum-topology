/-
The determinant of the adjoint representation on the torus, formally.
-/
import Canon.ClassicalLanglands.BorelTorus.Nilradical
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.Comodule.Abelian

/-!
# The determinant of the adjoint representation of a torus is a square

For the torus `T` of a reductive group, an invariant `D` of representations of `T` that is
multiplicative in short exact sequences, and a twisted one `Dθ`, the normalised value of `D` on
`g = Lie G` is the square of the normalised value of `Dθ` on `n = Lie N`, given the values on
trivial representations, the duality `Dθ (V^∨) = Dθ V` and the formula for a twist of
`V ⊕ V^∨`.

## Main results

* `HopfAlgebra.BorelTorus.adjoint_div_eq_sq`
-/

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  (hH : IsReductive k H)

include hH in
/-- The normalised invariant of `g|T` is the square of that of `n` twisted: with `o`, `t` the
values on the trivial line, `D g / o ^ dim g = (Dθ n / t ^ dim n)²`. -/
theorem adjoint_div_eq_sq {A : Type*} [CommGroup A]
    (D Dθ : FDComod k (AddMonoidAlgebra k X) → A) (o t : A)
    (hD : ∀ S : ShortComplex (FDComod k (AddMonoidAlgebra k X)), S.ShortExact →
      D S.X₂ = D S.X₁ * D S.X₃)
    (hθ : ∀ S : ShortComplex (FDComod k (AddMonoidAlgebra k X)), S.ShortExact →
      Dθ S.X₂ = Dθ S.X₁ * Dθ S.X₃)
    (hiso : ∀ V W : FDComod k (AddMonoidAlgebra k X), Nonempty (V ≅ W) → D V = D W)
    (htriv : ∀ V : FDComod k (AddMonoidAlgebra k X), (∀ x : V, V.coact x = x ⊗ₜ[k] 1) →
      D V = o ^ Module.finrank k V)
    (hdual : ∀ V : FDComod k (AddMonoidAlgebra k X), Dθ (FDComod.dual V) = Dθ V)
    (htwist : ∀ V : FDComod k (AddMonoidAlgebra k X),
      Dθ (FDComod.prod V (FDComod.dual V)) * o ^ (2 * Module.finrank k V) =
        D (FDComod.prod V (FDComod.dual V)) * t ^ (2 * Module.finrank k V)) :
    D ((adjointComodule k H).restrict P.torus.toCoalgHom) /
        o ^ Module.finrank k ((adjointComodule k H).restrict P.torus.toCoalgHom) =
      Dθ P.radicalComodule / t ^ Module.finrank k P.radicalComodule *
        (Dθ P.radicalComodule / t ^ Module.finrank k P.radicalComodule) := by
  let g := (adjointComodule k H).restrict P.torus.toCoalgHom
  let n := P.radicalComodule
  let j : n ⟶ g := FDComod.ofHom (M := n) (N := g) P.radicalLie.subtype (LinearMap.ext fun w ↦
    (FDComod.rTensor_subtype_sub_coact g P.radicalLie P.radicalLie_coact_mem w).symm)
  obtain ⟨T, hT, ⟨e⟩⟩ := P.exists_adjointComodule_iso hH j Subtype.val_injective fun ξ ↦
    ⟨fun ⟨w, hw⟩ ↦ hw ▸ P.mem_radicalLie.1 w.2, fun h ↦ ⟨⟨ξ, P.mem_radicalLie.2 h⟩, rfl⟩⟩
  have hg : D g = o ^ Module.finrank k T * D (FDComod.prod n (FDComod.dual n)) := by
    rw [hiso _ _ ⟨e⟩, hD _ (FDComod.shortExact_prod T _), htriv T hT]
  have hdim : Module.finrank k g = Module.finrank k T + 2 * Module.finrank k n := by
    have h₁ : Module.finrank k (FDComod.prod n (FDComod.dual n)) =
        Module.finrank k n + Module.finrank k (FDComod.dual n) :=
      FDComod.finrank_of_shortExact (FDComod.shortExact_prod n (FDComod.dual n))
    have h₂ : Module.finrank k (FDComod.prod T (FDComod.prod n (FDComod.dual n))) =
        Module.finrank k T + Module.finrank k (FDComod.prod n (FDComod.dual n)) :=
      FDComod.finrank_of_shortExact (FDComod.shortExact_prod T _)
    have h₃ : Module.finrank k (FDComod.dual n) = Module.finrank k n := Subspace.dual_finrank_eq
    have h₄ : Module.finrank k g =
        Module.finrank k (FDComod.prod T (FDComod.prod n (FDComod.dual n))) :=
      LinearEquiv.finrank_eq (LinearEquiv.ofBijective (FDComod.Hom.toLinearMap e.hom)
        ((FDComod.isIso_iff_bijective_toLinearMap e.hom).1 inferInstance))
    omega
  have hs : Dθ (FDComod.prod n (FDComod.dual n)) = Dθ n * Dθ n := by
    rw [hθ _ (FDComod.shortExact_prod n _), hdual n]
  have key := htwist n
  rw [hs] at key
  show D g / o ^ Module.finrank k g = _
  rw [hg, hdim, pow_add, mul_div_mul_left_eq_div, div_mul_div_comm, ← pow_add, ← two_mul]
  exact div_eq_div_iff_mul_eq_mul.2 key.symm

end HopfAlgebra.BorelTorus
