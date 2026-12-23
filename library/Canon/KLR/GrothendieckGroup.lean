import Canon.KLR.Grading
import Canon.KLR.Juxtaposition
import Canon.Lemmas.KLR.Juxtaposition
import Canon.Lemmas.KLR.JuxtHom
import Canon.KTheory.GradedK0
import Canon.Lemmas.KTheory.IdemOperations
import Mathlib.Algebra.GradedMonoid

/-!
# Grothendieck groups of Khovanov–Lauda–Rouquier algebras

For `ν ∈ ℕ[I]`, the group `KLRAlgebra.K₀ c Q ν` is the Grothendieck group `K₀(R(ν))` of
finitely generated graded projective modules over the graded algebra `R(ν)`. It is a module
over `ℤ[q, q⁻¹]`, the variable acting by the shift of the grading. Placing diagrams side by
side, `R(ν) ⊗ R(ν') → R(ν + ν')`, gives induction functors and with them the products
`K₀(R(ν)) × K₀(R(ν')) → K₀(R(ν + ν'))`.

## Main definitions

* `KLRAlgebra.K₀ c Q ν`: the Grothendieck group `K₀(R(ν))`.
* `KLRAlgebra.K0.ind c Q ν ν'`: the product induced by induction.
* `KLRAlgebra.K0.one c Q`: the class of `R(0)`, the unit for the product.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The Grothendieck group `K₀(R(ν))` of the Khovanov–Lauda–Rouquier algebra `R(ν)`, an
abbreviation: it is the group `KTheory.GradedK0` of the grading of `R(ν)` given by the form
`c`, the split Grothendieck group of the category of finitely generated graded projective left
`R(ν)`-modules, a module over `ℤ[q, q⁻¹]` in which `q` shifts the grading of a module up by
one. -/
abbrev K₀ (ν : Multiset I) : Type (max u v + 1) :=
  KTheory.GradedK0 (grading c Q ν)

/-- A biadditive map `B : K₀(R(ν)) × K₀(R(ν')) → K₀(R(ν + ν'))` is induced by induction along
`ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` when it is linear over `ℤ[q, q⁻¹]` in each variable, `q`
acting by the shift of the grading, and, for the modules `M = (⊕ᵢ R(ν){dᵢ}) p` and
`N = (⊕ⱼ R(ν'){d'ⱼ}) p'` cut out by homogeneous idempotent matrices `p` and `p'`, it sends
`([M], [N])` to the class of the module cut out by the matrix with entries
`ι_{ν,ν'}(p i k ⊗ p' j l)` and shifts `dᵢ + d'ⱼ`, which is the induced module
`R(ν + ν') 1_{ν,ν'} ⊗_{R(ν) ⊗ R(ν')} (M ⊗ N)`. -/
def K0.IsInd (ν ν' : Multiset I) (B : K₀ c Q ν →+ K₀ c Q ν' →+ K₀ c Q (ν + ν')) : Prop :=
  (∀ (a : LaurentPolynomial ℤ) (x : K₀ c Q ν) (y : K₀ c Q ν'), B (a • x) y = a • B x y) ∧
  (∀ (a : LaurentPolynomial ℤ) (x : K₀ c Q ν) (y : K₀ c Q ν'), B x (a • y) = a • B x y) ∧
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν))
    (hp : p * p = p) (hd : IdemModule.IsHomog (grading c Q ν) d d p) (d' : ι' → ℤ)
    (p' : Matrix ι' ι' (KLRAlgebra Q ν')) (hp' : p' * p' = p')
    (hd' : IdemModule.IsHomog (grading c Q ν') d' d' p')
    (r : Matrix (ι × ι') (ι × ι') (KLRAlgebra Q (ν + ν'))) (hr : r * r = r)
    (hdr : IdemModule.IsHomog (grading c Q (ν + ν')) (fun x : ι × ι' => d x.1 + d' x.2)
      (fun x : ι × ι' => d x.1 + d' x.2) r),
    (∀ x y, r x y = juxt Q ν ν' (p x.1 y.1 ⊗ₜ[k] p' x.2 y.2)) →
    B (KTheory.GradedK0.ofMatrix d p hp hd) (KTheory.GradedK0.ofMatrix d' p' hp' hd') =
      KTheory.GradedK0.ofMatrix (fun x : ι × ι' => d x.1 + d' x.2) r hr hdr

/-- There is exactly one biadditive map `K₀(R(ν)) × K₀(R(ν')) → K₀(R(ν + ν'))` induced by
induction: the classes of the modules cut out by homogeneous idempotent matrices generate the
two groups, every finitely generated graded projective module being cut out by one. -/
theorem K0.existsUnique_isInd (ν ν' : Multiset I) : ∃! B, K0.IsInd c Q ν ν' B := by
  refine ⟨KTheory.GradedK0.extProd (juxtHom Q ν ν') (juxtHom_mul Q ν ν')
    (juxtHom_mem_grading c Q ν ν'), ⟨?_, ?_, ?_⟩, fun B hB => ?_⟩
  · exact KTheory.GradedK0.extProd_smul_left (juxtHom Q ν ν') (juxtHom_mul Q ν ν')
      (juxtHom_mem_grading c Q ν ν')
  · exact KTheory.GradedK0.extProd_smul_right (juxtHom Q ν ν') (juxtHom_mul Q ν ν')
      (juxtHom_mem_grading c Q ν ν')
  · intro ι ι' _ _ d p hp hd d' p' hp' hd' r hr hdr h
    have hr' : r = IdemModule.kron (juxtHom Q ν ν') p p' := Matrix.ext fun x y => h x y
    subst hr'
    exact KTheory.GradedK0.extProd_ofIdem (juxtHom Q ν ν') (juxtHom_mul Q ν ν')
      (juxtHom_mem_grading c Q ν ν') (P := ⟨d, p, hp, hd⟩) (P' := ⟨d', p', hp', hd'⟩)
  · refine KTheory.GradedK0.hom_ext_ofMatrix fun n d p hp hd =>
      KTheory.GradedK0.hom_ext_ofMatrix fun n' d' p' hp' hd' => ?_
    exact (hB.2.2 (Fin n) (Fin n') d p hp hd d' p' hp' hd' _
      (IdemModule.Datum.kron (juxtHom Q ν ν') (juxtHom_mul Q ν ν')
        (juxtHom_mem_grading c Q ν ν') ⟨d, p, hp, hd⟩ ⟨d', p', hp', hd'⟩).idem
      (IdemModule.Datum.kron (juxtHom Q ν ν') (juxtHom_mul Q ν ν')
        (juxtHom_mem_grading c Q ν ν') ⟨d, p, hp, hd⟩ ⟨d', p', hp', hd'⟩).homog
      fun _ _ => rfl).trans
      (KTheory.GradedK0.extProd_ofIdem (juxtHom Q ν ν') (juxtHom_mul Q ν ν')
        (juxtHom_mem_grading c Q ν ν') (P := ⟨d, p, hp, hd⟩) (P' := ⟨d', p', hp', hd'⟩)).symm

/-- The product `K₀(R(ν)) × K₀(R(ν')) → K₀(R(ν + ν'))` induced by the induction functor
`Ind (M ⊠ N) = R(ν + ν') 1_{ν,ν'} ⊗_{R(ν) ⊗ R(ν')} (M ⊗ N)` along the inclusion
`ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')`: the only biadditive map, linear over `ℤ[q, q⁻¹]` in each
variable, that sends the classes of the modules `M = (⊕ᵢ R(ν){dᵢ}) p` and
`N = (⊕ⱼ R(ν'){d'ⱼ}) p'` cut out by homogeneous idempotent matrices `p`, `p'` to the class of
the induced module, which is cut out by the matrix with entries `ι_{ν,ν'}(p i k ⊗ p' j l)` and
shifts `dᵢ + d'ⱼ`.

See more: khovanov-lauda-i p.3
See more: khovanov-lauda-i p.26
Convention: this is the component at `ν`, `ν'` of the source's product on `K₀(R) = ⨁_ν K₀(R(ν))`, which `KLRAlgebra.K0.gring` sums; finitely generated graded projective modules are given by homogeneous idempotent matrices `p`, and `ι(p ⊗ p')` cuts out the module `Ind(M ⊠ N)` induced from those of `p` and `p'`. -/
noncomputable def K0.ind (ν ν' : Multiset I) : K₀ c Q ν →+ K₀ c Q ν' →+ K₀ c Q (ν + ν') :=
  Exists.choose (K0.existsUnique_isInd c Q ν ν')

/-- The class in `K₀(R(0))` of the algebra `R(0) = k` as a module over itself, the unit for the
products `K0.ind`: it is cut out by the identity matrix of size one, without shift. -/
noncomputable def K0.one : K₀ c Q 0 :=
  KTheory.GradedK0.ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ => 1)
    (Matrix.ext fun _ _ => by simp [Matrix.mul_apply])
    (fun _ _ => by simpa using SetLike.GradedOne.one_mem)

end KLRAlgebra
