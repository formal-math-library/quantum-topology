/-
Ideals of deformed incidence loci.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.CoordMap
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Ideals of deformed incidence loci

Two deformations over dual numbers are compared where the two parameters agree.  A closed relation
between families over the two factors cuts out the ideal of the functions vanishing at all related
pairs.  If the related pairs for parameter zero are the points of an ideal and these lift over dual
numbers, the special fibre is the subscheme of that ideal and the deformed one is flat: only
multiples of the parameter are killed by it.

## Main definitions and results

* `CautisKamnitzer.deformedLocusIdeal`
* `CautisKamnitzer.map_deformedLocusIdeal`: the special fibre.
* `CautisKamnitzer.mem_sup_of_eps_mul_mem`: flatness.
-/

noncomputable section

open DualNumber TrivSqZeroExt Submodule Algebra.TensorProduct

open scoped TensorProduct

namespace CautisKamnitzer

variable {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] {ι : Type}

/-- A relation between families of submodules at a value of the deformation parameter. -/
abbrev DeformedRelation (ι : Type) : Type 1 :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B],
    B → (ℕ → Submodule B (ι → B)) → (ℕ → Submodule B (ι → B)) → Prop

variable (R R') in
/-- The parameter of the first factor. -/
abbrev epsLeft : R[ε] ⊗[ℂ] R'[ε] := (ε : R[ε]) ⊗ₜ[ℂ] 1

variable (R R') in
/-- The parameter of the second factor. -/
abbrev epsRight : R[ε] ⊗[ℂ] R'[ε] := 1 ⊗ₜ[ℂ] (ε : R'[ε])

variable (R R') in
/-- The reduction of the two factors. -/
abbrev reduceBoth : R[ε] ⊗[ℂ] R'[ε] →ₐ[ℂ] R ⊗[ℂ] R' :=
  Algebra.TensorProduct.map (fstHom ℂ R R) (fstHom ℂ R' R')

/-- The pair of families at a point is related. -/
def IsRelatedAt (Rel : DeformedRelation ι) (M : ℕ → Submodule R[ε] (ι → R[ε]))
    (L : ℕ → Submodule R'[ε] (ι → R'[ε])) {B : Type} [CommRing B] [Algebra ℂ B]
    (φ : R[ε] ⊗[ℂ] R'[ε] →ₐ[ℂ] B) : Prop :=
  φ (epsLeft R R') = φ (epsRight R R') ∧
    Rel B (φ (epsLeft R R')) (fun k => coordMap (φ.comp includeLeft).toRingHom (M k))
      fun k => coordMap (φ.comp includeRight).toRingHom (L k)

/-- **The ideal of the functions vanishing at the related pairs.** -/
def deformedLocusIdeal (Rel : DeformedRelation ι) (M : ℕ → Submodule R[ε] (ι → R[ε]))
    (L : ℕ → Submodule R'[ε] (ι → R'[ε])) : Ideal (R[ε] ⊗[ℂ] R'[ε]) where
  carrier := {x | ∀ (B : Type) [CommRing B] [Algebra ℂ B] (φ : R[ε] ⊗[ℂ] R'[ε] →ₐ[ℂ] B),
    IsRelatedAt Rel M L φ → φ x = 0}
  add_mem' hx hy B _ _ φ h := by rw [map_add, hx B φ h, hy B φ h, add_zero]
  zero_mem' B _ _ φ _ := map_zero φ
  smul_mem' r x hx B _ _ φ h := by rw [smul_eq_mul, map_mul, hx B φ h, mul_zero]

variable {Rel : DeformedRelation ι} {M : ℕ → Submodule R[ε] (ι → R[ε])}
  {L : ℕ → Submodule R'[ε] (ι → R'[ε])}

/-- The two parameters agree on the deformed locus. -/
theorem epsLeft_sub_epsRight_mem :
    epsLeft R R' - epsRight R R' ∈ deformedLocusIdeal Rel M L := fun B _ _ φ h => by
  rw [map_sub, h.1, sub_self]

/-- Forgetting both parameters is surjective. -/
theorem reduceBoth_surjective : Function.Surjective (reduceBoth R R') :=
  TensorProduct.map_surjective (fun r => ⟨inl r, fst_inl R r⟩) fun r => ⟨inl r, fst_inl R' r⟩

/-- It kills only the combinations of the parameters. -/
theorem ker_reduceBoth_le :
    RingHom.ker (reduceBoth R R') ≤ Ideal.span {epsLeft R R', epsRight R R'} := by
  rw [Algebra.TensorProduct.map_ker _ _ (fun r => ⟨inl r, fst_inl R r⟩)
    fun r => ⟨inl r, fst_inl R' r⟩]
  have hker : ∀ {T : Type} [CommRing T] [Algebra ℂ T] {x : T[ε]},
      x ∈ RingHom.ker (fstHom ℂ T T) → x ∈ Ideal.span {(ε : T[ε])} := fun {T} _ _ x hx => by
    refine Ideal.mem_span_singleton'.2 ⟨inl x.snd, ?_⟩
    have h : x.fst = 0 := hx
    ext <;> simp [h]
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
    (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 (hker hx)
    rw [Ideal.mem_comap, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 (hker hx)
    rw [Ideal.mem_comap, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- Points of the special fibre are points with parameter zero. -/
theorem reduceBoth_eps {A : Type} [CommRing A] [Algebra ℂ A] (χ : R ⊗[ℂ] R' →ₐ[ℂ] A) :
    χ (reduceBoth R R' (epsLeft R R')) = 0 ∧ χ (reduceBoth R R' (epsRight R R')) = 0 := by
  constructor <;> simp [reduceBoth, epsLeft, epsRight]

variable (Rel M L) in
/-- The related pairs of parameter zero are the points of `I`. -/
def HasSpecialFibre (I : Ideal (R ⊗[ℂ] R')) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (χ : R ⊗[ℂ] R' →ₐ[ℂ] A),
    (∀ x ∈ I, χ x = 0) ↔ IsRelatedAt Rel M L (χ.comp (reduceBoth R R'))

variable (Rel M L) in
/-- The related pairs are the points of some ideal. -/
def IsClosedDeformedRelation : Prop :=
  ∃ E : Ideal (R[ε] ⊗[ℂ] R'[ε]), ∀ (B : Type) [CommRing B] [Algebra ℂ B]
    (φ : R[ε] ⊗[ℂ] R'[ε] →ₐ[ℂ] B), (∀ x ∈ E, φ x = 0) ↔ IsRelatedAt Rel M L φ

/-- **The special fibre** of a closed deformed locus. -/
theorem map_deformedLocusIdeal {I : Ideal (R ⊗[ℂ] R')} (hI : HasSpecialFibre Rel M L I)
    (hE : IsClosedDeformedRelation Rel M L) :
    (deformedLocusIdeal Rel M L).map (reduceBoth R R') = I := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 ?_) ?_
  · exact Ideal.Quotient.eq_zero_iff_mem.1 (hx _ ((Ideal.Quotient.mkₐ ℂ I).comp (reduceBoth R R'))
      ((hI _ _).1 fun y hy => Ideal.Quotient.eq_zero_iff_mem.2 hy))
  · obtain ⟨E, hE⟩ := hE
    let χ := Ideal.Quotient.mkₐ ℂ (Ideal.map (reduceBoth R R') (deformedLocusIdeal Rel M L))
    have h : IsRelatedAt Rel M L (χ.comp (reduceBoth R R')) := (hE _ _).1 fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ fun B _ _ φ hφ => (hE B φ).2 hφ x hx)
    exact fun x hx => Ideal.Quotient.eq_zero_iff_mem.1 ((hI _ χ).2 h x hx)

/-- Functions vanishing on the special fibre vanish on the deformation up to the parameter. -/
theorem mem_sup_of_reduceBoth_mem {I : Ideal (R ⊗[ℂ] R')} (hI : HasSpecialFibre Rel M L I)
    (hE : IsClosedDeformedRelation Rel M L) {g : R[ε] ⊗[ℂ] R'[ε]} (hg : reduceBoth R R' g ∈ I) :
    g ∈ deformedLocusIdeal Rel M L ⊔ Ideal.span {epsLeft R R'} := by
  rw [← map_deformedLocusIdeal hI hE,
    Ideal.mem_map_iff_of_surjective (reduceBoth R R') reduceBoth_surjective] at hg
  obtain ⟨x, hx, hxg⟩ := hg
  have hker : g - x ∈ RingHom.ker (reduceBoth R R') := by
    rw [RingHom.mem_ker, map_sub, hxg, sub_self]
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 (ker_reduceBoth_le hker)
  rw [show g = (x - v * (epsLeft R R' - epsRight R R')) + (u + v) * epsLeft R R' by
    linear_combination -huv]
  exact add_mem (Ideal.mem_sup_left (sub_mem hx (Ideal.mul_mem_left _ v epsLeft_sub_epsRight_mem)))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))

/-- **Flatness**: if the special fibre lifts over dual numbers, only multiples of the parameter
are killed by it on the deformed locus. -/
theorem mem_sup_of_eps_mul_mem {I : Ideal (R ⊗[ℂ] R')} (hI : HasSpecialFibre Rel M L I)
    (hE : IsClosedDeformedRelation Rel M L)
    (hlift : ∃ ψ : R[ε] ⊗[ℂ] R'[ε] →ₐ[ℂ] ((R ⊗[ℂ] R') ⧸ I)[ε], ψ (epsLeft R R') = ε ∧
      (fstHom ℂ _ _).comp ψ = (Ideal.Quotient.mkₐ ℂ I).comp (reduceBoth R R') ∧
      IsRelatedAt (B := ((R ⊗[ℂ] R') ⧸ I)[ε]) Rel M L ψ)
    {g : R[ε] ⊗[ℂ] R'[ε]} (hg : epsLeft R R' * g ∈ deformedLocusIdeal Rel M L) :
    g ∈ deformedLocusIdeal Rel M L ⊔ Ideal.span {epsLeft R R'} := by
  obtain ⟨ψ, hψε, hψ, hrel⟩ := hlift
  have h := hg ((R ⊗[ℂ] R') ⧸ I)[ε] ψ hrel
  rw [map_mul, hψε] at h
  have h2 : (ψ g).fst = 0 := by simpa using congrArg TrivSqZeroExt.snd h
  refine mem_sup_of_reduceBoth_mem hI hE (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  exact (DFunLike.congr_fun hψ g).symm.trans h2

end CautisKamnitzer

end
