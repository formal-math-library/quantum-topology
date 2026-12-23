/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SemifieldSeed.Basic

/-!
# Transport of seeds along isomorphisms of the ambient fields

Two seeds with the same exchange matrix and the same coefficients, after a renumbering of the
labels, differ by an isomorphism of the ambient fields, and this isomorphism carries cluster
variables to cluster variables.  Without coefficients, that is over a semifield with one element,
two seeds whose exchange matrices have the same exchange type therefore have isomorphic cluster
algebras: the mutation sequence between the matrices is followed by a sequence of seeds.

## Main results

* `Cluster.SemifieldSeed.exists_algEquiv_x`: the isomorphism of the ambient fields of two seeds.
* `Cluster.SemifieldSeed.Transports.image_clusterVariables`: it respects cluster variables.
* `Cluster.SemifieldSeed.exists_algEquiv_clusterVariables_of_sameExchangeType`: the case without
  coefficients.
-/

namespace Cluster

namespace SemifieldSeed

open ClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {F' : Type*} [Field F'] [Algebra (MonoidAlgebra ℤ P) F']
  {ι ι' : Type*}

/-- The ambient field of a seed is the field of fractions of the polynomial ring in its cluster:
the evaluation map of the fractions is bijective. -/
theorem exists_fractions_algEquiv {x : ι → F} (hx : AlgebraicIndependent (MonoidAlgebra ℤ P) x)
    (hgen : Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range x) = ⊤)
    [IsDomain (MonoidAlgebra ℤ P)] :
    ∃ g : FractionRing (MvPolynomial ι (MonoidAlgebra ℤ P)) ≃ₐ[MonoidAlgebra ℤ P] F,
      ∀ i, g (algebraMap (MvPolynomial ι (MonoidAlgebra ℤ P)) _ (MvPolynomial.X i)) = x i := by
  let f : MvPolynomial ι (MonoidAlgebra ℤ P) →ₐ[MonoidAlgebra ℤ P] F := MvPolynomial.aeval x
  have hf : Function.Injective f := hx
  let g : FractionRing (MvPolynomial ι (MonoidAlgebra ℤ P)) →ₐ[MonoidAlgebra ℤ P] F :=
    IsFractionRing.liftAlgHom hf
  have hg : ∀ a, g (algebraMap _ _ a) = f a := fun a => IsFractionRing.lift_algebraMap hf a
  have htop : g.toRingHom.fieldRange = ⊤ := by
    rw [eq_top_iff, ← hgen, Subfield.closure_le]
    rintro z (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨algebraMap _ _ a, g.commutes a⟩
    · exact ⟨algebraMap (MvPolynomial ι (MonoidAlgebra ℤ P)) _ (MvPolynomial.X i),
        (hg _).trans (MvPolynomial.aeval_X x i)⟩
  refine ⟨AlgEquiv.ofBijective g ⟨g.toRingHom.injective, ?_⟩,
    fun i => (hg _).trans (MvPolynomial.aeval_X x i)⟩
  exact RingHom.fieldRange_eq_top_iff.1 htop

/-- Two seeds whose labels are matched by a bijection `e` have ambient fields isomorphic over
`ℤP`, the cluster of the first going to the cluster of the second. -/
theorem exists_algEquiv_x (S : SemifieldSeed P F ι) (T : SemifieldSeed P F' ι') (e : ι ≃ ι') :
    ∃ φ : F ≃ₐ[MonoidAlgebra ℤ P] F', ∀ i, φ (S.x i) = T.x (e i) := by
  have : IsDomain (MonoidAlgebra ℤ P) := Function.Injective.isDomain
    (algebraMap (MonoidAlgebra ℤ P) F) S.algebraicIndependent.algebraMap_injective
  have hgen : Subfield.closure
      (Set.range (algebraMap (MonoidAlgebra ℤ P) F') ∪ Set.range (T.x ∘ e)) = ⊤ := by
    rw [e.surjective.range_comp]
    exact T.generates
  obtain ⟨g, hg⟩ := exists_fractions_algEquiv S.algebraicIndependent S.generates
  obtain ⟨g', hg'⟩ := exists_fractions_algEquiv
    (T.algebraicIndependent.comp e e.injective) hgen
  exact ⟨g.symm.trans g', fun i => by
    rw [← hg i, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hg' i, Function.comp_apply]⟩

/-- The map `φ` of fields and the bijection `e` of labels carry the seed `S` to the seed `T`. -/
structure Transports (φ : F →ₐ[MonoidAlgebra ℤ P] F') (e : ι ≃ ι') (S : SemifieldSeed P F ι)
    (T : SemifieldSeed P F' ι') : Prop where
  /-- The clusters correspond. -/
  x_eq : ∀ i, φ (S.x i) = T.x (e i)
  /-- The coefficients correspond. -/
  y_eq : ∀ i, S.y i = T.y (e i)
  /-- The exchange matrices correspond. -/
  B_eq : Matrix.reindex e e S.B = T.B

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {φ : F →ₐ[MonoidAlgebra ℤ P] F'} {e : ι ≃ ι'} {S : SemifieldSeed P F ι}
  {T : SemifieldSeed P F' ι'}

/-- Mutations at corresponding labels keep two seeds corresponding. -/
theorem Transports.mutate (h : Transports φ e S T) (k : ι) :
    Transports φ e (S.mutate k) (T.mutate (e k)) := by
  have hB : ∀ i j, S.B i j = T.B (e i) (e j) := fun i j => by simp [← h.B_eq]
  have hc : ∀ p : P, φ (coeff p) = coeff p := fun p => φ.commutes _
  have hv : φ (S.exchangeVariable k) = T.exchangeVariable (e k) := by
    simp only [exchangeVariable, map_div₀, map_add, map_mul, map_prod, map_pow, hc, h.x_eq,
      h.y_eq, hB]
    rw [← e.prod_comp fun i => T.x i ^ (T.B i (e k)).toNat,
      ← e.prod_comp fun i => T.x i ^ (-T.B i (e k)).toNat]
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · rcases eq_or_ne i k with rfl | hi
    · simp [SemifieldSeed.mutate, hv]
    · simp [SemifieldSeed.mutate, Function.update_of_ne hi,
        Function.update_of_ne (e.injective.ne hi), h.x_eq]
  · simp [SemifieldSeed.mutate, h.y_eq, hB]
  · simp only [SemifieldSeed.mutate, ← h.B_eq]
    exact (matrixMutation_reindex e S.B k).symm

/-- Every seed reached from `S` corresponds to one reached from `T`. -/
theorem Transports.exists_reachable (h : Transports φ e S T) {U : SemifieldSeed P F ι}
    (hU : Reachable S U) : ∃ V, Reachable T V ∧ Transports φ e U V := by
  induction hU with
  | refl => exact ⟨T, Reachable.refl T, h⟩
  | tail _ hst ih =>
    obtain ⟨V, hV, hUV⟩ := ih
    obtain ⟨k, rfl⟩ := hst
    exact ⟨V.mutate (e k), hV.trans (V.reachable_mutate _), hUV.mutate k⟩

/-- Every seed reached from `T` corresponds to one reached from `S`. -/
theorem Transports.exists_reachable' (h : Transports φ e S T) {V : SemifieldSeed P F' ι'}
    (hV : Reachable T V) : ∃ U, Reachable S U ∧ Transports φ e U V := by
  induction hV with
  | refl => exact ⟨S, Reachable.refl S, h⟩
  | tail _ hst ih =>
    obtain ⟨U, hU, hUV⟩ := ih
    obtain ⟨l, rfl⟩ := hst
    exact ⟨U.mutate (e.symm l), hU.trans (U.reachable_mutate _),
      by simpa using hUV.mutate (e.symm l)⟩

/-- The image of the cluster variables of `S` is the set of cluster variables of `T`. -/
theorem Transports.image_clusterVariables (h : Transports φ e S T) :
    φ '' S.clusterVariables = T.clusterVariables := by
  ext z
  simp only [Set.mem_image, mem_clusterVariables]
  constructor
  · rintro ⟨_, ⟨U, hU, i, rfl⟩, rfl⟩
    obtain ⟨V, hV, hUV⟩ := h.exists_reachable hU
    exact ⟨V, hV, e i, (hUV.x_eq i).symm⟩
  · rintro ⟨V, hV, i, rfl⟩
    obtain ⟨U, hU, hUV⟩ := h.exists_reachable' hV
    exact ⟨U.x (e.symm i), ⟨U, hU, _, rfl⟩, by rw [hUV.x_eq, e.apply_symm_apply]⟩

/-- Without coefficients, seeds whose exchange matrices have the same exchange type have cluster
algebras that correspond under an isomorphism of the ambient fields, and so do their cluster
variables. -/
theorem exists_algEquiv_clusterVariables_of_sameExchangeType [Subsingleton P]
    (S : SemifieldSeed P F ι) (T : SemifieldSeed P F' ι') (h : SameExchangeType S.B T.B) :
    ∃ φ : F ≃ₐ[MonoidAlgebra ℤ P] F', φ '' S.clusterVariables = T.clusterVariables ∧
      (Algebra.adjoin (MonoidAlgebra ℤ P) S.clusterVariables).map φ.toAlgHom =
        Algebra.adjoin (MonoidAlgebra ℤ P) T.clusterVariables := by
  obtain ⟨e, he⟩ := h
  have hr : Quiv.Reach (Matrix.reindex e e S.B) T.B := he
  obtain ⟨U, hU, hUB⟩ := exists_reachable_B hr.symm
  obtain ⟨φ, hφ⟩ := exists_algEquiv_x S U e
  have ht : Transports φ.toAlgHom e S U :=
    ⟨hφ, fun _ => Subsingleton.elim _ _, hUB.symm⟩
  have himage : φ.toAlgHom '' S.clusterVariables = T.clusterVariables := by
    rw [ht.image_clusterVariables, hU.clusterVariables_eq]
  refine ⟨φ, himage, ?_⟩
  rw [← Algebra.adjoin_image, himage]

end SemifieldSeed

end Cluster
