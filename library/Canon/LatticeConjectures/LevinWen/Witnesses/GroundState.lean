/-
The ground projection of the Levin–Wen Hamiltonian.
-/
import Canon.LatticeConjectures.LevinWen.Witnesses.FixedVector
import Canon.LatticeConjectures.LevinWen.Witnesses.SelfAdjoint
import Canon.LatticeConjectures.LevinWen.Witnesses.WholeSpace
import Canon.Lemmas.FusionTheory.WalkerWang.Plaquette
import Canon.Lemmas.LatticeConjectures.LevinWen.General.GroundProjection
import Canon.Lemmas.LatticeConjectures.LevinWen.General.RegionProjection

/-!
# The ground projection of the Levin–Wen Hamiltonian

The terms of the Hamiltonian are commuting idempotents, so their product is idempotent, absorbs
each of them and is not zero. As the Hamiltonian is self-adjoint, it is the orthogonal projection
onto the ground space.

## Main definitions

* `LatticeConjectures.LevinWen.termProduct`: the product of all vertex projections and all
  plaquette operators.

## Main results

* `LatticeConjectures.LevinWen.starProjection_groundSpace`: it is the ground projection.
* `LatticeConjectures.LevinWen.exists_starProjection_comp_eq`: an operator that it compresses to
  a multiple of itself is compressed by the ground projection to a multiple of that projection.
-/

namespace LatticeConjectures.LevinWen

open FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- The product of all vertex projections and all plaquette operators. -/
noncomputable def termProduct :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  ((Finset.univ : Finset V).toList.map fun v => T.vertexProj Γ b v).prod *
    ((Finset.univ : Finset F).toList.map fun p => T.plaquetteOp Γ b p).prod

variable {T Γ} (hΓ : Γ.IsTrivalent)

include hΓ

/-- The product of all terms absorbs each vertex projection and each plaquette operator, and is
idempotent. -/
theorem termProduct_absorb :
    (∀ v, T.vertexProj Γ b v * termProduct T Γ b = termProduct T Γ b ∧
      termProduct T Γ b * T.vertexProj Γ b v = termProduct T Γ b) ∧
    (∀ p, T.plaquetteOp Γ b p * termProduct T Γ b = termProduct T Γ b ∧
      termProduct T Γ b * T.plaquetteOp Γ b p = termProduct T Γ b) ∧
    termProduct T Γ b * termProduct T Γ b = termProduct T Γ b := by
  set l := ((Finset.univ : Finset V).toList.map fun v => T.vertexProj Γ b v) ++
    ((Finset.univ : Finset F).toList.map fun p => T.plaquetteOp Γ b p) with hl
  have hprod : termProduct T Γ b = l.prod := by rw [hl, List.prod_append, termProduct]
  have hcases : ∀ a ∈ l, (∃ v, T.vertexProj Γ b v = a) ∨ ∃ p, T.plaquetteOp Γ b p = a := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
      exact Or.inl ⟨v, rfl⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
      exact Or.inr ⟨p, rfl⟩
  have hcomm : ∀ a ∈ l, ∀ c ∈ l, Commute a c := by
    intro a ha c hc
    rcases hcases a ha with ⟨v, rfl⟩ | ⟨p, rfl⟩ <;> rcases hcases c hc with ⟨w, rfl⟩ | ⟨q, rfl⟩
    exacts [commute_vertexProj v w, LevinWenNet.commute_vertexProj_plaquetteOp hΓ b v q,
      (LevinWenNet.commute_vertexProj_plaquetteOp hΓ b w p).symm,
      LevinWenNet.commute_plaquetteOp hΓ b p q]
  have hidem : ∀ a ∈ l, a * a = a := by
    intro a ha
    rcases hcases a ha with ⟨v, rfl⟩ | ⟨p, rfl⟩
    exacts [(isStarProjection_vertexProj v).isIdempotentElem.eq,
      LevinWenNet.plaquetteOp_mul_self hΓ b p]
  rw [hprod]
  refine ⟨fun v => (list_prod_mul_of_mem hcomm hidem ?_).symm,
    fun p => (list_prod_mul_of_mem hcomm hidem ?_).symm, list_prod_mul_self hcomm hidem⟩
  · exact List.mem_append_left _ (List.mem_map.2 ⟨v, Finset.mem_toList.2 (Finset.mem_univ v), rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨p, Finset.mem_toList.2 (Finset.mem_univ p), rfl⟩)

/-- The product of all terms is the orthogonal projection onto the ground space. -/
theorem starProjection_groundSpace :
    (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection = termProduct T Γ b := by
  obtain ⟨hQ, hP, -⟩ := termProduct_absorb (T := T) b hΓ
  refine LatticeConjectures.starProjection_groundSpace_eq
    (Sum.elim (fun v => T.vertexProj Γ b v) fun p => T.plaquetteOp Γ b p) ?_ ?_ ?_
    (LevinWenNet.isSelfAdjoint_levinWenHamiltonian hΓ b) ?_ ?_ ?_
    (prod_vertexProj_mul_prod_plaquetteOp_ne_zero T hΓ b _ (Finset.nodup_toList _)
      fun q => Finset.mem_toList.2 (Finset.mem_univ q))
  · rintro (v | p)
    exacts [(isStarProjection_vertexProj v).isIdempotentElem.eq,
      LevinWenNet.plaquetteOp_mul_self hΓ b p]
  · rintro (v | p) (w | q)
    exacts [commute_vertexProj v w, LevinWenNet.commute_vertexProj_plaquetteOp hΓ b v q,
      (LevinWenNet.commute_vertexProj_plaquetteOp hΓ b w p).symm,
      LevinWenNet.commute_plaquetteOp hΓ b p q]
  · simp only [FusionTheory.levinWenHamiltonian, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      neg_add, sub_eq_add_neg]
  · rintro (v | p)
    exacts [(hQ v).1, (hP p).1]
  · rintro (v | p)
    exacts [(hQ v).2, (hP p).2]
  · intro ψ hψ
    suffices h : ∀ l : List (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
        EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)), (∀ a ∈ l, a ψ = ψ) → l.prod ψ = ψ by
      rw [termProduct, mul_apply_eq_comp, h _ fun a ha => ?_, h _ fun a ha => ?_]
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
        exact hψ (Sum.inl v)
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        exact hψ (Sum.inr p)
    intro l
    induction l with
    | nil => exact fun _ => one_apply_eq_self ψ
    | cons a t ih =>
      intro h
      rw [List.prod_cons, mul_apply_eq_comp, ih fun x hx => h x (List.mem_cons_of_mem _ hx),
        h a (by simp)]

/-- If the product of all terms compresses `O` to a multiple of itself, the ground projection
compresses it to a multiple of that projection. -/
theorem exists_starProjection_comp_eq
    {O : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {c : ℂ}
    (h : termProduct T Γ b * O * termProduct T Γ b = c • termProduct T Γ b) :
    ∃ z : ℂ, (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection ∘L O ∘L
        (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection =
      z • (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection := by
  refine ⟨c, ?_⟩
  rw [starProjection_groundSpace b hΓ, ← h, mul_assoc]
  rfl

end LatticeConjectures.LevinWen
