/-
The skein algebra of a group is reduced if the group is approximated by groups with reduced
skein algebras.
-/
import Canon.Lemmas.CharacterVariety.GroupSkein
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Reducedness of the skein algebra from finitely presented approximations

The skein algebra of a group `Γ` is the polynomial ring on the elements of `Γ` modulo the
relations `X 1 - 2` and `X g * X h - X (g * h) - X (g * h⁻¹)`.  That a class is nilpotent
involves finitely many elements of the group and finitely many of these relations.  So the skein
algebra of `Γ` is reduced as soon as every homomorphism to `Γ` from a free group of finite rank
which kills finitely many relators factors, through a homomorphism which kills the relators,
through a group whose skein algebra is reduced.

* `CharacterVariety.GroupSkeinAlgebra.exists_finset_mem_span_polyRelations`: an element of the
  ideal of the relations lies in the ideal of finitely many of them.
* `CharacterVariety.GroupSkeinAlgebra.isReduced_of_forall_freeGroup_factor`: the criterion.
-/

namespace CharacterVariety

namespace GroupSkeinAlgebra

open MvPolynomial

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ]

/-- The relation `X g * X h - X (g * h) - X (g * h⁻¹)` of the pair `(g, h)`. -/
noncomputable def pairRelation (R : Type*) [CommRing R] {Γ : Type*} [Group Γ] (p : Γ × Γ) :
    MvPolynomial Γ R :=
  X p.1 * X p.2 - X (p.1 * p.2) - X (p.1 * p.2⁻¹)

/-- An element of the ideal of the relations of the skein algebra lies in the ideal of `X 1 - 2`
and the relations of finitely many pairs. -/
theorem exists_finset_mem_span_polyRelations {a : MvPolynomial Γ R}
    (ha : a ∈ Ideal.span (polyRelations R Γ)) :
    ∃ Q : Finset (Γ × Γ), a ∈ Ideal.span (insert (X 1 - 2 : MvPolynomial Γ R)
      (pairRelation R '' (Q : Set (Γ × Γ)))) := by
  classical
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨q, rfl⟩
    · exact ⟨∅, Ideal.subset_span (Set.mem_insert _ _)⟩
    · refine ⟨{q}, Ideal.subset_span (Set.mem_insert_of_mem _ ⟨q, ?_, rfl⟩)⟩
      simp
  | zero => exact ⟨∅, Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q₁, h₁⟩ := hx
    obtain ⟨Q₂, h₂⟩ := hy
    refine ⟨Q₁ ∪ Q₂, Ideal.add_mem _ (Ideal.span_mono ?_ h₁) (Ideal.span_mono ?_ h₂)⟩
    · exact Set.insert_subset_insert (Set.image_mono (by simp))
    · exact Set.insert_subset_insert (Set.image_mono (by simp))
  | smul c x _ hx =>
    obtain ⟨Q, h⟩ := hx
    exact ⟨Q, Ideal.mul_mem_left _ c h⟩

/-- Under the factorisation hypothesis, finitely many elements of `Γ` and finitely many products
among them are lifted to a group with reduced skein algebra: for a finite set `S` containing `1`
and finitely many pairs `(g, h)` with `g`, `h`, `g * h`, `g * h⁻¹` in `S` there are a group `G`
with reduced skein algebra, a homomorphism `ι : G → Γ` and a map `σ : Γ → G` with `ι (σ g) = g`
on `S`, `σ 1 = 1`, `σ (g * h) = σ g * σ h` and `σ (g * h⁻¹) = σ g * (σ h)⁻¹` for the pairs. -/
theorem exists_group_of_forall_freeGroup_factor
    (h : ∀ (k : ℕ) (rels : Finset (FreeGroup (Fin k))) (φ : FreeGroup (Fin k) →* Γ),
      (∀ r ∈ rels, φ r = 1) → ∃ (G : Type) (_ : Group G) (ι : G →* Γ)
        (φ' : FreeGroup (Fin k) →* G), (∀ r ∈ rels, φ' r = 1) ∧ (∀ a, ι (φ' a) = φ a) ∧
          IsReduced (GroupSkeinAlgebra R G))
    (S : Finset Γ) (Q : Finset (Γ × Γ)) (h1 : (1 : Γ) ∈ S)
    (hQ : ∀ q ∈ Q, q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 * q.2 ∈ S ∧ q.1 * q.2⁻¹ ∈ S) :
    ∃ (G : Type) (_ : Group G) (ι : G →* Γ) (σ : Γ → G), (∀ g ∈ S, ι (σ g) = g) ∧ σ 1 = 1 ∧
      (∀ q ∈ Q, σ (q.1 * q.2) = σ q.1 * σ q.2 ∧ σ (q.1 * q.2⁻¹) = σ q.1 * (σ q.2)⁻¹) ∧
      IsReduced (GroupSkeinAlgebra R G) := by
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let idx : Γ → Fin S.card := fun g => if hg : g ∈ S then e ⟨g, hg⟩ else e ⟨1, h1⟩
  let φ : FreeGroup (Fin S.card) →* Γ := FreeGroup.lift fun i => (e.symm i : Γ)
  have hφ : ∀ g ∈ S, φ (FreeGroup.of (idx g)) = g := by
    intro g hg
    simp only [φ, idx, FreeGroup.lift_apply_of, dif_pos hg, Equiv.symm_apply_apply]
  let rels : Finset (FreeGroup (Fin S.card)) := insert (FreeGroup.of (idx 1))
    (Q.image (fun q => FreeGroup.of (idx q.1) * FreeGroup.of (idx q.2) *
        (FreeGroup.of (idx (q.1 * q.2)))⁻¹) ∪
      Q.image (fun q => FreeGroup.of (idx q.1) * (FreeGroup.of (idx q.2))⁻¹ *
        (FreeGroup.of (idx (q.1 * q.2⁻¹)))⁻¹))
  have hrels : ∀ r ∈ rels, φ r = 1 := by
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact hφ 1 h1
    rcases Finset.mem_union.1 hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨h₁, h₂, h₃, -⟩ := hQ q hq
      rw [map_mul, map_mul, map_inv, hφ _ h₁, hφ _ h₂, hφ _ h₃, mul_inv_cancel]
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨h₁, h₂, -, h₄⟩ := hQ q hq
      rw [map_mul, map_mul, map_inv, map_inv, hφ _ h₁, hφ _ h₂, hφ _ h₄, mul_inv_cancel]
  obtain ⟨G, _, ι, φ', hφ', hι, hred⟩ := h S.card rels φ hrels
  refine ⟨G, inferInstance, ι, fun g => φ' (FreeGroup.of (idx g)), fun g hg => ?_, ?_,
    fun q hq => ⟨?_, ?_⟩, hred⟩
  · rw [hι, hφ g hg]
  · exact hφ' _ (Finset.mem_insert_self _ _)
  · have h₁ := hφ' _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)))
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h₁
    exact h₁.symm
  · have h₂ := hφ' _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)))
    rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h₂
    exact h₂.symm

/-- **The skein algebra of a group is reduced if the group is approximated by groups with
reduced skein algebras**: if every homomorphism to `Γ` from a free group of finite rank which
kills finitely many relators factors, through a homomorphism which kills the relators, through a
group whose skein algebra is reduced, then the skein algebra of `Γ` is reduced. -/
theorem isReduced_of_forall_freeGroup_factor
    (h : ∀ (k : ℕ) (rels : Finset (FreeGroup (Fin k))) (φ : FreeGroup (Fin k) →* Γ),
      (∀ r ∈ rels, φ r = 1) → ∃ (G : Type) (_ : Group G) (ι : G →* Γ)
        (φ' : FreeGroup (Fin k) →* G), (∀ r ∈ rels, φ' r = 1) ∧ (∀ a, ι (φ' a) = φ a) ∧
          IsReduced (GroupSkeinAlgebra R G)) :
    IsReduced (GroupSkeinAlgebra R Γ) := by
  classical
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  -- a polynomial for the nilpotent class
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (equivPolyQuotient R Γ x)
  have hE : ∀ a : MvPolynomial Γ R,
      equivPolyQuotient R Γ (aeval (of R) a) = Ideal.Quotient.mk _ a := by
    intro a
    have hcomp : ((equivPolyQuotient R Γ : GroupSkeinAlgebra R Γ →ₐ[R] _).comp (aeval (of R))) =
        Ideal.Quotient.mkₐ R (Ideal.span (polyRelations R Γ)) := by
      apply MvPolynomial.algHom_ext
      intro g
      simp
    exact DFunLike.congr_fun hcomp a
  have hx : x = aeval (of R) p := (equivPolyQuotient R Γ).injective (by rw [hE, hp])
  have hpm : p ^ m ∈ Ideal.span (polyRelations R Γ) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hE, map_pow, ← hx, hm, map_zero]
  obtain ⟨Q, hQ⟩ := exists_finset_mem_span_polyRelations hpm
  -- the elements of the group that occur
  obtain ⟨G, _, ι, σ, hισ, hσ1, hσQ, hred⟩ := exists_group_of_forall_freeGroup_factor h
    (insert 1 (p.vars ∪ Q.biUnion fun q => {q.1, q.2, q.1 * q.2, q.1 * q.2⁻¹})) Q
    (Finset.mem_insert_self _ _) (fun q hq => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨q, hq, by simp⟩)))
  -- the class of the renamed polynomial is nilpotent, hence zero
  have hle : Ideal.span (insert (X 1 - 2 : MvPolynomial Γ R)
      (pairRelation R '' (Q : Set (Γ × Γ)))) ≤
      (Ideal.span (polyRelations R G)).comap (rename σ : MvPolynomial Γ R →ₐ[R] _) := by
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    · refine Ideal.mem_comap.2 ?_
      rw [map_sub, rename_X, hσ1, map_ofNat]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · refine Ideal.mem_comap.2 ?_
      obtain ⟨h₁, h₂⟩ := hσQ q hq
      rw [pairRelation, map_sub, map_sub, map_mul, rename_X, rename_X, rename_X, rename_X, h₁,
        h₂]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(σ q.1, σ q.2), rfl⟩)
  have hy : aeval (of R : G → GroupSkeinAlgebra R G) (rename σ p) = 0 := by
    refine hred.eq_zero _ ⟨m, ?_⟩
    rw [← map_pow, ← map_pow]
    exact polyRelations_le_ker R G _ (hle hQ)
  -- back in the skein algebra of `Γ`
  have key : aeval (of R : Γ → GroupSkeinAlgebra R Γ) p =
      map ι (aeval (of R : G → GroupSkeinAlgebra R G) (rename σ p)) := by
    rw [aeval_rename, comp_aeval_apply]
    refine hom_congr_vars (f₁ := (aeval (of R : Γ → GroupSkeinAlgebra R Γ)).toRingHom)
      (f₂ := (aeval fun g => map (R := R) ι ((of R ∘ σ) g)).toRingHom) ?_ ?_ rfl
    · ext r
      simp
    · intro g hg _
      have hg' := hισ g (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
      simp [hg']
  rw [hx, key, hy, map_zero]

end GroupSkeinAlgebra

end CharacterVariety
