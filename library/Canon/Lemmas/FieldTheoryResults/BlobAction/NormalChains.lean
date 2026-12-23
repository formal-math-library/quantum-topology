/-
Integral chains of the normal simplices of a group.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.TranslationModel

/-!
# Chains of the normal simplices

The normal simplices of `G`, with the faces followed by normalisation, are the simplices of the
quotient of the singular simplices of `G` by right translation.

## Main definitions

* `FieldTheoryResults.BlobAction.Translation.normalD`: the boundary of their integral chains.
* `FieldTheoryResults.BlobAction.Translation.IsAcyclicNormalChains`: these chains have no homology in
  positive degrees.

## Main results

* `FieldTheoryResults.BlobAction.Translation.exists_normal_contraction`: acyclic chains are contracted.
-/

open CategoryTheory Simplicial

universe u

noncomputable section

namespace FieldTheoryResults.BlobAction.Translation

open ChainFactorization

variable {G : Type u} [TopologicalSpace G] [Group G] [ContinuousMul G]

/-- The face of a simplex, normalised. -/
def normalFace {j : ℕ} (i : Fin (j + 2)) (s : Simplex G (j + 1)) : Normal G j :=
  normalise ((TopCat.toSSet.obj (TopCat.of G)).δ i s)

/-- The normalised face does not see a translation. -/
theorem normalFace_translate {j : ℕ} (i : Fin (j + 2)) (s : Simplex G (j + 1)) (g : G) :
    normalFace i (translate s g) = normalFace i s := by
  show normalise ((TopCat.toSSet.obj (TopCat.of G)).map (SimplexCategory.δ i).op (translate s g)) = _
  rw [map_translate, normalise_translate]
  rfl

/-- The normalised face of a normalised face is the normalised iterated face. -/
theorem normalFace_normalFace {j : ℕ} (i : Fin (j + 2)) (k : Fin (j + 3))
    (s : Simplex G (j + 2)) :
    normalFace i (normalFace k s).1 =
      normalise ((TopCat.toSSet.obj (TopCat.of G)).δ i ((TopCat.toSSet.obj (TopCat.of G)).δ k s)) :=
  normalFace_translate i _ _

/-- The boundary of the integral chains of normal simplices. -/
def normalD (j : ℕ) : (Normal G (j + 1) →₀ ℤ) →ₗ[ℤ] (Normal G j →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s =>
    ∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (normalFace i s.1) 1

/-- The boundary of one normal simplex. -/
theorem normalD_single {j : ℕ} (s : Normal G (j + 1)) :
    normalD j (Finsupp.single s 1) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (normalFace i s.1) (1 : ℤ) := by
  rw [normalD, Finsupp.linearCombination_single, one_smul]

/-- Two boundaries compose to zero. -/
theorem normalD_comp (j : ℕ) : normalD (G := G) j ∘ₗ normalD (j + 1) = 0 := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, normalD_single, map_sum, map_zsmul,
    LinearMap.zero_apply, normalFace_normalFace, Finset.smul_sum, smul_smul,
    ← Finset.sum_product']
  let S : Finset (Fin (j + 3) × Fin (j + 2)) := {p | (p.1 : ℕ) ≤ (p.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij'
    (fun p hp => (p.2.succ, ⟨p.1, by have := p.2.isLt; simp [S] at hp; omega⟩))
    (fun p hp => (p.2.castSucc, ⟨p.1 - 1, by have := p.1.isLt; simp [S] at hp; omega⟩))
    (fun p hp => by simp [S] at hp ⊢; omega) (fun p hp => by simp [S] at hp ⊢; omega)
    (fun p hp => by simp) (fun p hp => by simp [S] at hp; ext <;> simp; omega) fun p hp => ?_
  simp [S] at hp
  set i : Fin (j + 2) := ⟨p.1, by have := p.2.isLt; omega⟩
  have hfun : (TopCat.toSSet.obj (TopCat.of G)).δ i
      ((TopCat.toSSet.obj (TopCat.of G)).δ p.2.succ s.1) =
        (TopCat.toSSet.obj (TopCat.of G)).δ p.2 ((TopCat.toSSet.obj (TopCat.of G)).δ p.1 s.1) := by
    rw [SSet.δ_comp_δ_apply (show i ≤ p.2 from hp) s.1]
    congr 2
  rw [hfun, ← neg_smul]
  congr 1
  simp only [i, Fin.val_succ, pow_succ]
  ring

/-- A normal simplex of dimension zero is the point at `1`. -/
instance : Subsingleton (Normal G 0) := by
  refine ⟨fun s t => Subtype.ext (simplex_ext fun z => ?_)⟩
  rw [show z = stdSimplex.vertex 0 from
    Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) z (stdSimplex.vertex 0)]
  exact s.2.trans t.2.symm

/-- The boundary of a simplex of dimension one vanishes. -/
theorem normalD_zero : normalD (G := G) 0 = 0 := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, normalD_single, LinearMap.zero_apply]
  refine (Fin.sum_univ_two _).trans ?_
  rw [Subsingleton.elim (normalFace 1 s.1) (normalFace 0 s.1)]
  simp

variable (G) in
/-- The integral chains of normal simplices have no homology in positive degrees. -/
def IsAcyclicNormalChains : Prop :=
  ∀ (j : ℕ) (x : Normal G (j + 1) →₀ ℤ), normalD j x = 0 → ∃ y, normalD (j + 1) y = x

/-- Acyclic chains of normal simplices are contracted. -/
theorem exists_normal_contraction (h : IsAcyclicNormalChains G) :
    ∃ S : ∀ j, (Normal G j →₀ ℤ) →ₗ[ℤ] (Normal G (j + 1) →₀ ℤ),
      ∀ (j : ℕ) (x : Normal G (j + 1) →₀ ℤ), normalD (j + 1) (S (j + 1) x) + S j (normalD j x) = x := by
  have step : ∀ (j : ℕ) (T : (Normal G j →₀ ℤ) →ₗ[ℤ] (Normal G (j + 1) →₀ ℤ)),
      (∀ x, normalD j (x - T (normalD j x)) = 0) →
      ∃ T' : (Normal G (j + 1) →₀ ℤ) →ₗ[ℤ] (Normal G (j + 1 + 1) →₀ ℤ),
        ∀ x, normalD (j + 1) (T' x) + T (normalD j x) = x := fun j T hT => by
    choose y hy using fun s : Normal G (j + 1) => h j _ (hT (Finsupp.single s 1))
    refine ⟨Finsupp.linearCombination ℤ y, fun x => ?_⟩
    have key : normalD (j + 1) ∘ₗ Finsupp.linearCombination ℤ y + T ∘ₗ normalD j =
        LinearMap.id := Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
        Finsupp.linearCombination_single, one_smul, LinearMap.id_apply, hy, sub_add_cancel])
    exact congr($key x)
  choose next hnext using step
  let P : ∀ j, Type u := fun j =>
    {T : (Normal G j →₀ ℤ) →ₗ[ℤ] (Normal G (j + 1) →₀ ℤ) //
      ∀ x, normalD j (x - T (normalD j x)) = 0}
  let S : ∀ j, P j := fun j =>
    Nat.rec (motive := P) ⟨0, fun x => by rw [normalD_zero]; rfl⟩
      (fun j T => ⟨next j T.1 T.2, fun x => by
        have e := hnext j T.1 T.2 (normalD (j + 1) x)
        rw [show normalD j (normalD (j + 1) x) = 0 from congr($(normalD_comp j) x), map_zero,
          add_zero] at e
        rw [map_sub, e, sub_self]⟩) j
  exact ⟨fun j => (S j).1, fun j x => hnext j (S j).1 (S j).2 x⟩

end FieldTheoryResults.BlobAction.Translation

end
