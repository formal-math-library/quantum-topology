/-
Markings with one chart induce the same orientations.
-/
import Canon.Lemmas.Casson.BasisOrientation
import Canon.Lemmas.Casson.SymplecticOrientation
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.LinearAlgebra.SymplecticPairs
import Canon.Lemmas.SU2Rep.FoxSumInvariance
import Canon.Lemmas.Casson.PolygonLoop

/-!
# Markings with one chart induce the same orientations

The chart of a marking fixes its loop, so the products of commutators of the bases of two markings
with one chart are conjugate.  Two free bases of `2 g` elements with conjugate products of
commutators differ by an endomorphism of the free group that fixes the product of commutators,
followed by a conjugation.  This endomorphism keeps the symplectic form and has determinant one
on first homology; hence the changes of the bases of the two handlebodies have determinants of
one sign, and orientations that follow one marking follow all markings with its chart.

## Main results

* `Casson.exists_relatorEndomorphism`: the endomorphism between two such bases.
* `Casson.det_exponentSum_eq_one`: its determinant on first homology.
* `Casson.det_basisMatrix_mul_pos`: the signs of the changes of the bases of the handlebodies.
* `Casson.exists_orientations_of_chart`: orientations that follow every marking with a given
  chart.
-/

noncomputable section

open Matrix SU2Rep
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace Casson

variable {F Γ : Type*} [Group F] [Group Γ] {g : ℕ}

/-- The places of the members of the pairs: `(i, e)` is at `2 i + e`. -/
def pairPlace (g : ℕ) : Fin g × Fin 2 ≃ Fin (2 * g) :=
  finProdFinEquiv.trans (finCongr (mul_comm g 2))

/-- The place of a member of a pair. -/
theorem val_pairPlace (i : Fin g) (e : Fin 2) : (pairPlace g (i, e) : ℕ) = 2 * i + e := by
  simp [pairPlace, finProdFinEquiv]
  omega

omit [Group F] in
/-- The terms of even index are the first members of the pairs. -/
theorem evenTerms_eq (c : Fin (2 * g) → F) (i : Fin g) :
    evenTerms c i = c (pairPlace g (i, 0)) :=
  congrArg c (Fin.ext (by simp [val_pairPlace]))

omit [Group F] in
/-- The terms of odd index are the second members of the pairs. -/
theorem oddTerms_eq (c : Fin (2 * g) → F) (i : Fin g) :
    oddTerms c i = c (pairPlace g (i, 1)) :=
  congrArg c (Fin.ext (by simp [val_pairPlace]))

/-- The product of commutators as the one used for surface groups. -/
theorem commutatorWord_eq (c : Fin (2 * g) → F) :
    commutatorWord c = commutatorProd (evenTerms c) (oddTerms c) g := by
  unfold commutatorProd
  rw [List.take_of_length_le (by simp)]
  rfl

variable (c c' : FreeGroupBasis (Fin (2 * g)) F)

/-- Two free bases with conjugate products of commutators differ by an endomorphism of the free
group that fixes the product of commutators, followed by a conjugation. -/
theorem exists_relatorEndomorphism (h : IsConj (commutatorWord c) (commutatorWord c')) :
    ∃ (s : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2)) (k : F),
      s (commutatorProd (fun i => FreeGroup.of (i, 0)) (fun i => FreeGroup.of (i, 1)) g) =
          commutatorProd (fun i => FreeGroup.of (i, 0)) (fun i => FreeGroup.of (i, 1)) g ∧
      ∀ j, c' (pairPlace g j) =
        k * FreeGroup.lift (fun l => c (pairPlace g l)) (s (FreeGroup.of j)) * k⁻¹ := by
  obtain ⟨k, hk⟩ := isConj_iff.1 h
  set e := (c.reindex (pairPlace g).symm).repr
  have he : ∀ j, e.symm (FreeGroup.of j) = c (pairPlace g j) := fun j => by
    refine e.symm_apply_eq.2 ?_
    simpa [e] using ((c.reindex (pairPlace g).symm).repr_apply_coe j).symm
  have hlift : FreeGroup.lift (fun l => c (pairPlace g l)) = e.symm.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun j => by simp [he]
  set R := commutatorProd (fun i : Fin g => FreeGroup.of (i, (0 : Fin 2)))
    (fun i => FreeGroup.of (i, (1 : Fin 2))) g with hR
  have hW : e.symm R = commutatorWord c := by
    rw [commutatorWord_eq, funext (evenTerms_eq c), funext (oddTerms_eq c), hR]
    rw [← MulEquiv.coe_toMonoidHom, SU2Rep.map_commutatorProd]
    simp [he]
  refine ⟨(e.toMonoidHom.comp (MulAut.conj k⁻¹).toMonoidHom).comp
    (FreeGroup.lift fun l => c' (pairPlace g l)), k, ?_, fun j => ?_⟩
  · have hW' : FreeGroup.lift (fun l => c' (pairPlace g l)) R = commutatorWord c' := by
      rw [commutatorWord_eq, funext (evenTerms_eq c'), funext (oddTerms_eq c'), hR,
        SU2Rep.map_commutatorProd]
      simp
    simp only [MonoidHom.comp_apply, hW', MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rw [← hk, show k⁻¹ * (k * commutatorWord c * k⁻¹) * k = commutatorWord c by group, ← hW,
      MulEquiv.apply_symm_apply]
  · simp [hlift, mul_assoc]

/-- The images of a second basis with a conjugate product of commutators are standard generators
when those of the first are. -/
theorem isStandardGenerators_of_isConj (h : IsConj (commutatorWord c) (commutatorWord c'))
    (p : F →* Γ) (hab : IsStandardGenerators (fun i => p (evenTerms c i))
      (fun i => p (oddTerms c i))) :
    IsStandardGenerators (fun i => p (evenTerms c' i)) (fun i => p (oddTerms c' i)) := by
  let e : Fin g ⊕ Fin g ≃ Fin (2 * g) := Equiv.ofBijective _ (bijective_sumElim_even_odd g)
  set R := commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
    (fun j => FreeGroup.of (Sum.inr j)) g
  have hφ : ∀ b : FreeGroupBasis (Fin (2 * g)) F,
      ∃ φ : FreeGroup (Fin g ⊕ Fin g) ≃* F, φ R = commutatorWord b ∧
        FreeGroup.lift (Sum.elim (fun i => p (evenTerms b i)) fun i => p (oddTerms b i)) =
          p.comp φ.toMonoidHom := fun b => by
    set φ := (b.reindex e.symm).repr.symm
    have he : ∀ j, φ (FreeGroup.of j) = b (e j) := fun j => by
      refine (b.reindex e.symm).repr.symm_apply_eq.2 ?_
      simpa using ((b.reindex e.symm).repr_apply_coe j).symm
    refine ⟨φ, ?_, FreeGroup.ext_hom _ _ ?_⟩
    · rw [commutatorWord_eq, ← MulEquiv.coe_toMonoidHom, SU2Rep.map_commutatorProd]
      simp only [MulEquiv.coe_toMonoidHom, he]
      rfl
    · rintro (j | j) <;> simp [he] <;> rfl
  obtain ⟨φ, hφR, hφp⟩ := hφ c
  obtain ⟨φ', hφR', hφp'⟩ := hφ c'
  obtain ⟨hsurj, hker⟩ := hab
  rw [hφp] at hsurj hker
  have hps : Function.Surjective p := fun y => let ⟨x, hx⟩ := hsurj y; ⟨_, hx⟩
  have hpk : p.ker = Subgroup.normalClosure {commutatorWord c'} := by
    have h1 : p.ker = (Subgroup.normalClosure {R}).map φ.toMonoidHom := by
      rw [← hker, ← MonoidHom.comap_ker, Subgroup.map_comap_eq_self_of_surjective φ.surjective]
    rw [h1, Subgroup.map_normalClosure _ _ φ.surjective, Set.image_singleton,
      MulEquiv.coe_toMonoidHom, hφR]
    obtain ⟨k, hk⟩ := isConj_iff.1 h
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
    · rintro _ rfl
      have := (inferInstance : (Subgroup.normalClosure {commutatorWord c'}).Normal).conj_mem _
        (Subgroup.subset_normalClosure (Set.mem_singleton (commutatorWord c'))) k⁻¹
      rw [← hk] at this ⊢
      rwa [inv_inv, show k⁻¹ * (k * commutatorWord c * k⁻¹) * k = commutatorWord c by group]
        at this
    · rintro _ rfl
      rw [← hk]
      exact (inferInstance : (Subgroup.normalClosure {commutatorWord c}).Normal).conj_mem _
        (Subgroup.subset_normalClosure rfl) k
  refine ⟨?_, ?_⟩
  · rw [hφp']
    exact hps.comp φ'.surjective
  · rw [hφp', ← MonoidHom.comap_ker, hpk, ← hφR', ← MulEquiv.coe_toMonoidHom, ← Set.image_singleton,
      ← Subgroup.map_normalClosure _ _ φ'.surjective,
      Subgroup.comap_map_eq_self_of_injective φ'.injective]

/-- A second basis with a conjugate product of commutators gives the same symplectic
orientation. -/
theorem isSymplecticOrientation_of_isConj {n : ℕ} [HasTraceCharts Γ n] (p : F →* Γ)
    (h : IsConj (commutatorWord c) (commutatorWord c'))
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    (ho : IsSymplecticOrientation (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) o) :
    IsSymplecticOrientation (fun i => p (evenTerms c' i)) (fun i => p (oddTerms c' i)) o := by
  obtain ⟨hab, hall⟩ := ho
  have hab' := isStandardGenerators_of_isConj c c' h p hab
  obtain ⟨s, k, hs, hj⟩ := exists_relatorEndomorphism c c' h
  have hpair : ∀ (b : FreeGroupBasis (Fin (2 * g)) F) (j : Fin g × Fin 2),
      ![p (evenTerms b j.1), p (oddTerms b j.1)] j.2 = p (b (pairPlace g j)) := fun b j => by
    obtain ⟨i, e⟩ := j
    fin_cases e <;> simp [evenTerms_eq, oddTerms_eq]
  have hgen : ∀ j : Fin g × Fin 2, ![p (evenTerms c' j.1), p (oddTerms c' j.1)] j.2 =
      p k * FreeGroup.lift (fun l : Fin g × Fin 2 =>
        ![p (evenTerms c l.1), p (oddTerms c l.1)] l.2) (s (FreeGroup.of j)) * (p k)⁻¹ :=
      fun j => by
    rw [hpair, hj, map_mul, map_mul, map_inv, funext (hpair c)]
    exact congrArg (fun z => p k * z * (p k)⁻¹)
      (DFunLike.congr_fun (FreeGroup.ext_hom
        (p.comp (FreeGroup.lift fun l => c (pairPlace g l)))
        (FreeGroup.lift fun l => p (c (pairPlace g l))) fun l => by simp) _)
  have key : ∀ ρ u v, goldmanPairing hab' ρ u v = goldmanPairing hab ρ u v := fun ρ u v =>
    goldmanForm_eq_of_relatorEndomorphism (a' := fun i => p (evenTerms c' i))
      (b' := fun i => p (oddTerms c' i)) hab.commutatorProd_eq_one s hs (p k) hgen u.2 v.2
  have e : ∀ ρ (γ : Fin n → Γ),
      IsPositiveSymplecticFrame hab' ρ γ ↔ IsPositiveSymplecticFrame hab ρ γ := fun ρ γ =>
    ⟨fun ⟨f, h, hd⟩ => ⟨f, (Matrix.ext fun i j => (key ρ (f i) (f j)).symm).trans h, hd⟩,
      fun ⟨f, h, hd⟩ => ⟨f, (Matrix.ext fun i j => key ρ (f i) (f j)).trans h, hd⟩⟩
  refine ⟨hab', fun ρ hρ => ?_⟩
  obtain ⟨⟨γ, hγ⟩, hp⟩ := hall ρ hρ
  exact ⟨⟨γ, (e ρ γ).2 hγ⟩, fun γ hγ => hp γ ((e ρ γ).1 hγ)⟩

/-- The change between two bases with conjugate products of commutators has determinant one on
first homology. -/
theorem det_exponentSum_eq_one (h : IsConj (commutatorWord c) (commutatorWord c')) :
    (Matrix.of fun k s : Fin (2 * g) => exponentSum c (c' s) k).det = 1 := by
  set E : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ :=
    Matrix.of fun k s => exponentSum c (c' s) k
  obtain ⟨q, hq⟩ := exponentSum_hom c
  obtain ⟨s, a, hs, hj⟩ := exists_relatorEndomorphism c c' h
  set π : Fin (2 * g) → Multiplicative (Fin (2 * g) → ℤ) →* Multiplicative ℤ := fun k =>
    AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin (2 * g) => ℤ) k)
  have hπ : ∀ k y, (π k (q y)).toAdd = exponentSum c y k := fun k y => congrFun (hq y) k
  set B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ := Matrix.of fun i j =>
    if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then 1
    else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1 then -1 else 0
  have hB : ∀ (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) k l, (S * B * Sᵀ) k l =
      ∑ i : Fin g, (S k (pairPlace g (i, 0)) * S l (pairPlace g (i, 1)) -
        S k (pairPlace g (i, 1)) * S l (pairPlace g (i, 0))) := fun S k l => by
    have hBe : ∀ (i i' : Fin g) (e e' : Fin 2), B (pairPlace g (i, e)) (pairPlace g (i', e')) =
        if i = i' then ((e' : ℕ) : ℤ) - ((e : ℕ) : ℤ) else 0 := fun i i' e e' => by
      simp only [B, of_apply, val_pairPlace, Fin.ext_iff]
      fin_cases e <;> fin_cases e' <;> simp <;> split_ifs <;> omega
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← (pairPlace g).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← (pairPlace g).sum_comp, Fintype.sum_prod_type, hBe, Fin.sum_univ_two, mul_ite,
      mul_zero, ite_mul, zero_mul]
    simp
    ring
  have key : E * B * Eᵀ = B := by
    ext k l
    have e := foxSum_eq_of_relatorEndomorphism (TwoCocycle.cup (π k) (π l))
      (a := fun i => q (c (pairPlace g (i, 0)))) (b := fun i => q (c (pairPlace g (i, 1))))
      (a' := fun i => q (c' (pairPlace g (i, 0)))) (b' := fun i => q (c' (pairPlace g (i, 1))))
      (commutatorProd_eq_one_of_commute _ _ (fun _ => mul_comm _ _) g) s hs (q a) (fun j => by
        have hv : ∀ (b : Fin (2 * g) → F) (l : Fin g × Fin 2),
            ![q (b (pairPlace g (l.1, 0))), q (b (pairPlace g (l.1, 1)))] l.2 =
              q (b (pairPlace g l)) := fun b l => by
          obtain ⟨i, e⟩ := l
          fin_cases e <;> rfl
        rw [hv, hj, map_mul, map_mul, map_inv, funext (hv c)]
        exact congrArg (fun z => q a * z * (q a)⁻¹)
          (DFunLike.congr_fun (FreeGroup.ext_hom
            (q.comp (FreeGroup.lift fun l => c (pairPlace g l)))
            (FreeGroup.lift fun l => q (c (pairPlace g l))) fun l => by simp) _))
    rw [foxSum_cup, foxSum_cup] at e
    simp only [hπ] at e
    rw [hB, show B k l = ((1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) * B *
      (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)ᵀ : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) k l by
      simp, hB]
    simp only [exponentSum_self] at e
    refine Int.cast_injective (α := ℝ) ?_
    push_cast
    refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp [Pi.single_apply, Matrix.one_apply]
  have hdet := det_eq_one_of_transpose_mul_pairs_mul Eᵀ (by rw [transpose_transpose]; exact key)
  rwa [det_transpose] at hdet

/-- The exponent sums of the images of a second basis, in those of the images of the first one,
with a change of the basis of the target. -/
theorem exponentSum_change {G : Type*} [Group G] (x x' : FreeGroupBasis (Fin g) G) (j : F →* G)
    (a : Fin g) (s : Fin (2 * g)) :
    exponentSum x (j (c s)) a =
      ∑ k, (∑ b, basisMatrix x x' b a * exponentSum x' (j (c' k)) b) * exponentSum c' (c s) k := by
  rw [exponentSum_map c' x j (c s) a]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, show exponentSum x (j (c' k)) a =
    exponentSum x (MonoidHom.id _ (j (c' k))) a from rfl, exponentSum_map x' x]
  simp [basisMatrix, mul_comm]

/-- The changes of the free bases of the two handlebodies between positively related families
with conjugate products of commutators have determinants of one sign. -/
theorem det_basisMatrix_mul_pos {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h : IsConj (commutatorWord c) (commutatorWord c')) (j₁ : F →* G₁) (j₂ : F →* G₂)
    {x₁ x₁' : FreeGroupBasis (Fin g) G₁} {x₂ x₂' : FreeGroupBasis (Fin g) G₂}
    (hc : IsPositiveBasis c x₁ x₂ j₁ j₂) (hc' : IsPositiveBasis c' x₁' x₂' j₁ j₂) :
    0 < (basisMatrix x₁ x₁').det * (basisMatrix x₂ x₂').det := by
  let e : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
  set E : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ :=
    Matrix.of fun k s => exponentSum c' (c s) k
  set P := (fromBlocks (basisMatrix x₁ x₁')ᵀ 0 0 (basisMatrix x₂ x₂')ᵀ).submatrix e.symm e.symm
  have key : homologyMatrix c x₁ x₂ j₁ j₂ = P * homologyMatrix c' x₁' x₂' j₁ j₂ * E := by
    have hl : ∀ a : Fin g, (e (Sum.inl a) : ℕ) = a := fun a => by simp [e]
    have hr : ∀ a : Fin g, (e (Sum.inr a) : ℕ) = g + a := fun a => by simp [e]; omega
    ext q s
    obtain ⟨t, rfl⟩ := e.surjective q
    simp only [Matrix.mul_apply]
    rw [show (∑ k, (∑ q', P (e t) q' * homologyMatrix c' x₁' x₂' j₁ j₂ q' k) * E k s) =
        ∑ k, (∑ t', P (e t) (e t') * homologyMatrix c' x₁' x₂' j₁ j₂ (e t') k) * E k s from
      Finset.sum_congr rfl fun k _ => congrArg (· * E k s)
        (e.sum_comp fun q' => P (e t) q' * homologyMatrix c' x₁' x₂' j₁ j₂ q' k).symm]
    rcases t with a | a
    · simp only [homologyMatrix, of_apply, P, submatrix_apply, Equiv.symm_apply_apply,
        Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, transpose_apply, hl,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, a.isLt, dite_true,
        Fin.eta, Fin.is_lt]
      exact exponentSum_change c c' x₁ x₁' j₁ a s
    · have hlt : ∀ b : Fin g, ¬ g + (b : ℕ) < g := fun b => by omega
      simp only [homologyMatrix, of_apply, P, submatrix_apply, Equiv.symm_apply_apply,
        Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, hr,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hlt, dite_false]
      simp only [Nat.add_sub_cancel_left, Fin.eta]
      exact exponentSum_change c c' x₂ x₂' j₂ a s
  have hE : E.det = 1 := det_exponentSum_eq_one c' c h.symm
  have hP : P.det = (basisMatrix x₁ x₁').det * (basisMatrix x₂ x₂').det := by
    rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_transpose, det_transpose]
  rw [IsPositiveBasis] at hc hc'
  rw [key, det_mul, det_mul, hE, hP, mul_one] at hc
  exact (pos_iff_pos_of_mul_pos hc).2 hc'

section Marking

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {x₀ : M}
  {hx₀ : x₀ ∈ H₁ ∩ H₂} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ}
  {ℓ ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
  {b b' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
  {x₂ x₂' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}

/-- The chart of a marking fixes its loop, so two markings with one chart have conjugate products
of commutators. -/
theorem isConj_commutatorWord_of_isMarking (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ b x₁ x₂)
    (hm' : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ' b' x₁' x₂') :
    IsConj (commutatorWord b) (commutatorWord b') := by
  obtain rfl : ℓ = ℓ' :=
    ContinuousMap.ext fun z => Subtype.ext ((hm.2.1 z).trans (hm'.2.1 z).symm)
  exact hm.representsLoop_commutatorWord.isConj hm'.representsLoop_commutatorWord

/-- **Every marking with one chart gives the same orientations.**  When the basis of a marking
gives standard generators of the group of the surface, there are orientations of the three
irreducible loci that satisfy Casson's conventions for every marking with the chart of the given
one: for all its free bases of the three groups. -/
theorem exists_orientations_of_chart (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ b x₁ x₂)
    (hab : IsStandardGenerators
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (evenTerms b i))
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (oddTerms b i)))
    [HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)] :
    ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
        (irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)))
      (o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
        (irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)))
      (oS : Manifold.Orientation (𝓡 (6 * g - 6))
        (irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))),
      ∀ (ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
        (b' : FreeGroupBasis (Fin (2 * g))
          (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
        (x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
        (x₂' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
        IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ' b' x₁' x₂' →
          (IsPresentationOrientation x₁' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
              IsPresentationOrientation x₂' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∨
            IsPresentationOrientation x₁' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₁) ∧
              IsPresentationOrientation x₂' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₂)) ∧
            IsSymplecticOrientation
              (fun i => FundamentalGroup.map
                (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
                  C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (evenTerms b' i))
              (fun i => FundamentalGroup.map
                (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
                  C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (oddTerms b' i))
              oS := by
  obtain ⟨o₁, h₁⟩ := exists_isPresentationOrientation x₁
  obtain ⟨o₂, h₂⟩ := exists_isPresentationOrientation x₂
  obtain ⟨oS, hS⟩ := exists_isSymplecticOrientation hab
  refine ⟨o₁, o₂, oS, fun ℓ' b' x₁' x₂' hm' => ?_⟩
  have hconj := isConj_commutatorWord_of_isMarking hm hm'
  refine ⟨?_, isSymplecticOrientation_of_isConj b b' _ hconj hS⟩
  rcases mul_pos_iff.1 (det_basisMatrix_mul_pos b b' hconj _ _ hm.2.2.2 hm'.2.2.2) with
    ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩
  · exact Or.inl ⟨(isPresentationOrientation_basisChange x₁ x₁' h₁).1 p₁,
      (isPresentationOrientation_basisChange x₂ x₂' h₂).1 p₂⟩
  · exact Or.inr ⟨(isPresentationOrientation_basisChange x₁ x₁' h₁).2 p₁,
      (isPresentationOrientation_basisChange x₂ x₂' h₂).2 p₂⟩

end Marking

end Casson
