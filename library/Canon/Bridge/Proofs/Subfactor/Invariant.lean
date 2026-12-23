import Canon.Bridge.Proofs.Subfactor.Lattice
import Canon.Lemmas.Subfactor.TowerRelativeCommutantIso
import Canon.Lemmas.Subfactor.TowerWords
import Canon.Subfactor.StandardInvariant
import Canon.Other.Proofs.Lemmas.Subfactor.TowerUnion
import Canon.Other.Proofs.Lemmas.Subfactor.TowerMarkov
import Canon.Other.Proofs.Subfactor.StandardInvariant

/-!
# Bridge: the standard invariant read off a tower of the other part of the library

If the levels of a Jones tower of the other part of the library, inside their union, form a Jones tower of
`N ⊆ M`, and a tracial standard λ-lattice is the standard invariant of `N ⊆ M`, then the same
λ-lattice is the standard invariant read off that tower: the uniqueness of the Jones tower gives
the identification, and the trace of the lattice is recovered from the horizontal expectations.
-/

open scoped ENNReal

namespace Subfactor

universe u w z

open Canon.FiniteVonNeumannAlgebra (tr)
open Tower (mem_relativeCommutant_iff mem_of_mem_relativeCommutant)

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- An isomorphism realising a tracial λ-lattice on a Jones tower and compatible with the
horizontal expectations carries the trace of the lattice to the trace of the tower. -/
theorem tr_realisation_eq {B : Type z} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {t : B →ₗ[ℂ] ℂ}
    (hT : IsAlgebraicJonesTower T e t) (L : LambdaLattice 𝔄)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφR : ∀ i j (x : L.toCommutingSquareLattice.alg i (j + 1)), ∀ z ∈ T j,
      t (φ (L.toCommutingSquareLattice.condR i j x) * z) = t (φ x * z)) (x : 𝔄) :
    t (φ x) = L.tr x := by
  obtain ⟨n, hn⟩ := L.exists_mem_alg x
  induction n generalizing x with
  | zero =>
    rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hn
    obtain ⟨c, rfl⟩ := hn
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, SetLike.val_smul, map_smul,
      map_smul, OneMemClass.coe_one, hT.tr_one, L.tr_one]
  | succ n ih =>
    have h := hφR 0 n ⟨x, hn⟩ 1 (one_mem _)
    rw [mul_one, mul_one] at h
    change t (φ (L.cond 0 n x)) = t (φ x) at h
    rw [← L.tr_cond 0 n x, ← ih _ (L.cond_mem 0 n x)]
    exact h.symm

/-- If the levels of a Jones tower of the other part of the library form, in their union, a Jones tower of
`N ⊆ M`, a tracial standard λ-lattice that is the standard invariant of `N ⊆ M` is the standard
invariant read off that tower. -/
theorem isStandardInvariant_other_of_isJonesTower {M' : Type u} [CStarAlgebra M']
    [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M'] {P : Canon.Subfactor M'}
    (T' : P.JonesTower) (U : ℕ → StarSubalgebra ℂ T'.Union) (e' : ℕ → T'.Union)
    (hU : ∀ j x, x ∈ U j ↔ ∃ X, T'.toUnion j X = x)
    (he' : ∀ n, e' (n + 1) = T'.toUnion (n + 2) (T'.proj n))
    (hJ' : IsJonesTower N M U e' T'.unionTr) (L : LambdaLattice 𝔄)
    (h : IsStandardInvariant N M L.toCommutingSquareLattice) (hL : L.IsStandard) :
    T'.IsStandardInvariant (L.toOther hL) := by
  obtain ⟨-, B, _, _, _, _, T, e, t, hJ, φ, hφ, hφe, hφR, -⟩ := h
  have hT := hJ.isAlgebraic
  obtain ⟨Ψ, hΨ, hΨe, hΨtr, -, -⟩ := hJ.exists_starAlgEquiv_iSup_relativeCommutant hJ'
  let Φ := φ.trans Ψ
  have hΦtr : ∀ x, T'.unionTr (Φ x) = L.tr x := fun x => by
    rw [StarAlgEquiv.trans_apply, hΨtr]
    exact tr_realisation_eq hT L φ hφR x
  have hΦmem : ∀ i j x, x ∈ L.alg i j ↔
      (Φ x : T'.Union) ∈ relativeCommutant (U i) (U j) := fun i j x => by
    rw [StarAlgEquiv.trans_apply, hΨ i j (φ x)]
    exact hφ i j x
  have hΦe : ∀ j, (Φ (L.e j) : T'.Union) = e' j := fun j => by
    rw [StarAlgEquiv.trans_apply]
    exact hΨe j _ (hφe j)
  have hrange : ∀ j (x : L.alg 0 j), (Φ x : T'.Union) ∈ (T'.toUnion j).range := fun j x =>
    (hU j _).1 (mem_of_mem_relativeCommutant ((hΦmem 0 j x).1 x.2))
  let V : StarSubalgebra ℂ T'.Union := ⨆ j, relativeCommutant (U 0) (U j)
  let Φ' : 𝔄 →⋆ₐ[ℂ] T'.Union := V.subtype.comp Φ.toStarAlgHom
  let g : ∀ j, (L.toOther hL).alg 0 j →⋆ₐ[ℂ] T'.obj j := fun j =>
    ((StarAlgEquiv.ofInjective (T'.toUnion j) (T'.toUnion_injective j)).symm :
        (T'.toUnion j).range →⋆ₐ[ℂ] T'.obj j).comp
      ((Φ'.comp (L.alg 0 j).subtype).codRestrict _ (hrange j))
  have hg : ∀ j (x : L.alg 0 j), T'.toUnion j (g j x) = Φ x := fun j x =>
    congrArg Subtype.val ((StarAlgEquiv.ofInjective (T'.toUnion j)
      (T'.toUnion_injective j)).apply_symm_apply ⟨_, hrange j x⟩)
  refine ⟨?_, g, fun j x => ?_, fun i j hij => ?_, fun n => ?_, fun j x => ?_⟩
  · have h1 : T'.unionTr (e' 1) = ((P.index.toReal⁻¹ : ℝ) : ℂ) := by
      have := T'.tr_incl_mul_proj 0 1
      rwa [map_one, one_mul, Canon.FiniteVonNeumannAlgebra.tr_one, mul_one,
        ← T'.unionTr_toUnion (0 + 2), ← he' 0] at this
    have h2 : T'.unionTr (e' 1) = ((L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := by
      rw [← hΦe 1, hΦtr, L.tr_e le_rfl]
      norm_cast
    show P.index = ENNReal.ofReal (L.modulus⁻¹ ^ 2)⁻¹
    rw [← Complex.ofReal_injective (h1.symm.trans h2), inv_inv,
      ENNReal.ofReal_toReal T'.hasFiniteIndex]
  · refine T'.toUnion_injective (j + 1) ?_
    rw [T'.toUnion_incl, hg j x]
    exact hg (j + 1) _
  · have key : ∀ X : T'.obj j, X ∈ T'.higherRelativeCommutant hij ↔
        T'.toUnion j X ∈ relativeCommutant (U i) (U j) := fun X => by
      rw [T'.mem_higherRelativeCommutant_iff, mem_relativeCommutant_iff]
      refine ⟨fun hX => ⟨(hU j _).2 ⟨X, rfl⟩, fun s hs => ?_⟩, fun hX a => ?_⟩
      · obtain ⟨a, rfl⟩ := (hU i s).1 hs
        rw [← T'.toUnion_inclLE hij a, ← map_mul, ← map_mul, hX a]
      · refine T'.toUnion_injective j ?_
        rw [map_mul, map_mul, T'.toUnion_inclLE hij a]
        exact hX.2 _ ((hU i _).2 ⟨a, rfl⟩)
    refine Set.Subset.antisymm ?_ fun X hX => ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine (key _).2 ?_
      rw [hg j x]
      exact (hΦmem i j x).1 hx
    · have hX' : T'.toUnion j X ∈ relativeCommutant (U i) (U j) := (key X).1 hX
      have hV : T'.toUnion j X ∈
          (⨆ j, relativeCommutant (U 0) (U j) : StarSubalgebra ℂ T'.Union) := by
        refine le_iSup (fun j => relativeCommutant (U 0) (U j)) j
          (mem_relativeCommutant_iff.2 ⟨mem_of_mem_relativeCommutant hX', fun s hs => ?_⟩)
        exact (mem_relativeCommutant_iff.1 hX').2 s
          (hJ'.isAlgebraic.mono_le (Nat.zero_le i) hs)
      have hy : Φ.symm ⟨_, hV⟩ ∈ L.alg i j := by
        rw [hΦmem, Φ.apply_symm_apply]
        exact hX'
      refine ⟨⟨_, L.alg_mono i j 0 j (Nat.zero_le i) le_rfl hy⟩, hy, ?_⟩
      refine T'.toUnion_injective j ((hg j _).trans ?_)
      rw [Φ.apply_symm_apply]
  · refine T'.toUnion_injective (n + 2) ((hg (n + 2) _).trans ?_)
    rw [hΦe (n + 1), he']
  · rw [← T'.unionTr_toUnion, hg j x]
    exact hΦtr x

end Subfactor
