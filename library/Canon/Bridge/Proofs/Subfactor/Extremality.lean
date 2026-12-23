import Canon.Bridge.Proofs.Subfactor.Algebra
import Canon.Bridge.Proofs.Subfactor.Graph
import Canon.Bridge.Proofs.Subfactor.Index
import Canon.Bridge.Proofs.Subfactor.Tower
import Canon.Lemmas.Subfactor.ProjectionGraph
import Canon.Lemmas.Subfactor.TowerMatching
import Canon.Lemmas.Subfactor.TowerWords
import Canon.Other.Proofs.Lemmas.Subfactor.AmenableExtremal
import Canon.Other.Proofs.Lemmas.Subfactor.ExtremalTower
import Canon.Other.Proofs.Lemmas.Subfactor.TowerExistence

/-!
# An inclusion with an amenable principal graph is extremal

The levels of a Jones tower of the other part of the library form a Jones tower of the inclusion with the same
principal graph. The theorem of that library that an amenable subfactor is extremal then gives
the independence of the first Jones projection and `(T 1)' ∩ T 2` for the trace, hence
extremality of the inclusion.
-/

open scoped ENNReal ComplexOrder

universe u v w

namespace Subfactor

open Tower (mem_relativeCommutant_iff mem_of_mem_relativeCommutant)

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

section Union

variable {M' : Type u} [CStarAlgebra M'] [Canon.FiniteVonNeumannAlgebra M']
  [Canon.IIOneFactor M'] {P : Canon.Subfactor M'} (T' : P.JonesTower)
  {U : ℕ → StarSubalgebra ℂ T'.Union} {e' : ℕ → T'.Union}

/-- The embedding of a level into the union carries the higher relative commutants of the tower to
the relative commutants of the levels in the union. -/
theorem mem_higherRelativeCommutant_iff_toUnion
    (hU : ∀ j x, x ∈ U j ↔ ∃ X, T'.toUnion j X = x) {i j : ℕ} (hij : i ≤ j) (X : T'.obj j) :
    X ∈ T'.higherRelativeCommutant hij ↔ T'.toUnion j X ∈ relativeCommutant (U i) (U j) := by
  rw [T'.mem_higherRelativeCommutant_iff, mem_relativeCommutant_iff]
  refine ⟨fun hX => ⟨(hU j _).2 ⟨X, rfl⟩, fun s hs => ?_⟩, fun hX a => ?_⟩
  · obtain ⟨a, rfl⟩ := (hU i s).1 hs
    rw [← T'.toUnion_inclLE hij a, ← map_mul, ← map_mul, hX a]
  · refine T'.toUnion_injective j ?_
    rw [map_mul, map_mul, T'.toUnion_inclLE hij a]
    exact hX.2 _ ((hU i _).2 ⟨a, rfl⟩)

/-- The principal graph of a Jones tower of the other part of the library has the norm of the principal graph
read in the tower that its levels form inside their union. -/
theorem graphNorm_principalGraph_eq_principalGraphOfTower
    (hU : ∀ j x, x ∈ U j ↔ ∃ X, T'.toUnion j X = x)
    (he' : ∀ n, e' (n + 1) = T'.toUnion (n + 2) (T'.proj n))
    (hJ' : IsJonesTower N M U e' T'.unionTr) :
    T'.principalGraph.graphNorm = (principalGraphOfTower hJ').graphNorm := by
  have key := fun (i j : ℕ) (hij : i ≤ j) => mem_higherRelativeCommutant_iff_toUnion T' hU hij
  let h : ∀ k, T'.evenRow k →⋆ₐ[ℂ] relativeCommutant (U 0) (U k) := fun k =>
    ((T'.toUnion k).comp (T'.higherRelativeCommutant (Nat.zero_le k)).subtype).codRestrict _
      fun X => (key 0 k (Nat.zero_le k) X.1).1 X.2
  have hbij : ∀ k, Function.Bijective (h k) := fun k => by
    refine ⟨fun X Y hXY => Subtype.ext (T'.toUnion_injective k (congrArg Subtype.val hXY)),
      fun y => ?_⟩
    obtain ⟨X, hX⟩ := (hU k _).1 (mem_of_mem_relativeCommutant y.2)
    exact ⟨⟨X, (key 0 k (Nat.zero_le k) X).2 (hX ▸ y.2)⟩, Subtype.ext hX⟩
  let E := fun k => StarAlgEquiv.ofBijective (h k) (hbij k)
  have hsymm : ∀ k y, T'.toUnion k ((E k).symm y).1 = y.1 := fun k y =>
    congrArg Subtype.val ((E k).apply_symm_apply y)
  have : ∀ k, FiniteDimensional ℂ (relativeCommutant (U 0) (U k)) := fun k =>
    have := T'.finiteDimensional_evenRow k
    LinearEquiv.finiteDimensional (E k).toAlgEquiv.toLinearEquiv
  delta Canon.Subfactor.JonesTower.principalGraph Canon.Subfactor.principalGraph
  refine graphNorm_principalPart_eq (A := T'.evenRow)
    (fun k => relativeCommutant (U 0) (U k)) e' _ (fun k => (E k).symm.toStarAlgHom) _
    (T'.isMinimalProjection_one 0) (isMinimalProjection_one_of_isJonesTower hJ') T'.unionTr
    (fun k x hx hx0 => ?_) hJ'.isAlgebraic.e_zero (fun k => ?_) (fun k x hx => ?_)
    (fun k => (E k).symm.bijective) (fun k x hx => ?_) (fun k hk => ?_)
  · obtain ⟨r, hr, hxr⟩ :=
      hJ'.isAlgebraic.tr_star_mul_self_pos k x (mem_of_mem_relativeCommutant hx) hx0
    exact hxr.symm ▸ Complex.zero_lt_real.2 hr
  · exact mem_relativeCommutant_iff.2 ⟨hJ'.isAlgebraic.e_mem k, fun s hs =>
      (hJ'.isAlgebraic.e_commute k (hJ'.isAlgebraic.mono_le (Nat.zero_le k) hs)).symm⟩
  · exact Tower.mem_relativeCommutant_of_le le_rfl (hJ'.isAlgebraic.mono k) hx
  · refine Subtype.ext (T'.toUnion_injective (k + 1) ?_)
    refine Eq.trans ?_ (hsymm (k + 1) ⟨x.1, hx⟩).symm
    exact (T'.toUnion_incl k _).trans (hsymm k x)
  · refine Subtype.ext (T'.toUnion_injective (k + 2) ?_)
    exact (hsymm (k + 2) ⟨e' (k + 1), hk⟩).trans (he' k)

end Union

/-- **An inclusion whose principal graph has squared norm equal to the index is extremal**, the
graph being read in any Jones tower. -/
theorem isExtremal_of_graphNorm_sq_eq {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hT : IsJonesTower N M T e tr)
    (h : (principalGraphOfTower hT).graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M) :
    IsExtremal N M := by
  have hN := hT.isIIOneFactor_fst
  have hM := hT.isIIOneFactor_snd
  have hle := hT.le
  have hfin := hT.index_ne_top
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨M', _, _, _, θ, P, hθ, hP⟩ := VonNeumannAlgebra.exists_other_model hN hM hle hτ
  have hPfin : P.HasFiniteIndex :=
    hasFiniteIndex_other_of_starAlgEquiv hM.1 hle hτ hfin θ hθ P hP
  obtain ⟨T'⟩ := P.nonempty_jonesTower hPfin
  obtain ⟨U, e', hU, he', hJ'⟩ := exists_isJonesTower_union hN hM hle hτ hfin θ hθ P hP T'
  have h1 : T'.unionTr (e' 1) = ((P.index.toReal⁻¹ : ℝ) : ℂ) := by
    have := T'.tr_incl_mul_proj 0 1
    rwa [map_one, one_mul, Canon.FiniteVonNeumannAlgebra.tr_one, mul_one,
      ← T'.unionTr_toUnion (0 + 2), ← he' 0] at this
  have hind : VonNeumannAlgebra.jonesIndex N M = P.index := by
    rw [hJ'.jonesIndex_eq, h1, Complex.ofReal_re, inv_inv,
      ENNReal.ofReal_toReal T'.hasFiniteIndex]
  have hg : T'.principalGraph.graphNorm ^ 2 = P.index := by
    rw [graphNorm_principalGraph_eq_principalGraphOfTower T' hU he' hJ',
      (graphNorm_and_isExtremalTraceOn_congr hJ' hT).1, h, hind]
  have hext : P.IsExtremal := Canon.Subfactor.IsAmenable.isExtremal ⟨hPfin, T', hg⟩
  refine Tower.isExtremal_of_tr_e_one_mul_eq hJ' fun z hz => ?_
  obtain ⟨Z, rfl⟩ := (hU 2 z).1 (mem_of_mem_relativeCommutant hz)
  have hZ := (mem_higherRelativeCommutant_iff_toUnion T' hU one_le_two Z).2 hz
  have h2 := T'.tr_mul_proj_mul_of_isExtremal hext (j := 0) (k := 2) le_rfl 1 hZ
  rw [map_one, map_one, one_mul, T'.inclLE_self, Canon.FiniteVonNeumannAlgebra.tr_one,
    one_mul] at h2
  rw [h1, he' 0, ← map_mul, T'.unionTr_toUnion, T'.unionTr_toUnion]
  exact h2

end Subfactor
