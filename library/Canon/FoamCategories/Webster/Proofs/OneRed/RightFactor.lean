/-
Lemmas only: the quiver Hecke factor of a layer is split and has finite projective resolutions.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.Layer
import Canon.FoamCategories.Webster.Proofs.OneStrandSplit
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.FiniteDimension
import Canon.KLR.TensorProductGrading

/-!
# The right factor of a layer

A finite-dimensional graded module has finitely many degrees, so the dots, of positive degree,
are nilpotent on it. In finite type such modules of a quiver Hecke algebra then have bounded
projective dimension.

## Main results

* `FloerLinks.Webster.OneRed.exists_hasProjectiveDimensionLT_klr`
* `FloerLinks.Webster.OneRed.isSplit_klrDegree`
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace FloerLinks.Webster.OneRed

/-- An element of positive degree is nilpotent on a finite-dimensional graded module. -/
theorem exists_pow_smul_eq_zero {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {Y : GradedModuleCatB 𝒜}
    (hY : GradedModuleCatB.isFiniteDimensional k 𝒜 Y) {d : ℤ} (hd : 0 < d) {z : A}
    (hz : z ∈ 𝒜 d) : ∃ N : ℕ, ∀ x : Y, z ^ N • x = 0 := by
  classical
  let : Module k Y := Module.compHom Y (algebraMap k A)
  have : Module.Finite k Y := hY
  let R : Finset ℤ → Submodule k Y := fun s =>
    { (⨆ n ∈ s, Y.deg n : AddSubgroup Y) with
      smul_mem' := fun c x hx => by
        have hle : (⨆ n ∈ s, Y.deg n) ≤ AddSubgroup.comap
            (DistribSMul.toAddMonoidHom Y (algebraMap k A c)) (⨆ n ∈ s, Y.deg n) :=
          iSup₂_le fun n hn y hy => (le_iSup₂_of_le n hn le_rfl : Y.deg n ≤ _) (show
            algebraMap k A c • y ∈ Y.deg n by
              simpa using Y.smul_mem (SetLike.algebraMap_mem_graded 𝒜 c) hy)
        exact hle hx }
  have hmono : Monotone R := fun s t hst x hx =>
    (iSup₂_le fun n hn => le_iSup₂_of_le n (hst hn) le_rfl :
      (⨆ n ∈ s, Y.deg n) ≤ ⨆ n ∈ t, Y.deg n) hx
  obtain ⟨W, hW⟩ := Module.Finite.fg_top (R := k) (M := Y)
  have hs : ∀ w : Y, ∃ s : Finset ℤ, w ∈ ⨆ n ∈ s, Y.deg n := fun w => by
    obtain ⟨f, rfl⟩ := Y.isInternal.2 w
    induction f using DirectSum.induction_on with
    | zero => exact ⟨∅, by simp⟩
    | of i x => exact ⟨{i}, by simp⟩
    | add f g hf hg =>
      obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := And.intro hf hg
      refine ⟨s ∪ t, ?_⟩
      rw [map_add]
      exact add_mem (hmono Finset.subset_union_left hs) (hmono Finset.subset_union_right ht)
  choose s hs using hs
  let S := W.biUnion s
  have hall : ∀ x : Y, x ∈ ⨆ n ∈ S, Y.deg n := fun x => by
    have hle : Submodule.span k (W : Set Y) ≤ R S :=
      Submodule.span_le.2 fun w hw => hmono (Finset.subset_biUnion_of_mem s hw) (hs w)
    exact hle (hW ▸ Submodule.mem_top)
  have hbot : ∀ n ∉ S, Y.deg n = ⊥ := fun n hn => eq_bot_iff.2 fun x hx =>
    ((Y.isInternal.addSubgroup_iSupIndep n).mono_right
      (iSup₂_le fun m hm => le_iSup₂_of_le m (fun h : m = n => hn (h ▸ hm)) le_rfl)).le_bot
      ⟨hx, hall x⟩
  obtain ⟨m, hm⟩ := S.bddBelow
  obtain ⟨M, hM⟩ := S.bddAbove
  refine ⟨(M - m).toNat + 1, fun x => ?_⟩
  have hle : (⨆ n ∈ S, Y.deg n) ≤
      (DistribSMul.toAddMonoidHom Y (z ^ ((M - m).toNat + 1))).ker :=
    iSup₂_le fun n hn y hy => by
      have h := Y.smul_mem (SetLike.pow_mem_graded ((M - m).toNat + 1) hz) hy
      have hout : ((M - m).toNat + 1) • d + n ∉ S := fun hmem => by
        have h1 := hM hmem
        have h2 := hm hn
        have h3 : ((M - m).toNat : ℤ) + 1 ≤ ((M - m).toNat + 1) • d := by
          rw [nsmul_eq_mul]; push_cast; nlinarith
        have h4 := Int.self_le_toNat (M - m)
        omega
      rw [hbot _ hout, AddSubgroup.mem_bot] at h
      exact h
  exact hle (hall x)

open _root_.KLRAlgebra in
/-- **Finite resolutions over the right factor**: in finite type the finite-dimensional graded
modules of a quiver Hecke algebra have bounded projective dimension. -/
theorem exists_hasProjectiveDimensionLT_klr {I : Type u} [Fintype I]
    {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} (hC : C.IsFiniteType)
    (hQ : _root_.KLR.IsParameterPolynomials C Q) (μ : I →₀ ℕ) :
    ∃ b : ℕ, ∀ Y : GradedModuleCatB (Canon.KLR.degreePiece hQ.toOther μ),
      GradedModuleCatB.isFiniteDimensional k (Canon.KLR.degreePiece hQ.toOther μ) Y →
        HasProjectiveDimensionLT (ModuleCat.of (Canon.KLR.KLRAlgebra hQ.toOther μ) Y) (b + 1) := by
  classical
  have hν : Finsupp.toMultiset μ = Finsupp.toMultiset μ := rfl
  let e := otherEquiv hν hQ
  obtain ⟨b, hb⟩ :=
    QuiverHecke.exists_forall_hasProjectiveDimensionLT hC hQ (Finsupp.toMultiset μ)
  refine ⟨b, fun Y hY => ?_⟩
  let : Module (_root_.KLRAlgebra Q (Finsupp.toMultiset μ)) Y :=
    Module.compHom Y e.toAlgHom.toRingHom
  let : Module k Y := Module.compHom Y (algebraMap k (Canon.KLR.KLRAlgebra hQ.toOther μ))
  have : IsScalarTower k (_root_.KLRAlgebra Q (Finsupp.toMultiset μ)) Y := ⟨fun c r x => by
    show e (c • r) • x = algebraMap k _ c • e r • x
    rw [map_smul, Algebra.smul_def, mul_smul]
    rfl⟩
  have : FiniteDimensional k Y := hY
  have hnil : ∀ (a : Fin (Multiset.card (Finsupp.toMultiset μ))) (i : Seq (Finsupp.toMultiset μ)),
      IsNilpotent (Algebra.lsmul k k Y (dot Q a i)) := fun a i => by
    have hmem : e (dot Q a i) ∈ Canon.KLR.degreePiece hQ.toOther μ (C.pairing (i a) (i a)) := by
      rw [otherEquiv_dot, ← dotDegree_ofFn]
      exact Canon.KLR.x_mul_e_mem_degreePiece _ _ (seqEquivOther hν i)
    have hpos : 0 < C.pairing (i a) (i a) := by
      simp only [QuantumGroup.CartanDatum.pairing, C.cartan_diag]
      have := C.d_pos (i a)
      positivity
    obtain ⟨N, hN⟩ := exists_pow_smul_eq_zero hY hpos hmem
    refine ⟨N, LinearMap.ext fun x => ?_⟩
    rw [← map_pow]
    show e (dot Q a i ^ N) • x = 0
    rw [map_pow]
    exact hN x
  let F := ModuleCat.restrictScalars.{max u v} e.toRingEquiv.toRingHom
  have hexact : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
    ((Functor.exact_tfae F).out 1 3).1 fun S hS => by
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
      exact hS
  have := hexact.1
  have := hexact.2
  have hFY : HasProjectiveDimensionLT (F.obj (ModuleCat.of _ Y)) (b + 1) :=
    have : HasProjectiveDimensionLT (F.obj (ModuleCat.of _ Y)) b := hb Y hnil
    hasProjectiveDimensionLT_of_ge _ b _ b.le_succ
  exact QuiverHecke.hasProjectiveDimensionLT_of_map F
    (fun P hP => F.asEquivalence.map_projective_iff P |>.2 hP) b _ hFY

open _root_.KLRAlgebra in
/-- Quiver Hecke algebras are split. -/
theorem isSplit_klrDegree {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} (hQ : _root_.KLR.IsParameterPolynomials C Q)
    (μ : I →₀ ℕ) : GradedModuleCatB.IsSplit k (Canon.KLR.degreePiece hQ.toOther μ) := by
  classical
  have : Fact (_root_.KLR.IsParameterPolynomials C Q) := ⟨hQ⟩
  have hν : Finsupp.toMultiset μ = Finsupp.toMultiset μ := rfl
  refine isSplit_of_surjective (otherEquiv hν hQ).toAlgHom
    (fun n a ha => otherEquiv_mem_degreePiece hν hQ ha) (otherEquiv hν hQ).surjective
    (_root_.KLRAlgebra.isSplit C.pairing Q (fun i j => ?_) (fun i => ?_) _)
  · simp only [QuantumGroup.CartanDatum.pairing, C.symm i j]
  · simp only [QuantumGroup.CartanDatum.pairing, C.cartan_diag]
    have := C.d_pos i
    positivity

end FloerLinks.Webster.OneRed

end
