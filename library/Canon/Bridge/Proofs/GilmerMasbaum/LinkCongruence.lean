/-
Links of the handlebody are multiples of the empty link modulo `1 - A²` times the span of the
links coloured by powers of `v`.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.IntegralPaths
import Canon.Bridge.Proofs.GilmerMasbaum.VBracket
import Canon.Other.Proofs.Lemmas.Skein.Tubular.CopiesOfCopies
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalProbes

/-!
# Links modulo `h`

As `z = h v - 2`, a link with `n` components is `(-2) ^ n` times the empty link up to `h` times
sublinks coloured by `v`.  In the handlebody and in space the two congruences have the same `n`,
so a link of the handlebody is its bracket times the empty link modulo `h` times the span of the
links coloured by powers of `v`, and the vector of a row of petals closed below by an integral
morphism is its closure by the nests of the petals times the empty link.

## Main results

* `Canon.BHMVPlanar.exists_vector_sub_linkValue_smul_empty`
* `Canon.BHMVPlanar.exists_mkQ_petalVector_sub_nestTrace`
-/

noncomputable section

open Polynomial Finset CategoryTheory
open Canon.PlanarMatching (petalSize petalNest)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift)
open scoped Manifold ContDiff

namespace Canon

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  {o : ManifoldOrientation I M}

/-- Threading one along every component leaves the empty link. -/
theorem threadEach_one_eq_emptyLink {A : ℂˣ} (K : FramedLink I M) :
    threadEach o A K (fun _ => (1 : ℂ[X])) = mk o ℂ A (FramedLink.emptyLink I M) := by
  rw [show (fun _ : Fin K.numComponents => (1 : ℂ[X])) = fun _ => X ^ 0 from
    funext fun _ => (pow_zero _).symm,
    threadEach_X_pow (K.isParallelCopies_parallel fun _ => 0)]
  obtain ⟨e, δ, -, -, -, f, -⟩ := K.isParallelCopies_parallel fun _ => 0
  refine mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  have : IsEmpty (Fin (K.parallel fun _ => 0).numComponents) := ⟨fun x => (f x).2.elim0⟩
  rw [FramedLink.support, Set.iUnion_of_empty]
  simp [FramedLink.support, FramedLink.emptyLink]

/-- A link is `(-2) ^ n` times the empty link up to `h` times a combination of the links coloured
by powers of `v`. -/
theorem exists_mk_sub_smul_emptyLink {W : Type*} [AddCommGroup W] [Module ℂ W] {A : ℂˣ}
    (hA : (A : ℂ) ^ 2 ≠ 1) {O : Subring ℂ} (hAO : (A : ℂ) ∈ O)
    (φ : SkeinModule o ℂ A →ₗ[ℂ] W) (N : Submodule O W) (L : FramedLink I M)
    (hN : ∀ j : Fin L.numComponents → ℕ,
      φ (threadEach o A L fun c => BHMVPlanar.vColour A ^ j c) ∈ N) :
    ∃ w ∈ N, φ (mk o ℂ A L) - (-2 : ℂ) ^ L.numComponents • φ (mk o ℂ A
      (FramedLink.emptyLink I M)) = (1 - (A : ℂ) ^ 2) • w := by
  classical
  set h : ℂ := 1 - (A : ℂ) ^ 2
  have hh : h ≠ 0 := sub_ne_zero.2 (Ne.symm hA)
  have hhO : h ∈ O := sub_mem (one_mem O) (pow_mem hAO 2)
  set n := L.numComponents
  let P : Finset (Fin n) → Fin n → ℂ[X] := fun S c => if c ∈ S then BHMVPlanar.vColour A else 1
  have hsub : ∀ Q : ℂ[X], Q ∈ ({X, 1, BHMVPlanar.vColour A} : Set ℂ[X]) →
      Q.support ⊆ range 2 := by
    intro Q hQ i hi
    rw [Finset.mem_range]
    refine Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans ?_)
    rcases hQ with rfl | rfl | rfl
    · exact natDegree_X_le
    · simp
    · exact (natDegree_mul_le.trans (add_le_add (natDegree_C _).le (natDegree_X_add_C 2).le))
  have hsupp : ∀ S c, (P S c).support ⊆ range 2 := fun S c => hsub _ (by simp only [P]; split <;> simp)
  have key : φ (mk o ℂ A L) = ∑ S ∈ univ.powerset,
      (h ^ S.card * (-2) ^ (n - S.card)) • φ (threadEach o A L (P S)) := by
    rw [← threadEach_X L, threadEach_eq_sum_of_subset L _ (s := fun _ => range 2)
      fun _ => hsub X (by simp)]
    simp only [threadEach_eq_sum_of_subset L _ (s := fun _ => range 2) (hsupp _), map_sum,
      map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    calc ∏ c, (X : ℂ[X]).coeff (i c)
        = ∏ c, (h * (BHMVPlanar.vColour A).coeff (i c) + -2 * (1 : ℂ[X]).coeff (i c)) := by
          refine Finset.prod_congr rfl fun c _ => ?_
          rw [← coeff_C_mul, ← coeff_C_mul, ← coeff_add, ← BHMVPlanar.X_add_two_eq_mul_vColour hA,
            mul_one, map_neg, add_neg_cancel_right]
      _ = _ := by
          rw [Finset.prod_add]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
            Finset.card_univ_sdiff, Fintype.card_fin, mul_mul_mul_comm]
          congr 1
          rw [show univ \ S = univ.filter fun c => c ∉ S by ext c; simp,
            ← Finset.prod_filter_mul_prod_filter_not univ (fun c => c ∈ S)]
          refine congrArg₂ (· * ·) (Finset.prod_congr (by ext c; simp) fun c hc => ?_)
            (Finset.prod_congr rfl fun c hc => ?_)
          · simp only [mem_filter, mem_univ, true_and] at hc
            simp [P, hc]
          · simp only [mem_filter, mem_univ, true_and] at hc
            simp [P, hc]
  have hP : ∀ S, φ (threadEach o A L (P S)) ∈ N := fun S => by
    have e : P S = fun c => BHMVPlanar.vColour A ^ (if c ∈ S then 1 else 0) := funext fun c => by
      simp only [P]; split <;> simp
    exact e ▸ hN _
  refine ⟨∑ S ∈ univ.powerset.erase ∅, (h ^ (S.card - 1) * (-2) ^ (n - S.card)) •
    φ (threadEach o A L (P S)), Submodule.sum_mem _ fun S _ => ?_, ?_⟩
  · exact N.smul_mem (⟨_, mul_mem (pow_mem hhO _)
      (pow_mem (neg_mem (ofNat_mem O 2)) _)⟩ : O) (hP S)
  · rw [key, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset univ), Finset.smul_sum,
      show P ∅ = fun _ => (1 : ℂ[X]) from funext fun c => by simp [P], threadEach_one_eq_emptyLink]
    simp only [card_empty, pow_zero, one_mul, Nat.sub_zero, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hpos : 0 < S.card := card_pos.2 (nonempty_iff_ne_empty.2 (mem_erase.1 hS).1)
    rw [smul_smul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]

end SkeinModule

namespace BHMVPlanar

open Skein.SpaceBracket

variable {g p : ℕ} [Fact p.Prime] {A : ℂˣ} {O : Subring ℂ}

theorem sq_ne_one_of_isPrimitiveRoot (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    (A : ℂ) ^ 2 ≠ 1 := fun h => by
  have := Nat.le_of_dvd (by omega) ((hA.pow_eq_one_iff_dvd 2).1 h)
  have := (Fact.out : p.Prime).two_le
  omega

omit [Fact p.Prime] in
/-- The empty link is in the span of the links coloured by powers of `v`. -/
theorem vector_emptyLink_mem_vLattice :
    bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [g])) ∈
      vLattice O A g := by
  have h := threadEach_mem_vLattice O A
    (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [g])) (fun c => c.elim0)
  rw [show (fun c : Fin (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [g])).numComponents =>
    vColour A ^ Fin.elim0 c) = fun _ => (1 : ℂ[X]) from funext fun c => c.elim0,
    SkeinModule.threadEach_one_eq_emptyLink] at h
  exact h

variable (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hAO : (A : ℂ) ∈ O)
include hp2 hA hAO

/-- **A link is its bracket times the empty link**, modulo `h` times the span of the links
coloured by powers of `v`. -/
theorem exists_vector_sub_linkValue_smul_empty
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    ∃ w ∈ vLattice O A g, bhmvStateSpace.vector ℂ A L - linkValue A (inSpace L) •
      bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [g])) =
        (1 - (A : ℂ) ^ 2) • w := by
  have hA2 := sq_ne_one_of_isPrimitiveRoot hA
  obtain ⟨w, hw, e⟩ := SkeinModule.exists_mk_sub_smul_emptyLink hA2 hAO
    (Submodule.mkQ _ : SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ]
      bhmvStateSpace ℂ A [g]) (vLattice O A g) L (threadEach_mem_vLattice O A L)
  obtain ⟨c, hc, e'⟩ := SkeinModule.exists_mk_sub_smul_emptyLink (o := standardOrientation 3)
    hA2 hAO (spaceBracket A) (1 : Submodule O ℂ) (inSpace L) fun j =>
      Submodule.mem_one.2 ⟨⟨_, spaceBracket_threadEach_pow_vColour_mem hp2 hA hAO _ j⟩, rfl⟩
  obtain ⟨c', rfl⟩ := Submodule.mem_one.1 hc
  rw [spaceBracket_mk, spaceBracket_empty, smul_eq_mul, smul_eq_mul, mul_one,
    show (inSpace L).numComponents = L.numComponents from rfl, sub_eq_iff_eq_add] at e'
  refine ⟨w - c' • bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) _),
    sub_mem hw (Submodule.smul_mem _ _ vector_emptyLink_mem_vLattice), ?_⟩
  rw [smul_sub, ← e, e', Subring.smul_def]
  change _ = _ - _ - (1 - (A : ℂ) ^ 2) • (c' : ℂ) • _
  rw [add_smul, smul_smul]
  simp only [bhmvStateSpace.vector, Submodule.mkQ_apply,
    show (algebraMap O ℂ) c' = (c' : ℂ) from rfl]
  abel

variable {δ : ℂ}

omit hp2 hA hAO in
/-- The bracket of the petals closed by a matching counts the circles of the matching and the
nests. -/
theorem linkValue_inSpace_petalNet (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) {a : Fin g → ℕ}
    {D : PlanarMatching 0 (petalSize a)} {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift (petalNet a D)) :
    linkValue A (inSpace L) =
      TL.closureTrace (TL.diagram δ D ≫ TL.diagram δ (petalNest a).reflect) := by
  rw [petalNet, ← framed_image_planarLift (contDiff_profileMap _)] at hL
  have h := Skein.Encircling.mk_eq_pow_smul_of_isPlanarTangle (K := ℂ) (A := A)
    (isPositiveEmbedding_slabMap_profileMap (petalSize a)) hL
    (Skein.Encircling.isPlanarTangle_closureSet (strictMono_petalRow a) D (petalNest a))
  have h' := congrArg (spaceBracket A) h
  rw [map_smul, spaceBracket_mk, spaceBracket_empty, smul_eq_mul, mul_one, ← hδ] at h'
  rw [h', TL.diagram_comp, map_smul, TL.closureTrace_diagram, smul_eq_mul,
    PlanarMatching.loopCount_reflect_eq_loops,
    show (D.comp (petalNest a).reflect).closureCount = 0 from @Nat.card_of_isEmpty _ ⟨fun c => by
      induction c using Quotient.inductionOn with
      | h z => exact z.elim Fin.elim0 Fin.elim0⟩, pow_zero, mul_one]

variable (δ) in
omit hp2 hA hAO in
/-- The closure of a morphism into a row of petals by the nests of the petals. -/
def nestTrace (a : Fin g → ℕ) (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)) : ℂ :=
  TL.closureTrace (f ≫ TL.diagram δ (petalNest a).reflect)

/-- **Petals closed by an integral morphism**: the vector is the closure by the nests times the
empty link, modulo `h` times the span of the links coloured by powers of `v`. -/
theorem exists_mkQ_petalVector_sub_nestTrace (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
    {a : Fin g → ℕ} {f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)}
    (hf : f ∈ TL.integralHoms O δ 0 (petalSize a)) :
    ∃ w ∈ vLattice O A g, (Submodule.mkQ _ (petalVector A δ a f) : bhmvStateSpace ℂ A [g]) -
      nestTrace δ a f • bhmvStateSpace.vector ℂ A
        (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [g])) = (1 - (A : ℂ) ^ 2) • w := by
  induction hf using TL.integralHoms_induction with
  | diag D =>
    obtain ⟨L, hL⟩ := exists_link_petalNet a D
    obtain ⟨w, hw, e⟩ := exists_vector_sub_linkValue_smul_empty hp2 hA hAO L
    rw [linkValue_inSpace_petalNet hδ hL] at e
    exact ⟨w, hw, by rw [petalVector_diagram hL]; exact e⟩
  | zero => exact ⟨0, zero_mem _, by simp [nestTrace]⟩
  | add f f' _ _ h h' =>
    obtain ⟨w, hw, e⟩ := h
    obtain ⟨w', hw', e'⟩ := h'
    refine ⟨w + w', add_mem hw hw', ?_⟩
    rw [smul_add, ← e, ← e', nestTrace, Preadditive.add_comp, map_add, map_add, map_add, add_smul]
    simp only [nestTrace]
    abel
  | smul c hc f _ h =>
    obtain ⟨w, hw, e⟩ := h
    refine ⟨(⟨c, hc⟩ : O) • w, Submodule.smul_mem _ _ hw, ?_⟩
    rw [Subring.smul_def, smul_comm, ← e, nestTrace, Linear.smul_comp, map_smul, map_smul,
      map_smul, smul_sub, smul_smul, smul_eq_mul]
    rfl

/-- An integral morphism with closure by the nests divisible by `h` gives `h` times the span. -/
theorem exists_mkQ_petalVector_eq_smul (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
    {a : Fin g → ℕ} {f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)}
    (hf : f ∈ TL.integralHoms O δ 0 (petalSize a))
    {c : ℂ} (hc : c ∈ O) (hfc : nestTrace δ a f = (1 - (A : ℂ) ^ 2) * c) :
    ∃ w ∈ vLattice O A g,
      (Submodule.mkQ _ (petalVector A δ a f) : bhmvStateSpace ℂ A [g]) =
        (1 - (A : ℂ) ^ 2) • w := by
  obtain ⟨w, hw, e⟩ := exists_mkQ_petalVector_sub_nestTrace hp2 hA hAO hδ hf
  refine ⟨w + (⟨c, hc⟩ : O) • bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) _),
    add_mem hw (Submodule.smul_mem _ _ vector_emptyLink_mem_vLattice), ?_⟩
  rw [smul_add, ← e, Subring.smul_def, smul_smul, ← hfc, sub_add_cancel]

end BHMVPlanar

end Canon

end
