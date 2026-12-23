/-
Poincaré duality in degree one is onto, for coefficients in any abelian group.
-/
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.CGP.QuadraticLinking
import Canon.Lemmas.RelativeCohomology.CupCover
import Canon.Lemmas.MixedLemmas.Duality.Closed
import Canon.Lemmas.Torsion.Bridge
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.ClosedDuality

/-!
# Poincaré duality in degree one is onto

Let `M` be a closed oriented 3-manifold and `A` an abelian group.  Every class of `H₂(M; A)` is the
Poincaré dual of a class of `H¹(M; A)`.  A cycle with coefficients in `A` involves finitely many
elements of `A`, and the group that they generate is a sum of cyclic groups.  So the cycle is a sum
of integral chains that are cycles modulo an integer, each multiplied by an element of `A` that this
integer kills.  For such a chain the claim follows from integral duality.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_capChain_sub_eq`: duality for cycles modulo an integer.
* `ComparisonTheorems.QuadraticLinking.exists_isPoincareDual_eq`: duality is onto.
-/

open AlgebraicTopology CategoryTheory Set CGP.IsQuadraticLinkingValue
open DirectSum Simplicial Opposite
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- Finitely many elements of an abelian group are combinations of finitely many elements that are
independent up to their orders. -/
theorem exists_independent_generators {A : Type*} [AddCommGroup A] (s : Finset A) :
    ∃ (J : Type) (_ : Fintype J) (g : J → A) (m : J → ℤ) (c : A → J → ℤ),
      (∀ j, m j • g j = 0) ∧ (∀ a ∈ s, ∑ j, c a j • g j = a) ∧
        ∀ n : J → ℤ, ∑ j, n j • g j = 0 → ∀ j, m j ∣ n j := by
  classical
  let G := AddSubgroup.closure (s : Set A)
  have : AddGroup.FG G := (AddGroup.fg_iff_addSubgroup_fg _).2 ⟨s, rfl⟩
  obtain ⟨n, ι, _, p, -, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let b : Fin n ⊕ ι → (Fin n →₀ ℤ) × ⨁ i : ι, ZMod (p i ^ e i) :=
    Sum.elim (fun i => (Finsupp.single i 1, 0)) fun i => (0, DirectSum.of _ i 1)
  have hl : ∀ (k : Fin n ⊕ ι → ℤ) i, (∑ j, k j • b j).1 i = k (Sum.inl i) := fun k i => by
    simp [b, Fintype.sum_sum_type, Prod.fst_sum, Finsupp.single_apply]
  have hr : ∀ (k : Fin n ⊕ ι → ℤ) i,
      (∑ j, k j • b j).2 i = (k (Sum.inr i) : ZMod (p i ^ e i)) := fun k i => by
    have h : ∀ j, (k (Sum.inr j) • DirectSum.of (fun i => ZMod (p i ^ e i)) j 1) i =
        if j = i then (k (Sum.inr i) : ZMod (p i ^ e i)) else 0 := fun j => by
      rw [← map_zsmul, DirectSum.of_apply]
      split_ifs with h
      · subst h
        simp
      · rfl
    simp [b, Fintype.sum_sum_type, Prod.snd_sum, h]
  have hf : ∀ k : Fin n ⊕ ι → ℤ, ∑ j, k j • (f.symm (b j) : A) = f.symm (∑ j, k j • b j) :=
    fun k => by simp
  have h0 : ∀ k : Fin n ⊕ ι → ℤ, (∀ j, Sum.elim (fun _ => 0) (fun i => ((p i ^ e i : ℕ) : ℤ)) j ∣
      k j) ↔ ∑ j, k j • (f.symm (b j) : A) = 0 := fun k => by
    rw [hf, ZeroMemClass.coe_eq_zero, EmbeddingLike.map_eq_zero_iff, Sum.forall]
    refine ⟨fun h => Prod.ext (Finsupp.ext fun i => ?_) (DFinsupp.ext fun i => ?_),
      fun h => ⟨fun i => ?_, fun i => ?_⟩⟩
    · exact (hl k i).trans (zero_dvd_iff.1 (h.1 i))
    · exact (hr k i).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h.2 i))
    · exact zero_dvd_iff.2 ((hl k i).symm.trans (by rw [h]; rfl))
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((hr k i).symm.trans (by rw [h]; rfl))
  refine ⟨Fin n ⊕ ι, inferInstance, fun j => (f.symm (b j) : A), _, fun a => if h : a ∈ G then
      Sum.elim (fun i => (f ⟨a, h⟩).1 i) fun i => ((f ⟨a, h⟩).2 i).cast else 0, fun j => ?_,
      fun a ha => ?_, fun k => (h0 k).2⟩
  · have h := (h0 (Pi.single j (Sum.elim (fun _ => 0) (fun i => ((p i ^ e i : ℕ) : ℤ)) j))).1
      fun i => by
        obtain rfl | hi := eq_or_ne i j
        · rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hi]
          exact dvd_zero _
    rwa [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul])
      (fun h => (h (Finset.mem_univ j)).elim), Pi.single_eq_same] at h
  · have ha' : a ∈ G := AddSubgroup.subset_closure ha
    rw [hf]
    beta_reduce
    rw [dif_pos ha']
    refine congrArg Subtype.val (a₂ := ⟨a, ha'⟩) (f.symm_apply_eq.2 (Prod.ext ?_ ?_))
    · exact Finsupp.ext fun i => hl _ i
    · exact DFinsupp.ext fun i => (hr _ i).trans (by simp)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

section Integral

variable {o : Manifold.Orientation (𝓡 3) M} {μ : singularChain M 3}
  [CompactSpace M] (hμ : Manifold.IsFundamentalCycle o μ)

include hμ

/-- **Duality for cycles modulo an integer.**  If the boundary of the integral chain `z` is `m`
times a cycle, then `z` is, up to a boundary and a multiple of `m`, the cap product of the
fundamental cycle with a cochain whose coboundary is a multiple of `m`. -/
theorem exists_capChain_sub_eq {m : ℤ} {z : singularChain M 2} {w : singularChain M 1}
    (hz : singularChainBoundary M 2 z = m • w) (hw : singularChainBoundary M 1 w = 0) :
    ∃ (α : singularCochain M ℤ 1) (β : singularCochain M ℤ 2) (f : singularChain M 3)
      (e : singularChain M 2), singularCoboundary ℤ M ℤ 1 α = m • β ∧
        capChain 2 1 3 α μ - z = singularChainBoundary M 3 f + m • e := by
  obtain ⟨β, hβ, e, he⟩ := exists_cocycle_capChain_sub_eq hμ (p := 1) (q := 2) rfl hw
  obtain ⟨α, hα⟩ := exists_singularCoboundary_eq hμ (p := 1) (q := 1) rfl (β := m • β)
    (by rw [map_smul, hβ, smul_zero]) (f := m • e + z) (by
      rw [map_add, map_smul, he, hz, capChain_zsmul_left, smul_sub, sub_add_cancel])
  obtain ⟨γ, hγ, f, hf⟩ := exists_cocycle_capChain_sub_eq hμ (p := 2) (q := 1) rfl
    (z := m • e + z - capChain 2 1 3 α μ) (by
      rw [map_sub, map_add, map_smul, he, hz, singularChainBoundary_capChain 1 1 3 rfl, hα,
        hμ.boundary_eq_zero, map_zero, capChain_zsmul_left, smul_sub]
      norm_num)
  refine ⟨α + γ, β, f, e, by rw [map_add, hα, hγ, add_zero], ?_⟩
  rw [capChain_add_left, hf]
  abel

end Integral

section Coefficients

variable {A : Type} [AddCommGroup A]

variable (M A) in
/-- The complex of singular chains with coefficients in `A`. -/
private abbrev Chains : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} A))).obj (TopCat.of M)

/-- The integral chain `c` times the element `g` of `A`, a chain with coefficients in `A`. -/
private def scale (g : A) (p : ℕ) : singularChain M p →+ (Chains M A).X p :=
  Finsupp.liftAddHom fun σ =>
    (singularCoeffChain.{0, 0, 0} ℤ (ULift.{0} A) σ).toAddMonoidHom.comp
      (AddEquiv.ulift.symm.toAddMonoidHom.comp (zmultiplesHom A g))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
private theorem scale_single (g : A) {p : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋p⦌) (n : ℤ) :
    scale g p (Finsupp.single σ n) =
      singularCoeffChain.{0, 0, 0} ℤ (ULift.{0} A) σ (ULift.up (n • g)) := by
  simp only [scale, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply]
  exact congrArg _ (congrArg ULift.up (zmultiplesHom_apply A g n))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The boundary of a multiple is the multiple of the boundary. -/
private theorem d_scale (g : A) (p : ℕ) (c : singularChain M (p + 1)) :
    ((Chains M A).d (p + 1) p).hom (scale g (p + 1) c) =
      scale g p (singularChainBoundary M (p + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => rw [map_add, map_add, hf, hh, map_add, map_add]
  | single σ n =>
    rw [scale_single, singularChainBoundary_single_succ, map_sum]
    refine (d_singularCoeffChain.{0, 0, 0} ℤ (ULift.{0} A) σ _).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, scale_single]


omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The coefficients of a multiple. -/
private theorem equiv_scale_apply (g : A) {p : ℕ} (c : singularChain M p)
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋p⦌) :
    singularCoeffChainEquivFinsupp.{0, 0, 0} ℤ M (ULift.{0} A) p (scale g p c) σ =
      ULift.up (c σ • g) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_zero, Pi.zero_apply,
      zero_smul]
    rfl
  | add f h hf hh =>
    rw [map_add, map_add, Finsupp.add_apply, hf, hh, Finsupp.add_apply, add_smul]
    rfl
  | single τ n =>
    rw [scale_single, singularCoeffChainEquivFinsupp_singularCoeffChain, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs
    · rfl
    · rw [zero_smul]
      rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A multiple by an element that `m` kills vanishes on the multiples of `m`. -/
private theorem scale_smul_eq_zero {g : A} {m : ℤ} (h : m • g = 0) (p : ℕ) (c : singularChain M p) :
    scale g p (m • c) = 0 := by
  refine (singularCoeffChainEquivFinsupp.{0, 0, 0} ℤ M (ULift.{0} A) p).injective
    (Finsupp.ext fun σ => ?_)
  rw [equiv_scale_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm, mul_smul, h, smul_zero,
    map_zero]
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The cap product with a combination of integral cochains. -/
private theorem capChainWith_sum_apply {J : Type} [Fintype J] (α : J → singularCochain M ℤ 1)
    (g : J → A) (μ : singularChain M 3) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌) :
    capChainWith (fun s => ∑ j, α j s • g j) μ σ =
      ULift.up (∑ j, capChain 2 1 3 (α j) μ σ • g j) := by
  classical
  induction μ using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    rfl
  | add f h hf hh =>
    have hadd : capChainWith (fun s => ∑ j, α j s • g j) (f + h) =
        capChainWith (fun s => ∑ j, α j s • g j) f + capChainWith (fun s => ∑ j, α j s • g j) h :=
      Finsupp.sum_add_index' (fun s => by rw [zero_smul]; exact Finsupp.single_zero _)
        fun s m n => by rw [add_smul]; exact Finsupp.single_add _ _ _
    simp only [hadd, map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib, hf, hh]
    rfl
  | single s n =>
    have h1 : capChainWith (fun s => ∑ j, α j s • g j) (Finsupp.single s n) =
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).map (frontFace 2 3).op s) (ULift.up
          (n • ∑ j, α j ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 1 3).op s) • g j)) :=
      Finsupp.sum_single_index (by rw [zero_smul]; exact Finsupp.single_zero _)
    rw [h1, Finsupp.single_apply]
    simp only [capChain, Finsupp.linearCombination_single, Finsupp.smul_apply,
      Finsupp.single_apply]
    split_ifs
    · simp only [Finset.smul_sum, smul_smul, smul_eq_mul]
    · simp only [smul_zero, zero_smul, Finset.sum_const_zero]
      rfl

/-- **Poincaré duality is onto in degree one**, for coefficients in any abelian group. -/
theorem exists_isPoincareDual_eq [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (y : SecondHomology M A) : ∃ u : singularCohomologyB ℤ M A 1, IsPoincareDual o u y := by
  classical
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o finrank_euclideanSpace_fin
  let K := Chains M A
  let e : ∀ p, K.X p ≃ₗ[ℤ] _ := singularCoeffChainEquivFinsupp.{0, 0, 0} ℤ M (ULift.{0} A)
  obtain ⟨z, rfl⟩ : ∃ z : K.cycles 2, (K.homologyπ 2).hom z = y :=
    (ModuleCat.epi_iff_surjective _).1 (inferInstance : Epi (K.homologyπ 2)) y
  set x : K.X 2 := (K.iCycles 2).hom z with hx
  have hdx : (K.d 2 1).hom x = 0 := Torsion.d_iCycles_apply K 2 1 z
  obtain ⟨J, _, g, m, c, hg, hc, hdiv⟩ :=
    exists_independent_generators ((e 2 x).support.image fun σ => (e 2 x σ).down)
  let X : J → singularChain M 2 := fun j =>
    ∑ σ ∈ (e 2 x).support, Finsupp.single σ (c (e 2 x σ).down j)
  have hsum : ∀ {p : ℕ} (C : J → singularChain M p) τ,
      e p (∑ j, scale (g j) p (C j)) τ = ULift.up (∑ j, C j τ • g j) := fun C τ => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine (Finset.sum_congr rfl fun j _ => equiv_scale_apply _ _ _).trans ?_
    exact (map_sum (AddEquiv.ulift (α := A)).symm _ _).symm
  have hX : ∑ j, scale (g j) 2 (X j) = x := by
    refine (e 2).injective (Finsupp.ext fun σ => (hsum X σ).trans ?_)
    by_cases hσ : σ ∈ (e 2 x).support
    · have h : ∀ j, X j σ = c (e 2 x σ).down j := fun j => by
        simp [X, Finsupp.single_apply, hσ]
      simp only [h]
      exact congrArg ULift.up (hc _ (Finset.mem_image_of_mem _ hσ))
    · have h : ∀ j, X j σ = 0 := fun j => by
        simp [X, Finsupp.single_apply, hσ]
      simp only [h, zero_smul, Finset.sum_const_zero]
      exact (Finsupp.notMem_support_iff.1 hσ).symm
  have hd : ∀ {p : ℕ} (C : J → singularChain M (p + 1)),
      (K.d (p + 1) p).hom (∑ j, scale (g j) (p + 1) (C j)) =
        ∑ j, scale (g j) p (singularChainBoundary M (p + 1) (C j)) := fun C => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => d_scale _ _ _
  have hdvd : ∀ j τ, m j ∣ singularChainBoundary M 2 (X j) τ := fun j τ => by
    refine hdiv (fun j => singularChainBoundary M 2 (X j) τ) ?_ j
    have h := hd X
    rw [hX, hdx] at h
    refine ULift.up_injective ((hsum (fun j => singularChainBoundary M 2 (X j)) τ).symm.trans ?_)
    rw [← h, map_zero]
    rfl
  let W : J → singularChain M 1 := fun j =>
    (singularChainBoundary M 2 (X j)).mapRange (fun n => n / m j) (Int.zero_ediv _)
  have hW : ∀ j, singularChainBoundary M 2 (X j) = m j • W j := fun j =>
    Finsupp.ext fun τ => (Int.mul_ediv_cancel' (hdvd j τ)).symm
  have hW0 : ∀ j, singularChainBoundary M 1 (W j) = 0 := fun j => by
    obtain h | h := eq_or_ne (m j) 0
    · have : W j = 0 := Finsupp.ext fun τ => by simp [W, h]
      rw [this, map_zero]
    · have h1 := singularChainBoundary_singularChainBoundary 0 (X j)
      change singularChainBoundary M 1 (singularChainBoundary M 2 (X j)) = 0 at h1
      rw [hW, map_smul] at h1
      exact (smul_eq_zero.1 h1).resolve_left h
  choose α β f E hα hE using fun j => exists_capChain_sub_eq hμ (hW j) (hW0 j)
  let a : singularCocyclesB ℤ M A 1 := ⟨fun s => ∑ j, α j s • g j, by
    refine mem_singularCocycles_iff.2 (funext fun s => ?_)
    have h : ∀ j, singularCoboundary ℤ M ℤ 1 (α j) s • g j = 0 := fun j => by
      rw [hα, Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul, hg, smul_zero]
    rw [singularCoboundary_apply_eq_sum]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => (h j).symm.trans ?_ |>.symm
    rw [singularCoboundary_apply_eq_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_assoc]⟩
  have hcap : ∑ j, scale (g j) 2 (capChain 2 1 3 (α j) μ) =
      (e 2).symm (capChainWith (a : singularCochain M A 1) μ) := by
    refine ((e 2).eq_symm_apply).2 (Finsupp.ext fun σ => ?_)
    exact (hsum _ σ).trans (capChainWith_sum_apply α g μ σ).symm
  have hF : (e 2).symm (capChainWith (a : singularCochain M A 1) μ) - x =
      (K.d 3 2).hom (∑ j, scale (g j) 3 (f j)) := by
    rw [← hcap, ← hX, ← Finset.sum_sub_distrib, hd]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_sub, hE, map_add, scale_smul_eq_zero (hg j), add_zero]
  obtain ⟨z', hz'⟩ := HomologicalComplex.exists_iCycles_eq_of_d_eq_zero K 2
    ((e 2).symm (capChainWith (a : singularCochain M A 1) μ)) (by
      rw [ChainComplex.next_nat_succ, ← sub_add_cancel ((e 2).symm _) x, map_add, hdx, hF, add_zero]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (K.d_comp_d 3 2 1)) _)
  refine ⟨Submodule.Quotient.mk a, μ, a, z', hμ, rfl, ?_, ?_⟩
  · exact (congrArg (e 2) hz').trans ((e 2).apply_symm_apply _)
  · refine sub_eq_zero.1 ?_
    rw [← map_sub]
    refine (Torsion.homologyπ_eq_zero_iff K 2 (z' - z)).2 ⟨∑ j, scale (g j) 3 (f j), ?_⟩
    rw [map_sub, hz', ← hF]

end Coefficients

end ComparisonTheorems.QuadraticLinking

end
