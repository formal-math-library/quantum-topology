/-
Closed sets of lattices are closed subfunctors of `LG/L⁺G`.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.PolarMinors
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Topology

/-!
# Closed sets of lattices give closed subfunctors

A set of loops of one band and degree whose Plücker points are closed is cut out among all loops by
the forms vanishing on its Plücker points, so it is the set of `k`-points of a closed subfunctor
of `LG/L⁺G`.

## Main results

* `HopfAlgebra.WeightRep.exists_subfunctor_of_isClosedSet`: the closed subfunctor.
-/

noncomputable section

open CategoryTheory Matrix Grassmannian
open AlgebraicGeometry (LoopGroup ArcGroup IsClosedSubfunctor loopQuotient loopQuotientPoint)
open LaurentSeries (degreeGE bound windowVec bandWindow mem_degreeGE mulVec_mem_bound)

universe u v

namespace Grassmannian

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ]

/-- Forms are homogeneous in each vector. -/
theorem formEval_smul {R : Type*} [CommRing R] [Algebra k R] {e : ℕ} (G : (Fin e → σ) → k)
    (c : Fin e → R) (v : Fin e → σ → R) :
    formEval G (fun a s => c a * v a s) = (∏ a, c a) * formEval G v := by
  simp only [formEval, Finset.prod_mul_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun L _ => by ring

/-- A point outside a closed set of projective space is told apart by a form. -/
theorem exists_formEval_ne_zero [Infinite k] {S : Set (Projectivization k (σ → k))}
    (hS : IsClosed S) {p : Projectivization k (σ → k)} (hp : p ∉ S) :
    ∃ (e : ℕ) (G : (Fin e → σ) → k), (∀ q ∈ S, formEval G (fun _ => q.rep) = 0) ∧
      formEval G (fun _ => p.rep) ≠ 0 := by
  classical
  have hcone := AffineVariety.isClosed_iff_coneOver.1 hS
  have hp' : p.rep ∉ AffineVariety.coneOver S := fun h =>
    hp (AffineVariety.rep_mem_coneOver_iff.1 h)
  rw [← AffineVariety.zeroLocus_vanishingIdeal hcone, MvPolynomial.mem_zeroLocus_iff] at hp'
  push Not at hp'
  obtain ⟨f, hf, hfp⟩ := hp'
  rw [AffineVariety.aeval_apply_eq_eval] at hfp
  -- some homogeneous part of `f` does not vanish at the point
  have hcomp : ∀ q ∈ S, ∀ e,
      MvPolynomial.eval q.rep (MvPolynomial.homogeneousComponent e f) = 0 := by
    intro q hq
    let P : Polynomial k := ∑ e ∈ Finset.range (f.totalDegree + 1),
      Polynomial.C (MvPolynomial.eval q.rep (MvPolynomial.homogeneousComponent e f)) *
        Polynomial.X ^ e
    have hP : P = 0 := Polynomial.funext fun t => by
      rw [Polynomial.eval_zero]
      have h0 : MvPolynomial.eval (t • q.rep) f = 0 := by
        have := hf (t • q.rep) (AffineVariety.isCone_coneOver S t _
          (AffineVariety.rep_mem_coneOver_iff.2 hq))
        rwa [AffineVariety.aeval_apply_eq_eval] at this
      rw [← MvPolynomial.sum_homogeneousComponent f, map_sum] at h0
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h0
      rw [AffineVariety.eval_smul_of_isHomogeneous
        (MvPolynomial.homogeneousComponent_isHomogeneous e f), mul_comm]
    intro e
    rcases lt_or_ge e (f.totalDegree + 1) with he | he
    · have h := congrArg (fun Q : Polynomial k => Q.coeff e) hP
      simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        he] using h
    · rw [MvPolynomial.homogeneousComponent_eq_zero e f (by omega), map_zero]
  obtain ⟨e, he⟩ : ∃ e, MvPolynomial.eval p.rep (MvPolynomial.homogeneousComponent e f) ≠ 0 := by
    by_contra! h
    apply hfp
    rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
    exact Finset.sum_eq_zero fun e _ => h e
  set g := MvPolynomial.homogeneousComponent e f
  have hg : g.IsHomogeneous e := MvPolynomial.homogeneousComponent_isHomogeneous e f
  -- spell each monomial of `g` as a word
  have hword : ∀ m ∈ g.support, ∃ L : Fin e → σ,
      ∀ v : σ → k, ∏ a, v (L a) = ∏ i ∈ m.support, v i ^ m i := by
    intro m hm
    have hlen : m.toMultiset.toList.length = e := by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      simpa [Finsupp.weight_apply, Finsupp.sum] using hg (MvPolynomial.mem_support_iff.1 hm)
    refine ⟨fun a => m.toMultiset.toList.get (a.cast hlen.symm), fun v => ?_⟩
    have h1 : ∏ a : Fin m.toMultiset.toList.length, v (m.toMultiset.toList.get a) =
        (m.toMultiset.toList.map v).prod := by
      rw [← List.prod_ofFn]
      exact congrArg List.prod (List.ofFn_getElem_eq_map _ v)
    rw [Fintype.prod_equiv (finCongr hlen.symm)
      (fun a => v (m.toMultiset.toList.get (a.cast hlen.symm)))
      (fun a => v (m.toMultiset.toList.get a)) (fun a => rfl), h1, ← Multiset.prod_coe,
      ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
    rfl
  have : Nonempty (Fin e → σ) := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 p.rep_nonzero
    exact ⟨fun _ => i⟩
  choose! L hL using hword
  let G : (Fin e → σ) → k := fun l => ∑ m ∈ g.support with L m = l, g.coeff m
  have key : ∀ v : σ → k, formEval G (fun _ => v) = MvPolynomial.eval v g := fun v => by
    rw [MvPolynomial.eval_eq, formEval, ← Finset.sum_fiberwise g.support L]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.algebraMap_self_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_filter.1 hm
    rw [← hm'.2, hL m hm'.1 v]
  exact ⟨e, G, fun q hq => (key _).trans (hcomp q hq e), by rw [key]; exact he⟩

end Grassmannian

namespace Matrix

variable {k : Type*} [Field k]

/-- Rows with only zero as a common zero have an invertible square part. -/
theorem exists_det_submatrix_ne_zero {m : Type*} {d : ℕ} (C : Matrix m (Fin d) k)
    (hC : ∀ v, C *ᵥ v = 0 → v = 0) : ∃ P : Fin d → m, (C.submatrix P id).det ≠ 0 := by
  classical
  have hspan : Submodule.span k (Set.range C.row) = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    refine hφ ((Pi.basisFun k (Fin d)).ext fun a => ?_)
    have hv := hC (fun a => φ (Pi.single a 1)) (funext fun i => ?_)
    · rw [Pi.basisFun_apply, congr_fun hv a, LinearMap.zero_apply]
      rfl
    · have h1 := hle (Submodule.subset_span ⟨i, rfl⟩)
      rw [LinearMap.mem_ker, ← (Pi.basisFun k (Fin d)).sum_repr (C.row i), map_sum] at h1
      simpa [Matrix.mulVec, dotProduct, Pi.basisFun_apply] using h1
  obtain ⟨s, hs, hspan', hli⟩ := exists_linearIndependent k (Set.range C.row)
  have hb : Submodule.span k (Set.range ((↑) : s → Fin d → k)) = ⊤ := by
    rw [Subtype.range_coe, hspan', hspan]
  let b : Module.Basis s k (Fin d → k) := Module.Basis.mk hli hb.ge
  have : Finite s := Module.Finite.finite_basis b
  have := Fintype.ofFinite s
  have hcard : Fintype.card s = d := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi, Fintype.card_fin]
  let σ : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose P hP using fun a : Fin d => hs (σ a).2
  refine ⟨P, fun h0 => ?_⟩
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hv (funext fun a => Fintype.linearIndependent_iff.1 (hli.comp σ σ.injective) v ?_ a)
  funext c
  rw [← congr_fun hv0 c]
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Matrix.vecMul,
    dotProduct, Matrix.submatrix_apply, id]
  exact Finset.sum_congr rfl fun a _ => by rw [← hP a]; rfl

end Matrix

namespace HopfAlgebra.WeightRep

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section

variable {X : Type*} [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ}
  (V : WeightRep T n)

/-- A lattice is in a band exactly when the loop and its inverse have bounded poles. -/
theorem inBand_lattice_iff {N : ℕ} {g : LoopGroup k H k} :
    LaurentSeries.InBand N (V.lattice g) ↔
      ∀ i j, V.mat g i j ∈ degreeGE (-N : ℤ) ∧ V.mat g⁻¹ i j ∈ degreeGE (-N : ℤ) := by
  classical
  refine ⟨fun h i j => ⟨?_, ?_⟩, fun h => ⟨fun v hv => ?_, fun v hv => ?_⟩⟩
  · have hcol : V.mat g *ᵥ Pi.single j 1 ∈ V.lattice g := by
      rw [mem_lattice, Matrix.mulVec_mulVec, mat_inv_mul, Matrix.one_mulVec]
      intro l m hm
      by_cases hl : l = j
      · subst hl
        rw [Pi.single_eq_same]
        exact HahnSeries.coeff_single_of_ne hm.ne
      · simp [Pi.single_eq_of_ne hl]
    simpa using h.2 hcol i
  · have hv : Pi.single j (HahnSeries.single (N : ℤ) (1 : k)) ∈
        (bound (N : ℤ) : Submodule k (Fin n → LaurentSeries k)) := fun l m hm => by
      by_cases hl : l = j
      · subst hl
        rw [Pi.single_eq_same]
        exact HahnSeries.coeff_single_of_ne hm.ne
      · simp [Pi.single_eq_of_ne hl]
    intro m hm
    have h1 := (V.mem_lattice.1 (h.1 hv)) i (m + N) (by omega)
    simpa [Matrix.mulVec_single, HahnSeries.coeff_mul_single] using h1
  · exact mulVec_mem_bound (fun i j => (h i j).2) (by omega) hv
  · have h1 := mulVec_mem_bound (q := (-N : ℤ)) (fun i j => (h i j).1) (by omega)
      (V.mem_lattice.1 hv)
    rwa [Matrix.mulVec_mulVec, mat_mul_inv, Matrix.one_mulVec] at h1

/-- Over the field the polar band is the band and the degree. -/
theorem isPolarBand_iff {N : ℕ} {e : ℤ} {g : LoopGroup k H k} :
    V.IsPolarBand N e (CommAlgCat.of k k) g ↔
      LaurentSeries.InBand N (V.lattice g) ∧ V.degree g = e := by
  have hne : ∀ g : LoopGroup k H k, (V.mat g).det ≠ 0 := fun g h0 => by
    simpa [h0] using congrArg Matrix.det (V.mat_mul_inv g)
  have hinv : (V.mat g⁻¹).det.order = -(V.mat g).det.order := by
    have h := HahnSeries.order_mul (hne g) (hne g⁻¹)
    rw [← Matrix.det_mul, mat_mul_inv, Matrix.det_one, HahnSeries.order_one] at h
    omega
  rw [V.inBand_lattice_iff, degree]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨fun i j => ⟨fun m hm => h₁ (i, j, ⟨m, hm⟩), fun m hm => h₂ (i, j, ⟨m, hm⟩)⟩, ?_⟩
    have h5 := (HahnSeries.le_order_iff_forall (hne g)).2 fun m hm => h₃ ⟨m, hm⟩
    have h6 := (HahnSeries.le_order_iff_forall (hne g⁻¹)).2 fun m hm => h₄ ⟨m, hm⟩
    omega
  · rintro ⟨h, rfl⟩
    exact ⟨fun p => (h p.1 p.2.1).1 _ p.2.2.2, fun p => (h p.1 p.2.1).2 _ p.2.2.2,
      fun m => HahnSeries.coeff_eq_zero_of_lt_order m.2,
      fun m => HahnSeries.coeff_eq_zero_of_lt_order (by have := m.2; omega)⟩

/-- The window of a lattice is the common kernel of the polar rows. -/
theorem mem_window_iff {N : ℕ} {g : LoopGroup k H k} {x : Fin n × Fin (2 * N) → k} :
    x ∈ bandWindow N (V.lattice g) ↔
      ∀ p, ∑ q, V.polarRow N (R := CommAlgCat.of k k) g p q * x q = 0 := by
  have key : ∀ p, ∑ q, V.polarRow N (R := CommAlgCat.of k k) g p q * x q =
      ((V.mat g⁻¹ *ᵥ windowVec N x) p.1).coeff (-((p.2 : ℤ) + 1)) := by
    intro p
    simp only [windowVec, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      HahnSeries.coeff_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [HahnSeries.coeff_mul_single]
    rfl
  rw [bandWindow, Submodule.mem_comap, mem_lattice, LaurentSeries.mem_bound]
  refine ⟨fun h p => (key p).trans (h p.1 _ (by omega)), fun h i m hm => ?_⟩
  have h1 := (key (i, (-m - 1).toNat)).symm.trans (h _)
  rwa [show -((((-m - 1).toNat : ℕ) : ℤ) + 1) = m by omega] at h1

variable {N d : ℕ} {g : LoopGroup k H k} {M : Matrix (Fin d) (Fin n × Fin (2 * N)) k}

/-- Minors of polar rows are multiples of the Plücker coordinates. -/
theorem exists_polarMinors_eq (hM : Presents M (bandWindow N (V.lattice g))) :
    (∀ P, ∃ a : k, V.polarMinors N (R := CommAlgCat.of k k) g P = fun J => a * minors M J) ∧
      ∃ P, ∃ a : k, a ≠ 0 ∧
        V.polarMinors N (R := CommAlgCat.of k k) g P = fun J => a * minors M J := by
  obtain ⟨J₀, hJ₀⟩ := hM.exists_isUnit_minor
  obtain ⟨S, hS⟩ := exists_rightInverse hJ₀
  let A : Matrix (Fin n × ℕ) (Fin n × Fin (2 * N)) k :=
    fun p q => V.polarRow N (R := CommAlgCat.of k k) g p q
  have hA : ∀ v, v ∈ bandWindow N (V.lattice g) ↔ A *ᵥ v = 0 := fun v =>
    V.mem_window_iff.trans ⟨fun h => funext h, fun h p => congr_fun h p⟩
  have hfac : A = A * S * M := by
    refine Matrix.ext_of_mulVec_single fun q => ?_
    have h1 := (hA (Pi.single q 1 - (S * M) *ᵥ Pi.single q 1)).1 (by
      rw [hM.eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hS, Matrix.one_mul, sub_self])
    rwa [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at h1
  have hP : ∀ P : Fin d → Fin n × ℕ, V.polarMinors N (R := CommAlgCat.of k k) g P =
      fun J => ((A * S).submatrix P id).det * minors M J := fun P => funext fun J => by
    rw [polarMinors, minors, ← Matrix.det_mul,
      ← Matrix.submatrix_mul _ _ P id J Function.bijective_id, ← hfac]
    rfl
  refine ⟨fun P => ⟨_, hP P⟩, ?_⟩
  obtain ⟨P, hdet⟩ := Matrix.exists_det_submatrix_ne_zero (A * S) fun v hv => by
    have h1 : S *ᵥ v ∈ bandWindow N (V.lattice g) := (hA _).2 (by rwa [Matrix.mulVec_mulVec])
    rw [hM.eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS,
      Matrix.one_mulVec] at h1
    exact h1
  exact ⟨P, _, hdet, hP P⟩

end

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n) [IsAlgClosed k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]
  [NeZero n] (b : D.P.Base)

include b in
/-- **A closed set of lattices is the set of `k`-points of a closed subfunctor.** -/
theorem exists_subfunctor_of_isClosedSet {S : Set (LoopGroup k H k)} (hS : V.IsClosedSet S)
    (hsat : ∀ g ∈ S, ∀ g', V.lattice g = V.lattice g' → g' ∈ S) :
    ∃ W : Subfunctor (loopQuotient k H), IsClosedSubfunctor W ∧
      ∀ g, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ W.obj (CommAlgCat.of k k) ↔ g ∈ S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · obtain ⟨W, hW, hempty⟩ :=
      AlgebraicGeometry.exists_isClosedSubfunctor_empty (F := loopQuotient k H)
    exact ⟨W, hW, fun g => by rw [hempty (CommAlgCat.of k k) inferInstance]; simp⟩
  obtain ⟨N₀, e, hmem, hcl⟩ := hS
  set N := N₀ + 1
  set d := Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (V.lattice z)) with hdd
  have hd : (d : ℤ) = n * N + e := by
    have h := V.finrank_window_lattice b ((hmem z hz).1.mono (show N₀ ≤ N by omega))
    rwa [(hmem z hz).2, ← hdd] at h
  have : NeZero (2 * N) := ⟨by omega⟩
  have : Nonempty (Fin d → Fin n × Fin (2 * N)) := ⟨fun _ => (0, 0)⟩
  let 𝒢 : Set (Σ r : ℕ, (Fin r → Fin d → Fin n × Fin (2 * N)) → k) :=
    {G | ∀ q ∈ V.points N d S, formEval G.2 (fun _ => q.rep) = 0}
  obtain ⟨W, hW, hWmem⟩ := (V.isClosedLoopCondition_formZeros N e d 𝒢).exists_subfunctor
    (V.formZeros_mul_arc N e d 𝒢)
  refine ⟨W, hW, fun g => (hWmem (CommAlgCat.of k k) g).trans ⟨fun h => ?_, fun hg => ?_⟩⟩
  · have hg : g ∈ V.band N e := V.isPolarBand_iff.1 h.1
    have hfr := V.finrank_of_mem_band b (le_refl N) hd hg
    obtain ⟨M, hM⟩ := exists_presents hfr
    have hpt : pluckerPoint d (bandWindow N (V.lattice g)) ∈ V.points N d S := by
      by_contra hp
      obtain ⟨r, G, hG, hne⟩ := exists_formEval_ne_zero (hcl N d (by omega) hd) hp
      obtain ⟨-, P, a, ha, hPa⟩ := V.exists_polarMinors_eq hM
      obtain ⟨c, hc⟩ := exists_rep_pluckerPoint hM
      have h0 := h.2 ⟨⟨⟨r, G⟩, hG⟩, fun _ => P⟩
      simp only [hPa, formEval_smul G (fun _ => a) (fun _ => minors M), mul_eq_zero,
        Finset.prod_eq_zero_iff, ha, and_false, exists_false, false_or] at h0
      refine hne ?_
      rw [hc, show (fun _ : Fin r => c • minors M) = fun _ J => (c : k) * minors M J from rfl,
        formEval_smul G (fun _ => (c : k)) fun _ => minors M, h0, mul_zero]
    obtain ⟨z', hz', hlat⟩ := (V.mem_points_iff hg.1 hfr fun g' hg' =>
      ⟨(hmem g' hg').1.mono (by omega), V.finrank_of_mem_band b (by omega) hd (hmem g' hg')⟩).1 hpt
    exact hsat z' hz' g hlat
  · have hgb : g ∈ V.band N e := ⟨(hmem g hg).1.mono (by omega), (hmem g hg).2⟩
    refine ⟨V.isPolarBand_iff.2 hgb, fun p => ?_⟩
    obtain ⟨M, hM⟩ := exists_presents (V.finrank_of_mem_band b (le_refl N) hd hgb)
    choose a ha using (V.exists_polarMinors_eq hM).1
    obtain ⟨c, hc⟩ := exists_rep_pluckerPoint hM
    have h0 := p.1.2 _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    simp only [hc, show (fun _ : Fin p.1.1.1 => c • minors M) =
      fun _ J => (c : k) * minors M J from rfl, formEval_smul _ (fun _ => (c : k)), mul_eq_zero,
      Finset.prod_eq_zero_iff, Units.ne_zero, and_false, exists_false, false_or] at h0
    simp only [ha, formEval_smul _ (fun x => a (p.2 x)) fun _ => minors M, h0, mul_zero]

end HopfAlgebra.WeightRep
