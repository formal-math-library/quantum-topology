/-
Closures of semi-infinite orbits in the lattice model.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Topology
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Weights
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Curves

/-!
# Semi-infinite orbits

The orbits of `t^y` under `N(k((t)))` decompose the loops modulo arcs.  The union of the orbits
of `η ≤ y` is ind-closed and every ind-closed set containing the orbit of `y` contains it.

## Main definitions

* `HopfAlgebra.CellDatum.semiOrbit`: the loops in `N(k((t))) t^y G(k⟦t⟧)`.
* `HopfAlgebra.CellDatum.semiOrbitLE`: the union of the orbits below `y`.

## Main results

* `HopfAlgebra.WeightRep.tpow_mem_of_isClosed`: contraction to the fixed point.
* `HopfAlgebra.WeightRep.sub_mem_corootLattice_of_mem_cell`: orbits respect classes of cells.
* `HopfAlgebra.WeightRep.isIndClosed_semiOrbitLE`: the union below `y` is ind-closed.
* `HopfAlgebra.WeightRep.semiOrbitLE_subset`: it is the closure of the orbit.
* `HopfAlgebra.WeightRep.semiOrbit_eq_diff`: an orbit is locally closed.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries Grassmannian
open scoped Matrix

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- The loops in `N(k((t))) t^y G(k⟦t⟧)`. -/
def semiOrbit (y : Y) : Set (LoopGroup k H k) :=
  {g | ∃ u ∈ D.loopUnipotent b, ∃ c ∈ (ArcGroup.toLoopGroup k H k).range,
    g = u * D.tpow (ofAdd y) * c}

/-- The union of the semi-infinite orbits of the coweights below `y`. -/
def semiOrbitLE (y : Y) : Set (LoopGroup k H k) :=
  {g | ∃ η, y - η ∈ b.corootCone ∧ g ∈ D.semiOrbit b η}

/-- Semi-infinite orbits are stable under arcs on the right. -/
theorem mul_mem_semiOrbit {y : Y} {g c : LoopGroup k H k} (hg : g ∈ D.semiOrbit b y)
    (hc : c ∈ (ArcGroup.toLoopGroup k H k).range) : g * c ∈ D.semiOrbit b y := by
  obtain ⟨u, hu, c', hc', rfl⟩ := hg
  exact ⟨u, hu, c' * c, mul_mem hc' hc, by group⟩

variable [Finite ι] [D.P.IsReduced]

/-- A loop lies in one semi-infinite orbit. -/
theorem semiOrbit_unique (hsurj : Function.Surjective D.torus) {g : LoopGroup k H k} {y z : Y}
    (hy : g ∈ D.semiOrbit b y) (hz : g ∈ D.semiOrbit b z) : y = z := by
  obtain ⟨u, hu, c, hc, rfl⟩ := hy
  obtain ⟨v, hv, c', hc', he⟩ := hz
  refine D.eq_of_tpow_mul_mem_range b hsurj (mul_mem (inv_mem hu) hv) ?_
  have h1 : (D.tpow (ofAdd y))⁻¹ * (u⁻¹ * v) * D.tpow (ofAdd z) = c * c'⁻¹ := by
    have h0 := congrArg (fun g => (D.tpow (ofAdd y))⁻¹ * u⁻¹ * g * c'⁻¹) he
    simpa [mul_assoc] using h0.symm
  rw [h1]
  exact mul_mem hc (inv_mem hc')

end HopfAlgebra.CellDatum

namespace HopfAlgebra.WeightRep

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  (b : D.P.Base) [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X]

omit [IsAlgClosed k] [NeZero n] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] [NeZero (2 : k)] in
/-- A translation by a coroot has degree zero. -/
theorem degree_tpow_coroot (i : ι) : V.degree (D.tpow (ofAdd (D.P.coroot i))) = 0 := by
  have hw : V.degree (D.w i) = 0 := by
    rw [CellDatum.w, degree_mul, degree_mul, degree_x, degree_x]
    simp
  have h : V.degree (D.cotor i (unitT k) * D.w i) = 0 := by
    rw [← D.x_mul_x_mul_x, degree_mul, degree_mul, degree_x, degree_x]
    simp
  rw [degree_mul, hw, add_zero] at h
  rwa [D.tpow_coroot]

omit [IsAlgClosed k] [NeZero n] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] [NeZero (2 : k)] in
/-- The degree of a translation depends only on the class modulo coroots. -/
theorem degree_tpow_eq_of_sub_mem {x y : Y} (h : y - x ∈ b.corootLattice) :
    V.degree (D.tpow (ofAdd y)) = V.degree (D.tpow (ofAdd x)) := by
  have h0 : V.degree (D.tpow (ofAdd (y - x))) = 0 := by
    refine Submodule.span_induction (p := fun z _ => V.degree (D.tpow (ofAdd z)) = 0) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨i, rfl⟩; exact V.degree_tpow_coroot i
    · rw [ofAdd_zero, map_one, degree, mat_one, Matrix.det_one, HahnSeries.order_one]
    · intro z z' _ _ hz hz'
      rw [ofAdd_add, map_mul, degree_mul, hz, hz', add_zero]
    · intro c z _ hz
      rw [degree_tpow] at hz ⊢
      simp only [exps, map_smul, smul_eq_mul] at hz ⊢
      rw [← Finset.mul_sum, hz, mul_zero]
  have h1 := V.degree_mul (D.tpow (ofAdd (y - x))) (D.tpow (ofAdd x))
  rw [← map_mul, ← ofAdd_add, sub_add_cancel, h0, zero_add] at h1
  exact h1

include b in
omit [IsAlgClosed k] [NeZero n] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] [NeZero (2 : k)] in
/-- The degree of a member of a semi-infinite orbit. -/
theorem degree_of_mem_semiOrbit {g : LoopGroup k H k} {y : Y} (hg : g ∈ D.semiOrbit b y) :
    V.degree g = V.degree (D.tpow (ofAdd y)) := by
  obtain ⟨u, hu, c, hc, rfl⟩ := hg
  rw [degree_mul, degree_mul, V.degree_loopUnipotent b hu, V.degree_eq_zero_of_mem_range hc]
  simp

omit [NeZero n] in
/-- A closed set of Plücker points that contains the torus orbit of a point of a semi-infinite
orbit contains the fixed point of that orbit. -/
theorem tpow_mem_of_isClosed {N d : ℕ} [Nonempty (Fin d → Fin n × Fin (2 * N))]
    {Z : Set (Projectivization k ((Fin d → Fin n × Fin (2 * N)) → k))} (hZ : IsClosed Z)
    {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b) {y : Y}
    (hband : InBand N (V.lattice (u * D.tpow (ofAdd y))))
    (hd : (d : ℤ) = n * N + V.degree (u * D.tpow (ofAdd y)))
    (hmem : ∀ s : Multiplicative X →* k,
      V.point N d (D.tor ((algebraMap k (LaurentSeries k) : k →* LaurentSeries k).comp s) *
        (u * D.tpow (ofAdd y))) ∈ Z) :
    V.point N d (D.tpow (ofAdd y)) ∈ Z := by
  classical
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  have hbound := V.exps_bound_of_inBand b hu hband
  have hcard : (outside N (V.exps y)).card = d := by
    have h := card_outside hbound
    rw [degree_mul, V.degree_loopUnipotent b hu, zero_add, degree_tpow] at hd
    omega
  set C := V.baseCoord hcard with hC
  set w : Fin n → ℤ := V.exps r with hw
  let wt : (Fin d → Fin n × Fin (2 * N)) → ℤ := fun J => ∑ a, w (J a).1
  have hwt : ∀ J, wt J = D.P.toLinearMap (V.coordWeight J) r := fun J => by
    simp [wt, hw, coordWeight, exps]
  set M := V.presentation u hcard with hM
  -- the coordinates along the torus orbit
  let Φ : (Fin d → Fin n × Fin (2 * N)) → Polynomial k := fun J =>
    Polynomial.C (minors M J) * Polynomial.X ^ (wt C - wt J).toNat
  have key : ∀ c : k, c ≠ 0 → (fun J => (Φ J).eval c) ∈ AffineVariety.coneOver Z := by
    intro c hc
    set s : Multiplicative X →* k := cocharacterPoint (D.P.toLinearMap.flip r) (Units.mk0 c hc)
      with hs
    set S := D.tor ((algebraMap k (LaurentSeries k) : k →* LaurentSeries k).comp s) with hS
    set T := D.tpow (ofAdd y)
    have hsval : ∀ l, s (ofAdd (V.χ l)) = c ^ w l := fun l => by
      simp [hs, hw, cocharacterPoint, exps, Units.val_zpow_eq_zpow_val]
    have hST : S * T = T * S := by
      rw [hS]
      exact D.tor_comm _ _
    set u' := S * u * S⁻¹ with hu'def
    have hu' : u' ∈ D.loopUnipotent b := D.torusLoops_loopUnipotent b ⟨_, rfl⟩ hu
    have hSrange : S ∈ (ArcGroup.toLoopGroup k H k).range :=
      D.torusArcs_le_range ⟨_, fun x => algebraMap_mem_degreeGE _, rfl⟩
    have hlat : V.lattice (S * (u * T)) = V.lattice (u' * T) := by
      rw [V.lattice_eq_iff, show (S * (u * T))⁻¹ * (u' * T) = T⁻¹ * S⁻¹ * T by
        rw [hu'def]; group, show T⁻¹ * S⁻¹ * T = S⁻¹ by
        rw [← mul_inv_rev, hST, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]]
      exact inv_mem hSrange
    have hb' : InBand N (V.lattice (u' * T)) := by
      rw [← hlat, lattice_mul]
      obtain ⟨a, ha⟩ := hSrange
      have hA : ∀ (a : ArcGroup k H k) (i j : Fin n),
          V.mat (ArcGroup.toLoopGroup k H k a) i j ∈ degreeGE (-(0 : ℕ) : ℤ) := fun a i j => by
        simpa using V.mat_toLoopGroup_mem a i j
      have h := hband.comap (M := 0) (A := V.mat S⁻¹) (B := V.mat S)
        (fun i j => by rw [← ha, ← map_inv]; exact hA _ i j)
        (fun i j => by rw [← ha]; exact hA _ i j) (V.mat_mul_inv S)
      exact h
    have hpres := V.presents_lattice b hu' hb' hcard
    have hmat : ∀ l p, V.mat u'⁻¹ l p = HahnSeries.single (0 : ℤ) (c ^ (w l - w p)) *
        V.mat u⁻¹ l p := by
      intro l p
      have hinv : S⁻¹ = D.tor ((algebraMap k (LaurentSeries k) : k →* LaurentSeries k).comp
          (cocharacterPoint (D.P.toLinearMap.flip r) (Units.mk0 c hc)⁻¹)) := by
        rw [eq_comm, eq_inv_iff_mul_eq_one, hS, CellDatum.tor, CellDatum.tor, ← torusPoint_mul,
          ← torusPoint_one D.torus]
        refine congrArg _ (MonoidHom.ext fun x => ?_)
        simp [hs, cocharacterPoint, hc, zpow_ne_zero]
      rw [hu'def, show (S * u * S⁻¹)⁻¹ = S * u⁻¹ * S⁻¹ by group, mat_mul, mat_mul, hinv, hS,
        mat_tor, mat_tor, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have h2 : cocharacterPoint (D.P.toLinearMap.flip r) (Units.mk0 c hc)⁻¹ (ofAdd (V.χ p)) =
          c ^ (-w p) := by
        simp [hw, cocharacterPoint, exps, Units.val_zpow_eq_zpow_val, zpow_neg]
      simp only [MonoidHom.comp_apply, MonoidHom.coe_coe, hsval, h2, sub_eq_add_neg]
      have hsingle : ∀ x : k, HahnSeries.single (0 : ℤ) x = algebraMap k (LaurentSeries k) x :=
        fun x => by rw [HahnSeries.algebraMap_apply']; simp
      rw [zpow_add₀ hc, hsingle, map_mul]
      ring
    have hentry : ∀ a q, V.presentation u' hcard a q = c ^ (w (C a).1 - w q.1) * M a q := by
      intro a q
      simp only [presentation, Matrix.submatrix_apply, id, windowMatrix, Matrix.of_apply, hM]
      rw [hmat, HahnSeries.coeff_single_mul, sub_zero]
    have hminor : ∀ J, minors (V.presentation u' hcard) J = (Φ J).eval c := by
      intro J
      have h1 : (V.presentation u' hcard).submatrix id J =
          Matrix.diagonal (fun a => c ^ w (C a).1) * M.submatrix id J *
            Matrix.diagonal fun a => c ^ (-w (J a).1) := by
        ext a a'
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, hentry, id,
          sub_eq_add_neg, zpow_add₀ hc, Matrix.submatrix_apply, id]
        ring
      rw [minors, h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      change _ * minors M J * _ = _
      simp only [Φ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      by_cases h0 : minors M J = 0
      · simp [h0]
      have hnn : 0 ≤ wt C - wt J := by
        have h2 := (V.exists_perm_of_minors_ne_zero b hu hcard h0).1
        rw [hwt, hwt, ← LinearMap.sub_apply, ← map_sub]
        exact b.toLinearMap_nonneg (fun j hj => (hr j (b.isPos_of_mem_support hj)).le) h2
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      have hprod : ∀ f : Fin d → ℤ, ∏ a, c ^ f a = c ^ ∑ a, f a := fun f => by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction with
        | empty => simp
        | insert a t ha ih => rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, zpow_add₀ hc]
      rw [hprod, hprod, Finset.sum_neg_distrib, mul_right_comm, ← zpow_add₀ hc, ← sub_eq_add_neg,
        mul_comm]
    intro hne
    have h := hmem s
    rw [point, ← hS, hlat, pluckerPoint_eq hpres] at h
    convert h using 1
    congr 1
    exact funext fun J => (hminor J).symm
  have h0 : (fun J => (Φ J).eval 0) ∈ AffineVariety.coneOver Z := by
    have hcl := AffineVariety.isClosed_iff_coneOver.1 hZ
    obtain ⟨T, hT⟩ := (AffineVariety.isClosed_iff_isAlgebraicSet _).1 hcl
    rw [hT]
    intro f hf
    have hP : MvPolynomial.aeval Φ f = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (fun c hc => ?_)
        ((Set.finite_singleton (0 : k)).infinite_compl))
      have h1 := hT.subset (key c hc) f hf
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, ← Polynomial.coe_evalRingHom,
        MvPolynomial.map_aeval]
      refine Eq.trans ?_ h1
      simp only [MvPolynomial.eval₂Hom, Polynomial.coe_evalRingHom]
      change MvPolynomial.eval₂ _ _ f = MvPolynomial.eval₂ _ _ f
      congr 1
      ext a
      simp
    have h2 := congrArg (Polynomial.eval (0 : k)) hP
    rw [← Polynomial.coe_evalRingHom, MvPolynomial.map_aeval, map_zero] at h2
    refine Eq.trans ?_ h2
    change MvPolynomial.eval₂ _ _ f = MvPolynomial.eval₂ _ _ f
    congr 1
    ext a
    simp
  have hone : (1 : LoopGroup k H k) ∈ D.loopUnipotent b := one_mem _
  have hb1 : InBand N (V.lattice (1 * D.tpow (ofAdd y))) := by
    rw [one_mul, lattice_tpow]
    exact inBand_monomial hbound
  have hpres1 := V.presents_lattice b hone hb1 hcard
  have hlim : (fun J => (Φ J).eval 0) = minors (V.presentation 1 hcard) := by
    funext J
    simp only [Φ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hJ : V.coordWeight J = V.coordWeight C
    · rw [show wt C - wt J = 0 by rw [hwt, hwt, hJ, sub_self]]
      simp [hM, V.minors_presentation_eq b hu hcard hJ]
    · have h1 : minors (V.presentation 1 hcard) J = 0 := by
        by_contra hne
        obtain ⟨hcone, -⟩ := V.exists_perm_of_minors_ne_zero b hone hcard hne
        have hid : V.mat ((1 : LoopGroup k H k))⁻¹ = 1 := by rw [inv_one, mat_one]
        obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin d), J = C ∘ σ := by
          rw [minors, Matrix.det_apply] at hne
          obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          refine ⟨σ, funext fun a => ?_⟩
          have h2 : windowMatrix N N (V.mat ((1 : LoopGroup k H k))⁻¹) (C (σ a)) (J a) ≠ 0 :=
            fun hz => hσ (by rw [Finset.prod_eq_zero (Finset.mem_univ a)
              (by simpa [presentation] using hz), smul_zero])
          have h3 := V.windowMatrix_eq_or_isAbove (b := b) ((V.isUnitriangular_mat b hone).2) h2
          by_contra hJa
          rw [hid] at h2
          simp only [windowMatrix, Matrix.of_apply, Matrix.one_apply] at h2
          split_ifs at h2 with hfst
          · rcases h3 with h3 | h3
            · exact hJa h3.symm
            · exact lt_irrefl _ (hfst ▸ h3.2 r hr)
          · simp at h2
        exact hJ (by rw [hσ]; exact Equiv.sum_comp σ fun a => V.χ (C a).1)
      by_cases h0 : minors M J = 0
      · simp [h0, h1]
      · have h2 := (V.exists_perm_of_minors_ne_zero b hu hcard h0).1
        have hpos : 0 < wt C - wt J := by
          refine lt_of_le_of_ne ?_ fun he => hJ (sub_eq_zero.1
            (b.eq_zero_of_pairing_eq_zero h2
                (fun j hj => hr j (b.isPos_of_mem_support hj)) ?_)).symm
          · rw [hwt, hwt, ← LinearMap.sub_apply, ← map_sub]
            exact b.toLinearMap_nonneg (fun j hj => (hr j (b.isPos_of_mem_support hj)).le) h2
          · rw [map_sub, LinearMap.sub_apply, ← hwt, ← hwt]
            exact he.symm
        rw [h1, zero_pow (by omega), mul_zero]
  rw [hlim] at h0
  have h := h0 hpres1.minors_ne_zero
  rw [← pluckerPoint_eq hpres1] at h
  rwa [point, ← one_mul (D.tpow (ofAdd y))]

omit [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X] in
/-- A member of a semi-infinite orbit has the lattice of an element of `N` times the
translation. -/
theorem exists_lattice_eq_of_mem_semiOrbit {g : LoopGroup k H k} {y : Y}
    (hg : g ∈ D.semiOrbit b y) :
    ∃ u ∈ D.loopUnipotent b, V.lattice g = V.lattice (u * D.tpow (ofAdd y)) := by
  obtain ⟨u, hu, c, hc, rfl⟩ := hg
  refine ⟨u, hu, V.lattice_eq_iff.2 ?_⟩
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact inv_mem hc

include V in
/-- A semi-infinite orbit meets only cells of its class modulo coroots. -/
theorem sub_mem_corootLattice_of_mem_cell (hsurj : Function.Surjective D.torus)
    {g : LoopGroup k H k} {x y : Y} (hx : g ∈ (D.iwahoriDatum b).cell x)
    (hy : g ∈ D.semiOrbit b y) : y - x ∈ b.corootLattice := by
  classical
  obtain ⟨F, ⟨N₀, e, hmem, hcl⟩, hxF, hF⟩ := V.exists_isClosedSet_cells b hsurj x
  obtain ⟨u, hu, c, hc, rfl⟩ := hy
  have hu0 : u * D.tpow (ofAdd y) ∈ D.cells b F := by
    obtain ⟨i, hi, c', hc', he⟩ := (D.mem_cell_iff b).1 hx
    refine ⟨x, hxF, (D.mem_cell_iff b).2 ⟨i, hi, c' * c⁻¹, mul_mem hc' (inv_mem hc), ?_⟩⟩
    rw [← mul_assoc, ← he, mul_inv_cancel_right]
  set g₀ := u * D.tpow (ofAdd y) with hg₀
  set N := N₀ + 1
  have hband : InBand N (V.lattice g₀) := (hmem g₀ hu0).1.mono (by omega)
  set d := Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (V.lattice g₀)) with hdd
  have hd : (d : ℤ) = n * N + e := by
    have h := V.finrank_window_lattice b hband
    rwa [(hmem g₀ hu0).2, ← hdd] at h
  have : NeZero (2 * N) := ⟨by omega⟩
  have : Nonempty (Fin d → Fin n × Fin (2 * N)) := ⟨fun _ => (0, 0)⟩
  have hlim := V.tpow_mem_of_isClosed b (hcl N d (by omega) hd) hu hband
    (by rw [(hmem g₀ hu0).2]; exact hd) fun s => by
      obtain ⟨z, hzF, hz⟩ := hu0
      exact ⟨_, ⟨_, ⟨z, hzF, D.mul_mem_cell b (D.torusArcs_le_iwahori b
        ⟨_, fun _ => algebraMap_mem_degreeGE _, rfl⟩) hz⟩, rfl⟩, rfl⟩
  have hyband : D.tpow (ofAdd y) ∈ V.band N e := by
    refine ⟨?_, ?_⟩
    · rw [lattice_tpow]
      exact inBand_monomial (V.exps_bound_of_inBand b hu hband)
    · rw [← (hmem g₀ hu0).2, hg₀, degree_mul, V.degree_loopUnipotent b hu, zero_add]
  obtain ⟨g', ⟨z, hzF, hz⟩, he⟩ := (V.mem_points_iff hyband.1
    (V.finrank_of_mem_band b le_rfl hd hyband) fun h hh => ⟨(hmem h hh).1.mono (by omega),
      V.finrank_of_mem_band b le_rfl hd ⟨(hmem h hh).1.mono (by omega), (hmem h hh).2⟩⟩).1 hlim
  have hyz : D.tpow (ofAdd y) ∈ (D.iwahoriDatum b).cell z := by
    obtain ⟨i, hi, c', hc', hg'⟩ := (D.mem_cell_iff b).1 hz
    refine (D.mem_cell_iff b).2 ⟨i, hi, c' * (g'⁻¹ * D.tpow (ofAdd y)),
      mul_mem hc' (V.lattice_eq_iff.1 he), ?_⟩
    rw [← mul_assoc, ← hg', mul_inv_cancel_left]
  rw [D.cell_unique V b hsurj (x := y) (y := z)
    ((D.mem_cell_iff b).2 ⟨1, one_mem _, 1, one_mem _, by simp⟩) hyz]
  exact hF z hzF

omit [NeZero n] in
/-- Finitely many cells meet a band. -/
theorem finite_setOf_cell_inter_band (hsurj : Function.Surjective D.torus) (N₀ : ℕ) (e : ℤ) :
    {x | ((D.iwahoriDatum b).cell x ∩ V.band N₀ e).Nonempty}.Finite := by
  refine ((Set.Finite.pi fun _ : Fin n => Set.finite_Icc (-(N₀ : ℤ)) N₀).preimage
    (V.exps_injective b hsurj).injOn).subset ?_
  rintro x ⟨g, hx, hg, -⟩
  obtain ⟨i, hi, c, hc, rfl⟩ := (D.mem_cell_iff b).1 hx
  have hlat : V.lattice (i * D.tpow (ofAdd x) * c) = V.lattice (i * D.tpow (ofAdd x)) :=
    V.lattice_eq_iff.2 (by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact inv_mem hc)
  obtain ⟨a, ha⟩ := D.iwahori_le_range b hi
  have hA : ∀ (a : ArcGroup k H k) (l m : Fin n),
      V.mat (ArcGroup.toLoopGroup k H k a) l m ∈ degreeGE (-(0 : ℕ) : ℤ) := fun a l m => by
    simpa using V.mat_toLoopGroup_mem a l m
  have h := hg.comap (hA a) (hA a⁻¹) (by rw [map_inv, mat_inv_mul])
  rw [hlat, ha, ← inv_inv i, ← lattice_mul, inv_inv, inv_mul_cancel_left] at h
  have h2 := V.exps_bound_of_inBand b (one_mem _) (N := N₀ + 0) (y := x) (by rwa [one_mul])
  exact fun l _ => h2 l

omit [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X] in
/-- Twice the form at a sum of simple coroots is a sum of simple roots. -/
theorem two_smul_traceForm_mem_rootCone [Finite ι] [D.P.IsReduced] [NeZero (2 : k)] {v : Y}
    (hv : v ∈ b.corootCone) : (2 : ℤ) • V.traceForm v ∈ b.rootCone := by
  induction hv using AddSubmonoid.closure_induction with
  | mem v h =>
    obtain ⟨j, hj, rfl⟩ := h
    rw [V.two_smul_traceForm_coroot j, toLinearMap_traceForm_self,
      ← Int.toNat_of_nonneg (Finset.sum_nonneg fun l _ => mul_self_nonneg _), natCast_zsmul]
    exact nsmul_mem (b.root_mem_rootCone (b.isPos_of_mem_support hj)) _
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [map_add, smul_add]; exact add_mem hv hw

omit [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X] in
/-- Sums of simple coroots are combinations of coroots. -/
theorem corootCone_le_corootLattice {v : Y} (hv : v ∈ b.corootCone) : v ∈ b.corootLattice :=
  (AddSubmonoid.closure_le.2 (by
    rintro _ ⟨i, -, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self i)) :
      b.corootCone ≤ b.corootLattice.toAddSubmonoid) hv

/-- The union of the orbits below `y` is ind-closed. -/
theorem isIndClosed_semiOrbitLE (hsurj : Function.Surjective D.torus) (y : Y) :
    V.IsIndClosed (D.semiOrbitLE b y) := by
  classical
  refine ⟨fun g ⟨η, hη, hg⟩ c hc => ⟨η, hη, D.mul_mem_semiOrbit b hg hc⟩, fun N e => ?_⟩
  by_cases he : e = V.degree (D.tpow (ofAdd y))
  swap
  · rw [show D.semiOrbitLE b y ∩ V.band N e = ∅ from Set.eq_empty_iff_forall_notMem.2
      fun g ⟨⟨η, hη, hg⟩, hgb⟩ => he (by
        rw [← hgb.2, V.degree_of_mem_semiOrbit b hg]
        exact (V.degree_tpow_eq_of_sub_mem b (corootCone_le_corootLattice b hη)).symm)]
    exact V.isClosedSet_empty
  choose F hF using fun x : Y => V.exists_isClosedSet_cells b hsurj x
  set s := (V.finite_setOf_cell_inter_band b hsurj N e).toFinset.filter
    fun x => x - y ∈ b.corootLattice with hs
  set A := ⋃ x ∈ s, D.cells b (F x) ∩ V.band N e with hA
  obtain ⟨N₁, e₁, hmem₁, hcl₁⟩ := V.isClosedSet_biUnion (e := e) s
    (fun x => D.cells b (F x) ∩ V.band N e) (fun x _ => (hF x).1.inter_band V b N e)
    fun _ _ g hg => hg.2.2
  have hsub : D.semiOrbitLE b y ∩ V.band N e ⊆ A := by
    rintro g ⟨⟨η, hη, hg⟩, hgb⟩
    obtain ⟨x, hx⟩ := (D.iwahoriDatum b).exists_cell g
    have h1 := V.sub_mem_corootLattice_of_mem_cell b hsurj hx hg
    refine Set.mem_iUnion₂.2 ⟨x, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨g, hx, hgb⟩,
      ?_⟩, ⟨x, (hF x).2.1, hx⟩, hgb⟩
    have h2 := corootCone_le_corootLattice b hη
    convert neg_mem (add_mem h2 h1) using 1
    abel
  refine ⟨N₁ + N, e, fun g hg => ⟨hg.2.1.mono (by omega), hg.2.2⟩, fun N' d hN' hd inst => ?_⟩
  rcases (D.semiOrbitLE b y ∩ V.band N e).eq_empty_or_nonempty with h0 | ⟨g₁, hg₁⟩
  · simp [points, h0]
  have he₁ : e₁ = e := (hmem₁ g₁ (hsub hg₁)).2.symm.trans hg₁.2.2
  let P : (Fin d → Fin n × Fin (2 * N')) → Prop := fun J =>
    (2 : ℤ) • (V.traceForm y + N' • ∑ l, V.χ l - V.coordWeight J) ∉ b.rootCone
  have hforms : IsClosed {p : Projectivization k ((Fin d → Fin n × Fin (2 * N')) → k) |
      ∀ J, P J → p.rep J = 0} := by
    have heq : {p : Projectivization k ((Fin d → Fin n × Fin (2 * N')) → k) |
        ∀ J, P J → p.rep J = 0} =
          ⋂ J ∈ {J | P J}, AffineVariety.formZeros (MvPolynomial.X J) := by
      ext p
      simp [AffineVariety.formZeros]
    rw [heq]
    exact isClosed_biInter fun J _ =>
      AffineVariety.isClosed_formZeros (MvPolynomial.isHomogeneous_X k J)
  -- the coordinates of a member of an orbit
  have hcoord : ∀ {g : LoopGroup k H k} {η : Y}, g ∈ V.band N e → g ∈ D.semiOrbit b η →
      ((∀ J, P J → (V.point N' d g).rep J = 0) ↔
        (2 : ℤ) • V.traceForm (y - η) ∈ b.rootCone) := by
    intro g η hgb hg
    obtain ⟨u, hu, hlat⟩ := V.exists_lattice_eq_of_mem_semiOrbit b hg
    have hband : InBand N' (V.lattice (u * D.tpow (ofAdd η))) := hlat ▸ hgb.1.mono (by omega)
    have hbound := V.exps_bound_of_inBand b hu hband
    have hcard : (outside N' (V.exps η)).card = d := by
      have h := card_outside hbound
      have h2 := hgb.2
      rw [V.degree_eq_of_lattice_eq hlat, degree_mul, V.degree_loopUnipotent b hu, zero_add,
        degree_tpow] at h2
      omega
    obtain ⟨a, ha⟩ := exists_rep_pluckerPoint (V.presents_lattice b hu hband hcard)
    have hrep : ∀ J, (V.point N' d g).rep J = (a : k) * minors (V.presentation u hcard) J :=
      fun J => by rw [point, hlat, ha]; rfl
    refine ⟨fun h => by_contra fun hne => ?_, fun h J hJ => ?_⟩
    · have h1 := h (V.baseCoord hcard) (by
        simpa only [P, V.coordWeight_baseCoord hbound hcard, add_sub_add_right_eq_sub,
          ← map_sub] using hne)
      rw [hrep, V.minors_presentation_baseCoord b hu hcard, mul_one] at h1
      exact a.ne_zero h1
    · rw [hrep]
      by_contra hne
      refine hJ ?_
      have h1 := (V.exists_perm_of_minors_ne_zero b hu hcard (right_ne_zero_of_mul hne)).1
      rw [V.coordWeight_baseCoord hbound hcard] at h1
      have h2 := add_mem h (add_mem h1 h1)
      convert h2 using 1
      rw [map_sub]
      module
  convert (hcl₁ N' d (by omega) (he₁ ▸ hd)).inter hforms using 1
  ext p
  rw [points_eq_image, points_eq_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨η, hη, hgη⟩ := hg.1
    exact ⟨⟨g, hsub hg, rfl⟩, (hcoord hg.2 hgη).2 (V.two_smul_traceForm_mem_rootCone b hη)⟩
  · rintro ⟨⟨g, hg, rfl⟩, hp⟩
    obtain ⟨x, hxs, ⟨z, hz, hgz⟩, hgb⟩ := Set.mem_iUnion₂.1 hg
    obtain ⟨u, hu, η, h, hgη⟩ := D.exists_loopUnipotent_mul b g
    have hgη' : g ∈ D.semiOrbit b η := ⟨u, hu, _, ⟨h, rfl⟩, hgη⟩
    refine ⟨g, ⟨⟨η, ?_, hgη'⟩, hgb⟩, rfl⟩
    refine V.sub_mem_corootCone_of_traceForm b hsurj ?_ ((hcoord hgb hgη').1 hp)
    have h1 := V.sub_mem_corootLattice_of_mem_cell b hsurj hgz hgη'
    have h2 := (hF x).2.2 z hz
    have h3 := (Finset.mem_filter.1 hxs).2
    convert neg_mem (add_mem (add_mem h1 h2) h3) using 1
    abel

omit [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X] in
/-- A non-zero sum of simple coroots loses a simple coroot. -/
theorem eq_zero_or_exists_sub_mem {v : Y} (hv : v ∈ b.corootCone) :
    v = 0 ∨ ∃ j ∈ b.support, v - D.P.coroot j ∈ b.corootCone := by
  induction hv using AddSubmonoid.closure_induction with
  | mem v h =>
    obtain ⟨j, hj, rfl⟩ := h
    exact Or.inr ⟨j, hj, by rw [sub_self]; exact zero_mem _⟩
  | zero => exact Or.inl rfl
  | add v w hv hw ihv ihw =>
    rcases ihv with rfl | ⟨j, hj, h⟩
    · rwa [zero_add]
    · exact Or.inr ⟨j, hj, by rw [add_sub_right_comm]; exact add_mem h hw⟩

/-- An ind-closed set containing a semi-infinite orbit contains the orbit one simple coroot
below. -/
theorem semiOrbit_sub_coroot_subset {Z : Set (LoopGroup k H k)} (hZ : V.IsIndClosed Z) {x : Y}
    (hx : D.semiOrbit b x ⊆ Z) {j : ι} (hj : j ∈ b.support) :
    D.semiOrbit b (x - D.P.coroot j) ⊆ Z := by
  rintro g ⟨u, hu, c, hc, rfl⟩
  refine hZ.1 _ ?_ c hc
  obtain ⟨d, hd⟩ := D.exists_curve j
  set e := D.P.root' j x - 1 with he
  set γ : (Fin 1 → k) → LoopGroup k H k :=
    fun a => u * D.x (D.opp j) (HahnSeries.single (-e) (d * a 0)) with hγ
  obtain ⟨M, hM⟩ := V.exists_isPolyCurve (D.opp j) (-e) (-d) u⁻¹
  have hfam : V.IsPolyFamily M fun a => (γ a)⁻¹ := by
    convert hM.family V (0 : Fin 1) using 1
    funext a
    rw [hγ, mul_inv_rev, D.x_inv, ← HahnSeries.single_neg, neg_mul]
  have hdeg : ∀ a, V.degree (γ a * D.tpow (ofAdd (x - D.P.coroot j))) =
      V.degree (D.tpow (ofAdd (x - D.P.coroot j))) := fun a => by
    simp [hγ, degree_mul, degree_x, V.degree_loopUnipotent b hu]
  have hcl := hZ.isClosed_preimage V b hfam _ hdeg
  have hsub : (Set.univ : Set (Fin 1 → k)) ⊆
      {a | γ a * D.tpow (ofAdd (x - D.P.coroot j)) ∈ Z} ∪
        {a | MvPolynomial.eval a (MvPolynomial.X 0) = 0} := by
    intro a _
    by_cases ha : a 0 = 0
    · exact Or.inr (by simpa using ha)
    · refine Or.inl ?_
      have h := hd x e (by omega) (a 0)⁻¹ (inv_ne_zero ha)
      rw [inv_inv, show (D.P.root' j x - e) • D.P.coroot j = D.P.coroot j by
        rw [he, sub_sub_cancel, one_smul]] at h
      refine hZ.mem_of_lattice_eq V (g := u * D.x j (HahnSeries.single e (a 0)⁻¹) *
        D.tpow (ofAdd x)) (hx ⟨_, mul_mem hu (D.x_mem_loopUnipotent b
          (b.isPos_of_mem_support hj) _), 1, one_mem _, (mul_one _).symm⟩) ?_
      refine (V.lattice_eq_iff.2 ?_).symm
      simp only [hγ, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h ⊢
      exact h
  rcases isPreirreducible_iff_isClosed_union_isClosed.1
      AffineVariety.isIrreducible_univ.2 _ _ hcl (AffineVariety.isClosed_setOf_eval_eq_zero _)
      hsub with h | h
  · have h0 := h (Set.mem_univ (0 : Fin 1 → k))
    simpa [hγ, D.x_zero] using h0
  · exact absurd (h (Set.mem_univ (fun _ => (1 : k)))) (by simp)

/-- An ind-closed set containing a semi-infinite orbit contains the union of the orbits below. -/
theorem semiOrbitLE_subset {Z : Set (LoopGroup k H k)} (hZ : V.IsIndClosed Z) {y : Y}
    (hy : D.semiOrbit b y ⊆ Z) : D.semiOrbitLE b y ⊆ Z := by
  have key : ∀ {v : Y}, v ∈ b.corootCone → ∀ x, D.semiOrbit b x ⊆ Z →
      D.semiOrbit b (x - v) ⊆ Z := by
    intro v hv
    induction hv using AddSubmonoid.closure_induction with
    | mem v h =>
      obtain ⟨j, hj, rfl⟩ := h
      exact fun x hx => V.semiOrbit_sub_coroot_subset b hZ hx hj
    | zero => exact fun x hx => by rwa [sub_zero]
    | add v w _ _ hv hw => exact fun x hx => by rw [← sub_sub]; exact hw _ (hv x hx)
  rintro g ⟨η, hη, hg⟩
  exact key hη y hy (by rwa [sub_sub_cancel])

omit [IsAlgClosed k] [NeZero (2 : k)] [Module.Finite ℤ X] in
/-- A semi-infinite orbit is the union of the orbits below it with the smaller ones removed. -/
theorem semiOrbit_eq_diff (hsurj : Function.Surjective D.torus) (y : Y) :
    D.semiOrbit b y =
      D.semiOrbitLE b y \ ⋃ j ∈ b.support, D.semiOrbitLE b (y - D.P.coroot j) := by
  ext g
  constructor
  · refine fun hg => ⟨⟨y, by simp, hg⟩, fun h => ?_⟩
    obtain ⟨j, hj, η, hη, hg'⟩ := Set.mem_iUnion₂.1 h
    rw [← D.semiOrbit_unique b hsurj hg hg', sub_sub_cancel_left] at hη
    exact D.P.flip.ne_zero j
      (b.eq_zero_of_mem_corootCone (b.coroot_mem_corootCone hj) hη)
  · rintro ⟨⟨η, hη, hg⟩, hne⟩
    rcases eq_zero_or_exists_sub_mem b hη with h | ⟨j, hj, h⟩
    · rwa [sub_eq_zero.1 h]
    · refine (hne (Set.mem_iUnion₂.2 ⟨j, hj, η, ?_, hg⟩)).elim
      rwa [sub_right_comm]

end HopfAlgebra.WeightRep
