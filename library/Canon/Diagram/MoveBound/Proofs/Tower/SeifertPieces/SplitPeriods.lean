/-
The periods of a split level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.PairPeriods
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SolidSplit

/-!
# The periods of a split level

A level with one torus is split as a solid torus of winding `p` and an outer level of order `q`,
with coordinates of both tori whose first circle is the fibre.  Then the periods over the solid
torus are the multiples of `(p, v)` with a bounded `v`, those over the level are the multiples of
one pair `(q * p, a)`, and the relation of the outer level holds between `q * v` and `a`.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_sidePeriods_of_solidTorus`: the solid torus.
* `LowDimensionalTopology.Tower.IsSolidSplit.exists_periods`: the split level.
-/

open Set Complex Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **The solid torus.**  The periods over a level that is a solid torus, in coordinates whose
first circle is the fibre, are the multiples of one pair whose first number is the largest
exceptional order. -/
theorem IsSeifertLevel.exists_sidePeriods_of_solidTorus {t N p : ℕ} {V : Set E3}
    {h : ∀ x : V, FundamentalGroup V x} (hV : IsSeifertLevel t V h) (eV : V ≃ₜ Canon.SolidTorus)
    {c : ℂ → E3} {d : E3 → ℂ} (hc : IsTorusChart N (frontier V) c d) {b : C(ℂ, frontier V)}
    (hb : ∀ z, (b z : E3) = c z)
    (hfib : ∀ x : V, (x : E3) = c 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = c (s : ℝ)) ∧ fromPath (qmk l) = h x)
    (hord : ∀ k, k ∈ fibreOrders h ↔ k ∣ p) :
    0 < p ∧ ∃ v : ℤ, IsCoprime (p : ℤ) v ∧ v.natAbs ≤ iteratedExp 16 (N + 10) ∧
      sidePeriods b V = range fun j : ℤ => j • ((p : ℤ), v) := by
  have hVc := hV.polyhedron.isCompact
  have hsub := hVc.isClosed.frontier_subset
  obtain ⟨⟨p', v⟩, hp0, hco, hS, -, hv⟩ := exists_sidePeriods_generator hVc
    (interior_nonempty_of_isTopologicalManifold hV.isManifold hV.isConnected.nonempty) hc hb
  dsimp only at hp0 hco hv
  let x : V := ⟨c 0, hsub (hc.apply_mem 0)⟩
  obtain ⟨l, hl, hlh⟩ := hfib x rfl
  obtain ⟨g, hg⟩ := exists_root_of_solidTorus subset_rfl hVc.isClosed eV hc hb hco hS (x := x)
    rfl l hl hlh
  have hinf := hV.isFibreClass.infinite x
  have hp' : 0 < p' := hp0.lt_of_ne fun h0 => hinf (by
    rw [← hg, ← h0, zpow_zero]
    exact IsOfFinOrder.one)
  -- a map that winds `p'` on the fibre shows that the root generates
  obtain ⟨f, gf, hf, hgf, hk⟩ : ((p', v) : ℤ × ℤ) ∈ sidePeriods b V := hS ▸ ⟨1, one_smul _ _⟩
  obtain ⟨G, hG, hGper⟩ := (hc.isLatticeCover hb).exists_lift_periods gf
  rw [hk] at hGper
  let fV : C(V, Circle) := ⟨V.domRestrict f, hf.domRestrict⟩
  let cV : ℂ → V := fun z => ⟨c z, hsub (hc.apply_mem z)⟩
  have hG' : ∀ z, Circle.exp (2 * Real.pi * G z) = fV (cV z) := fun z => by
    rw [hG, hgf, hb]
    rfl
  have hψ : circleHom fV x (h x) = Multiplicative.ofAdd p' := by
    rw [← hlh, circleHom_line fV hG' hGper 1 0 l fun s => Subtype.ext (by simp [cV, hl])]
    simp
  have : SimplyConnectedSpace Canon.ClosedDisc :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  let E : FundamentalGroup V x ≃* Multiplicative ℤ :=
    (MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph eV x)).trans
      (FundamentalGroup.circleProdEquiv (eV x).1 (eV x).2)
  set w := E.symm (Multiplicative.ofAdd 1)
  have hgen : ∀ a, a = w ^ Multiplicative.toAdd (E a) := fun a => E.injective (by
    rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])
  set γ := Multiplicative.toAdd (E g) with hγ
  have hunit : IsUnit γ := by
    have h1 := congrArg (fun a => Multiplicative.toAdd (circleHom fV x a)) hg
    rw [hgen g] at h1
    simp only [map_zpow, toAdd_zpow, hψ, toAdd_ofAdd, smul_eq_mul] at h1
    exact isUnit_of_mul_isUnit_left (y := Multiplicative.toAdd (circleHom fV x w))
      ((mul_left_cancel₀ hp'.ne' (h1.trans (mul_one p').symm)) ▸ isUnit_one)
  have hroot : ∀ a, ∃ A : ℤ, a = g ^ A := fun a => ⟨γ * Multiplicative.toAdd (E a), by
    conv_lhs => rw [hgen a]
    conv_rhs => rw [hgen g, ← zpow_mul, ← hγ, ← mul_assoc, Int.isUnit_mul_self hunit, one_mul]⟩
  have hginf : ∀ k : ℤ, g ^ k = 1 → k = 0 := fun k hk => by
    by_contra hk0
    refine hinf ?_
    rw [← hg]
    exact (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk0, hk⟩).zpow
  have := isConnected_iff_connectedSpace.1 hV.isConnected
  have := hV.isManifold.pathConnectedSpace
  have hpath : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hiff := fun k : ℕ => mem_fibreOrders_iff_at hV.isFibreClass hpath x (k := k)
  have hp'N : (p'.natAbs : ℤ) = p' := Int.natAbs_of_nonneg hp'.le
  -- the winding is an order and the largest one
  have hmem : p'.natAbs ∈ fibreOrders h := by
    refine (hiff _).2 ⟨Int.natAbs_pos.2 hp'.ne', g, ?_, fun m hm hmem => ?_⟩
    · rw [← zpow_natCast, hp'N, hg]
      exact Subgroup.mem_zpowers _
    · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hmem
      have h0 := hginf ((m : ℤ) - p' * j)
        (by rw [zpow_sub, zpow_natCast, zpow_mul, hg, hj, mul_inv_cancel])
      have := Int.le_of_dvd (by exact_mod_cast hm : 0 < (m : ℤ))
        (⟨j, by linear_combination h0⟩ : p' ∣ (m : ℤ))
      omega
  obtain ⟨hp, a, -, hmin⟩ := (hiff p).1 ((hord p).2 dvd_rfl)
  obtain ⟨A, rfl⟩ := hroot a
  have hle : p ≤ p'.natAbs := hmin _ (Int.natAbs_pos.2 hp'.ne') (by
    rw [← zpow_natCast, hp'N, ← zpow_mul, mul_comm, zpow_mul, hg]
    exact Subgroup.zpow_mem_zpowers _ _)
  have hge := Nat.le_of_dvd hp ((hord _).1 hmem)
  obtain rfl : p' = p := by omega
  exact ⟨hp, v, hco, hv, hS⟩

/-- **The periods of a split level.**  The periods of the solid torus and of the level, in
coordinates whose first circles are the fibre, and the relation of the outer level. -/
theorem IsSolidSplit.exists_periods {B t : ℕ} {X V C : Set E3}
    {h : ∀ x : X, FundamentalGroup X x} {hV : ∀ x : V, FundamentalGroup V x}
    {hC : ∀ x : C, FundamentalGroup C x} (hs : IsSolidSplit B X h V C hV hC)
    (hX : IsSeifertLevel t X h) {N NV : ℕ} {χ cV : ℂ → E3} {d dV : E3 → ℂ}
    (hχ : IsTorusChart N (frontier X) χ d) (hcV : IsTorusChart NV (frontier V) cV dV)
    (hfibV : ∀ x : V, (x : E3) = cV 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = cV (s : ℝ)) ∧ fromPath (qmk l) = hV x)
    (hfibC : ∀ x : C, (x : E3) = cV 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = cV (s : ℝ)) ∧ fromPath (qmk l) = hC x)
    (hfibX : ∀ x : C, (x : E3) = χ 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = χ (s : ℝ)) ∧ fromPath (qmk l) = hC x)
    {bV : C(ℂ, frontier V)} {bX : C(ℂ, frontier X)} (hbV : ∀ z, (bV z : E3) = cV z)
    (hbX : ∀ z, (bX z : E3) = χ z) {p q : ℕ} (hpq : Nat.Coprime p q)
    (hordV : ∀ k, k ∈ fibreOrders hV ↔ k ∣ p) (hordC : ∀ k, k ∈ fibreOrders hC ↔ k ∣ q) :
    0 < p ∧ 0 < q ∧ ∃ v a K s s₂ : ℤ, IsUnit s ∧ IsUnit s₂ ∧
      v.natAbs ≤ iteratedExp 16 (NV + 10) ∧
      sidePeriods bV V = range (fun j : ℤ => j • ((p : ℤ), v)) ∧
      sidePeriods bX X = range (fun j : ℤ => j • ((q : ℤ) * p, a)) ∧
      (∀ x y : ℤ × ℤ, (x, y) ∈ pairPeriods bV bX C ↔
        ∃ n : ℤ, x.1 = q * n ∧ y.1 = q * n ∧ s * x.2 + s₂ * y.2 = K * n) ∧
      s * (q * v) + s₂ * a = K * p := by
  classical
  obtain ⟨eV⟩ := hs.solidTorus
  obtain ⟨hp, v, -, hv, hSV⟩ :=
    hs.level_left.exists_sidePeriods_of_solidTorus eV hcV hbV hfibV hordV
  have hq : 0 < q := ((hordC q).2 dvd_rfl).1
  have hd : Disjoint (frontier V) (frontier X) := disjoint_left.2 fun z hz hzX => hzX.2
    (hs.subset_interior (hs.level_left.polyhedron.isCompact.isClosed.frontier_subset hz))
  obtain ⟨K, s, s₂, hu, hu₂, hiff⟩ := exists_pairPeriods hs.level_right
    (hs.frontier_right.trans (union_comm _ _)) hd hcV hχ hfibC hfibX hbV hbX hordC
  have hVcl := hs.level_left.polyhedron.isCompact.isClosed
  have hCcl := hs.level_right.polyhedron.isCompact.isClosed
  have hXc := hX.polyhedron.isCompact
  have hlatV := hcV.isLatticeCover hbV
  obtain ⟨⟨m, a⟩, hm, -, hSX, -, -⟩ := exists_sidePeriods_generator hXc
    (interior_nonempty_of_isTopologicalManifold hX.isManifold hX.isConnected.nonempty) hχ hbX
  dsimp only at hm
  -- the periods over the level restrict to the two pieces
  have hdvd : (q : ℤ) * p ∣ m := by
    obtain ⟨f, g, hf, hgf, hk⟩ : ((m, a) : ℤ × ℤ) ∈ sidePeriods bX X :=
      hSX ▸ ⟨1, one_smul _ _⟩
    let gV : C(frontier V, Circle) := ⟨(frontier V).domRestrict f,
      (hf.mono ((hVcl.frontier_subset).trans hs.subset_left)).domRestrict⟩
    obtain ⟨n, hx, hy, -⟩ := (hiff (periods bV gV) (m, a)).1
      ⟨f, gV, g, hf.mono hs.subset_right, fun _ => rfl, hgf, rfl, hk⟩
    obtain ⟨i, hi⟩ : periods bV gV ∈ range fun j : ℤ => j • ((p : ℤ), v) :=
      hSV ▸ ⟨f, gV, hf.mono hs.subset_left, fun _ => rfl, rfl⟩
    simp only [← hi, Prod.smul_fst, smul_eq_mul] at hx
    obtain ⟨k, rfl⟩ : (q : ℤ) ∣ i :=
      (Nat.isCoprime_iff_coprime.2 hpq.symm).dvd_of_dvd_mul_right ⟨n, hx⟩
    simp only at hy
    exact ⟨k, by linear_combination hy - hx⟩
  -- a multiple of the pair of the solid torus extends
  set B₂ : ℤ := s₂ * (K * p - s * (q * v)) with hB₂
  obtain ⟨f, g, g₂, hf, hgf, hg₂f, hx, hy⟩ : (((q : ℤ) * p, (q : ℤ) * v), ((q : ℤ) * p, B₂)) ∈
      pairPeriods bV bX C := (hiff _ _).2 ⟨p, rfl, rfl, by
    rw [hB₂]
    linear_combination (K * p - s * (q * v)) * Int.isUnit_mul_self hu₂⟩
  obtain ⟨F, hF, hFg⟩ := exists_extension_of_mem_sidePeriods hlatV isClosed_frontier g
    (show periods bV g ∈ sidePeriods bV V from hSV ▸ ⟨q, by simp [hx]⟩)
  have hfrF : ∀ z ∈ frontier V, F z = f z := fun z hz => (hFg ⟨z, hz⟩).trans (hgf ⟨z, hz⟩)
  have hin : ((q : ℤ) * p, B₂) ∈ sidePeriods bX X := by
    refine ⟨V.piecewise F f, g₂, ?_, fun z => ?_, hy⟩
    · rw [← hs.union_eq]
      refine ContinuousOn.union_of_isClosed (hF.congr fun z hz => piecewise_eq_of_mem _ _ _ hz)
        (hf.congr fun z hz => ?_) hVcl hCcl
      by_cases hzV : z ∈ V
      · rw [piecewise_eq_of_mem _ _ _ hzV, hfrF z (hs.inter_eq.subset ⟨hzV, hz⟩)]
      · rw [piecewise_eq_of_notMem _ _ _ hzV]
    · rw [piecewise_eq_of_notMem _ _ _ fun hzV => z.2.2 (hs.subset_interior hzV), hg₂f]
  rw [hSX] at hin
  obtain ⟨j, hj⟩ := hin
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hj
  have hpos : (0 : ℤ) < (q : ℤ) * p := by exact_mod_cast Nat.mul_pos hq hp
  have hjp : 0 < j := pos_of_mul_pos_left (hj.1 ▸ hpos) hm
  obtain rfl : m = (q : ℤ) * p :=
    Int.dvd_antisymm hm hpos.le ⟨j, by linear_combination -hj.1⟩ hdvd
  obtain rfl : j = 1 := mul_right_cancel₀ hpos.ne' (hj.1.trans (one_mul _).symm)
  refine ⟨hp, hq, v, a, K, s, s₂, hu, hu₂, hv, hSV, hSX, hiff, ?_⟩
  simp only [one_mul] at hj
  rw [hj.2, hB₂]
  linear_combination (K * p - s * (q * v)) * Int.isUnit_mul_self hu₂

end LowDimensionalTopology.Tower

end
