/-
Loops added to lollipop combs: the sticks and the path stay.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LongitudeProduct
import Canon.Bridge.Proofs.GilmerMasbaum.PetalBlocks

/-!
# Loops added to lollipop combs

A row of tangles, one on each petal, stacked on the forks and the path of a comb gives a
combination of the combs with the same sticks and path and loops no more than the bundles of the
row; the comb with loops as many as the bundles appears as often as in the row under the
idempotents.  An innermost strand under the idempotents raises a loop by one, so stacking the loop
round a hole adds one to the loop of that hole, up to combs with smaller loops, and the graph-like
vectors are triangular in the combs.

## Main results

* `Canon.TL.stableOf_petalIdem_eq_blockRow`;
* `Canon.TL.projections_mul_sh_cup_mul_forkOf`;
* `Canon.BHMVPlanar.rowVector_blockRow_mem_span`,
  `Canon.BHMVPlanar.rowVector_blockRow_sub_mem_span`;
* `Canon.BHMVPlanar.stateMul_loopVector_sub_mem_span`;
* `Canon.BHMVPlanar.graphVector_sub_lollipopVector_mem_span`.
-/

noncomputable section

open Finset Polynomial CategoryTheory
open Canon.PlanarMatching (petalSize)
open Canon.Skein.Encircling (loopEigen rootPoly_dvd)
open Canon.StrandShift (rowOffset)

namespace Canon

namespace TL

variable {K : Type*} [Field K] {δ : K}

variable {q : Kˣ} (hδ : δ = -qInt q 2)
include hδ

/-- The idempotents of a row of petals are a row. -/
theorem stableOf_petalIdem_eq_blockRow : ∀ {g : ℕ} (b : Fin g → ℕ) {b' : ℕ → ℕ},
    (∀ j : Fin g, b' j = b j) →
    stableOf (petalIdem δ b) = (stableStrands δ).blockRow (fun t => b' t + b' t)
      (fun t => (stableStrands δ).projection q (b' t) *
        (stableStrands δ).sh (b' t) ((stableStrands δ).projection q (b' t))) g
  | 0, b, b', _ => by
    exact stableOf_id (δ := δ) 0
  | g + 1, b, b', hb => by
    have ih := stableOf_petalIdem_eq_blockRow (fun j => b j.castSucc) (b' := b')
      fun j => hb j.castSucc
    have e : stableOf (petalIdem δ b) = stableOf (tensorHom δ (tensorHom δ
        (petalIdem δ fun j => b j.castSucc) (jonesWenzl δ (b (Fin.last g))).asHom)
          (jonesWenzl δ (b (Fin.last g))).asHom) := rfl
    have hl : b' g = b (Fin.last g) := hb (Fin.last g)
    rw [e, stableOf_tensorHom, stableOf_tensorHom, ← projection_stableStrands q hδ, ← hl,
      StrandShift.blockRow, ← ih,
      sum_range_add_self_eq_petalSize (b := b') (fun j => b j.castSucc) fun j => hb j.castSucc,
      ← mul_assoc, ← (stableStrands δ).sh_sh (i := petalSize fun j => b j.castSucc) (j := b' g) rfl
        ((stableStrands δ).projection q (b' g)), ← map_mul,
      (stableStrands δ).projection_comm q _ le_rfl]

variable {k : ℕ} (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0)
include hq

/-- An innermost strand under the idempotents raises the loop of a lollipop. -/
theorem projections_mul_sh_cup_mul_forkOf {a s : ℕ} (hs : truncatedCG k a a s = 1) (ha : a < k) :
    (stableStrands δ).projection q (a + 1) *
        (stableStrands δ).sh (a + 1) ((stableStrands δ).projection q (a + 1)) *
        (stableStrands δ).sh a (stableStrands δ).cup * (stableStrands δ).forkOf q a a s =
      (stableStrands δ).forkOf q (a + 1) (a + 1) s := by
  obtain ⟨x, y, z, hxy, hyz, hxz, hl⟩ := exists_vertex hs
  have hzx : z = x := by omega
  subst z
  set S := stableStrands δ
  have hP : S.projection q (a + 1) * S.projection q a = S.projection q (a + 1) :=
    S.projection_mul_projection hδ hq (by omega) (Nat.le_succ a)
  have hP' : S.projection q (a + 1) * S.sh 1 (S.projection q a) = S.projection q (a + 1) :=
    S.projection_mul_sh hδ hq (by omega) (by omega)
  rw [S.forkOf_eq q hxy hyz hxz, S.fork_eq q hxy hyz hxz,
    S.forkOf_eq q (show x + (y + 1) = a + 1 by omega) (show y + 1 + x = a + 1 by omega) hxz,
    S.fork_eq q (show x + (y + 1) = a + 1 by omega) (show y + 1 + x = a + 1 by omega) hxz,
    S.arcCup_succ, map_mul, S.sh_sh hxy]
  have h1 : ∀ w, S.sh a S.cup * (S.projection q a * w) = S.projection q a * (S.sh a S.cup * w) :=
    fun w => by rw [← mul_assoc, ← S.projection_comm q _ le_rfl, mul_assoc]
  have h2 : ∀ w, S.sh a S.cup * (S.sh a (S.projection q a) * w) =
      S.sh (a + 1) (S.sh 1 (S.projection q a)) * (S.sh a S.cup * w) := fun w => by
    rw [← mul_assoc, ← map_mul, ← S.shift_shift_mul_cup, map_mul, S.sh_sh (k := a + 1 + 1)
      (by omega), mul_assoc, show a + 1 + 1 = a + 2 from rfl]
    exact congrArg (· * _) (S.sh_sh (i := a) (j := 2) rfl _).symm
  have h3 : ∀ w, S.sh (a + 1) (S.projection q (a + 1)) * (S.projection q a * w) =
      S.projection q a * (S.sh (a + 1) (S.projection q (a + 1)) * w) := fun w => by
    rw [← mul_assoc, ← S.projection_comm q _ (Nat.le_succ a), mul_assoc]
  simp only [mul_assoc]
  rw [h1, h2, h3, ← mul_assoc (S.projection q (a + 1)) (S.projection q a), hP,
    ← mul_assoc (S.sh (a + 1) _) (S.sh (a + 1) _), ← map_mul, hP']

end TL

namespace BHMVPlanar

variable {g m : ℕ} {A : ℂˣ} {δ : ℂ} (hm : 1 ≤ m)
  (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)

section
include hm hord hδ

private theorem params :
    δ = -qInt (A ^ 2) 2 ∧ (∀ d : ℕ, 0 < d → d < 2 * m - 1 + 2 → qInt (A ^ 2) (d : ℤ) ≠ 0) ∧
      (∀ j : ℕ, 1 ≤ j → j < 2 * m - 1 + 1 → (Chebyshev.S ℂ j).eval δ ≠ 0) ∧
      ∀ n ≤ 2 * (2 * m - 1), IsUnit (TL.gramMatrix δ n).det := by
  have hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1) := hord.pow (by omega) rfl
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (2 * m + 1) := by
    have := hA2.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨m, rfl⟩)
    rwa [← pow_mul] at this
  refine ⟨hδ.trans (neg_qInt_sq_two A), fun d h1 h2 => qInt_ne_zero_of_isPrimitiveRoot_sq
    (m := 2 * m + 1) (by push_cast; rwa [← pow_mul]) h1 (by omega), fun j _ hj => ?_,
    fun n hn => hδ ▸ isUnit_det_gramMatrix_of_pow_four (by omega) hA4 (by omega)⟩
  rw [show δ = ((-A ^ 2 : ℂˣ) : ℂ) + (((-A ^ 2)⁻¹ : ℂˣ) : ℂ) by rw [hδ]; simp [inv_pow]; ring]
  exact chebyshevS_ne_zero_of_isPrimitiveRoot_sq (by push_cast; rwa [neg_sq, ← pow_mul])
    (by omega : j + 1 < 2 * m + 1)

/-- A probe of a comb on any row below `m`. -/
private theorem exists_probe (y : LollipopPath (2 * m - 1) m g) :
    ∃ (F : bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ) (C : ℂ), C ≠ 0 ∧
      ∀ (a : Fin g → ℕ), (∀ j, a j < m) → ∀ f : TL.StableTangle δ,
        F (rowVector A hδ0 a f) = C * TL.closureTrace (TL.stableClose hδ0 0
          ((TL.stableStrands δ).lollipopMergePath (A ^ 2) y.loops y.sticks y.colours g *
            (TL.stableOf (TL.petalIdem δ fun j => (y.1.1 j : ℕ)) *
              (TL.stableOf (TL.petalBand δ a fun j => (y.1.1 j : ℕ)) * f)))) := by
  obtain ⟨hδq, hq, -, hG⟩ := params hm hord hδ
  set R : Subring ℂ := ⊤
  have hQ : ∀ d : ℕ, d < 2 * m + 1 → qInt (A ^ 2) d ∈ R ∧ (qInt (A ^ 2) d)⁻¹ ∈ R :=
    fun d _ => ⟨Subring.mem_top _, Subring.mem_top _⟩
  have hδR : δ ∈ R := Subring.mem_top _
  set b : Fin g → ℕ := fun j => (y.1.1 j : ℕ) with hb
  have h := TL.lollipopMergePath_mem_stableIntegralHoms hδR hQ (k := 2 * m - 1) (by omega)
    y.colours_zero (fun t ht => y.truncatedCG_sticks (t := t) ht)
    fun t ht => y.truncatedCG_colours (t := t) ht
  rw [y.colours_self, TL.sum_range_add_self_eq_petalSize b y.loops_eq] at h
  obtain ⟨M, hM, hMy⟩ := h
  change TL.stableOf M = _ at hMy
  have he := TL.mem_integralHoms_of_stableOf_mem hδ0
    (TL.stableOf_petalIdem_mem_stableIntegralHoms hδR hQ hδq b fun j => by
      have := (y.1.1 j).isLt; simp only [hb]; omega)
  set Q : ℂ[X] := ∏ k ∈ Finset.Icc 1 (2 * m - 2), (X - C (loopEigen A k))
  obtain ⟨F, -, hF⟩ := exists_probe_of_mem_integralHoms (g := g) (N := 2 * m - 2) (A := A)
    (R := R) (q := Q) (fun i => Subring.mem_top _) hδ
    (fun n hn => hG n (by omega)) b (TL.comp_mem_integralHoms hδR he hM)
  refine ⟨F, Q.eval δ ^ g, pow_ne_zero _ (hδ ▸ eval_prod_loopEigen_ne_zero
    (hord.pow (by omega) rfl : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1)) (by omega)),
    fun a ha f => ?_⟩
  rw [rowVector, LinearMap.comp_apply, LinearMap.comp_apply, hF a (fun j => by
    have := ha j; have := (y.1.1 j).isLt; simp only [hb]; omega) (fun j => rootPoly_dvd A (by
    have := ha j; have := (y.1.1 j).isLt; simp only [hb]; omega)), ← mul_assoc, ← mul_assoc,
    ← hMy, TL.stableOf_mul, TL.stableOf_mul, TL.stableClose_stableOf_mul]

/-- A row under a comb with other sticks or another path, or with more loops than the bundles of
the row, vanishes. -/
private theorem merges_mul_row_eq_zero (y x : LollipopPath (2 * m - 1) m g) (a : ℕ → ℕ)
    (L : ℕ → TL.StableTangle δ)
    (hL : ∀ t < g, L t ∈ TL.stableHoms δ (x.loops t + x.loops t) (a t + a t))
    (hne : ¬((∀ t < g, y.sticks t = x.sticks t) ∧ (∀ t ≤ g, y.colours t = x.colours t) ∧
      ∀ t < g, y.loops t ≤ a t)) :
    (TL.stableStrands δ).lollipopMergePath (A ^ 2) y.loops y.sticks y.colours g *
      (TL.stableOf (TL.petalIdem δ fun j => (y.1.1 j : ℕ)) *
        (TL.stableOf (TL.petalBand δ (fun j : Fin g => a j) fun j => (y.1.1 j : ℕ)) *
          ((TL.stableStrands δ).blockRow (fun t => a t + a t) L g *
            (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g))) = 0 := by
  obtain ⟨hδq, hq, -, -⟩ := params hm hord hδ
  set S := TL.stableStrands δ
  set P : ℕ → TL.StableTangle δ := fun t =>
    S.projection (A ^ 2) (y.loops t) * S.sh (y.loops t) (S.projection (A ^ 2) (y.loops t))
  have hB : ∀ t < g, TL.petalBlock δ (a t) (y.loops t) * L t ∈
      TL.stableHoms δ (x.loops t + x.loops t) (y.loops t + y.loops t) := fun t ht =>
    TL.mul_mem_stableHoms (TL.petalBlock_mem_stableHoms _ _) (hL t ht)
  rw [TL.stableOf_petalIdem_eq_blockRow hδq _ y.loops_eq,
    TL.stableOf_petalBand _ _ (a' := a) (b' := y.loops) (fun _ => rfl) y.loops_eq,
    ← mul_assoc (S.blockRow _ (fun t => TL.petalBlock δ (a t) (y.loops t)) g),
    TL.blockRow_mul (fun t _ => TL.petalBlock_mem_stableHoms _ _) hL,
    ← mul_assoc (S.blockRow _ _ g),
    TL.blockRow_mul (fun t _ => TL.projections_mem_stableHoms hδq _ _) hB]
  set L' : ℕ → TL.StableTangle δ := fun t => P t * (TL.petalBlock δ (a t) (y.loops t) * L t)
  have hL' : ∀ t < g, L' t ∈ TL.stableHoms δ (x.loops t + x.loops t) (y.loops t + y.loops t) :=
    fun t ht => TL.mul_mem_stableHoms (TL.projections_mem_stableHoms hδq _ _) (hB t ht)
  obtain ⟨u, hu, hu0⟩ := TL.exists_stickMerges_mul_blockRow_mul_stickForks hδq hq
    (fun t ht => x.truncatedCG_sticks (t := t) ht) (fun t ht => y.truncatedCG_sticks (t := t) ht)
    hL'
  by_cases hloop : ∀ t < g, y.loops t ≤ a t
  swap
  · push Not at hloop
    obtain ⟨t, ht, hlt⟩ := hloop
    obtain ⟨c, hc, hc0⟩ := TL.exists_projections_mul_petalBlock hδq hq (n := a t)
      (m := y.loops t) (by rw [LollipopPath.loops, dif_pos ht]; omega) hlt.le
    rw [StrandShift.blockRow_eq_zero S ht
      (show L' t = 0 by simp only [L', P, ← mul_assoc]; rw [hc, hc0 hlt.ne, zero_smul, zero_mul]),
      zero_mul, mul_zero]
  rw [← TL.stickForks_mul_forkPath hδq x.colours_zero
      (fun t ht => x.truncatedCG_sticks (t := t) ht) fun t ht => x.truncatedCG_colours (t := t) ht,
    ← TL.mergePath_mul_stickMerges hδq y.colours_zero
      (fun t ht => y.truncatedCG_sticks (t := t) ht) fun t ht => y.truncatedCG_colours (t := t) ht,
    mul_assoc, ← mul_assoc (S.blockRow _ L' g), ← mul_assoc (S.stickMerges _ _ _ g),
    ← mul_assoc (S.stickMerges _ _ _ g), hu, smul_mul_assoc, mul_smul_comm]
  by_cases hs : ∀ t < g, y.sticks t = x.sticks t
  swap
  · rw [hu0 hs, zero_smul]
  have hfork : TL.stableOf (TL.bundleIdem δ fun i : Fin g => x.sticks i) *
      S.forkPath (A ^ 2) x.sticks x.colours g = S.forkPath (A ^ 2) x.sticks x.colours g := by
    have h := TL.stableOf_bundleIdem_mul hδq (b := x.sticks) (fun i : Fin g => x.sticks i)
      (fun _ => rfl) 0 (S.forkPath (A ^ 2) x.sticks x.colours g) fun t ht => by
        have := TL.sh_projection_mul_forkPath_from (N := g) (p := x.colours) (b := x.sticks) hδq hq
          (fun t ht => x.truncatedCG_colours (t := t) ht) ht
        rwa [x.colours_zero] at this
    rwa [StrandShift.sh_zero] at h
  obtain ⟨c, hc, hiff⟩ := TL.exists_mergePath_mul_forkPath hδq hq x.colours_zero y.colours_zero
    (b := x.sticks) (fun t ht => x.truncatedCG_colours (t := t) ht) (N := g) fun t ht => by
      rw [← hs t ht]; exact y.truncatedCG_colours (t := t) ht
  have hmerge : S.mergePath (A ^ 2) y.sticks y.colours g =
      S.mergePath (A ^ 2) x.sticks y.colours g := by
    have : ∀ N ≤ g, S.mergePath (A ^ 2) y.sticks y.colours N =
        S.mergePath (A ^ 2) x.sticks y.colours N := fun N => by
      induction N with
      | zero => exact fun _ => rfl
      | succ N ih =>
        intro hN
        rw [StrandShift.mergePath, StrandShift.mergePath, ih (by omega), hs N (by omega)]
    exact this g le_rfl
  rw [hfork, hmerge, hc, (not_imp_comm.1 hiff.1) fun e => hne ⟨hs, fun t ht => (e t ht).symm,
    hloop⟩, zero_smul, smul_zero]

/-- A row with as many bundles as a comb has loops is seen through its idempotents. -/
private theorem exists_idem_mul_band (y : LollipopPath (2 * m - 1) m g) :
    ∃ c : ℂ, TL.stableOf (TL.petalIdem δ fun j => (y.1.1 j : ℕ)) *
        TL.stableOf (TL.petalBand δ (fun j => (y.1.1 j : ℕ)) fun j => (y.1.1 j : ℕ)) =
      c • TL.stableOf (TL.petalIdem δ fun j => (y.1.1 j : ℕ)) := by
  obtain ⟨hδq, hq, -, -⟩ := params hm hord hδ
  set S := TL.stableStrands δ
  choose c hc hc0 using fun t : ℕ => TL.exists_projections_mul_petalBlock hδq hq
    (n := y.loops t) (m := y.loops t) (k := 2 * m - 1)
    (by rw [LollipopPath.loops]; split_ifs <;> omega) le_rfl
  refine ⟨∏ t ∈ range g, c t, ?_⟩
  rw [TL.stableOf_petalIdem_eq_blockRow hδq _ y.loops_eq,
    TL.stableOf_petalBand _ _ (a' := y.loops) (b' := y.loops) y.loops_eq y.loops_eq,
    TL.blockRow_mul (fun t _ => TL.projections_mem_stableHoms hδq _ _)
      (fun t _ => TL.petalBlock_mem_stableHoms _ _), ← StrandShift.blockRow_smul]
  exact StrandShift.blockRow_congr S (fun t _ => rfl) fun t _ => hc t

/-- The coordinates of a row stacked on the forks of a comb. -/
private theorem exists_repr_row :
    ∃ b : Module.Basis (LollipopPath (2 * m - 1) m g) ℂ (bhmvStateSpace ℂ A [g]),
      (∀ y, b y = lollipopVector A hδ0 y) ∧
      (∀ (x y : LollipopPath (2 * m - 1) m g) (a : ℕ → ℕ) (L : ℕ → TL.StableTangle δ),
        (∀ t < g, a t < m) →
        (∀ t < g, L t ∈ TL.stableHoms δ (x.loops t + x.loops t) (a t + a t)) →
        ¬((∀ t < g, y.sticks t = x.sticks t) ∧ (∀ t ≤ g, y.colours t = x.colours t) ∧
          ∀ t < g, y.loops t ≤ a t) →
        b.repr (rowVector A hδ0 (fun j : Fin g => a j)
          ((TL.stableStrands δ).blockRow (fun t => a t + a t) L g *
            (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g)) y = 0) ∧
      ∀ (y : LollipopPath (2 * m - 1) m g) (f : TL.StableTangle δ),
        b.repr (rowVector A hδ0 (fun j => (y.1.1 j : ℕ))
            (TL.stableOf (TL.petalIdem δ fun j => (y.1.1 j : ℕ)) * f)) y =
          b.repr (rowVector A hδ0 (fun j => (y.1.1 j : ℕ)) f) y := by
  classical
  obtain ⟨hδq, hq, hu, hG⟩ := params hm hord hδ
  obtain ⟨b, -, -, hb, -⟩ := exists_lollipopBasis_span_eq (g := g) (R := (⊤ : Subring ℂ)) hm hord
    (Subring.mem_top _) (Subring.mem_top _) (fun _ _ => Subring.mem_top _) hδ hδ0
  choose F C hC hF using exists_probe (g := g) hm hord hδ hδ0
  set S := TL.stableStrands δ
  set e := fun y : LollipopPath (2 * m - 1) m g => TL.petalIdem δ fun j => (y.1.1 j : ℕ)
  have hee : ∀ y, TL.stableOf (e y) * TL.stableOf (e y) = TL.stableOf (e y) := fun y => by
    rw [TL.stableOf_mul, TL.petalIdem_comp_self hu fun j => by
      have := (y.1.1 j).isLt; omega]
  have hfix : ∀ z : LollipopPath (2 * m - 1) m g,
      TL.stableOf (e z) * S.lollipopForkPath (A ^ 2) z.loops z.sticks z.colours g =
        S.lollipopForkPath (A ^ 2) z.loops z.sticks z.colours g := fun z =>
    TL.stableOf_petalIdem_mul_lollipopForkPath hδq hq _ z.loops_eq z.colours_zero
      (fun t ht => z.truncatedCG_sticks (t := t) ht) fun t ht => z.truncatedCG_colours (t := t) ht
  have h1 : TL.closureTrace (TL.stableClose hδ0 0 (1 : TL.StableTangle δ)) = 1 := by
    rw [← TL.stableOf_id 0, TL.stableClose_stableOf, TL.closureTrace_id, pow_zero]
  have hdiag : ∀ y z, z ≠ y → F y (b z) = 0 := by
    rintro y z hzy
    rw [hb, lollipopVector_eq_rowVector, hF y _ fun j => (z.1.1 j).isLt, ← hfix z]
    have hkey : TL.stableOf (e y) * (TL.stableOf (TL.petalBand δ (fun j => (z.1.1 j : ℕ))
        fun j => (y.1.1 j : ℕ)) * TL.stableOf (e z)) = TL.stableOf (TL.petalIdem δ
          (fun j => (z.1.1 j : ℕ)) ≫ TL.petalBand δ _ _ ≫ e y) := by
      rw [TL.stableOf_mul, TL.stableOf_mul, Category.assoc]
    rw [← mul_assoc (TL.stableOf (TL.petalBand δ _ _)), ← mul_assoc (TL.stableOf (e y)), hkey,
      TL.petalIdem_comp_petalBand_comp hu (fun j => by have := (z.1.1 j).isLt; omega)
        (fun j => by have := (y.1.1 j).isLt; omega) hG]
    split_ifs with h
    · obtain ⟨⟨a, sp, hp⟩, hy⟩ := y
      obtain rfl : z.1.1 = a := funext fun j => Fin.ext (congrFun h j)
      rw [eqToHom_refl, Category.comp_id, map_smul, smul_mul_assoc, hfix, mul_smul_comm, map_smul,
        map_smul]
      obtain ⟨c, hc, hc0, -⟩ := TL.exists_lollipopMergePath_mul_forkPath (R := (⊤ : Subring ℂ))
        (r := 2 * m + 1) (a := z.loops) (fun d _ => ⟨Subring.mem_top _, Subring.mem_top _⟩) hδq hq
        (by omega) z.colours_zero (LollipopPath.colours_zero ⟨(z.1.1, sp, hp), hy⟩)
        (fun t ht => z.truncatedCG_sticks (t := t) ht)
        (fun t ht => LollipopPath.truncatedCG_sticks ⟨(z.1.1, sp, hp), hy⟩ (t := t) ht)
        (fun t ht => z.truncatedCG_colours (t := t) ht)
        fun t ht => LollipopPath.truncatedCG_colours ⟨(z.1.1, sp, hp), hy⟩ (t := t) ht
      refine mul_eq_zero_of_right _ (smul_eq_zero_of_right _ ?_)
      refine (congrArg (fun s => TL.closureTrace (TL.stableClose hδ0 0 s)) hc).trans ?_
      rw [hc0 fun e => hzy (LollipopPath.ext_of_eq (fun _ => rfl) (fun t ht => (e.1 t ht).symm)
        fun t ht => (e.2 t ht).symm), zero_smul, map_zero, map_zero]
    · rw [map_zero, zero_mul, mul_zero, map_zero, map_zero, mul_zero]
  have hne : ∀ y, F y (b y) ≠ 0 := fun y => by
    rw [hb, lollipopVector_eq_rowVector, hF y _ fun j => (y.1.1 j).isLt, ← hfix y]
    have hkey : TL.stableOf (e y) * (TL.stableOf (TL.petalBand δ (fun j => (y.1.1 j : ℕ))
        fun j => (y.1.1 j : ℕ)) * TL.stableOf (e y)) = TL.stableOf (TL.petalIdem δ
          (fun j => (y.1.1 j : ℕ)) ≫ TL.petalBand δ _ _ ≫ e y) := by
      rw [TL.stableOf_mul, TL.stableOf_mul, Category.assoc]
    rw [← mul_assoc (TL.stableOf (TL.petalBand δ _ _)), ← mul_assoc (TL.stableOf (e y)), hkey,
      TL.petalIdem_comp_petalBand_comp hu (fun j => by have := (y.1.1 j).isLt; omega)
        (fun j => by have := (y.1.1 j).isLt; omega) hG, dif_pos rfl, eqToHom_refl,
      Category.comp_id, map_smul, smul_mul_assoc, hfix, mul_smul_comm, map_smul, map_smul]
    obtain ⟨c, hc, -, hc1⟩ := TL.exists_lollipopMergePath_mul_forkPath (R := (⊤ : Subring ℂ))
      (r := 2 * m + 1) (a := y.loops) (fun d _ => ⟨Subring.mem_top _, Subring.mem_top _⟩) hδq hq
      (by omega) y.colours_zero y.colours_zero
      (fun t ht => y.truncatedCG_sticks (t := t) ht) (fun t ht => y.truncatedCG_sticks (t := t) ht)
      (fun t ht => y.truncatedCG_colours (t := t) ht)
      fun t ht => y.truncatedCG_colours (t := t) ht
    rw [hc, y.colours_self, StrandShift.projection_zero, map_smul, map_smul, h1]
    exact mul_ne_zero (hC y) (smul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero
      (TL.closureTrace_jonesWenzl_ne_zero hu (by have := (y.1.1 j).isLt; omega)))
      (smul_ne_zero (hc1 ⟨fun _ _ => rfl, fun _ _ => rfl⟩).1 one_ne_zero))
  have hrepr : ∀ v y, F y v = b.repr v y * F y (b y) := fun v y => by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, Finset.sum_eq_single y (fun z _ hz => by rw [map_smul, hdiag y z hz, smul_zero])
      fun h => absurd (Finset.mem_univ y) h, map_smul, smul_eq_mul]
  refine ⟨b, hb, fun x y a L ha hL hne' => ?_, fun y f => ?_⟩
  · refine (mul_eq_zero.1 ((hrepr _ y).symm.trans ?_)).resolve_right (hne y)
    rw [hF y _ fun j => ha j j.isLt, merges_mul_row_eq_zero hm hord hδ y x a L hL hne', map_zero,
      map_zero, mul_zero]
  · refine mul_right_cancel₀ (hne y) ?_
    rw [← hrepr, ← hrepr, hF y _ fun j => (y.1.1 j).isLt, hF y _ fun j => (y.1.1 j).isLt]
    obtain ⟨c, hc⟩ := exists_idem_mul_band hm hord hδ y
    rw [← mul_assoc (TL.stableOf (e y)), ← mul_assoc (TL.stableOf (e y)), hc, smul_mul_assoc,
      smul_mul_assoc, ← mul_assoc (TL.stableOf (e y)), hee]

/-- **Sticks and paths through a row.**  A row on the forks of a comb is a combination of combs
with its sticks and path and loops no more than its bundles. -/
theorem rowVector_blockRow_mem_span (x : LollipopPath (2 * m - 1) m g) (a : ℕ → ℕ)
    (L : ℕ → TL.StableTangle δ) (ha : ∀ t < g, a t < m)
    (hL : ∀ t < g, L t ∈ TL.stableHoms δ (x.loops t + x.loops t) (a t + a t)) :
    rowVector A hδ0 (fun j : Fin g => a j)
        ((TL.stableStrands δ).blockRow (fun t => a t + a t) L g *
          (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g) ∈
      Submodule.span ℂ (lollipopVector A hδ0 ''
        {y : LollipopPath (2 * m - 1) m g | y.1.2 = x.1.2 ∧ ∀ j : Fin g, (y.1.1 j : ℕ) ≤ a j}) := by
  obtain ⟨b, hb, h0, -⟩ := exists_repr_row (g := g) hm hord hδ hδ0
  rw [← funext hb, b.mem_span_image]
  intro y hy
  by_contra hmem
  refine Finsupp.mem_support_iff.1 hy (h0 x y a L ha hL fun ⟨hs, hp, hl⟩ => hmem ⟨?_, fun j => ?_⟩)
  · exact Prod.ext (funext fun j => Fin.ext (by
      simpa [LollipopPath.sticks, j.isLt] using hs j j.isLt))
      (funext fun t => Fin.ext (by
        simpa [LollipopPath.colours, t.isLt] using hp t (Nat.le_of_lt_succ t.isLt)))
  · simpa [LollipopPath.loops_eq] using hl j j.isLt

/-- A row that is the forks of a comb under the idempotents is that comb up to smaller loops. -/
theorem rowVector_blockRow_sub_mem_span (x x' : LollipopPath (2 * m - 1) m g) (hx : x'.1.2 = x.1.2)
    (L : ℕ → TL.StableTangle δ)
    (hL : ∀ t < g, L t ∈ TL.stableHoms δ (x.loops t + x.loops t) (x'.loops t + x'.loops t))
    (hfork : TL.stableOf (TL.petalIdem δ fun j => (x'.1.1 j : ℕ)) *
        ((TL.stableStrands δ).blockRow (fun t => x'.loops t + x'.loops t) L g *
          (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g) =
      (TL.stableStrands δ).lollipopForkPath (A ^ 2) x'.loops x'.sticks x'.colours g) :
    rowVector A hδ0 (fun j => (x'.1.1 j : ℕ))
        ((TL.stableStrands δ).blockRow (fun t => x'.loops t + x'.loops t) L g *
          (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g) -
        lollipopVector A hδ0 x' ∈
      Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
        y.1.2 = x'.1.2 ∧ (∀ j, (y.1.1 j : ℕ) ≤ x'.1.1 j) ∧ y.loopSum < x'.loopSum}) := by
  obtain ⟨b, hb, h0, h1⟩ := exists_repr_row (g := g) hm hord hδ hδ0
  have hmem := rowVector_blockRow_mem_span hm hord hδ hδ0 x x'.loops L
    (fun t ht => by rw [LollipopPath.loops, dif_pos ht]; omega) hL
  simp only [LollipopPath.loops_eq, ← hx] at hmem
  have hsub := Submodule.sub_mem _ hmem (Submodule.subset_span
    (Set.mem_image_of_mem (lollipopVector A hδ0)
      (show x' ∈ {y : LollipopPath (2 * m - 1) m g | y.1.2 = x'.1.2 ∧
        ∀ j, (y.1.1 j : ℕ) ≤ x'.1.1 j} from ⟨rfl, fun j => le_rfl⟩)))
  rw [← funext hb, b.mem_span_image] at hsub ⊢
  intro y hy
  obtain ⟨hys, hyl⟩ := hsub hy
  refine ⟨hys, hyl, lt_of_le_of_ne (Finset.sum_le_sum fun j _ => hyl j) fun e => ?_⟩
  have hyx : y = x' := Subtype.ext (Prod.ext (funext fun j => Fin.ext
    ((Finset.sum_eq_sum_iff_of_le fun j _ => hyl j).1 e j (Finset.mem_univ j))) hys)
  subst hyx
  refine Finsupp.mem_support_iff.1 hy ?_
  rw [map_sub, Finsupp.sub_apply, ← h1, hfork, hb, ← lollipopVector_eq_rowVector, sub_self]

/-- **A loop raises a loop.**  Stacking the loop round a hole on a comb gives the comb with that
loop one more, up to combs with the same sticks and path and smaller loops. -/
theorem stateMul_loopVector_sub_mem_span (j : Fin g) (x x' : LollipopPath (2 * m - 1) m g)
    (hx : x'.1.2 = x.1.2) (ha : ∀ t : Fin g, (x'.1.1 t : ℕ) = x.1.1 t + if t = j then 1 else 0) :
    stateMul g ℂ A (loopVector A hδ0 j) (lollipopVector A hδ0 x) - lollipopVector A hδ0 x' ∈
      Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
        y.1.2 = x'.1.2 ∧ (∀ t, (y.1.1 t : ℕ) ≤ x'.1.1 t) ∧ y.loopSum < x'.loopSum}) := by
  obtain ⟨hδq, hq, -, -⟩ := params hm hord hδ
  have hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by rw [hδ]; ring
  set S := TL.stableStrands δ
  set L : ℕ → TL.StableTangle δ := fun t => if t = j then S.sh (x.loops t) S.cup else 1
  have hl : ∀ t < g, x'.loops t = x.loops t + if t = j then 1 else 0 := fun t ht => by
    simp [LollipopPath.loops, ht, ha, Fin.ext_iff]
  have hsticks : x'.sticks = x.sticks := funext fun t => by
    simp only [LollipopPath.sticks, hx]
  have hcolours : x'.colours = x.colours := funext fun t => by
    simp only [LollipopPath.colours, hx]
  have hcup : S.cup ∈ TL.stableHoms δ 0 2 := by
    simpa [StrandShift.arcCup] using TL.arcCup_mem_stableHoms (δ := δ) 1
  have hL : ∀ t < g, L t ∈ TL.stableHoms δ (x.loops t + x.loops t) (x'.loops t + x'.loops t) := by
    intro t ht
    simp only [L, hl t ht]
    split_ifs with h
    · exact TL.pad_mem_stableHoms (k := x.loops t) (by omega) (by omega)
        (TL.sh_mem_stableHoms (x.loops t) hcup)
    · exact ⟨𝟙 _, by rw [TL.stableOf_id]⟩
  have hrow : ∀ N ≤ g, S.blockRow (fun t => x'.loops t + x'.loops t) L N =
      if (j : ℕ) < N then S.sh (rowOffset (fun t : Fin g => (x.1.1 t : ℕ)) j + x.1.1 j) S.cup
      else 1 := fun N hN => by
    rw [StrandShift.blockRow_single S (j := (j : ℕ)) fun t _ ht => if_neg ht]
    refine if_congr Iff.rfl ?_ rfl
    simp only [if_true, x.loops_eq]
    rw [S.sh_sh rfl, ← TL.sum_range_add_self_eq_rowOffset _ x.loops_eq j.isLt.le]
    refine congrArg (fun n => S.sh (n + (x.1.1 j : ℕ)) S.cup) (sum_congr rfl fun t ht => ?_)
    have := mem_range.1 ht
    rw [hl t (by omega), if_neg (show t ≠ (j : ℕ) by omega)]
    rfl
  have hupd : Function.update (fun t : Fin g => (x.1.1 t : ℕ)) j ((x.1.1 j : ℕ) + 1) =
      fun t => (x'.1.1 t : ℕ) := funext fun t => by
    rcases eq_or_ne t j with rfl | h <;> simp [*]
  rw [lollipopVector_eq_rowVector _ _ x, stateMul_loopVector_rowVector hδA hδ0 j, hupd,
    show S.sh (rowOffset (fun t : Fin g => (x.1.1 t : ℕ)) j + x.1.1 j) S.cup =
      S.blockRow (fun t => x'.loops t + x'.loops t) L g by rw [hrow g le_rfl, if_pos j.isLt]]
  refine rowVector_blockRow_sub_mem_span hm hord hδ hδ0 x x' hx L hL ?_
  rw [TL.stableOf_petalIdem_eq_blockRow hδq _ x'.loops_eq, ← mul_assoc,
    TL.blockRow_mul (fun t _ => TL.projections_mem_stableHoms hδq _ _) hL]
  -- the petals one at a time
  suffices h : ∀ N ≤ g, S.blockRow (fun t => x'.loops t + x'.loops t) (fun t =>
        S.projection (A ^ 2) (x'.loops t) * S.sh (x'.loops t) (S.projection (A ^ 2) (x'.loops t)) *
          L t) N * S.stickForks (A ^ 2) x.loops x.sticks N =
      S.stickForks (A ^ 2) x'.loops x'.sticks N by
    rw [← TL.stickForks_mul_forkPath hδq x.colours_zero
        (fun t ht => x.truncatedCG_sticks (t := t) ht)
        fun t ht => x.truncatedCG_colours (t := t) ht,
      ← TL.stickForks_mul_forkPath hδq x'.colours_zero
        (fun t ht => x'.truncatedCG_sticks (t := t) ht)
        fun t ht => x'.truncatedCG_colours (t := t) ht,
      ← mul_assoc, h g le_rfl, hsticks, hcolours]
  intro N hN
  induction N with
  | zero => simp [StrandShift.blockRow, StrandShift.stickForks]
  | succ N ih =>
    have hloc : S.projection (A ^ 2) (x'.loops N) *
          S.sh (x'.loops N) (S.projection (A ^ 2) (x'.loops N)) * L N *
          S.forkOf (A ^ 2) (x.loops N) (x.loops N) (x.sticks N) =
        S.forkOf (A ^ 2) (x'.loops N) (x'.loops N) (x.sticks N) := by
      have hs := x.truncatedCG_sticks (t := N) (by omega)
      simp only [L, hl N (by omega)]
      split_ifs with h
      · refine TL.projections_mul_sh_cup_mul_forkOf hδq hq hs ?_
        rw [LollipopPath.loops, dif_pos (show N < g by omega)]
        omega
      · obtain ⟨u, v, w, hu, hv, hw, hk⟩ := TL.exists_vertex hs
        rw [add_zero, mul_one, S.forkOf_eq _ hu hv hw, mul_assoc,
          S.sh_projection_mul_fork hδq hq hu hv (by omega),
          S.projection_mul_fork hδq hq hu (by omega)]
    have hF := TL.mem_stableHoms_of_mem_stableIntegralHoms
      (TL.stickForks_mem_stableIntegralHoms (R := (⊤ : Subring ℂ)) (q := A ^ 2) (r := 2 * m + 1)
        (Subring.mem_top δ) (fun d _ => ⟨Subring.mem_top _, Subring.mem_top _⟩) (by omega)
        (a := x.loops) (s := x.sticks) (N := N)
        fun t ht => x.truncatedCG_sticks (t := t) (by omega)).1
    simp only [StrandShift.blockRow, StrandShift.stickForks]
    have hrowN := TL.blockRow_mem_stableHoms (N := N) (w := fun t => x'.loops t + x'.loops t)
      (L := fun t => S.projection (A ^ 2) (x'.loops t) *
        S.sh (x'.loops t) (S.projection (A ^ 2) (x'.loops t)) * L t)
      fun t ht => TL.mul_mem_stableHoms (TL.projections_mem_stableHoms hδq _ _) (hL t (by omega))
    obtain ⟨f, hf⟩ := TL.mul_mem_stableHoms
      (TL.projections_mem_stableHoms hδq (x'.loops N) (x'.loops N))
      (hL N (by omega))
    rw [mul_assoc, ← mul_assoc _ (S.stickForks _ _ _ N), ih (by omega), ← hf]
    rw [← mul_assoc, TL.sh_mul_of_mem_stableHoms (ih (by omega) ▸ TL.mul_mem_stableHoms hrowN hF),
      hf, mul_assoc, ← map_mul, hloc, hsticks]

/-- The loop round a hole plus two maps the triangle below a comb to that below the next. -/
private theorem step (j : Fin g) (x x' : LollipopPath (2 * m - 1) m g) (hx : x'.1.2 = x.1.2)
    (ha : ∀ t : Fin g, (x'.1.1 t : ℕ) = x.1.1 t + if t = j then 1 else 0)
    (v : bhmvStateSpace ℂ A [g])
    (hv : v - lollipopVector A hδ0 x ∈ Submodule.span ℂ (lollipopVector A hδ0 ''
      {y : LollipopPath (2 * m - 1) m g |
        y.1.2 = x.1.2 ∧ (∀ t, (y.1.1 t : ℕ) ≤ x.1.1 t) ∧ y.loopSum < x.loopSum})) :
    (stateMul g ℂ A (loopVector A hδ0 j) + (2 : ℂ) • 1) v - lollipopVector A hδ0 x' ∈
      Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
        y.1.2 = x'.1.2 ∧ (∀ t, (y.1.1 t : ℕ) ≤ x'.1.1 t) ∧ y.loopSum < x'.loopSum}) := by
  set T := stateMul g ℂ A (loopVector A hδ0 j) + (2 : ℂ) • 1
  set U := Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
    y.1.2 = x'.1.2 ∧ (∀ t, (y.1.1 t : ℕ) ≤ x'.1.1 t) ∧ y.loopSum < x'.loopSum})
  have hsum : x'.loopSum = x.loopSum + 1 := by
    simp [LollipopPath.loopSum, ha, Finset.sum_add_distrib]
  have hlow : ∀ y : LollipopPath (2 * m - 1) m g, y.1.2 = x.1.2 →
      (∀ t, (y.1.1 t : ℕ) ≤ x.1.1 t) → lollipopVector A hδ0 y ∈ U := fun y h1 h2 =>
    Submodule.subset_span ⟨y, ⟨h1.trans hx.symm, fun t => by rw [ha]; have := h2 t; omega, by
      rw [hsum]
      exact Nat.lt_succ_of_le (Finset.sum_le_sum fun t _ => h2 t)⟩, rfl⟩
  have happ : ∀ w, T w = stateMul g ℂ A (loopVector A hδ0 j) w + (2 : ℂ) • w := fun w => by
    simp [T]
  have hxj : (x.1.1 j : ℕ) + 1 < m := by
    have h := ha j
    rw [if_pos rfl] at h
    have := (x'.1.1 j).isLt
    omega
  have hmain : T (lollipopVector A hδ0 x) - lollipopVector A hδ0 x' ∈ U := by
    rw [happ, add_sub_right_comm]
    exact U.add_mem (stateMul_loopVector_sub_mem_span hm hord hδ hδ0 j x x' hx ha)
      (U.smul_mem _ (hlow x rfl fun t => le_rfl))
  have hrest : T (v - lollipopVector A hδ0 x) ∈ U := by
    refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_) hv : _ ∈ U.comap T)
    rintro _ ⟨y, ⟨hys, hyl, hyn⟩, rfl⟩
    obtain ⟨y', hy', hya⟩ : ∃ y' : LollipopPath (2 * m - 1) m g, y'.1.2 = y.1.2 ∧
        ∀ t : Fin g, (y'.1.1 t : ℕ) = y.1.1 t + if t = j then 1 else 0 := by
      refine ⟨⟨(fun t => ⟨(y.1.1 t : ℕ) + if t = j then 1 else 0, ?_⟩, y.1.2), fun t => ?_,
        y.2.2⟩, rfl, fun _ => rfl⟩
      · split_ifs with h
        · subst h; have := hyl t; omega
        · simp
      · have := (y.stick_spec t).1
        have := (y.stick_spec t).2
        have := (y.1.1 t).isLt
        have := hyl t
        simp only [TL.truncatedCG]
        rw [if_pos]
        split_ifs with h
        · subst h; omega
        · omega
    have hle : ∀ t, (y'.1.1 t : ℕ) ≤ x'.1.1 t := fun t => by
      rw [hya, ha]; have := hyl t; omega
    have hsum' : y'.loopSum = y.loopSum + 1 := by
      simp [LollipopPath.loopSum, hya, Finset.sum_add_distrib]
    have hey : y'.1.2 = x'.1.2 := hy'.trans (hys.trans hx.symm)
    show T (lollipopVector A hδ0 y) ∈ U
    rw [happ]
    refine U.add_mem ?_ (U.smul_mem _ (hlow y hys hyl))
    rw [← sub_add_cancel (stateMul g ℂ A (loopVector A hδ0 j) (lollipopVector A hδ0 y))
      (lollipopVector A hδ0 y')]
    refine U.add_mem (Submodule.span_mono (Set.image_mono ?_)
      (stateMul_loopVector_sub_mem_span hm hord hδ hδ0 j y y' hy' hya))
      (Submodule.subset_span ⟨y', ⟨hey, hle, by omega⟩, rfl⟩)
    rintro w ⟨hw1, hw2, hw3⟩
    exact ⟨hw1.trans hey, fun t => (hw2 t).trans (hle t), by omega⟩
  have := U.add_mem hrest hmain
  rwa [map_sub, ← add_sub_assoc, sub_add_cancel] at this

/-- **Triangularity.**  The graph-like vector of a comb is the comb up to combs with the same
sticks and path and smaller loops. -/
theorem graphVector_sub_lollipopVector_mem_span (x : LollipopPath (2 * m - 1) m g) :
    graphVector A hδ0 x - lollipopVector A hδ0 x ∈ Submodule.span ℂ (lollipopVector A hδ0 ''
      {y : LollipopPath (2 * m - 1) m g |
        y.1.2 = x.1.2 ∧ (∀ j, (y.1.1 j : ℕ) ≤ x.1.1 j) ∧ y.loopSum < x.loopSum}) := by
  classical
  set T := fun j => stateMul g ℂ A (loopVector A hδ0 j) + (2 : ℂ) • 1
  set n := fun j : Fin g => (x.1.1 j : ℕ) - (x.1.2.1 j : ℕ) / 2
  have hc := fun j : Fin g => (x.stick_spec j).2
  have hp := fun j : Fin g => (x.stick_spec j).1
  have key : ∀ (z : LollipopPath (2 * m - 1) m g) (l : List (Fin g)), l.Nodup →
      z.1.2 = x.1.2 → (∀ j, (z.1.1 j : ℕ) =
        if j ∈ l then (x.1.1 j : ℕ) else (x.1.2.1 j : ℕ) / 2) →
      (l.map fun j => T j ^ n j).prod (lollipopVector A hδ0 x.halve) - lollipopVector A hδ0 z ∈
        Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
          y.1.2 = z.1.2 ∧ (∀ j, (y.1.1 j : ℕ) ≤ z.1.1 j) ∧ y.loopSum < z.loopSum}) := by
    intro z l
    induction l generalizing z with
    | nil =>
      intro _ hz ha
      rw [show z = x.halve from Subtype.ext (Prod.ext (funext fun j => Fin.ext (by
        simpa [LollipopPath.halve] using ha j)) (by rw [hz]; rfl))]
      simp
    | cons i l ih =>
      intro hnd hz ha
      obtain ⟨hi, hnd⟩ := List.nodup_cons.1 hnd
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      suffices h : ∀ k ≤ n i, ∀ z' : LollipopPath (2 * m - 1) m g, z'.1.2 = x.1.2 →
          (∀ j, (z'.1.1 j : ℕ) = if j = i then (x.1.2.1 j : ℕ) / 2 + k else
            if j ∈ l then (x.1.1 j : ℕ) else (x.1.2.1 j : ℕ) / 2) →
          (T i ^ k) ((l.map fun j => T j ^ n j).prod (lollipopVector A hδ0 x.halve)) -
              lollipopVector A hδ0 z' ∈ Submodule.span ℂ (lollipopVector A hδ0 ''
            {y : LollipopPath (2 * m - 1) m g |
              y.1.2 = z'.1.2 ∧ (∀ j, (y.1.1 j : ℕ) ≤ z'.1.1 j) ∧ y.loopSum < z'.loopSum}) by
        refine h (n i) le_rfl z hz fun j => ?_
        rw [ha]
        rcases eq_or_ne j i with rfl | hj
        · simp only [List.mem_cons_self, if_true, n]; have := hc j; omega
        · simp [hj]
      intro k
      induction k with
      | zero =>
        intro _ z' hz' ha'
        exact ih z' hnd hz' fun j => by
          rcases eq_or_ne j i with rfl | hj
          · simpa [hi] using ha' j
          · simpa [hj] using ha' j
      | succ k ihk =>
        intro hk z' hz' ha'
        obtain ⟨w, hw, hwa⟩ : ∃ w : LollipopPath (2 * m - 1) m g, w.1.2 = x.1.2 ∧
            ∀ j, (w.1.1 j : ℕ) = if j = i then (x.1.2.1 j : ℕ) / 2 + k else
              if j ∈ l then (x.1.1 j : ℕ) else (x.1.2.1 j : ℕ) / 2 := by
          refine ⟨⟨(fun j => ⟨if j = i then (x.1.2.1 j : ℕ) / 2 + k else
              if j ∈ l then (x.1.1 j : ℕ) else (x.1.2.1 j : ℕ) / 2, ?_⟩, x.1.2), fun j => ?_,
            x.2.2⟩, rfl, fun _ => rfl⟩
          · have := (x.1.1 j).isLt
            have := hc j
            split_ifs with h h'
            · subst h; simp only [n] at hk; omega
            · omega
            · omega
          · have := (x.1.1 j).isLt
            have := hc j
            have := hp j
            simp only [TL.truncatedCG]
            rw [if_pos]
            split_ifs with h h'
            · subst h; simp only [n] at hk; omega
            · omega
            · omega
        rw [pow_succ', Module.End.mul_apply]
        refine step hm hord hδ hδ0 i w z' (hz'.trans hw.symm) (fun t => ?_) _
          (ihk (by omega) w hw hwa)
        rw [ha', hwa]
        rcases eq_or_ne t i with rfl | h <;> simp [*]
        omega
  have h := key x (List.finRange g) (List.nodup_finRange g) rfl fun j => by simp
  rwa [← List.ofFn_eq_map] at h

end

end BHMVPlanar

end Canon

end
