/-
Uniqueness in the Cartan decomposition of a split loop group.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Bruhat
import Canon.RingTheory.LaurentSeries.Derivation

/-!
# Uniqueness in the Cartan decomposition

Whether `g ∈ G(k⟦t⟧)` carries one point `t^z` of the cosets to another one `t^y` is unchanged by
the loop rotations `t ↦ c t`, so it holds for the constant term of `g`, at `c = 0`.  The Bruhat
decomposition of that constant term shows that `y` and `z` are conjugate under the Weyl group
when they are dominant, hence equal.

## Main results

* `HopfAlgebra.CellDatum.rotate_mem_range`: membership is preserved by loop rotation.
* `HopfAlgebra.CellDatum.constant_conj_mem_range`: and so passes to the constant term.
* `HopfAlgebra.CellDatum.cartan_unique`: uniqueness in the Cartan decomposition.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries

universe u

namespace LaurentSeries

variable {k : Type u} [Field k]

/-- The rotation `t ↦ c t` of power series, as an algebra map. -/
def rescaleAlgHom (c : k) : PowerSeries k →ₐ[k] PowerSeries k :=
  { PowerSeries.rescale c with
    commutes' := fun r => by
      ext n
      rw [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, PowerSeries.coeff_rescale, PowerSeries.algebraMap_eq,
        PowerSeries.coeff_C]
      split_ifs with h <;> simp [h] }

/-- The inclusion of power series sends `X` to `t`. -/
theorem ofPowerSeriesAlgHom_X :
    ofPowerSeriesAlgHom k k PowerSeries.X = ((unitT k : (LaurentSeries k)ˣ) : LaurentSeries k) :=
  HahnSeries.ofPowerSeries_X

/-- The loop rotation `t ↦ c t` of Laurent series extends that of power series and sends `t` to
`c t`. -/
theorem exists_rotation (c : k) (hc : c ≠ 0) :
    ∃ σ : LaurentSeries k →ₐ[k] LaurentSeries k,
      σ.comp (ofPowerSeriesAlgHom k k) = (ofPowerSeriesAlgHom k k).comp (rescaleAlgHom c) ∧
      σ (unitT k : LaurentSeries k) =
        algebraMap k (LaurentSeries k) c * (unitT k : LaurentSeries k) := by
  set f : PowerSeries k →+* LaurentSeries k :=
    ((ofPowerSeriesAlgHom k k).comp (rescaleAlgHom c)).toRingHom with hf
  have hX : f PowerSeries.X = algebraMap k (LaurentSeries k) c * (unitT k : LaurentSeries k) := by
    change ofPowerSeriesAlgHom k k (PowerSeries.rescale c PowerSeries.X) = _
    rw [PowerSeries.rescale_X, map_mul, ofPowerSeriesAlgHom_X, ← PowerSeries.algebraMap_eq,
      AlgHom.commutes]
  have hu : ∀ y : Submonoid.powers (PowerSeries.X : PowerSeries k), IsUnit (f y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, hX]
    exact ((IsUnit.mk0 c hc).map _ |>.mul (unitT k).isUnit).pow n
  set σ : LaurentSeries k →+* LaurentSeries k :=
    IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : PowerSeries k))
      (S := LaurentSeries k) hu
  have hσ : ∀ p, σ (ofPowerSeriesAlgHom k k p) = f p := fun p => IsLocalization.lift_eq hu p
  refine ⟨{ σ with commutes' := fun r => ?_ }, AlgHom.ext hσ, ?_⟩
  · change σ (algebraMap k (LaurentSeries k) r) = algebraMap k (LaurentSeries k) r
    rw [← AlgHom.commutes (ofPowerSeriesAlgHom k k) r, hσ]
    exact ((ofPowerSeriesAlgHom k k).comp (rescaleAlgHom c)).commutes r |>.trans
      ((ofPowerSeriesAlgHom k k).commutes r).symm
  · change σ (unitT k : LaurentSeries k) = _
    rw [← ofPowerSeriesAlgHom_X, hσ, hX, ofPowerSeriesAlgHom_X]

end LaurentSeries

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

omit D in
/-- A loop whose coordinates have no polar part is an arc. -/
theorem mem_range_of_forall_degreeGE {g : LoopGroup k H k}
    (h : ∀ a, g.toAlgHom a ∈ degreeGE (k := k) 0) :
    g ∈ (ArcGroup.toLoopGroup k H k).range := by
  set ι₀ := ofPowerSeriesAlgHom k k
  have hinj : Function.Injective ι₀ := HahnSeries.ofPowerSeries_injective
  set ψ : H →ₐ[k] PowerSeries k := (AlgEquiv.ofInjective ι₀ hinj).symm.toAlgHom.comp
    (g.toAlgHom.codRestrict ι₀.range fun a => mem_degreeGE_zero_iff.1 (h a)) with hψ
  refine ⟨Points.ofAlgHom k H ψ, ?_⟩
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
  change ι₀ (ψ a) = g.toAlgHom a
  simp only [hψ, AlgHom.comp_apply]
  exact congrArg Subtype.val ((AlgEquiv.ofInjective ι₀ hinj).apply_symm_apply _)

/-- Coordinates of an arc have no polar part. -/
theorem toAlgHom_mem_degreeGE {g : LoopGroup k H k}
    (h : g ∈ (ArcGroup.toLoopGroup k H k).range) (a : H) :
    g.toAlgHom a ∈ degreeGE (k := k) 0 := by
  obtain ⟨g, rfl⟩ := h
  exact mem_degreeGE_zero_iff.2 ⟨g.toAlgHom a, rfl⟩

/-- Loop rotation preserves the relation `(t^y)⁻¹ g t^z ∈ G(k⟦t⟧)`. -/
theorem rotate_mem_range {g : ArcGroup k H k} {y z : Y}
    (h : (D.tpow (ofAdd y))⁻¹ * ArcGroup.toLoopGroup k H k g * D.tpow (ofAdd z) ∈
      (ArcGroup.toLoopGroup k H k).range) {c : k} (hc : c ≠ 0) :
    (D.tpow (ofAdd y))⁻¹ *
        ArcGroup.toLoopGroup k H k (pointsMap k H (rescaleAlgHom c) g) * D.tpow (ofAdd z) ∈
      (ArcGroup.toLoopGroup k H k).range := by
  obtain ⟨σ, hσ, hσt⟩ := exists_rotation c hc
  set cu : (LaurentSeries k)ˣ :=
    Units.map (algebraMap k (LaurentSeries k) : k →* LaurentSeries k) (Units.mk0 c hc)
  have hmap : ∀ p, pointsMap k H σ (ArcGroup.toLoopGroup k H k p) =
      ArcGroup.toLoopGroup k H k (pointsMap k H (rescaleAlgHom c) p) := fun p => by
    rw [ArcGroup.toLoopGroup, pointsMap_pointsMap, hσ, ← pointsMap_pointsMap]
  have htpow : ∀ w : Y, ∃ κ ∈ D.torusArcs,
      pointsMap k H σ (D.tpow (ofAdd w)) = κ * D.tpow (ofAdd w) := by
    intro w
    set n := D.P.toLinearMap.flip w
    refine ⟨D.tor (cocharacterPoint n cu), ⟨_, fun x => ?_, rfl⟩, ?_⟩
    · simp only [cocharacterPoint, MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply,
        cu, ← map_zpow, Units.coe_map]
      exact algebraMap_mem_degreeGE _
    · change pointsMap k H σ (D.tor (cocharacterPoint n (unitT k))) =
        D.tor (cocharacterPoint n cu) * D.tor (cocharacterPoint n (unitT k))
      rw [map_tor, tor, tor, tor, ← torusPoint_mul]
      refine congrArg _ (MonoidHom.ext fun x => ?_)
      have hU : Units.map (σ : LaurentSeries k →* LaurentSeries k) (unitT k) = cu * unitT k :=
        Units.ext hσt
      simp only [cocharacterPoint, MonoidHom.comp_apply, MonoidHom.mul_apply, Units.coeHom_apply,
        zpowersHom_apply, ← Units.val_mul, ← mul_zpow, ← hU, ← map_zpow, Units.coe_map]
  obtain ⟨p, hp⟩ := h
  obtain ⟨κy, hκy, hy⟩ := htpow y
  obtain ⟨κz, hκz, hz⟩ := htpow z
  have h1 := congrArg (pointsMap k H σ) hp
  rw [map_mul, map_mul, map_inv, hmap, hmap, hy, hz] at h1
  have hcy : κy * D.tpow (ofAdd y) = D.tpow (ofAdd y) * κy :=
    (mul_inv_eq_iff_eq_mul.1 (D.tpow_torusArcs y hκy)).symm
  have hcz : κz * D.tpow (ofAdd z) = D.tpow (ofAdd z) * κz :=
    (mul_inv_eq_iff_eq_mul.1 (D.tpow_torusArcs z hκz)).symm
  rw [hcy, hcz, mul_inv_rev] at h1
  have h2 := mul_mem (mul_mem (D.torusArcs_le_range hκy)
    (⟨_, h1⟩ : _ ∈ (ArcGroup.toLoopGroup k H k).range)) (inv_mem (D.torusArcs_le_range hκz))
  simpa [mul_assoc] using h2

variable [Infinite k]

/-- The relation `(t^y)⁻¹ g t^z ∈ G(k⟦t⟧)` passes to the constant term of `g`. -/
theorem constant_conj_mem_range {g : ArcGroup k H k} {y z : Y}
    (h : (D.tpow (ofAdd y))⁻¹ * ArcGroup.toLoopGroup k H k g * D.tpow (ofAdd z) ∈
      (ArcGroup.toLoopGroup k H k).range) :
    (D.tpow (ofAdd y))⁻¹ *
        pointsMap k H (Algebra.ofId k (LaurentSeries k)) (ArcGroup.reduction k H g) *
        D.tpow (ofAdd z) ∈ (ArcGroup.toLoopGroup k H k).range := by
  set cL := LaurentSeries.mapCoeffAlgHom (Algebra.ofId k (Polynomial k))
  set φ : PowerSeries k →ₐ[k] LaurentSeries (Polynomial k) :=
    { (HahnSeries.ofPowerSeries ℤ (Polynomial k)).comp
        ((PowerSeries.rescale (Polynomial.X : Polynomial k)).comp
          (PowerSeries.map (Polynomial.C : k →+* Polynomial k))) with
      commutes' := fun r => by
        ext m
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.comp_apply, PowerSeries.algebraMap_eq, PowerSeries.map_C]
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
          HahnSeries.ofPowerSeries_C]
        rw [show PowerSeries.rescale (Polynomial.X : Polynomial k)
            (PowerSeries.C (Polynomial.C r)) = PowerSeries.C (Polynomial.C r) by
          ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with h <;> simp [h],
          HahnSeries.ofPowerSeries_C]
        rfl }
  set Z : Points k H (LaurentSeries (Polynomial k)) :=
    pointsMap k H cL (D.tpow (ofAdd y))⁻¹ * pointsMap k H φ g *
      pointsMap k H cL (D.tpow (ofAdd z))
  set ev : k → (LaurentSeries (Polynomial k) →ₐ[k] LaurentSeries k) :=
    fun c => LaurentSeries.mapCoeffAlgHom (Polynomial.aeval c)
  have hcL : ∀ c, (ev c).comp cL = AlgHom.id k _ := fun c => AlgHom.ext fun p =>
    HahnSeries.ext (funext fun m => by simp [ev, cL])
  have hφ : ∀ c, (ev c).comp φ = (ofPowerSeriesAlgHom k k).comp (rescaleAlgHom c) := fun c =>
    AlgHom.ext fun p => HahnSeries.ext (funext fun m => by
      change Polynomial.aeval c ((HahnSeries.ofPowerSeries ℤ (Polynomial k)
        (PowerSeries.rescale Polynomial.X (PowerSeries.map Polynomial.C p))).coeff m) =
        (HahnSeries.ofPowerSeries ℤ k (PowerSeries.rescale c p)).coeff m
      rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
      split_ifs
      · rw [map_zero]
      · simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_map, map_mul, map_pow,
          Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply])
  have hev : ∀ c, pointsMap k H (ev c) Z = (D.tpow (ofAdd y))⁻¹ *
      ArcGroup.toLoopGroup k H k (pointsMap k H (rescaleAlgHom c) g) * D.tpow (ofAdd z) := by
    intro c
    have hid : ∀ q : LoopGroup k H k, pointsMap k H ((ev c).comp cL) q = q := fun q => by
      rw [hcL]; exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => rfl))
    simp only [Z, map_mul, pointsMap_pointsMap, hid, hφ, ArcGroup.toLoopGroup]
  have h0 : rescaleAlgHom (0 : k) =
      (Algebra.ofId k (PowerSeries k)).comp
        { PowerSeries.constantCoeff (R := k) with
          commutes' := fun r => by simp [PowerSeries.algebraMap_eq] } := by
    refine AlgHom.ext fun p => ?_
    change PowerSeries.rescale 0 p = algebraMap k (PowerSeries k) (PowerSeries.constantCoeff p)
    rw [PowerSeries.rescale_zero_apply, PowerSeries.algebraMap_eq]
  have hred : pointsMap k H (Algebra.ofId k (LaurentSeries k)) (ArcGroup.reduction k H g) =
      ArcGroup.toLoopGroup k H k (pointsMap k H (rescaleAlgHom 0) g) := by
    rw [h0, ArcGroup.toLoopGroup, ArcGroup.reduction, pointsMap_pointsMap, pointsMap_pointsMap,
      ← AlgHom.comp_assoc, Subsingleton.elim ((ofPowerSeriesAlgHom k k).comp
        (Algebra.ofId k (PowerSeries k))) (Algebra.ofId k _)]
  rw [hred, ← hev]
  refine mem_range_of_forall_degreeGE fun a m hm => ?_
  rw [Points.toAlgHom_pointsMap, AlgHom.comp_apply]
  change Polynomial.aeval (0 : k) ((Z.toAlgHom a).coeff m) = 0
  rw [Polynomial.eq_zero_of_infinite_isRoot ((Z.toAlgHom a).coeff m) ?_, map_zero]
  refine Set.Infinite.mono (fun c hc => ?_) (Set.finite_singleton (0 : k)).infinite_compl
  have hc0 : c ≠ 0 := hc
  have h1 := toAlgHom_mem_degreeGE (hev c ▸ D.rotate_mem_range h hc0) a m hm
  rw [Points.toAlgHom_pointsMap, AlgHom.comp_apply] at h1
  change Polynomial.aeval c ((Z.toAlgHom a).coeff m) = 0 at h1
  simpa [Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval] using h1

variable [Finite ι] [D.P.IsReduced] (b : D.P.Base)

omit [Infinite k] [Finite ι] [D.P.IsReduced] in
/-- An element of `W` moves translations by an element of the Weyl group. -/
theorem exists_weylPoints_tpow {n : Points k H k} (hn : n ∈ D.weylPoints b) :
    ∃ f ∈ b.coweightWeyl, ∀ y : Y,
      pointsMap k H (Algebra.ofId k (LaurentSeries k)) n * D.tpow (ofAdd y) =
        D.tpow (ofAdd (f y)) * pointsMap k H (Algebra.ofId k (LaurentSeries k)) n := by
  induction hn using Subgroup.closure_induction with
  | mem n h =>
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨_, b.coreflection_mem_coweightWeyl hj, fun y => by rw [map_w]; exact D.w_tpow j y⟩
  | one => exact ⟨1, one_mem _, fun y => by rw [map_one, one_mul, mul_one]; rfl⟩
  | mul n m _ _ hn hm =>
    obtain ⟨f, hf, hn⟩ := hn
    obtain ⟨f', hf', hm⟩ := hm
    exact ⟨f * f', mul_mem hf hf', fun y => by
      rw [map_mul, mul_assoc, hm, ← mul_assoc, hn, mul_assoc]; rfl⟩
  | inv n _ hn =>
    obtain ⟨f, hf, hn⟩ := hn
    refine ⟨f⁻¹, inv_mem hf, fun y => ?_⟩
    have h := hn (f⁻¹ y)
    rw [show f (f⁻¹ y) = y from f.apply_symm_apply y] at h
    rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]

omit [Infinite k] [Finite ι] [D.P.IsReduced] in
/-- Dominant translations conjugate `B` into the arcs. -/
theorem tpow_borelPoints {x : Y} (hx : b.IsDominantCoweight x) {u : Points k H k}
    (hu : u ∈ D.borelPoints b) :
    D.tpow (ofAdd x) * pointsMap k H (Algebra.ofId k (LaurentSeries k)) u *
      (D.tpow (ofAdd x))⁻¹ ∈ (ArcGroup.toLoopGroup k H k).range := by
  refine (Subgroup.closure_le (((ArcGroup.toLoopGroup k H k).range.comap
    (MulAut.conj (D.tpow (ofAdd x))).toMonoidHom).comap
    (pointsMap k H (Algebra.ofId k (LaurentSeries k))))).2 ?_ hu
  rintro _ (⟨t, rfl⟩ | ⟨i, hi, c, rfl⟩)
  · change D.tpow (ofAdd x) * pointsMap k H (Algebra.ofId k (LaurentSeries k)) (D.tor t) *
      (D.tpow (ofAdd x))⁻¹ ∈ (ArcGroup.toLoopGroup k H k).range
    have hmem : pointsMap k H (Algebra.ofId k (LaurentSeries k)) (D.tor t) ∈ D.torusArcs :=
      ⟨_, fun y => algebraMap_mem_degreeGE (t y), (D.map_tor _ t).symm⟩
    rw [D.tpow_torusArcs x hmem]
    exact D.torusArcs_le_range hmem
  · change D.tpow (ofAdd x) * pointsMap k H (Algebra.ofId k (LaurentSeries k)) (D.x i c) *
      (D.tpow (ofAdd x))⁻¹ ∈ (ArcGroup.toLoopGroup k H k).range
    rw [map_x]
    exact D.loopRoot_le_range (add_nonneg le_rfl (b.root'_nonneg_of_isPos hx hi))
      (D.tpow_loopRoot x (D.x_mem_loopRoot (algebraMap_mem_degreeGE c)))

/-- Uniqueness in the Cartan decomposition: double cosets of dominant translations are
distinct. -/
theorem cartan_unique (hsurj : Function.Surjective D.torus) {x y : Y}
    (hx : b.IsDominantCoweight x) (hy : b.IsDominantCoweight y) {g g' : ArcGroup k H k}
    (h : D.tpow (ofAdd y) =
      ArcGroup.toLoopGroup k H k g * D.tpow (ofAdd x) * ArcGroup.toLoopGroup k H k g') :
    y = x := by
  have h1 : (D.tpow (ofAdd (-y)))⁻¹ * ArcGroup.toLoopGroup k H k g'⁻¹ * D.tpow (ofAdd (-x)) ∈
      (ArcGroup.toLoopGroup k H k).range := ⟨g, by
    rw [ofAdd_neg, ofAdd_neg, map_inv, map_inv, inv_inv, h, map_inv]; group⟩
  have h2 := D.constant_conj_mem_range h1
  obtain ⟨u, hu, n, hn, v, hv, he⟩ := D.exists_bruhat b (ArcGroup.reduction k H g'⁻¹)
  obtain ⟨f, hf, hfn⟩ := D.exists_weylPoints_tpow b hn
  rw [he, map_mul, map_mul, ofAdd_neg, ofAdd_neg, map_inv, map_inv, inv_inv] at h2
  have huy := D.tpow_borelPoints b hy hu
  have hvx := D.tpow_borelPoints b hx hv
  have h3 := mul_mem (mul_mem (inv_mem huy) h2) (inv_mem hvx)
  have hnK := constant_mem_range (k := k) (H := H) n
  set cn := pointsMap k H (Algebra.ofId k (LaurentSeries k)) n
  have hn' : (D.tpow (ofAdd (f x)))⁻¹ = cn * (D.tpow (ofAdd x))⁻¹ * cn⁻¹ := by
    have h := hfn (-x)
    rw [show f (-x) = -f x from map_neg f x, ofAdd_neg, ofAdd_neg, map_inv, map_inv] at h
    exact eq_mul_inv_iff_mul_eq.2 h.symm
  have h4 : D.tpow (ofAdd y) * (D.tpow (ofAdd (f x)))⁻¹ ∈
      (ArcGroup.toLoopGroup k H k).range := by
    rw [hn']
    convert mul_mem h3 (inv_mem hnK) using 1
    group
  have h5 : (D.tpow (ofAdd (f x)))⁻¹ * 1 * D.tpow (ofAdd y) ∈
      (ArcGroup.toLoopGroup k H k).range := by
    rwa [mul_one, ← map_inv, ← map_mul, mul_comm, map_mul, map_inv]
  exact (b.eq_of_apply_eq hx hy hf (D.eq_of_tpow_mul_mem_range b hsurj (one_mem _) h5)).symm

end HopfAlgebra.CellDatum
