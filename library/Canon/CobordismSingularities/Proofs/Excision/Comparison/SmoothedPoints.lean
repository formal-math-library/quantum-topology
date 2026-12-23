import Canon.CobordismSingularities.Proofs.Excision.Comparison.BandExchange
import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedConfig
import Canon.CobordismSingularities.Proofs.Excision.Product.ProductZone

/-!
# The points of a smoothing of configurations

A smoothing of the members of a family of configurations which keeps the zone of the stand-ins,
the zones of the strata and the sign changes of the radial coordinates has points like those of
configurations, with the values at their feet: the first coordinates are those of the foot, a point
uses only the coordinates of its stratum, and changing the stand-in and the signs of the radial
coordinates stays in the smoothing, over the foot changed in the same way.

## Main definitions

* `CobordismSingularities.Excision.IsHeadZoneProduct`, `IsSupportZoneProduct`,
  `IsSignEquivariant`: what a smoothing has to keep.
* `CobordismSingularities.Excision.footValue`: the value at the foot of a point.

## Main results

* `CobordismSingularities.Excision.isStandIn_point`, `support_point`, `exists_mirror_point`.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

open Product (exchange colourIncl colourProj footPoint IsZoneProduct IsEquivariant)

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {N : ℕ}

/-- The tag of a point in coordinates. -/
def coordTag (q : Coords n N × (Fin l → ℝ)) : ℝ :=
  (inclLinear n N q.1).1 0

variable (S : Set (Coords n N × (Fin l → ℝ))) (g : Coords n N × (Fin l → ℝ) → Coords n N)
  (Z : Set (Coords n N × ((Fin l → ℝ) × I)))
  (P : Coords n N × ((Fin l → ℝ) × I) → Coords n N →L[ℝ] Coords n N)

/-- The smoothing keeps the zone everywhere of all coordinates beyond the stand-ins, with the tag
as label. -/
abbrev IsHeadZoneProduct : Prop :=
  IsZoneProduct S g Z P (colourIncl (coordColour n N univ) fun _ ↦ true)
    (colourProj (coordColour n N univ) fun _ ↦ true) (fun _ ↦ 0) coordTag

variable (k) in
/-- The smoothing keeps, for each codimension, the zone of the coordinates of its stratum around
its tag. -/
def IsSupportZoneProduct : Prop :=
  ∀ c ≤ k, ∃ (φ : Coords n N × (Fin l → ℝ) → ℝ) (Λ : Type)
      (lam : Coords n N × (Fin l → ℝ) → Λ),
    (∀ p ∈ S, coordTag p = c → φ p < 1 / 4) ∧
      IsZoneProduct S g Z P (colourIncl (coordColour n N (stratumCoords k c)) fun _ ↦ true)
        (colourProj (coordColour n N (stratumCoords k c)) fun _ ↦ true) φ lam

variable (k) in
/-- The smoothing follows the sign change of each radial coordinate. -/
def IsSignEquivariant : Prop :=
  ∀ p : Fin N, n + 2 ≤ (p : ℕ) → (p : ℕ) < n + 2 + k → ∃ L : Coords n N ≃L[ℝ] Coords n N,
    (∀ w : Coords n N, L w = (Function.update w.1 p (-w.1 p), w.2)) ∧ IsEquivariant g Z P L

variable {S g Z P} (v : ExtSimplex l → ConfigMember X m K) (d₀ : ConfigValue X)

variable (g) in
/-- The value at the foot of a point. -/
def footValue (x : Coords n N × (Fin l → ℝ)) : ConfigValue X :=
  ((v ((ExtSimplex.chart l).symm x.2)).value (inclLinear n N (x.1 - g x))).getD d₀

variable {v d₀} {G : ParamFamily n n m K (ExtSimplex l)} (hv : IsConfigFamily v)
  (hG : G.member = fun s ↦ (v s).base)

include hG in
/-- A point in coordinates lies in a part of the tuple just when the member has it. -/
theorem mem_part_coords_iff {β : Fin m} {w : Coords n N} {s : Fin l → ℝ} :
    paramIncl N (w, (ExtSimplex.chart l).symm s) ∈ G.part β ↔
      inclLinear n N w ∈ (v ((ExtSimplex.chart l).symm s)).base.part β := by
  rw [paramIncl_eq, ← show (G.member _).part = (v _).base.part from
    congrArg (fun μ : FamilyMember n m K ↦ μ.part) (congrFun hG _)]
  rfl

include hv in
/-- The value at the foot, at a foot in a part. -/
theorem value_foot {x : Coords n N × (Fin l → ℝ)} {β : Fin m}
    (h : inclLinear n N (x.1 - g x) ∈ (v ((ExtSimplex.chart l).symm x.2)).base.part β) :
    (v ((ExtSimplex.chart l).symm x.2)).value (inclLinear n N (x.1 - g x)) =
      some (footValue g v d₀ x) := by
  obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
  have h' := (hw ⟨(inclLinear n N (x.1 - g x), (ExtSimplex.chart l).symm x.2),
    mem_iUnion.2 ⟨β, h⟩⟩).1
  rw [footValue, h']
  rfl

variable (S v) in
/-- The set `S` is that of the points of the parts of the members. -/
abbrev IsMemberSet : Prop :=
  ∀ q : Coords n N × (Fin l → ℝ),
    q ∈ S ↔ ∃ β, inclLinear n N q.1 ∈ (v ((ExtSimplex.chart l).symm q.2)).base.part β

variable (hS : IsMemberSet S v) (hfoot : ∀ z ∈ Z, footPoint g z ∈ S)
  {z : Coords n N × ((Fin l → ℝ) × I)}

include hv hS hfoot in
/-- The foot of a point is in a part, with the value at the foot. -/
theorem exists_foot_mem (hz : z ∈ Z) : ∃ β,
    inclLinear n N (footPoint g z).1 ∈ (v ((ExtSimplex.chart l).symm z.2.1)).base.part β ∧
      (v ((ExtSimplex.chart l).symm z.2.1)).value (inclLinear n N (footPoint g z).1) =
        some (footValue g v d₀ (z.1, z.2.1)) := by
  obtain ⟨β, hβ⟩ := (hS _).1 (hfoot z hz)
  exact ⟨β, hβ, value_foot hv (x := (z.1, z.2.1)) hβ⟩

omit hfoot hS in
/-- Where the other component of the defect vanishes, a point has the coordinates of its foot. -/
theorem inclLinear_eq_foot_of_notMem {s : Set ℕ}
    (h : colourProj (coordColour n N s) (fun _ ↦ true) false (g (z.1, z.2.1)) = 0) {q : ℕ}
    (hq : ¬(n + 2 ≤ q ∧ q - (n + 2) ∈ s)) :
    (inclLinear n N z.1).1 q = (inclLinear n N (footPoint g z).1).1 q := by
  by_cases hqN : q < N
  · have hc : coordColour n N s ⟨q, hqN⟩ = false := by simpa [coordColour] using hq
    have := congrFun (congrArg Prod.fst h) ⟨⟨q, hqN⟩, hc⟩
    rw [Product.colourProj_apply] at this
    simp only [Prod.fst_zero, Pi.zero_apply] at this
    simp [inclLinear, hqN, footPoint, this]
  · simp [inclLinear, hqN]

include hv hS hfoot in
/-- **Stand-ins.** The first coordinates of a point are a stand-in of the codimension at its
foot. -/
theorem isStandIn_point (hk : k ≤ n) (hhead : IsHeadZoneProduct S g Z P) (hz : z ∈ Z) :
    IsStandIn n (codim (footValue g v d₀ (z.1, z.2.1))) (inclLinear n N z.1).1 := by
  obtain ⟨β, hβ, hval⟩ := exists_foot_mem hv hS hfoot (d₀ := d₀) hz
  have h := (hv.member _).standIn β _ hβ _ hval
  have hc := (Nat.lt_succ_iff.1 (footValue g v d₀ (z.1, z.2.1)).1.ofTopology.1.isLt).trans hk
  have heq : ∀ q < n + 2, (inclLinear n N z.1).1 q = (inclLinear n N (footPoint g z).1).1 q :=
    fun q hq ↦ inclLinear_eq_foot_of_notMem (hhead.proj_false z hz (by norm_num))
      fun h' ↦ absurd h'.1 (not_le.2 hq)
  refine ⟨(heq 0 (by omega)).trans h.tag, ?_, fun q hq hq' ↦ (heq q hq').trans (h.rest q hq hq')⟩
  refine Eq.trans (Finset.sum_congr rfl fun q hq ↦ ?_) h.sphere
  rw [heq (q + 1) (by have := Finset.mem_range.1 hq; simp only [codim] at this; omega)]

include hv hS hfoot in
/-- **Supports.** A point uses only the coordinates of the stratum of its foot. -/
theorem support_point (hsupp : IsSupportZoneProduct k S g Z P) (hz : z ∈ Z) {p : ℕ}
    (hp : p ∉ stratumCoords k (codim (footValue g v d₀ (z.1, z.2.1)))) :
    coordPart n (inclLinear n N z.1).1 p = 0 := by
  obtain ⟨β, hβ, hval⟩ := exists_foot_mem hv hS hfoot (d₀ := d₀) hz
  obtain ⟨φ, Λ, lam, hφ, hzone⟩ := hsupp (codim (footValue g v d₀ (z.1, z.2.1)))
    (Nat.lt_succ_iff.1 (footValue g v d₀ (z.1, z.2.1)).1.ofTopology.1.isLt)
  have htag : coordTag (footPoint g z) = codim (footValue g v d₀ (z.1, z.2.1)) :=
    ((hv.member _).standIn β _ hβ _ hval).tag
  refine (inclLinear_eq_foot_of_notMem (hzone.proj_false z hz (hφ _ (hfoot z hz) htag))
    fun h ↦ hp (by simpa using h.2)).trans ?_
  exact (hv.member _).support β _ hβ _ hval p hp

/-- The vanishing of coordinates is inherited by changed stand-ins. -/
theorem inclLinear_projLinear_of_eq (hN : n + 2 ≤ N) {w : Coords n N} {y : ℕ → ℝ}
    (hy : ∀ q, n + 2 ≤ q → |y q| = |(inclLinear n N w).1 q|) :
    inclLinear n N (projLinear n N (y, w.2)) = (y, w.2) := by
  refine Prod.ext (funext fun q ↦ ?_) (by simp [inclLinear, projLinear])
  by_cases hq : q < N
  · simp [inclLinear, projLinear, hq]
  · have h := hy q (by omega)
    rw [show (inclLinear n N w).1 q = 0 by simp [inclLinear, hq], abs_zero, abs_eq_zero] at h
    simp [inclLinear, projLinear, hq, h]

include hv in
omit hS hfoot in
/-- **Sign changes.** Changing the sign of a radial coordinate of a point stays in the smoothing,
with the foot changed in the same way, in the same part and with the same value. -/
theorem exists_flip_point (hk : k ≤ n) (hsign : IsSignEquivariant k g Z P) (hz : z ∈ Z) {β : Fin m}
    (hβ : inclLinear n N (footPoint g z).1 ∈ (v ((ExtSimplex.chart l).symm z.2.1)).base.part β)
    {p : ℕ} (hp : p < k - codim (footValue g v d₀ (z.1, z.2.1))) (hpN : n + 2 + p < N) :
    ∃ z' ∈ Z, z'.2 = z.2 ∧
      inclLinear n N z'.1 = (Function.update (inclLinear n N z.1).1 (n + 2 + p)
        (-(inclLinear n N z.1).1 (n + 2 + p)), z.1.2) ∧
      inclLinear n N (footPoint g z').1 ∈ (v ((ExtSimplex.chart l).symm z.2.1)).base.part β ∧
      footValue g v d₀ (z'.1, z.2.1) = footValue g v d₀ (z.1, z.2.1) := by
  set u := footValue g v d₀ (z.1, z.2.1)
  obtain ⟨L, hL, hequiv⟩ := hsign ⟨n + 2 + p, hpN⟩ (Nat.le_add_right _ _) (by simp; omega)
  have hincl : ∀ w : Coords n N, inclLinear n N (L w) =
      (Function.update (inclLinear n N w).1 (n + 2 + p) (-(inclLinear n N w).1 (n + 2 + p)),
        w.2) := fun w ↦ by
    refine Prod.ext (funext fun q ↦ ?_) (by simp [inclLinear, hL])
    by_cases hq : q < N
    · by_cases hqp : q = n + 2 + p
      · subst hqp; simp [inclLinear, hq, hL]
      · simp [inclLinear, hq, hqp, hL, Fin.ext_iff]
    · have hqp : q ≠ n + 2 + p := by omega
      simp [inclLinear, hq, hqp]
  have hval := value_foot hv (x := (z.1, z.2.1)) (d₀ := d₀) hβ
  have hfl := hequiv.footPoint_eq z hz
  set e := inclLinear n N (footPoint g z).1
  have hst := (hv.member _).standIn β e hβ u hval
  obtain ⟨he, hev⟩ := (hv.member _).invariant β e hβ u hval
    (Function.update e.1 (n + 2 + p) (-e.1 (n + 2 + p)))
    ⟨by rw [Function.update_of_ne (by omega)]; exact hst.tag,
      (Finset.sum_congr rfl fun q hq ↦ by
        rw [Function.update_of_ne (by
          have h₁ := Finset.mem_range.1 hq
          have h₂ := Nat.lt_succ_iff.1 u.1.ofTopology.1.isLt
          simp only [codim] at h₁
          omega)]).trans hst.sphere,
      fun q hq hq' ↦ by rw [Function.update_of_ne (by omega)]; exact hst.rest q hq hq'⟩
    (funext fun r ↦ by
      simp only [foldedCoord, fold, coordPart]
      by_cases hr : r = p
      · subst hr; simp [hp]
      · simp [hr])
  have hfoot' : inclLinear n N (footPoint g (L z.1, z.2)).1 =
      (Function.update e.1 (n + 2 + p) (-e.1 (n + 2 + p)), e.2) := by
    rw [hfl]; exact hincl _
  refine ⟨(L z.1, z.2), hequiv.mem z hz, rfl, hincl _, hfoot'.symm ▸ he, ?_⟩
  have := value_foot hv (x := (L z.1, z.2.1)) (g := g) (d₀ := d₀)
    (show inclLinear n N (footPoint g (L z.1, z.2)).1 ∈ _ from hfoot'.symm ▸ he)
  rw [show inclLinear n N (L z.1 - g (L z.1, z.2.1)) = _ from hfoot'] at this
  exact Option.some_injective _ (this.symm.trans hev)

include hv hS in
omit hfoot in
/-- **Mirror points.** A point with another stand-in and other signs of the radial coordinates is
in the smoothing, its foot in the same part with the same value. -/
theorem exists_mirror_point (hk : k ≤ n) (hN : n + 2 ≤ N) (hhead : IsHeadZoneProduct S g Z P)
    (hsign : IsSignEquivariant k g Z P) (hz : z ∈ Z) {β : Fin m}
    (hβ : inclLinear n N (footPoint g z).1 ∈ (v ((ExtSimplex.chart l).symm z.2.1)).base.part β)
    {y : ℕ → ℝ} (hy : IsStandIn n (codim (footValue g v d₀ (z.1, z.2.1))) y)
    (hfold : foldedCoord y (footValue g v d₀ (z.1, z.2.1)) =
      foldedCoord (inclLinear n N z.1).1 (footValue g v d₀ (z.1, z.2.1))) :
    ∃ w : Coords n N, inclLinear n N w = (y, z.1.2) ∧ (w, z.2) ∈ Z ∧
      inclLinear n N (footPoint g (w, z.2)).1 ∈
        (v ((ExtSimplex.chart l).symm z.2.1)).base.part β ∧
      footValue g v d₀ (w, z.2.1) = footValue g v d₀ (z.1, z.2.1) := by
  set u := footValue g v d₀ (z.1, z.2.1)
  -- first change the signs one by one
  have hflips : ∀ c, c ≤ k - codim u → ∃ z' ∈ Z,
      z'.2 = z.2 ∧ z'.1.2 = z.1.2 ∧
      (∀ q, n + 2 ≤ q → (inclLinear n N z'.1).1 q =
        if q < n + 2 + c then y q else (inclLinear n N z.1).1 q) ∧
      inclLinear n N (footPoint g z').1 ∈ (v ((ExtSimplex.chart l).symm z.2.1)).base.part β ∧
      footValue g v d₀ (z'.1, z.2.1) = u := by
    intro c
    induction c with
    | zero =>
      exact fun _ ↦ ⟨z, hz, rfl, rfl, fun q hq ↦ (if_neg (by omega)).symm, hβ, rfl⟩
    | succ c ih =>
      intro hc
      obtain ⟨z', hz', hs', ht', hr', hβ', hu'⟩ := ih (by omega)
      have habs : |y (n + 2 + c)| = |(inclLinear n N z'.1).1 (n + 2 + c)| := by
        have := congrFun hfold c
        simp only [foldedCoord, fold, coordPart, if_pos (show c < k - codim u by omega)] at this
        rw [hr' _ (by omega), if_neg (by omega), this]
      have hstep : ∀ z'' ∈ Z, z''.2 = z'.2 → z''.1.2 = z'.1.2 →
          (∀ q, n + 2 ≤ q → q ≠ n + 2 + c →
            (inclLinear n N z''.1).1 q = (inclLinear n N z'.1).1 q) →
          (inclLinear n N z''.1).1 (n + 2 + c) = y (n + 2 + c) →
          ∀ q, n + 2 ≤ q → (inclLinear n N z''.1).1 q =
            if q < n + 2 + (c + 1) then y q else (inclLinear n N z.1).1 q := by
        intro z'' _ _ _ h₁ h₂ q hq
        by_cases hqc : q = n + 2 + c
        · subst hqc; rw [h₂, if_pos (by omega)]
        · rw [h₁ q hq hqc, hr' q hq]
          by_cases hlt : q < n + 2 + c
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      by_cases heq : (inclLinear n N z'.1).1 (n + 2 + c) = y (n + 2 + c)
      · exact ⟨z', hz', hs', ht', hstep z' hz' rfl rfl (fun _ _ _ ↦ rfl) heq, hβ', hu'⟩
      · have hneg : -(inclLinear n N z'.1).1 (n + 2 + c) = y (n + 2 + c) :=
          ((abs_eq_abs.1 habs).resolve_left (Ne.symm heq)).symm
        have hcN : n + 2 + c < N := by
          by_contra hcN
          rw [show (inclLinear n N z'.1).1 (n + 2 + c) = 0 by simp [inclLinear, hcN]] at heq hneg
          exact heq (by simpa using hneg)
        have hs'₁ : z'.2.1 = z.2.1 := congrArg Prod.fst hs'
        rw [← hs'₁] at hβ' hu'
        obtain ⟨z'', hz'', hs'', hincl, hβ'', hu''⟩ := exists_flip_point hv (d₀ := d₀)
          hk hsign hz' hβ' (p := c) (by rw [hu']; omega) hcN
        have ht'' : z''.1.2 = z'.1.2 := by
          simpa [inclLinear] using congrArg Prod.snd hincl
        refine ⟨z'', hz'', hs''.trans hs', ht''.trans ht', hstep z'' hz'' hs'' ht''
          (fun q _ hq ↦ by rw [hincl]; exact Function.update_of_ne hq _ _)
          (by rw [hincl]; simpa using hneg), ?_, ?_⟩
        · rwa [hs'₁] at hβ''
        · rw [← hs'₁, hu'', hu']
  obtain ⟨z', hz', hs', ht', hr', hβ', hu'⟩ := hflips (k - codim u) le_rfl
  have hs'₁ : z'.2.1 = z.2.1 := congrArg Prod.fst hs'
  have hr : ∀ q, n + 2 ≤ q → (inclLinear n N z'.1).1 q = y q := fun q hq ↦ by
    rw [hr' q hq]
    split
    · rfl
    · have h := congrFun hfold (q - (n + 2))
      simp only [foldedCoord, fold, coordPart, Nat.add_sub_cancel' hq,
        if_neg (show ¬ q - (n + 2) < k - codim u by omega)] at h
      exact h.symm
  -- then exchange the stand-in
  set e := inclLinear n N (footPoint g z').1 with he_def
  have hval : (v ((ExtSimplex.chart l).symm z.2.1)).value e = some u := by
    rw [← hs'₁] at hβ' hu' ⊢
    rw [← hu']
    exact value_foot hv (x := (z'.1, z'.2.1)) hβ'
  have hst := (hv.member _).standIn β e hβ' u hval
  have hc : codim u ≤ n := (Nat.lt_succ_iff.1 u.1.ofTopology.1.isLt).trans hk
  let y' : ℕ → ℝ := fun q ↦ if q < n + 2 then y q else e.1 q
  have hy' : IsStandIn n (codim u) y' :=
    ⟨by simpa [y'] using hy.tag,
      (Finset.sum_congr rfl fun q hq ↦ by
        have := Finset.mem_range.1 hq
        simp [y', show q + 1 < n + 2 by omega]).trans hy.sphere,
      fun q hq hq' ↦ by simpa [y', hq'] using hy.rest q hq hq'⟩
  obtain ⟨hmem, hmemv⟩ := (hv.member _).invariant β e hβ' u hval y' hy'
    (congrArg (fold _) (funext fun r ↦ by simp [y', coordPart]))
  set w₀ : Coords n N := projLinear n N (y', e.2)
  have hw₀ : inclLinear n N w₀ = (y', e.2) := by
    have he₂ : e.2 = (footPoint g z').1.2 := by simp [he_def, inclLinear]
    rw [show w₀ = projLinear n N (y', (footPoint g z').1.2) from
      congrArg (fun t ↦ projLinear n N (y', t)) he₂, he₂]
    exact inclLinear_projLinear_of_eq hN fun q hq ↦ by
      simp [y', show ¬ q < n + 2 by omega, he_def]
  have hw₀S : (w₀, z'.2.1) ∈ S := (hS _).2 ⟨β, by rw [hw₀, hs'₁]; exact hmem⟩
  obtain ⟨hmemZ, hfootw, -, -⟩ := hhead.exchange_mem z' hz' (by norm_num) w₀ hw₀S
    (by norm_num) (by
      show (inclLinear n N w₀).1 0 = e.1 0
      rw [hw₀]
      exact hy'.tag.trans hst.tag.symm)
    (by
      have hpt : ∀ a b : Coords n N, a.2 = b.2 →
          (∀ q : ℕ, n + 2 ≤ q → (inclLinear n N a).1 q = (inclLinear n N b).1 q) →
          colourProj (coordColour n N univ) (fun _ ↦ true) true a =
            colourProj (coordColour n N univ) (fun _ ↦ true) true b := fun a b h₂ h₁ ↦ by
        rw [Product.colourProj_apply, Product.colourProj_apply]
        refine Prod.ext (funext fun q ↦ ?_) (funext fun _ ↦ by rw [h₂])
        have hq : n + 2 ≤ (q.1 : ℕ) := by
          have h := q.2
          simp only [coordColour, decide_eq_true_eq] at h
          exact h.1
        have h := h₁ q.1 hq
        simpa [inclLinear, q.1.isLt] using h
      refine hpt _ _ ?_ fun q hq ↦ ?_
      · simpa [inclLinear, he_def] using congrArg Prod.snd hw₀
      · rw [hw₀]
        simp [y', show ¬ q < n + 2 by omega, he_def])
  set w := exchange (colourIncl (coordColour n N univ) fun _ ↦ true)
    (colourProj (coordColour n N univ) fun _ ↦ true) true w₀ z'.1
  refine ⟨w, ?_, hs' ▸ hmemZ, ?_, ?_⟩
  · rw [inclLinear_exchange_true, ht', hw₀]
    refine Prod.ext (funext fun q ↦ ?_) rfl
    simp only [exchangeCoord]
    by_cases hq : n + 2 ≤ q
    · rw [if_pos ⟨hq, trivial⟩]
      exact hr q hq
    · rw [if_neg fun h ↦ hq h.1]
      simp [y', show q < n + 2 by omega]
  · rw [← hs', hfootw]
    exact hw₀.symm ▸ hs'₁ ▸ hmem
  · have h := value_foot hv (x := (w, z.2.1)) (g := g) (d₀ := d₀) (β := β) (by
      rw [show w - g (w, z.2.1) = w₀ from by simpa [footPoint, hs'₁] using congrArg Prod.fst hfootw]
      exact hw₀.symm ▸ hmem)
    rw [show w - g (w, z.2.1) = w₀ from by simpa [footPoint, hs'₁] using congrArg Prod.fst hfootw,
      hw₀, hmemv] at h
    exact (Option.some_injective _ h).symm

end CobordismSingularities.Excision
