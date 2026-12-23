/-
Destabilisation of a weighted grid at a lattice point whose upper row has invertible weight.
-/
import Canon.Lemmas.Dowlin.CrossingCone

/-!
# Destabilisation

If the weight `rN` of the upper row outside a block is invertible, `phiR ∘ psiP = rN` splits off
from the states off the point a copy of those through it, and the rest can be eliminated: the
boundary for the weights `p`, `q = b rN`, `r`, `s` is homotopy equivalent to the boundary
`dX + b s • centre` of the grid with the two lines through the point deleted, extended by the pair
`r rN - s cE`, `p - b cW` (`BlockAlgebra.IsShort.destabilisation`).  The weight `q` can be
arbitrary as `rN` is invertible.
-/

namespace BlockAlgebra

variable {R : Type*} [CommRing R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] (B : BlockAlgebra R X Y)

/-- The composite `north ∘ south`. -/
def turn : Module.End R Y := B.north ∘ₗ B.south

/-- The value of `turn`. -/
theorem turn_apply (y : Y) : B.turn y = B.north (B.south y) := rfl

/-- The commutator of `dY` and `turn`. -/
theorem dY_turn (y : Y) : B.dY (B.turn y) = B.turn (B.dY y) + B.rN • B.south y -
    B.rS • B.north y - B.psiP (B.phiR (B.south y)) - B.west (B.psiP (B.phiS y)) := by
  simp only [turn_apply, B.dY_north, B.dY_south, map_sub, map_smul, B.north_psiQ]
  module

/-- On `psiP`, `turn` acts as minus `swirl`. -/
theorem turn_psiP (x : X) : B.turn (B.psiP x) = -B.swirl (B.psiP x) := by
  rw [turn_apply, swirl_psiP, B.east_west_psiP, neg_neg]

/-- `turn` commutes with `west`. -/
theorem turn_west (y : Y) : B.turn (B.west y) = B.west (B.turn y) := by
  simp only [turn_apply, B.west_north, B.west_south, map_neg, neg_neg]

/-- `turn` commutes with `east`. -/
theorem turn_east (y : Y) : B.turn (B.east y) = B.east (B.turn y) := by
  simp only [turn_apply, B.east_north, B.east_south, map_neg, neg_neg]

/-- `turn` commutes with `inner`. -/
theorem turn_inner (y : Y) : B.turn (B.inner y) = B.inner (B.turn y) := by
  simp only [turn_apply, B.south_inner, B.north_inner, map_neg, neg_neg]

/-- `turn` commutes with `swirl`. -/
theorem turn_swirl (y : Y) : B.turn (B.swirl y) = B.swirl (B.turn y) := by
  simp only [swirl_apply, map_add, turn_west, turn_east]

variable (N : ℕ) (a : R)

/-- The inverse of `1 + a • turn`, as a polynomial in `turn`. -/
def turnInv : Module.End R Y := ∑ i ∈ Finset.range N, (-(a • B.turn)) ^ i

variable {B N a}

/-- `turnInv` undoes `1 + a • turn` on the right. -/
theorem IsShort.add_turnInv (hB : B.IsShort N) (y : Y) :
    B.turnInv N a y + a • B.turn (B.turnInv N a y) = y := by
  have h := mul_neg_geom_sum (-(a • B.turn)) N
  rw [sub_neg_eq_add, neg_pow, smul_pow, show B.turn ^ N = 0 from hB.turn_pow, smul_zero, mul_zero,
    sub_zero] at h
  simpa [turnInv, Finset.smul_sum, Finset.sum_add_distrib] using LinearMap.congr_fun h y

/-- `1 + a • turn` is injective. -/
theorem IsShort.eq_of_add_turn_eq (hB : B.IsShort N) {u v : Y}
    (h : u + a • B.turn u = v + a • B.turn v) : u = v := by
  have h' := geom_sum_mul_neg (-(a • B.turn)) N
  rw [sub_neg_eq_add, neg_pow, smul_pow, show B.turn ^ N = 0 from hB.turn_pow, smul_zero, mul_zero,
    sub_zero] at h'
  have e : ∀ y, B.turnInv N a (y + a • B.turn y) = y := fun y => by
    simpa [turnInv, Finset.sum_add_distrib] using LinearMap.congr_fun h' y
  rw [← e u, h, e]

variable (B N) (p b r s zi : R)

/-- The boundary before destabilisation: the weight of `q` is `b rN`. -/
def destabBoundary : (X × Y) →ₗ[R] X × Y := B.boundary p (b * B.rN) r s

/-- The boundary after destabilisation. -/
def destabilised : (X × X) →ₗ[R] X × X :=
  LinearMap.pairExtend (-(B.dX + (b * s) • B.centre)) (r * B.rN - s * B.cE) (p - b * B.cW)

/-- The lift of the states through the point to the others. -/
def destabLift : (X × X) →ₗ[R] Y :=
  B.turnInv N (b * s) ∘ₗ LinearMap.coprod B.psiP (b • (B.west ∘ₗ B.psiP))

/-- The inclusion of the destabilised boundary. -/
def destabIncl : (X × X) →ₗ[R] X × Y :=
  LinearMap.prod (LinearMap.snd R X X) (B.destabLift N b s)

/-- The homotopy, on the states off the point. -/
def destabOff : Y →ₗ[R] Y := zi • (B.turnInv N (b * s) ∘ₗ B.north)

/-- The projection to the destabilised boundary; `zi` is the inverse of `rN`. -/
def destabProj : (X × Y) →ₗ[R] X × X :=
  LinearMap.prod
    ((zi • B.phiR + (b * s) • (B.phiS ∘ₗ B.west ∘ₗ B.destabOff N b s zi)) ∘ₗ LinearMap.snd R X Y)
    (LinearMap.fst R X Y - s • (B.phiS ∘ₗ B.destabOff N b s zi ∘ₗ LinearMap.snd R X Y))

/-- The homotopy between the two boundaries. -/
def destabHomotopy : (X × Y) →ₗ[R] X × Y :=
  LinearMap.prod 0 (-(B.destabOff N b s zi) ∘ₗ LinearMap.snd R X Y)

variable {B N p b r s zi}

/-- The values of the four maps to the states through the point on a lift. -/
theorem IsShort.apply_destabLift (hB : B.IsShort N) (v : X × X) :
    B.phiR (B.destabLift N b s v) = B.rN • v.1 ∧
      B.phiS (B.destabLift N b s v) = b • B.centre v.2 - B.cE • v.1 ∧
      B.phiS (B.west (B.destabLift N b s v)) = B.centre v.1 ∧
      B.phiR (B.east (B.destabLift N b s v)) = 0 ∧ B.north (B.destabLift N b s v) = 0 := by
  obtain ⟨x₂, x₁⟩ := v
  set u := B.psiP x₂ + b • B.west (B.psiP x₁) with hu
  have hv : B.destabLift N b s (x₂, x₁) = B.turnInv N (b * s) u := rfl
  rw [hv]
  set y := B.turnInv N (b * s) u
  have hy₀ : y + (b * s) • B.turn y = u := hB.add_turnInv u
  have hu' : B.turn u = -B.swirl u := by
    simp only [hu, map_add, map_smul, turn_west, turn_psiP, map_neg]
    rw [show B.swirl (B.west (B.psiP x₁)) = B.west (B.swirl (B.psiP x₁)) from
      LinearMap.congr_fun B.commute_swirl_west _]
    module
  have hy : y = u + (b * s) • B.swirl y := by
    have h1 : B.turn y = -B.swirl y := by
      refine hB.eq_of_add_turn_eq (a := b * s) ?_
      have h2 := congrArg B.turn hy₀
      have h3 := congrArg B.swirl hy₀
      simp only [map_add, map_smul, map_neg, turn_swirl] at h2 h3 ⊢
      linear_combination (norm := module) h2 + h3 + hu'
    rw [h1] at hy₀
    linear_combination (norm := module) hy₀
  have hW : ∀ (k : ℕ), B.phiS (B.west ((B.swirl ^ (k + 1)) u)) = 0 := fun k => by
    rw [← B.swirl_pow_apply B.commute_swirl_west]
    simp only [hu, map_add, map_smul, B.west_west, smul_zero, add_zero,
      phiS_swirl_west_psiP, hB.phiR_swirl]
  have hE : ∀ (k : ℕ), B.phiR (B.east ((B.swirl ^ (k + 1)) u)) = 0 := fun k => by
    rw [← B.swirl_pow_apply B.commute_swirl_east]
    simp only [hu, map_add, map_smul, B.east_psiP, zero_add]
    rw [← swirl_psiP, ← swirl_pow_succ_apply, phiR_swirl_psiP, smul_zero]
  have hR : ∀ (k : ℕ), B.phiR ((B.swirl ^ (k + 1)) u) = 0 := fun k => by
    simp only [hu, map_add, map_smul, phiR_swirl_psiP, phiR_swirl_west, smul_zero, add_zero]
  have hS : ∀ (k : ℕ), B.phiS ((B.swirl ^ (k + 1)) u) = 0 := fun k => by
    simp only [hu, map_add, map_smul, phiS_swirl_psiP, phiS_swirl_west_psiP, hB.phiR_swirl,
      smul_zero, add_zero]
  have h0 := B.phiS_swirl_west_psiP 0 x₁
  have h0' := B.phiS_swirl_west_psiP 0 x₂
  simp only [pow_zero, Module.End.one_apply] at h0 h0'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hB.apply_eq_of_eq_add_smul_swirl B.phiR _ hy hR]
    simp [hu, B.phiR_psiP, B.phiR_west]
  · rw [hB.apply_eq_of_eq_add_smul_swirl B.phiS _ hy hS]
    simp only [hu, map_add, map_smul, B.phiS_psiP, h0, centre, LinearMap.comp_apply]
    module
  · refine (hB.apply_eq_of_eq_add_smul_swirl (B.phiS ∘ₗ B.west) _ hy hW).trans ?_
    simp [hu, B.west_west, h0', centre]
  · refine (hB.apply_eq_of_eq_add_smul_swirl (B.phiR ∘ₗ B.east) _ hy hE).trans ?_
    simp [hu, B.east_west_psiP, B.east_psiP, B.phiR_north]
  · have h := congrArg B.north hy₀
    simpa [turn_apply, hu, B.north_north, B.north_psiP, B.north_west_psiP] using h

/-- **The inclusion of the destabilised boundary is a chain map.** -/
theorem IsShort.destabBoundary_destabIncl (hB : B.IsShort N) (v : X × X) :
    B.destabBoundary p b r s (B.destabIncl N b s v) =
      B.destabIncl N b s (B.destabilised p b r s v) := by
  obtain ⟨hR, hS, hW, hE, hN⟩ := hB.apply_destabLift (b := b) (s := s) v
  obtain ⟨x₂, x₁⟩ := v
  set y := B.destabLift N b s (x₂, x₁) with hy
  have hy₀ : y + (b * s) • B.turn y = B.psiP x₂ + b • B.west (B.psiP x₁) := hB.add_turnInv _
  have hy₁ : B.destabLift N b s (B.destabilised p b r s (x₂, x₁)) +
      (b * s) • B.turn (B.destabLift N b s (B.destabilised p b r s (x₂, x₁))) =
      B.psiP (B.destabilised p b r s (x₂, x₁)).1 +
        b • B.west (B.psiP (B.destabilised p b r s (x₂, x₁)).2) := hB.add_turnInv _
  simp only at hR hS hW hE
  have hRS : B.phiR (B.south y) = -B.centre x₂ := by rw [B.phiR_south, hW]
  simp only [destabBoundary, destabIncl, LinearMap.prod_apply, Function.prod_apply, ← hy,
    boundary_apply, LinearMap.snd_apply, Prod.mk.injEq]
  constructor
  · simp only [destabilised, LinearMap.pairExtend_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply, hR, hS]
    module
  · refine hB.eq_of_add_turn_eq (a := b * s) ?_
    rw [hy₁]
    have e₀ := congrArg B.dY hy₀
    have e₁ := congrArg B.west hy₀
    have e₂ := congrArg B.east hy₀
    have e₃ := congrArg B.inner hy₀
    have hSS : B.turn (B.south y) = 0 := by rw [turn_apply, B.south_south, map_zero]
    simp only [destabilised, LinearMap.pairExtend_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_smul, map_neg, map_sub, hN, smul_zero, add_zero,
      B.dY_turn, B.dY_west, B.dY_psiP, B.phiR_psiP, B.west_west, B.east_psiP,
      B.east_west_psiP, B.inner_psiP, B.inner_west_psiP, B.turn_psiP, B.turn_west, B.turn_east,
      B.turn_inner, hSS, hRS, hS] at e₀ e₁ e₂ e₃ ⊢
    simp only [B.south_psiQ, turn_apply, swirl_apply, B.east_psiP, B.east_west_psiP,
      map_zero] at e₀ e₁ e₂ e₃ ⊢
    linear_combination (norm := module) e₀ + ((b * B.rN) * r) • e₁ + (p * s) • e₂ +
      (p * (b * B.rN) * r * s) • e₃

/-- The projection splits the inclusion. -/
theorem IsShort.destabProj_destabIncl (hB : B.IsShort N) (hz : zi * B.rN = 1) (v : X × X) :
    B.destabProj N b s zi (B.destabIncl N b s v) = v := by
  obtain ⟨hR, -, -, -, hN⟩ := hB.apply_destabLift (b := b) (s := s) v
  obtain ⟨x₂, x₁⟩ := v
  simp [destabProj, destabIncl, destabOff, hR, hN, smul_smul, hz]

/-- The two composites differ by the homotopy. -/
theorem IsShort.destabIncl_destabProj (hB : B.IsShort N) (hz : zi * B.rN = 1) (w : X × Y) :
    B.destabIncl N b s (B.destabProj N b s zi w) =
      w + (B.destabBoundary p b r s (B.destabHomotopy N b s zi w) +
        B.destabHomotopy N b s zi (B.destabBoundary p b r s w)) := by
  obtain ⟨x, y⟩ := w
  set v := B.destabOff N b s zi y with hv
  have hv₀ : v + (b * s) • B.turn v = zi • B.north y := by
    rw [hv, destabOff, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_comm (b * s),
      ← smul_add, hB.add_turnInv]
  have hR : B.phiR v = 0 := by
    simpa [turn_apply, B.phiR_north] using congrArg B.phiR hv₀
  have hN : B.north v = 0 := by
    simpa [turn_apply, B.north_north] using congrArg B.north hv₀
  have hRS : B.phiR (B.south v) = -B.phiS (B.west v) := B.phiR_south v
  simp only [destabBoundary, destabHomotopy, destabIncl, destabProj, LinearMap.prod_apply,
    Function.prod_apply, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    LinearMap.zero_apply, boundary_apply, ← hv, Prod.mk_add_mk, Prod.mk.injEq, map_zero,
    smul_zero, zero_add, map_neg, smul_neg, hR]
  constructor
  · module
  · have hS₀ : B.turn (B.south v) = 0 := by rw [turn_apply, B.south_south, map_zero]
    have hS₁ : ∀ u, B.destabOff N b s zi u + (b * s) • B.turn (B.destabOff N b s zi u) =
        zi • B.north u := fun u => by
      rw [destabOff, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_comm (b * s),
        ← smul_add, hB.add_turnInv]
    set o := B.destabOff N b s zi (p • B.psiP x + (b * B.rN) • B.psiQ x +
      (B.dY y + (p * r) • B.north y + ((b * B.rN) * s) • B.south y + ((b * B.rN) * r) • B.west y +
        (p * s) • B.east y + (p * (b * B.rN) * r * s) • B.inner y)) with ho
    have ho₀ := hS₁ (p • B.psiP x + (b * B.rN) • B.psiQ x +
      (B.dY y + (p * r) • B.north y + ((b * B.rN) * s) • B.south y + ((b * B.rN) * r) • B.west y +
        (p * s) • B.east y + (p * (b * B.rN) * r * s) • B.inner y))
    rw [← ho] at ho₀
    refine hB.eq_of_add_turn_eq (a := b * s) ?_
    rw [destabLift, LinearMap.comp_apply, hB.add_turnInv]
    have e₀ := congrArg B.dY hv₀
    have e₁ := congrArg B.west hv₀
    have e₂ := congrArg B.east hv₀
    have e₃ := congrArg B.inner hv₀
    have hq : ∀ u, B.inner (B.north u) = -B.north (B.inner u) := fun u => by
      rw [B.north_inner, neg_neg]
    simp only [LinearMap.coprod_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, map_add, map_sub, map_smul, map_neg, map_zero,
      smul_zero, add_zero, hN, hRS, hS₀, B.dY_turn, B.dY_north, B.west_north, B.east_north,
      hq, B.north_north, B.north_psiP, B.north_psiQ, B.turn_west, B.turn_east, B.turn_inner]
      at e₀ e₁ e₂ e₃ ho₀ ⊢
    simp only [turn_apply] at e₀ e₁ e₂ e₃ ho₀ ⊢
    linear_combination (norm := skip) e₀ + ((b * B.rN) * r) • e₁ + (p * s) • e₂ +
      (p * (b * B.rN) * r * s) • e₃ + ho₀
    match_scalars <;> grind

/-- **The projection to the destabilised boundary is a chain map.** -/
theorem IsShort.destabilised_destabProj (hB : B.IsShort N) (hz : zi * B.rN = 1) (w : X × Y) :
    B.destabilised p b r s (B.destabProj N b s zi w) =
      B.destabProj N b s zi (B.destabBoundary p b r s w) := by
  have h := congrArg (B.destabBoundary p b r s ·)
    (hB.destabIncl_destabProj (p := p) (b := b) (r := r) (s := s) hz w)
  have h' := hB.destabIncl_destabProj (p := p) (b := b) (r := r) (s := s) hz (B.destabBoundary p b r s w)
  simp only [destabBoundary] at h h'
  simp only [map_add, B.boundary_boundary] at h
  rw [B.boundary_boundary, map_smul] at h'
  have hc := hB.destabBoundary_destabIncl (p := p) (b := b) (r := r) (s := s) (B.destabProj N b s zi w)
  simp only [destabBoundary] at hc
  rw [hc] at h
  have h'' : B.destabIncl N b s (B.destabilised p b r s (B.destabProj N b s zi w)) =
      B.destabIncl N b s (B.destabProj N b s zi (B.boundary p (b * B.rN) r s w)) := by
    linear_combination (norm := module) h - h'
  simpa [destabBoundary, hB.destabProj_destabIncl hz] using congrArg (B.destabProj N b s zi) h''

/-- **Destabilisation.**  If `zi` is inverse to `rN`, the boundary for the weights `p`, `q`, `r`,
`s` is homotopy equivalent to the destabilised boundary for `b = q zi`. -/
def IsShort.destabilisation (hB : B.IsShort N) {q : R} (hz : zi * B.rN = 1) :
    LinearMap.HomotopyEquivalence (B.destabilised p (q * zi) r s) (B.boundary p q r s) :=
  have hq : B.boundary p q r s = B.destabBoundary p (q * zi) r s := by
    rw [destabBoundary, mul_assoc, hz, mul_one]
  { toMap := B.destabIncl N (q * zi) s
    invMap := B.destabProj N (q * zi) s zi
    homotopy := 0
    homotopy' := B.destabHomotopy N (q * zi) s zi
    toMap_comm := fun v => hq ▸ hB.destabBoundary_destabIncl v
    invMap_comm := fun w => hq ▸ hB.destabilised_destabProj hz w
    invMap_toMap := fun v => by simp [hB.destabProj_destabIncl hz]
    toMap_invMap := fun w => hq ▸ hB.destabIncl_destabProj hz w }

end BlockAlgebra
