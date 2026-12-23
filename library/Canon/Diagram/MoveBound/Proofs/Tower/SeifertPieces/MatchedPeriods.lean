/-
The matched map of two split levels on periods.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitPeriods
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Transport

/-!
# Matched levels on periods

The tori of matched toral levels inject, so in coordinates whose first circles are the fibres the
given map pulls periods back by a shear `(a, b) ↦ (a, j * a + δ * b)`.  If the levels are split
with the same orders, one bounded shear of the inner tori carries the periods over the solid tori
and, with that of the outer tori, the pairs over the outer levels to each other.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertMatched.exists_periods_comp`: the shear of the given map.
* `LowDimensionalTopology.Tower.exists_splitShear`: the shear of the inner tori.
-/

open Set Complex Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {t t' N N' : ℕ} {X X' : Set E3} {h : ∀ x : X, FundamentalGroup X x}
  {h' : ∀ x : X', FundamentalGroup X' x} {χ χ' : ℂ → E3} {d d' : E3 → ℂ}

/-- A loop of the torus of a toral level with the class of the fibre winds as the first circle. -/
theorem IsSeifertLevel.winding_eq_fst (hX : IsSeifertLevel t X h) (hT : IsToralPiece X)
    (hχ : IsTorusChart N (frontier X) χ d)
    {b : C(ℂ, frontier X)} (hb : ∀ z, (b z : E3) = χ z)
    (hfib : ∀ x : X, (x : E3) = χ 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = χ (s : ℝ)) ∧ fromPath (qmk l) = h x)
    {y : frontier X} (hy : (y : E3) = χ 0) {x : X} (hx : (x : E3) = χ 0) (l : Path y y)
    (L : Path x x) (hL : ∀ s, (L s : E3) = l s) (hclass : fromPath (qmk L) = h x)
    (f : C(frontier X, Circle)) :
    Multiplicative.toAdd (circleHom f y (fromPath (qmk l))) = (periods b f).1 := by
  obtain ⟨L₁, hL₁, hL₁h⟩ := hfib x hx
  obtain ⟨G, hG, hGper⟩ := (hχ.isLatticeCover hb).exists_lift_periods f
  let B := Canon.manifoldBoundary 3 X
  have hB : ∀ {z : X}, (z : E3) ∈ frontier X → z ∈ B := fun hz => hX.manifoldBoundary_eq.superset hz
  let ι : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let κ : C(B, frontier X) := ⟨fun z => ⟨z.1.1, hX.manifoldBoundary_eq.subset z.2⟩, by fun_prop⟩
  let x₀ : B := ⟨x, hB (by rw [hx]; exact hχ.apply_mem 0)⟩
  obtain rfl : κ x₀ = y := Subtype.ext (hx.trans hy.symm)
  let lb : Path x₀ x₀ :=
    ⟨⟨fun s => ⟨L s, hB (hL s ▸ (l s).2)⟩, by fun_prop⟩, Subtype.ext L.source,
      Subtype.ext L.target⟩
  let lb₁ : Path x₀ x₀ :=
    ⟨⟨fun s => ⟨L₁ s, hB (hL₁ s ▸ hχ.apply_mem _)⟩, by fun_prop⟩, Subtype.ext L₁.source,
      Subtype.ext L₁.target⟩
  have he : fromPath (qmk lb) = fromPath (qmk lb₁) := hT.isPi1Injective x₀ (by
    show FundamentalGroup.map ι x₀ _ = FundamentalGroup.map ι x₀ _
    exact hclass.trans hL₁h.symm)
  have hmap : FundamentalGroup.map κ x₀ (fromPath (qmk lb)) = fromPath (qmk l) :=
    congrArg (fun p => fromPath (qmk p)) (Path.ext (funext fun s => Subtype.ext (hL s)))
  rw [← hmap, he, ← circleHom_comp]
  rw [circleHom_line (f.comp κ) (c := fun z => (⟨⟨χ z,
      hX.polyhedron.isCompact.isClosed.frontier_subset
      (hχ.apply_mem z)⟩, hB (hχ.apply_mem z)⟩ : B)) (G := G)
    (fun z => (hG z).trans (congrArg f (Subtype.ext (hb z)))) hGper 1 0 lb₁
    fun s => Subtype.ext (Subtype.ext (by simp [lb₁, hL₁]))]
  simp

/-- **The shear of the given map.**  In coordinates whose first circles are the fibres, a matching
of toral levels with one torus pulls periods back by a shear. -/
theorem IsSeifertMatched.exists_periods_comp {g : E3 → E3} (hm : IsSeifertMatched X h X' h' g)
    (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h') (hT : IsToralPiece X)
    (hT' : IsToralPiece X') (hχ : IsTorusChart N (frontier X) χ d)
    (hχ' : IsTorusChart N' (frontier X') χ' d')
    (hfib : ∀ x : X, (x : E3) = χ 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = χ (s : ℝ)) ∧ fromPath (qmk l) = h x)
    (hfib' : ∀ x : X', (x : E3) = χ' 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = χ' (s : ℝ)) ∧ fromPath (qmk l) = h' x)
    {b : C(ℂ, frontier X)} {b' : C(ℂ, frontier X')} (hb : ∀ z, (b z : E3) = χ z)
    (hb' : ∀ z, (b' z : E3) = χ' z) :
    let gT : C(frontier X, frontier X') :=
      ⟨hm.bijOn.mapsTo.restrict, hm.continuousOn.mapsToRestrict hm.bijOn.mapsTo⟩
    ∃ j δ : ℤ, IsUnit δ ∧ ∀ f : C(frontier X', Circle), periods b (f.comp gT) =
      ((periods b' f).1, j * (periods b' f).1 + δ * (periods b' f).2) := by
  intro gT
  have hlat := hχ.isLatticeCover hb
  have hlat' := hχ'.isLatticeCover hb'
  have hcl := hX.polyhedron.isCompact.isClosed
  have hcl' := hX'.polyhedron.isCompact.isClosed
  -- the fibre keeps the first number
  have hfst : ∀ f : C(frontier X', Circle), (periods b (f.comp gT)).1 = (periods b' f).1 :=
    fun f => by
    let y : frontier X := ⟨χ 0, hχ.apply_mem 0⟩
    let x : X := ⟨χ 0, hcl.frontier_subset (hχ.apply_mem 0)⟩
    let x' : X' := ⟨g (χ 0), hcl'.frontier_subset (hm.bijOn.mapsTo (hχ.apply_mem 0))⟩
    obtain ⟨L, L', hLL, hLh, hL'h⟩ := hm.fibre x x' (hχ.apply_mem 0) rfl
    let l : Path y y := ⟨⟨fun s => ⟨L s, (hLL s).1⟩, by fun_prop⟩,
      Subtype.ext (congrArg (Subtype.val : X → E3) L.source),
      Subtype.ext (congrArg (Subtype.val : X → E3) L.target)⟩
    rw [← hX.winding_eq_fst hT hχ hb hfib (y := y) rfl (x := x) rfl l L (fun s => rfl) hLh,
      circleHom_comp]
    -- move to the origin of the second chart
    let z : X' := ⟨χ' 0, hcl'.frontier_subset (hχ'.apply_mem 0)⟩
    let w : frontier X' := ⟨χ' 0, hχ'.apply_mem 0⟩
    have : PathConnectedSpace (frontier X') := by
      have hsurj : Function.Surjective b' := hlat'.surjective
      exact hsurj.pathConnectedSpace b'.continuous
    let σ : Path (gT y) w := PathConnectedSpace.somePath _ _
    let κ : C(frontier X', X') :=
      ⟨inclusion hcl'.frontier_subset, continuous_inclusion _⟩
    have hz : fundamentalGroupMulEquivOfPath σ
        (FundamentalGroup.map gT y (fromPath (qmk l))) =
        fromPath (qmk (σ.symm.trans ((l.map gT.continuous).trans σ))) :=
      FundamentalGroup.fundamentalGroupMulEquivOfPath_apply _ _
    rw [← circleHom_mulEquivOfPath f σ, hz]
    refine hX'.winding_eq_fst hT' hχ' hb' hfib' (y := w) rfl (x := z) rfl _
      ((σ.symm.trans ((l.map gT.continuous).trans σ)).map κ.continuous) (fun s => rfl) ?_ f
    have hmap : FundamentalGroup.map κ w (fromPath (qmk (σ.symm.trans
        ((l.map gT.continuous).trans σ)))) = h' z := by
      rw [← hz, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
      rw [show FundamentalGroup.map κ (gT y) (FundamentalGroup.map gT y (fromPath (qmk l))) =
        h' (κ (gT y)) from ?_]
      · exact hX'.isFibreClass.natural _ _ _
      · refine Eq.trans ?_ hL'h
        exact congrArg (fun p => fromPath (qmk p))
          (Path.ext (funext fun s => Subtype.ext (hLL s).2.symm))
    exact hmap
  -- the periods are linear
  obtain ⟨f₁, hf₁⟩ := hlat'.exists_periods_eq (1, 0)
  obtain ⟨f₂, hf₂⟩ := hlat'.exists_periods_eq (0, 1)
  set j := (periods b (f₁.comp gT)).2
  set δ := (periods b (f₂.comp gT)).2
  have hlin : ∀ f : C(frontier X', Circle), periods b (f.comp gT) =
      ((periods b' f).1, j * (periods b' f).1 + δ * (periods b' f).2) := fun f => by
    set e := f / (f₁ ^ (periods b' f).1 * f₂ ^ (periods b' f).2) with he
    have he0 : periods b' e = 0 := by
      rw [he, hlat'.periods_div, hlat'.periods_mul, hlat'.periods_zpow, hlat'.periods_zpow, hf₁,
        hf₂]
      simp
    obtain ⟨ψ, hψ⟩ := hlat'.periods_eq_zero_iff.1 he0
    have h0 : periods b (e.comp gT) = 0 :=
      hlat.periods_eq_zero_iff.2 ⟨ψ.comp gT, fun x => hψ _⟩
    have hdiv : f.comp gT = e.comp gT * ((f₁.comp gT) ^ (periods b' f).1 *
        (f₂.comp gT) ^ (periods b' f).2) := ContinuousMap.ext fun x => by
      simp [he]
    refine Prod.ext (hfst f) ?_
    rw [hdiv, hlat.periods_mul, h0, hlat.periods_mul, hlat.periods_zpow, hlat.periods_zpow]
    simp [j, δ, mul_comm]
  refine ⟨j, δ, ?_, hlin⟩
  -- and onto
  obtain ⟨k, hk⟩ := hlat.exists_periods_eq (0, 1)
  have : CompactSpace (frontier X) := isCompact_iff_compactSpace.1
    (hX.polyhedron.isCompact.of_isClosed_subset isClosed_frontier hcl.frontier_subset)
  let H : frontier X ≃ₜ frontier X' := Continuous.homeoOfEquivCompactToT2
    (f := hm.bijOn.equiv g) gT.continuous
  have hcomp : (k.comp (H.symm : C(frontier X', frontier X))).comp gT = k :=
    ContinuousMap.ext fun x => congrArg k (H.symm_apply_apply x)
  have h1 := hlin (k.comp (H.symm : C(frontier X', frontier X)))
  rw [hcomp, hk, Prod.ext_iff] at h1
  obtain ⟨h1, h2⟩ := h1
  rw [← h1, mul_zero, zero_add] at h2
  exact IsUnit.of_mul_eq_one _ h2.symm

/-- **The shear of the inner tori.**  Matched toral levels split with the same orders have one
bounded shear of the inner tori that carries the periods over the solid tori and, with that of
the matching, the pairs over the outer levels to each other. -/
theorem exists_splitShear {B B' NV NV' : ℕ} {V C V' C' : Set E3} {g : E3 → E3}
    {hV : ∀ x : V, FundamentalGroup V x} {hC : ∀ x : C, FundamentalGroup C x}
    {hV' : ∀ x : V', FundamentalGroup V' x} {hC' : ∀ x : C', FundamentalGroup C' x}
    (hm : IsSeifertMatched X h X' h' g) (hX : IsSeifertLevel t X h)
    (hX' : IsSeifertLevel t' X' h') (hT : IsToralPiece X) (hT' : IsToralPiece X')
    (hs : IsSolidSplit B X h V C hV hC) (hs' : IsSolidSplit B' X' h' V' C' hV' hC')
    {cV cV' : ℂ → E3} {dV dV' : E3 → ℂ}
    (hχ : IsTorusChart N (frontier X) χ d) (hχ' : IsTorusChart N' (frontier X') χ' d')
    (hcV : IsTorusChart NV (frontier V) cV dV) (hcV' : IsTorusChart NV' (frontier V') cV' dV')
    (hfibV : ∀ x : V, (x : E3) = cV 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = cV (s : ℝ)) ∧ fromPath (qmk l) = hV x)
    (hfibC : ∀ x : C, (x : E3) = cV 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = cV (s : ℝ)) ∧ fromPath (qmk l) = hC x)
    (hfibX : ∀ x : C, (x : E3) = χ 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = χ (s : ℝ)) ∧ fromPath (qmk l) = hC x)
    (hfibV' : ∀ x : V', (x : E3) = cV' 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = cV' (s : ℝ)) ∧ fromPath (qmk l) = hV' x)
    (hfibC' : ∀ x : C', (x : E3) = cV' 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = cV' (s : ℝ)) ∧ fromPath (qmk l) = hC' x)
    (hfibX' : ∀ x : C', (x : E3) = χ' 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = χ' (s : ℝ)) ∧ fromPath (qmk l) = hC' x)
    {bV : C(ℂ, frontier V)} {bX : C(ℂ, frontier X)}
    {bV' : C(ℂ, frontier V')} {bX' : C(ℂ, frontier X')}
    (hbV : ∀ z, (bV z : E3) = cV z) (hbX : ∀ z, (bX z : E3) = χ z)
    (hbV' : ∀ z, (bV' z : E3) = cV' z) (hbX' : ∀ z, (bX' z : E3) = χ' z)
    {p q : ℕ} (hpq : Nat.Coprime p q)
    (hordV : ∀ k, k ∈ fibreOrders hV ↔ k ∣ p) (hordC : ∀ k, k ∈ fibreOrders hC ↔ k ∣ q)
    (hordV' : ∀ k, k ∈ fibreOrders hV' ↔ k ∣ p) (hordC' : ∀ k, k ∈ fibreOrders hC' ↔ k ∣ q) :
    let gT : C(frontier X, frontier X') :=
      ⟨hm.bijOn.mapsTo.restrict, hm.continuousOn.mapsToRestrict hm.bijOn.mapsTo⟩
    ∃ j δ k ε : ℤ, IsUnit δ ∧ IsUnit ε ∧
      k.natAbs ≤ iteratedExp 16 (NV + 10) + iteratedExp 16 (NV' + 10) ∧
      (∀ f : C(frontier X', Circle), periods bX (f.comp gT) =
        ((periods bX' f).1, j * (periods bX' f).1 + δ * (periods bX' f).2)) ∧
      (∀ x : ℤ × ℤ, (x.1, k * x.1 + ε * x.2) ∈ sidePeriods bV V ↔ x ∈ sidePeriods bV' V') ∧
      ∀ x y : ℤ × ℤ, ((x.1, k * x.1 + ε * x.2), (y.1, j * y.1 + δ * y.2)) ∈ pairPeriods bV bX C ↔
        (x, y) ∈ pairPeriods bV' bX' C' := by
  intro gT
  obtain ⟨hp, hq, v, a, K, s, s₂, hs1, hs2, hv, hSV, hSX, hiff, hrel⟩ :=
    hs.exists_periods hX hχ hcV hfibV hfibC hfibX hbV hbX hpq hordV hordC
  obtain ⟨-, -, v', a', K', s', s₂', hs1', hs2', hv', hSV', hSX', hiff', hrel'⟩ :=
    hs'.exists_periods hX' hχ' hcV' hfibV' hfibC' hfibX' hbV' hbX' hpq hordV' hordC'
  -- the fibres of the levels at the origins
  have push : ∀ {B : ℕ} {X V C : Set E3} {h : ∀ x : X, FundamentalGroup X x}
      {hV : ∀ x : V, FundamentalGroup V x} {hC : ∀ x : C, FundamentalGroup C x} {χ : ℂ → E3}
      {N : ℕ} {d : E3 → ℂ}, IsSolidSplit B X h V C hV hC → IsTorusChart N (frontier X) χ d →
      (∀ x : C, (x : E3) = χ 0 → ∃ l : Path x x,
        (∀ s : unitInterval, (l s : E3) = χ (s : ℝ)) ∧ fromPath (qmk l) = hC x) →
      ∀ x : X, (x : E3) = χ 0 → ∃ l : Path x x,
        (∀ s : unitInterval, (l s : E3) = χ (s : ℝ)) ∧ fromPath (qmk l) = h x := by
    intro B X V C h hV hC χ N d hs hχ hfibX x hx
    have hxC : (x : E3) ∈ C := hs.level_right.polyhedron.isCompact.isClosed.frontier_subset
      (hs.frontier_right ▸ Or.inl (hx ▸ hχ.apply_mem 0))
    obtain ⟨l, hl, hlh⟩ := hfibX ⟨x, hxC⟩ hx
    let i : C(C, X) := ⟨inclusion hs.subset_right, continuous_inclusion _⟩
    refine ⟨(l.map i.continuous).cast rfl rfl, fun u => hl u, ?_⟩
    have hh := hs.map_right hs.subset_right ⟨x, hxC⟩
    rw [← hlh] at hh
    exact hh
  obtain ⟨j, δ, hδ, hlin⟩ := hm.exists_periods_comp hX hX' hT hT' hχ hχ' (push hs hχ hfibX)
    (push hs' hχ' hfibX') hbX hbX'
  -- the periods over the levels correspond
  have hj : j * (q * p) + δ * a' = a := by
    obtain ⟨f', g', hf', hg', hk⟩ : ((q : ℤ) * p, a') ∈ sidePeriods bX' X' :=
      hSX' ▸ ⟨1, one_smul _ _⟩
    obtain ⟨F, hF⟩ := hm.circle_pullback ⟨X'.domRestrict f', hf'.domRestrict⟩
    have hsub := hX.polyhedron.isCompact.isClosed.frontier_subset
    have hsub' := hX'.polyhedron.isCompact.isClosed.frontier_subset
    have hmem : periods bX (g'.comp gT) ∈ sidePeriods bX X := by
      have hFg : g'.comp gT = F.comp ⟨inclusion hsub, continuous_inclusion hsub⟩ :=
        ContinuousMap.ext fun z =>
          ((hF ⟨z, hsub z.2⟩ ⟨gT z, hsub' (gT z).2⟩ z.2 rfl).trans (hg' _).symm).symm
      exact hFg ▸ periods_comp_inclusion_mem hsub bX F
    rw [hlin, hk, hSX] at hmem
    obtain ⟨i, hi⟩ := hmem
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hi
    obtain rfl : i = 1 := mul_right_cancel₀ (show ((q : ℤ) * p) ≠ 0 by positivity)
      (hi.1.trans (one_mul _).symm)
    linear_combination -hi.2
  obtain ⟨k, ε, hε, hkv, hpair⟩ := exists_twist_of_relations (a := a) (a' := a') (K := K)
    (K' := K') (j := j) (q := (q : ℤ)) (v := v) (v' := v') (p := (p : ℤ)) (by positivity)
    (Nat.isCoprime_iff_coprime.2 hpq) hδ hs1 hs2 hs1' hs2' hrel hrel' hj
  refine ⟨j, δ, k, ε, hδ, hε, ?_, hlin, fun x => ?_, fun x y => ?_⟩
  · calc k.natAbs ≤ k.natAbs * p := Nat.le_mul_of_pos_right _ hp
      _ = (v - ε * v').natAbs := by
        rw [show v - ε * v' = k * p by linear_combination -hkv, Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ v.natAbs + (ε * v').natAbs := Int.natAbs_sub_le _ _
      _ ≤ _ := by
        rw [Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 hε, one_mul]
        exact Nat.add_le_add hv hv'
  · rw [hSV, hSV']
    constructor
    · rintro ⟨i, hi⟩
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hi
      exact ⟨i, Prod.ext hi.1 (mul_left_cancel₀ hε.ne_zero
        (by simp only [Prod.smul_mk, smul_eq_mul]; linear_combination hi.2 + i * hkv - k * hi.1))⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Prod.ext rfl (by
        simp only [Prod.smul_mk, smul_eq_mul]; linear_combination -(i : ℤ) * hkv)⟩
  · rw [hiff, hiff']
    constructor
    · rintro ⟨n, hx, hy, hxy⟩
      dsimp only at hx hy hxy
      refine ⟨n, hx, hy, ?_⟩
      -- the second number is forced
      have h1 := hpair n x.2 (s₂' * (K' * n - s' * x.2))
        (by linear_combination (K' * n - s' * x.2) * Int.isUnit_mul_self hs2')
      rw [hx, hy] at hxy
      have h2 : y.2 = s₂' * (K' * n - s' * x.2) :=
        mul_left_cancel₀ hδ.ne_zero (mul_left_cancel₀ hs2.ne_zero (by linear_combination hxy - h1))
      rw [h2]
      linear_combination (K' * n - s' * x.2) * Int.isUnit_mul_self hs2'
    · rintro ⟨n, hx, hy, hxy⟩
      refine ⟨n, hx, hy, ?_⟩
      dsimp only
      rw [hx, hy]
      exact hpair n x.2 y.2 hxy

end LowDimensionalTopology.Tower

end
