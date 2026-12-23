/-
Schubert varieties in the lattice model.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.SemiInfinite
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.ArcGenerators
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Cartan

/-!
# Schubert varieties

The orbits of `t^ν` under arcs, for dominant `ν ≤ μ`, form the closure of the orbit of `t^μ`,
which is also the closure of `N(k⟦t⟧) t^μ`.  A semi-infinite orbit meets this closure exactly
when the closure contains its translation.

## Main definitions

* `HopfAlgebra.CellDatum.arcCell`: the loops in `G(k⟦t⟧) t^μ G(k⟦t⟧)`.
* `HopfAlgebra.CellDatum.unipotentCell`: the loops in `N(k⟦t⟧) t^μ G(k⟦t⟧)`.
* `HopfAlgebra.CellDatum.schubertUnion`: the union of the orbits of dominant `ν ≤ μ`.

## Main results

* `HopfAlgebra.WeightRep.schubertUnion_subset`: closed sets with the orbit contain the union.
* `HopfAlgebra.WeightRep.exists_closure_points_unipotentCell`: the union is the closure of
  `N(k⟦t⟧) t^μ`.
* `HopfAlgebra.WeightRep.isIndClosed_schubertUnion`: the union is closed.
* `HopfAlgebra.WeightRep.arcCell_eq_diff`: an orbit is open in its closure.
* `HopfAlgebra.WeightRep.tpow_mem_schubertUnion`: a semi-infinite orbit meeting the closure has
  its translation there.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries Grassmannian

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- The loops in `G(k⟦t⟧) t^μ G(k⟦t⟧)`. -/
def arcCell (μ : Y) : Set (LoopGroup k H k) :=
  {g | ∃ h ∈ (ArcGroup.toLoopGroup k H k).range, ∃ c ∈ (ArcGroup.toLoopGroup k H k).range,
    g = h * D.tpow (ofAdd μ) * c}

/-- The loops in `N(k⟦t⟧) t^μ G(k⟦t⟧)`. -/
def unipotentCell (μ : Y) : Set (LoopGroup k H k) :=
  {g | ∃ u ∈ D.unipotentGE b 0, ∃ c ∈ (ArcGroup.toLoopGroup k H k).range,
    g = u * D.tpow (ofAdd μ) * c}

/-- The union of the orbits of the dominant coweights below `μ`. -/
def schubertUnion (μ : Y) : Set (LoopGroup k H k) :=
  {g | ∃ ν, b.IsDominantCoweight ν ∧ μ - ν ∈ b.corootCone ∧ g ∈ D.arcCell ν}

/-- Translations lie in their orbits. -/
theorem tpow_mem_arcCell (μ : Y) : D.tpow (ofAdd μ) ∈ D.arcCell μ :=
  ⟨1, one_mem _, 1, one_mem _, by simp⟩

/-- Orbits are stable under arcs on the right. -/
theorem mul_mem_arcCell {μ : Y} {g c : LoopGroup k H k} (hg : g ∈ D.arcCell μ)
    (hc : c ∈ (ArcGroup.toLoopGroup k H k).range) : g * c ∈ D.arcCell μ := by
  obtain ⟨h, hh, c', hc', rfl⟩ := hg
  exact ⟨h, hh, c' * c, mul_mem hc' hc, by group⟩

/-- The integral points of `N` are arcs. -/
theorem unipotentGE_zero_le_range :
    D.unipotentGE b 0 ≤ (ArcGroup.toLoopGroup k H k).range := by
  rw [unipotentGE, Subgroup.closure_le]
  rintro _ ⟨i, -, r, hr, rfl⟩
  exact D.loopRoot_le_range (by simp) (D.x_mem_loopRoot hr)

/-- The orbit of `N(k⟦t⟧)` lies in the orbit of the arcs. -/
theorem unipotentCell_subset_arcCell (μ : Y) : D.unipotentCell b μ ⊆ D.arcCell μ :=
  fun _ ⟨u, hu, c, hc, he⟩ => ⟨u, D.unipotentGE_zero_le_range b hu, c, hc, he⟩

/-- The orbit of `N(k⟦t⟧)` lies in the semi-infinite orbit. -/
theorem unipotentCell_subset_semiOrbit (μ : Y) : D.unipotentCell b μ ⊆ D.semiOrbit b μ :=
  fun _ ⟨u, hu, c, hc, he⟩ => ⟨u, D.unipotentGE_le_loopUnipotent b 0 hu, c, hc, he⟩

/-- The union of the orbits below `μ` is stable under arcs on the left. -/
theorem mul_mem_schubertUnion {μ : Y} {h g : LoopGroup k H k}
    (hh : h ∈ (ArcGroup.toLoopGroup k H k).range) (hg : g ∈ D.schubertUnion b μ) :
    h * g ∈ D.schubertUnion b μ := by
  obtain ⟨ν, hν, hle, h', hh', c, hc, rfl⟩ := hg
  exact ⟨ν, hν, hle, h * h', mul_mem hh hh', c, hc, by group⟩

variable [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]

omit [Module.Finite ℤ X] in
/-- A loop lies in one orbit of a dominant coweight. -/
theorem arcCell_unique (hsurj : Function.Surjective D.torus) {g : LoopGroup k H k} {μ ν : Y}
    (hμ : b.IsDominantCoweight μ) (hν : b.IsDominantCoweight ν) (h : g ∈ D.arcCell μ)
    (h' : g ∈ D.arcCell ν) : μ = ν := by
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ := h
  obtain ⟨_, ⟨a', rfl⟩, _, ⟨c', rfl⟩, he⟩ := h'
  refine D.cartan_unique b hsurj hν hμ (g := a⁻¹ * a') (g' := c' * c⁻¹) ?_
  rw [map_mul, map_mul, map_inv, map_inv]
  calc D.tpow (ofAdd μ) = (ArcGroup.toLoopGroup k H k a)⁻¹ *
        (ArcGroup.toLoopGroup k H k a * D.tpow (ofAdd μ) * ArcGroup.toLoopGroup k H k c) *
          (ArcGroup.toLoopGroup k H k c)⁻¹ := by group
    _ = _ := by rw [he]; group

end HopfAlgebra.CellDatum

namespace HopfAlgebra.WeightRep

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  (b : D.P.Base) [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X]

omit [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X] in
/-- An orbit of the arcs lies in a band. -/
theorem exists_arcCell_subset_band (μ : Y) :
    ∃ N, D.arcCell μ ⊆ V.band N (V.degree (D.tpow (ofAdd μ))) := by
  obtain ⟨N, hN⟩ := V.exists_inBand (D.tpow (ofAdd μ))
  refine ⟨N, fun g ⟨h, hh, c, hc, he⟩ => ?_⟩
  have hlat : V.lattice g = V.lattice (h * D.tpow (ofAdd μ)) :=
    V.lattice_eq_iff.2
      (by rw [he, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact inv_mem hc)
  obtain ⟨h1, h2⟩ := V.mul_mem_band hh (⟨hN, rfl⟩ : D.tpow (ofAdd μ) ∈ V.band N _)
  exact ⟨hlat ▸ h1, by rw [V.degree_eq_of_lattice_eq hlat, h2]⟩

include b in
/-- An ind-closed set containing the orbit of `μ` contains the orbit of a dominant coweight a
positive coroot below. -/
theorem arcCell_sub_coroot_subset {Z : Set (LoopGroup k H k)} (hZ : V.IsIndClosed Z) {x : Y}
    (hx : D.arcCell x ⊆ Z) {i : ι} (hi : 1 ≤ D.P.root' i x) :
    D.arcCell (x - D.P.coroot i) ⊆ Z := by
  rintro g ⟨h, hh, c, hc, rfl⟩
  refine hZ.1 _ ?_ c hc
  obtain ⟨d, hd⟩ := D.exists_curve i
  set e := D.P.root' i x - 1 with he
  set γ : (Fin 1 → k) → LoopGroup k H k :=
    fun a => h * D.x (D.opp i) (HahnSeries.single (-e) (d * a 0)) with hγ
  obtain ⟨M, hM⟩ := V.exists_isPolyCurve (D.opp i) (-e) (-d) h⁻¹
  have hfam : V.IsPolyFamily M fun a => (γ a)⁻¹ := by
    convert hM.family V (0 : Fin 1) using 1
    funext a
    rw [hγ, mul_inv_rev, D.x_inv, ← HahnSeries.single_neg, neg_mul]
  have hdeg : ∀ a, V.degree (γ a * D.tpow (ofAdd (x - D.P.coroot i))) =
      V.degree (D.tpow (ofAdd (x - D.P.coroot i))) := fun a => by
    simp [hγ, degree_mul, degree_x, V.degree_eq_zero_of_mem_range hh]
  have hcl := hZ.isClosed_preimage V b hfam _ hdeg
  have hsub : (Set.univ : Set (Fin 1 → k)) ⊆
      {a | γ a * D.tpow (ofAdd (x - D.P.coroot i)) ∈ Z} ∪
        {a | MvPolynomial.eval a (MvPolynomial.X 0) = 0} := by
    intro a _
    by_cases ha : a 0 = 0
    · exact Or.inr (by simpa using ha)
    · refine Or.inl ?_
      have h1 := hd x e (by omega) (a 0)⁻¹ (inv_ne_zero ha)
      rw [inv_inv, show (D.P.root' i x - e) • D.P.coroot i = D.P.coroot i by
        rw [he, sub_sub_cancel, one_smul]] at h1
      refine hZ.mem_of_lattice_eq V (g := h * D.x i (HahnSeries.single e (a 0)⁻¹) *
        D.tpow (ofAdd x)) (hx ⟨_, mul_mem hh (D.loopRoot_le_range (by omega)
          (D.single_mem_loopRoot i e _)), 1, one_mem _, (mul_one _).symm⟩) ?_
      refine (V.lattice_eq_iff.2 ?_).symm
      simp only [hγ, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h1 ⊢
      exact h1
  rcases isPreirreducible_iff_isClosed_union_isClosed.1
      AffineVariety.isIrreducible_univ.2 _ _ hcl (AffineVariety.isClosed_setOf_eval_eq_zero _)
      hsub with h1 | h1
  · have h0 := h1 (Set.mem_univ (0 : Fin 1 → k))
    simpa [hγ, D.x_zero] using h0
  · exact absurd (h1 (Set.mem_univ (fun _ => (1 : k)))) (by simp)

/-- An ind-closed set containing the orbit of `μ` contains the orbits of the dominant coweights
below. -/
theorem schubertUnion_subset {Z : Set (LoopGroup k H k)} (hZ : V.IsIndClosed Z) {μ : Y}
    (hμ : b.IsDominantCoweight μ) (h : D.arcCell μ ⊆ Z) : D.schubertUnion b μ ⊆ Z := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : Module.IsReflexive ℤ Y := .of_isPerfPair D.P.flip.toLinearMap
  have : D.P.flip.IsReduced := RootPairing.instFlipIsReduced D.P
  obtain ⟨r, hr⟩ := b.flip.exists_forall_root'_pos
  suffices key : ∀ m : ℕ, ∀ ν, b.IsDominantCoweight ν → μ - ν ∈ b.corootCone →
      D.P.toLinearMap r (μ - ν) ≤ m → D.arcCell ν ⊆ Z by
    rintro g ⟨ν, hν, hle, hg⟩
    exact key _ ν hν hle (Int.self_le_toNat _) hg
  have hpos : ∀ v ∈ b.corootCone, 0 ≤ D.P.toLinearMap r v := fun v hv => by
    induction hv using AddSubmonoid.closure_induction with
    | mem v h =>
      obtain ⟨j, hj, rfl⟩ := h
      exact (hr j (b.flip_isPos (b.isPos_of_mem_support hj))).le
    | zero => simp
    | add v w _ _ hv hw => rw [map_add]; exact add_nonneg hv hw
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ν hν hle hm
    by_cases hne : ν = μ
    · rwa [hne]
    obtain ⟨i, hi, h2, hdom, hle'⟩ := b.exists_isPos_add_coroot_isDominant hμ hν hle hne
    have hlt : 0 < D.P.toLinearMap r (D.P.coroot i) := hr i (b.flip_isPos hi)
    have hm' := hpos _ hle'
    have hsplit : D.P.toLinearMap r (μ - ν) =
        D.P.toLinearMap r (μ - (ν + D.P.coroot i)) + D.P.toLinearMap r (D.P.coroot i) := by
      rw [← map_add]
      congr 1
      abel
    have h1 := ih (m - 1) (by omega) _ hdom hle' (by omega)
    have h3 := V.arcCell_sub_coroot_subset b hZ h1 (i := i) (by omega)
    rwa [add_sub_cancel_right] at h3

omit [NeZero (2 : k)] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] [IsAlgClosed k]
  [NeZero n] in
/-- The Plücker points of the images of a set. -/
theorem point_mem_points {N d : ℕ} [Nonempty (Fin d → Fin n × Fin (2 * N))]
    {S : Set (LoopGroup k H k)} {g : LoopGroup k H k} (hg : g ∈ S) :
    V.point N d g ∈ V.points N d S :=
  ⟨_, ⟨g, hg, rfl⟩, rfl⟩

/-- The generators of the arcs carry `N(k⟦t⟧) t^μ` into every ind-closed set that contains it. -/
theorem mul_unipotentCell_subset {μ : Y} (hμ : b.IsDominantCoweight μ)
    {C : Set (LoopGroup k H k)} (hC : V.IsIndClosed C) (hcell : D.unipotentCell b μ ⊆ C)
    {h : LoopGroup k H k} (hh : h ∈ (D.torusArcs : Set (LoopGroup k H k)) ∪
      {g | ∃ i, (b.IsPos i ∨ ∃ j ∈ b.support, i = D.opp j) ∧
        ∃ r ∈ degreeGE (k := k) 0, D.x i r = g}) :
    ∀ g ∈ D.unipotentCell b μ, h * g ∈ C := by
  rintro _ ⟨u, hu, c, hc, rfl⟩
  rcases hh with ⟨t, ht, rfl⟩ | ⟨i, hi | ⟨j, hj, rfl⟩, r, hr, rfl⟩
  · have htr : D.tor t ∈ (ArcGroup.toLoopGroup k H k).range := D.torusArcs_le_range ⟨t, ht, rfl⟩
    refine hcell ⟨D.tor t * u * (D.tor t)⁻¹, D.mem_unipotentGE_zero_of_mem_range b
      (D.torusLoops_loopUnipotent b ⟨t, rfl⟩ (D.unipotentGE_le_loopUnipotent b 0 hu))
      (mul_mem (mul_mem htr (D.unipotentGE_zero_le_range b hu)) (inv_mem htr)),
      D.tor t * c, mul_mem htr hc, ?_⟩
    have hcomm : D.tor t * D.tpow (ofAdd μ) = D.tpow (ofAdd μ) * D.tor t := D.tor_comm _ _
    calc D.tor t * (u * D.tpow (ofAdd μ) * c)
        = D.tor t * u * (D.tor t)⁻¹ * (D.tor t * D.tpow (ofAdd μ)) * c := by group
      _ = _ := by rw [hcomm]; group
  · exact hcell ⟨_, mul_mem (D.x_mem_unipotentGE b hi (by simpa using hr)) hu, c, hc, by group⟩
  -- a negative simple root point, by continuity in the constant term of the simple parameter
  rw [show D.x (D.opp j) r * (u * D.tpow (ofAdd μ) * c) =
    D.x (D.opp j) r * u * D.tpow (ofAdd μ) * c by group]
  refine hC.1 _ ?_ c hc
  obtain ⟨s, hs, v, hv, rfl⟩ := D.exists_split_simple b hj hu
  set γ : (Fin 1 → k) → LoopGroup k H k := fun a =>
    D.x (D.opp j) r * D.x j (HahnSeries.single 0 (a 0)) * (D.x j s * v) with hγ
  obtain ⟨M₁, hM₁⟩ := V.exists_isPolyFamily_const (τ := Fin 1) (D.x j s * v)⁻¹
  obtain ⟨M₂, hM₂⟩ := V.exists_isPolyCurve j 0 (-1) (D.x (D.opp j) r)⁻¹
  have hfam : V.IsPolyFamily (M₁ + M₂) fun a => (γ a)⁻¹ := by
    convert hM₁.mul V (hM₂.family V (0 : Fin 1)) using 1
    funext a
    rw [hγ, neg_one_mul, HahnSeries.single_neg, ← D.x_inv]
    group
  have hdeg : ∀ a, V.degree (γ a * D.tpow (ofAdd μ)) =
      V.degree (D.x j s * v) + V.degree (D.tpow (ofAdd μ)) := fun a => by
    simp [hγ, degree_mul, degree_x]
  have hcl := hC.isClosed_preimage V b hfam _ hdeg
  have hsub : (Set.univ : Set (Fin 1 → k)) ⊆ {a | γ a * D.tpow (ofAdd μ) ∈ C} ∪
      {a | MvPolynomial.eval a
        (1 + MvPolynomial.C (r.coeff 0) * (MvPolynomial.X 0 + MvPolynomial.C (s.coeff 0))) =
            0} := by
    intro a _
    by_cases ha : 1 + r.coeff 0 * (a 0 + s.coeff 0) = 0
    · exact Or.inr (by simpa using ha)
    · refine Or.inl ?_
      obtain ⟨u', hu', c', hc', he⟩ := D.x_opp_mul_tpow b hj hμ hr
        (add_mem (single_mem_degreeGE 0 (a 0)) hs) hv (by simpa using ha)
      refine hcell ⟨u', hu', c', hc', ?_⟩
      rw [← he, D.x_add]
      simp only [hγ, mul_assoc]
  rcases isPreirreducible_iff_isClosed_union_isClosed.1
      AffineVariety.isIrreducible_univ.2 _ _ hcl (AffineVariety.isClosed_setOf_eval_eq_zero _)
      hsub with h | h
  · simpa [hγ, D.x_zero, mul_assoc] using h (Set.mem_univ (0 : Fin 1 → k))
  · exfalso
    have h0 := h (Set.mem_univ (fun _ => -s.coeff 0 : Fin 1 → k))
    simp at h0

/-- The union of the orbits below `μ` is closed, and it is the closure of `N(k⟦t⟧) t^μ` in all
large windows. -/
theorem exists_closure_points_unipotentCell (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) :
    ∃ N₀ : ℕ, D.schubertUnion b μ ⊆ V.band N₀ (V.degree (D.tpow (ofAdd μ))) ∧
      D.schubertUnion b μ ⊆ D.semiOrbitLE b μ ∧
      V.IsClosedSet (D.schubertUnion b μ) ∧
      ∀ N d : ℕ, N₀ ≤ N → (d : ℤ) = n * N + V.degree (D.tpow (ofAdd μ)) →
        ∀ [Nonempty (Fin d → Fin n × Fin (2 * N))],
          closure (V.point N d '' D.unipotentCell b μ) = V.points N d (D.schubertUnion b μ) := by
  classical
  set e := V.degree (D.tpow (ofAdd μ)) with he
  obtain ⟨N₀, hN₀⟩ := V.exists_arcCell_subset_band μ
  obtain ⟨N₁, e₁, hm₁, hc₁⟩ := (V.isIndClosed_semiOrbitLE b hsurj μ).2 N₀ e
  have htA : D.tpow (ofAdd μ) ∈ D.semiOrbitLE b μ ∩ V.band N₀ e :=
    ⟨⟨μ, by simp, 1, one_mem _, 1, one_mem _, by simp⟩, hN₀ (D.tpow_mem_arcCell μ)⟩
  have he₁ : e₁ = e := (hm₁ _ htA).2.symm
  have main : ∀ N d : ℕ, N₀ + N₁ + 1 ≤ N → (d : ℤ) = n * N + e →
      ∀ [Nonempty (Fin d → Fin n × Fin (2 * N))],
        D.schubertUnion b μ ⊆ V.band N₀ e ∧ D.schubertUnion b μ ⊆ D.semiOrbitLE b μ ∧
          V.IsClosedSet (D.schubertUnion b μ) ∧
          closure (V.point N d '' D.unipotentCell b μ) = V.points N d (D.schubertUnion b μ) := by
    intro N d hN hd _
    set A := D.semiOrbitLE b μ ∩ V.band N₀ e
    set P := V.point N d '' D.unipotentCell b μ
    have hPA : closure P ⊆ V.points N d A := by
      refine closure_minimal ?_ (hc₁ N d (by omega) (he₁ ▸ hd))
      rintro _ ⟨g, hg, rfl⟩
      exact V.point_mem_points ⟨⟨μ, by simp, D.unipotentCell_subset_semiOrbit b μ hg⟩,
        hN₀ (D.unipotentCell_subset_arcCell b μ hg)⟩
    set C := {g | g ∈ V.band N₀ e ∧ V.point N d g ∈ closure P} with hC
    have hcellC : D.unipotentCell b μ ⊆ C := fun g hg =>
      ⟨hN₀ (D.unipotentCell_subset_arcCell b μ hg), subset_closure ⟨g, hg, rfl⟩⟩
    have hCpts : V.points N d C = closure P := by
      ext p
      rw [points_eq_image]
      refine ⟨fun ⟨g, hg, hgp⟩ => hgp ▸ hg.2, fun hp => ?_⟩
      have h := hPA hp
      rw [points_eq_image] at h
      obtain ⟨g, hg, rfl⟩ := h
      exact ⟨g, ⟨hg.2, hp⟩, rfl⟩
    have hclosedC : IsClosed (V.points N d C) := hCpts ▸ isClosed_closure
    have hCset : V.IsClosedSet C :=
      V.isClosedSet_of_isClosed_points b (fun g hg => hg.1) (by omega) hd hclosedC
    have hCind : V.IsIndClosed C := by
      refine ⟨fun g hg c hc => ?_, fun N' e' => hCset.inter_band V b N' e'⟩
      have hlat : V.lattice (g * c) = V.lattice g :=
        V.lattice_eq_iff.2
          (by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact inv_mem hc)
      refine ⟨⟨hlat ▸ hg.1.1, (V.degree_eq_of_lattice_eq hlat).trans hg.1.2⟩, ?_⟩
      rw [point, hlat]
      exact hg.2
    -- `C` lies in the union of the semi-infinite orbits below `μ`
    have hCA : C ⊆ D.semiOrbitLE b μ := by
      intro g hg
      have h := hPA hg.2
      rw [points_eq_image] at h
      obtain ⟨a, ha, hap⟩ := h
      exact (V.isIndClosed_semiOrbitLE b hsurj μ).mem_of_lattice_eq V ha.1
        (V.point_inj b (show N₀ ≤ N by omega) hd ha.2 hg.1 hap)
    -- `C` is stable under arcs
    have hext : ∀ h ∈ (ArcGroup.toLoopGroup k H k).range,
        (∀ g ∈ D.unipotentCell b μ, h * g ∈ C) → ∀ g ∈ C, h * g ∈ C := by
      intro h hh hcell g hg
      have hcl := V.isClosed_points_left b (S := C) (fun g hg => hg.1) (show N₀ ≤ N by omega) hd
        hclosedC hh (Z := closure P) isClosed_closure
      have hsub : P ⊆ V.points N d {g | g ∈ C ∧ V.point N d (h * g) ∈ closure P} := by
        rintro _ ⟨g, hg, rfl⟩
        exact V.point_mem_points ⟨hcellC hg, (hcell g hg).2⟩
      have h1 := closure_minimal hsub hcl hg.2
      rw [points_eq_image] at h1
      obtain ⟨g', ⟨hg'C, hg'⟩, hg'p⟩ := h1
      have hlat := V.point_inj b (show N₀ ≤ N by omega) hd hg'C.1 hg.1 hg'p
      refine ⟨V.mul_mem_band hh hg.1, ?_⟩
      rw [point, lattice_mul, ← hlat, ← lattice_mul]
      exact hg'
    have hleft : ∀ h ∈ (ArcGroup.toLoopGroup k H k).range, ∀ g ∈ C, h * g ∈ C := by
      intro h hh
      rw [D.range_eq_closure b] at hh
      induction hh using Subgroup.closure_induction'' with
      | one => exact fun g hg => by rwa [one_mul]
      | mul h h' _ _ ih ih' => exact fun g hg => by rw [mul_assoc]; exact ih _ (ih' g hg)
      | mem h hh =>
        refine hext h (by rw [D.range_eq_closure b]; exact Subgroup.subset_closure hh) ?_
        exact V.mul_unipotentCell_subset b hμ hCind hcellC hh
      | inv_mem h hh =>
        refine hext h⁻¹
            (by rw [D.range_eq_closure b]; exact inv_mem (Subgroup.subset_closure hh)) ?_
        refine V.mul_unipotentCell_subset b hμ hCind hcellC ?_
        rcases hh with hh | ⟨i, hi, r, hr, rfl⟩
        · exact Or.inl (inv_mem hh)
        · exact Or.inr ⟨i, hi, -r, neg_mem hr, (D.x_inv i r).symm⟩
    have harc : D.arcCell μ ⊆ C := by
      rintro g ⟨h, hh, c, hc, rfl⟩
      exact hCind.1 _ (hleft h hh _ (hcellC ⟨1, one_mem _, 1, one_mem _, by simp⟩)) c hc
    have hle : D.schubertUnion b μ ⊆ C := V.schubertUnion_subset b hCind hμ harc
    have hge : C ⊆ D.schubertUnion b μ := by
      intro g hg
      obtain ⟨ν, hν, a, a', hga⟩ := D.exists_cartan b g
      have h1 : D.tpow (ofAdd ν) ∈ C := by
        have h2 := hCind.1 _ (hleft _ (inv_mem ⟨a, rfl⟩) g hg) _ (inv_mem ⟨a', rfl⟩)
        convert h2 using 1
        rw [hga]
        group
      obtain ⟨η, hη, hην⟩ := hCA h1
      rw [D.semiOrbit_unique b hsurj (y := η) (z := ν) hην
        ⟨1, one_mem _, 1, one_mem _, by simp⟩] at hη
      exact ⟨ν, hν, hη, _, ⟨a, rfl⟩, _, ⟨a', rfl⟩, hga⟩
    rw [Set.Subset.antisymm hle hge]
    exact ⟨fun g hg => hg.1, hCA, hCset, hCpts.symm⟩
  have hdex : ∀ N, N₀ ≤ N → ∃ d : ℕ, (d : ℤ) = n * N + e := fun N hN =>
    ⟨_, V.finrank_window_lattice b ((hN₀ (D.tpow_mem_arcCell μ)).1.mono hN)⟩
  obtain ⟨d₀, hd₀⟩ := hdex (N₀ + N₁ + 1) (by omega)
  have : NeZero (2 * (N₀ + N₁ + 1)) := ⟨by omega⟩
  have : Nonempty (Fin d₀ → Fin n × Fin (2 * (N₀ + N₁ + 1))) := ⟨fun _ => (0, 0)⟩
  obtain ⟨hband, hle, hset, -⟩ := main _ d₀ le_rfl hd₀
  exact ⟨N₀ + N₁ + 1, fun g hg => V.band_mono (by omega) e (hband hg), hle, hset,
    fun N d hN hd _ => (main N d hN hd).2.2.2⟩

/-- The union of the orbits below a dominant coweight is ind-closed. -/
theorem isIndClosed_schubertUnion (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) : V.IsIndClosed (D.schubertUnion b μ) := by
  obtain ⟨N₀, -, -, hset, -⟩ := V.exists_closure_points_unipotentCell b hsurj hμ
  exact ⟨fun g ⟨ν, hν, hle, hg⟩ c hc => ⟨ν, hν, hle, D.mul_mem_arcCell hg hc⟩,
    fun N e => hset.inter_band V b N e⟩

/-- An orbit is open in its closure: the rest is closed. -/
theorem arcCell_eq_diff (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) :
    ∃ Z, V.IsIndClosed Z ∧ D.arcCell μ = D.schubertUnion b μ \ Z := by
  classical
  have hfin : {ν | b.IsDominantCoweight ν ∧ μ - ν ∈ b.corootCone ∧ ν ≠ μ}.Finite :=
    (b.finite_saturation μ).subset fun ν hν => b.mem_saturation_of_isDominant hν.1 hν.2.1
  set S := hfin.toFinset with hS
  refine ⟨⋃ ν ∈ S, D.schubertUnion b ν, V.isIndClosed_biUnion S _ fun ν hν =>
    V.isIndClosed_schubertUnion b hsurj ((Set.Finite.mem_toFinset _).1 hν).1, ?_⟩
  ext g
  constructor
  · refine fun hg => ⟨⟨μ, hμ, by simp, hg⟩, fun h => ?_⟩
    obtain ⟨ν, hν, η, hη, hle, hg'⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨-, hνμ, hne⟩ := (Set.Finite.mem_toFinset _).1 hν
    rw [← D.arcCell_unique b hsurj hμ hη hg hg', ← neg_sub μ ν] at hle
    exact hne (sub_eq_zero.1 (b.eq_zero_of_mem_corootCone hνμ hle)).symm
  · rintro ⟨⟨ν, hν, hle, hg⟩, hne⟩
    by_cases h : ν = μ
    · rwa [← h]
    · exact (hne (Set.mem_iUnion₂.2 ⟨ν, (Set.Finite.mem_toFinset _).2 ⟨hν, hle, h⟩,
        ν, hν, by simp, hg⟩)).elim

include V in
/-- If a semi-infinite orbit meets the closure of an orbit, its translation is there. -/
theorem tpow_mem_schubertUnion (hsurj : Function.Surjective D.torus) {μ η : Y}
    (hμ : b.IsDominantCoweight μ) {g : LoopGroup k H k} (hg : g ∈ D.semiOrbit b η)
    (hgμ : g ∈ D.schubertUnion b μ) : D.tpow (ofAdd η) ∈ D.schubertUnion b μ := by
  classical
  have hind := V.isIndClosed_schubertUnion b hsurj hμ
  obtain ⟨u, hu, hlat⟩ := V.exists_lattice_eq_of_mem_semiOrbit b hg
  have hu0 := hind.mem_of_lattice_eq V hgμ hlat
  obtain ⟨N₀, -, -, ⟨N₁, e, hmem, hcl⟩, -⟩ := V.exists_closure_points_unipotentCell b hsurj hμ
  set N := N₁ + 1
  have hband : InBand N (V.lattice (u * D.tpow (ofAdd η))) := (hmem _ hu0).1.mono (by omega)
  set d := Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸
    bandWindow N (V.lattice (u * D.tpow (ofAdd η)))) with hdd
  have hd : (d : ℤ) = n * N + e := by
    have h := V.finrank_window_lattice b hband
    rwa [(hmem _ hu0).2, ← hdd] at h
  have : NeZero (2 * N) := ⟨by omega⟩
  have : Nonempty (Fin d → Fin n × Fin (2 * N)) := ⟨fun _ => (0, 0)⟩
  have hlim := V.tpow_mem_of_isClosed b (hcl N d (by omega) hd) hu hband
    (by rw [(hmem _ hu0).2]; exact hd) fun s => V.point_mem_points
      (D.mul_mem_schubertUnion b
        (D.torusArcs_le_range ⟨_, fun _ => algebraMap_mem_degreeGE _, rfl⟩) hu0)
  have hyband : D.tpow (ofAdd η) ∈ V.band N e := by
    refine ⟨?_, ?_⟩
    · rw [lattice_tpow]
      exact inBand_monomial (V.exps_bound_of_inBand b hu hband)
    · rw [← (hmem _ hu0).2, degree_mul, V.degree_loopUnipotent b hu, zero_add]
  rw [points_eq_image] at hlim
  obtain ⟨g', hg', he⟩ := hlim
  exact hind.mem_of_lattice_eq V hg' (V.point_inj b le_rfl hd
    ⟨(hmem g' hg').1.mono (by omega), (hmem g' hg').2⟩ hyband he)

end HopfAlgebra.WeightRep
