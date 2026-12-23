/-
The potential of a chain between the two lines.
-/
import Canon.Bridge.Proofs.AnnulusLemma.LineSetting
import Canon.Bridge.Proofs.TorusTheorem.Homology.Exact
import Canon.Lemmas.Manifold3.AnnulusLemma.LineChain

/-!
# The potential between two lines

In a line setting the chains of edges along the line of the band and along the path differ, modulo
the powers of the translation `δ ^ k`, by the boundary of a chain of triangles, while no multiple
of the line of the band does. The chain of triangles is the jump of a potential on the lifted
tetrahedra off the boundary.

## Main definitions

* `AnnulusLemma.IsLineJump`: a potential with such a jump.

## Main results

* `AnnulusLemma.IsLineSetting.exists_isLineJump`: there is one.
-/

open Set Topology Geometry Filter Finsupp
open Canon (manifoldBoundary)
open scoped Manifold Classical

noncomputable section

namespace AnnulusLemma

open TorusTheorem (IsLiftedPiece LiftedCell Incidence carrier cellCofaces cellFace deckLoopEquiv)
open Canon.SphereTheorem (liftedFaces outside)

attribute [local instance] TorusTheorem.pointOrder

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  {η : Circle × ℝ → M} {L : C(ℝ × ℝ, T)} {δ : Canon.deckTransformations p} {k : ℤ}
  {R Rp D : Set M} {y₀ : T} {γ : Path y₀ ((δ ^ k) • y₀)}
  (hS : IsLineSetting p K ρ coord η L δ k R Rp D γ)

namespace IsLineSetting

/-- The class of the translation of the strip. -/
abbrev coreElement : FundamentalGroup M (p (L 0)) :=
  hS.piece.universal.deckLoop (L 0) δ

/-- The subgroup of the translations that keep both lines. -/
abbrev lineGroup : Subgroup (FundamentalGroup M (p (L 0))) :=
  Subgroup.zpowers (hS.coreElement ^ k)

/-- The incidence system of the setting. -/
abbrev system :
    Incidence (FundamentalGroup M (p (L 0))) (Canon.Piece (p (L 0)) (manifoldBoundary 3 M)) :=
  hS.piece.incidence (L 0)

include hS

omit [FiniteDimensional ℝ E] in
/-- The powers of the class are the classes of the powers. -/
theorem deckLoop_zpow (n : ℤ) : hS.piece.universal.deckLoop (L 0) (δ ^ n) = hS.coreElement ^ n := by
  have := TorusTheorem.locallyPathConnectedSpace_cover hS.piece
  exact map_zpow (deckLoopEquiv hS.piece.universal (L 0)) δ n

/-- The powers of the class move the cells as the powers of the translation. -/
theorem zpow_smul_val {j : ℕ} (n : ℤ) (x : LiftedCell p K ρ j) :
    ((hS.system.action j).smul (hS.coreElement ^ n) x : LiftedCell p K ρ j).1 =
      x.1.image ((δ ^ n) • ·) := by
  have := TorusTheorem.locallyPathConnectedSpace_cover hS.piece
  show x.1.image (((deckLoopEquiv hS.piece.universal (L 0)).symm _) • ·) = _
  rw [← hS.deckLoop_zpow, ← TorusTheorem.deckLoopEquiv_apply, MulEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
/-- The powers of the translation move the strip along. -/
theorem zpow_deck (n : ℤ) : ∀ z, (δ ^ n) • L z = L (z.1 + n * (2 * Real.pi), z.2) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    intro z
    rw [zpow_add_one, mul_smul, hS.deck, ih]
    congr 2
    push_cast; ring
  | pred n ih =>
    intro z
    have hinv : δ⁻¹ • L z = L (z.1 - 2 * Real.pi, z.2) := by
      rw [inv_smul_eq_iff, hS.deck]; simp
    rw [zpow_sub_one, mul_smul, hinv, ih]
    congr 2
    push_cast; ring

omit [FiniteDimensional ℝ E] in
/-- The class has infinite order. -/
theorem eq_zero_of_zpow_eq_one {n : ℤ} (h : hS.coreElement ^ n = 1) : n = 0 := by
  have := TorusTheorem.locallyPathConnectedSpace_cover hS.piece
  rw [← hS.deckLoop_zpow, ← TorusTheorem.deckLoopEquiv_apply, MulEquiv.map_eq_one_iff] at h
  have h1 := hS.zpow_deck n 0
  rw [h, one_smul] at h1
  have h2 := congrArg Prod.fst (bandLift_injective hS.piece.universal hS.isEmbedding hS.lift
    hS.injective_map h1)
  simp only [Prod.fst_zero, zero_add, zero_eq_mul, Int.cast_eq_zero] at h2
  exact h2.resolve_right (by positivity)

/-- A cell where the chain of orbits of a finite chain is not zero is a translate of one of it. -/
theorem exists_of_lift_ne {j : ℕ} {s : LiftedCell p K ρ j →₀ ℚ} {x : LiftedCell p K ρ j}
    (h : hS.system.lift hS.lineGroup (TorusTheorem.push (hS.system.cls hS.lineGroup) s) x ≠ 0) :
    ∃ (n : ℤ) (e : _), e ∈ s.support ∧ x.1 = e.1.image (((δ ^ k) ^ n) • ·) := by
  have hx := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h)
  obtain ⟨e, he, hce⟩ := Finset.mem_image.1 hx
  obtain ⟨g, hg, rfl⟩ := Incidence.cls_eq_iff.1 hce
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  refine ⟨n, e, he, ?_⟩
  rw [← zpow_mul, ← zpow_mul]
  exact hS.zpow_smul_val (k * n) e

end IsLineSetting

/-- A potential `n` on the lifted tetrahedra and chains `z`, `cP`, `cR` modulo the translations:
`z` is the jump of `n` off the boundary and has boundary `cP - cR`, these lie near the line of the
band and near the translates of the path, and `cP` does not bound. -/
structure IsLineJump (n : LiftedCell p K ρ 3 → ℚ) (z : hS.system.Orb hS.lineGroup 2 →₀ ℚ)
    (cP cR : hS.system.Orb hS.lineGroup 1 →₀ ℚ) : Prop where
  boundary : hS.system.dorb hS.lineGroup 1 z = cP - cR
  near_band : ∀ e : LiftedCell p K ρ 1, hS.system.lift hS.lineGroup cP e ≠ 0 →
    ∀ v ∈ e.1, ∃ s, v ∈ carrier p K ρ (L (s, 0))
  near_path : ∀ e : LiftedCell p K ρ 1, hS.system.lift hS.lineGroup cR e ≠ 0 →
    ∃ (j : ℤ) (u : unitInterval), ∀ v ∈ e.1, v ∈ carrier p K ρ (((δ ^ k) ^ j) • γ u)
  not_bound : ∀ (c : hS.system.Orb hS.lineGroup 2 →₀ ℚ) (r : ℚ),
    hS.system.dorb hS.lineGroup 1 c = r • cP → r = 0
  jump : ∀ t : LiftedCell p K ρ 2, hS.system.rim t = 0 →
    hS.system.dhat 2 (fun q => hS.system.weight q * n q) t = hS.system.lift hS.lineGroup z t

include hS

/-- **There is a potential between the lines.** -/
theorem IsLineSetting.exists_isLineJump [T2Space M] :
    ∃ n z cP cR, IsLineJump hS n z cP cR := by
  have hc := hS.piece.covered
  have hf := hS.piece.image_space
  set H := hS.lineGroup with hH
  set C := hS.system
  -- a vertex at each start
  have hvert : ∀ w, ∃ v : LiftedCell p K ρ 0, v.1 ⊆ carrier p K ρ w := fun w => by
    obtain ⟨x, hx⟩ := TorusTheorem.carrier_nonempty hc hf w
    exact ⟨⟨{x}, Canon.SphereTheorem.IsCoveredPolyhedron.down_closed
      (TorusTheorem.carrier_mem hc hf w) (Finset.singleton_subset_iff.2 hx)
      (Finset.singleton_nonempty x), Finset.card_singleton x⟩, Finset.singleton_subset_iff.2 hx⟩
  -- the chain along a path to the translate
  have hline : ∀ {w : T} (Γ : Path w ((δ ^ k) • w)), ∃ (v : C.Cell 0) (s : C.Cell 1 →₀ ℚ),
      C.d 0 s = single ((hS.coreElement ^ k) • v) 1 - single v 1 ∧
        ∀ e ∈ s.support, ∃ u, (e : LiftedCell p K ρ 1).1 ⊆ carrier p K ρ (Γ u) := by
    intro w Γ
    obtain ⟨v, hv⟩ := hvert w
    let v' : LiftedCell p K ρ 0 := (C.action 0).smul (hS.coreElement ^ k) v
    obtain ⟨s, hs, hs'⟩ := TorusTheorem.exists_edgeChain hc hf Γ hv (v := v') (by
      rw [show v'.1 = _ from hS.zpow_smul_val k v, TorusTheorem.carrier_smul hc hf]
      exact Finset.image_subset_image hv)
    exact ⟨v, s, hs, hs'⟩
  let ΓP : Path (L 0) ((δ ^ k) • L 0) :=
    ⟨⟨fun u : unitInterval => L ((u : ℝ) * (k * (2 * Real.pi)), 0), by fun_prop⟩,
      by simp [← Prod.mk_zero_zero], by simp [hS.zpow_deck]⟩
  obtain ⟨vP, sP, hP, hP'⟩ := hline ΓP
  obtain ⟨vR, sR, hR, hR'⟩ := hline γ
  obtain ⟨z, hz⟩ := Incidence.exists_dorb_eq_sub (hS.piece.exact_zero (L 0))
    (hS.piece.exact_one (L 0)) hP hR
  set cP := TorusTheorem.push (C.cls H) sP
  set cR := TorusTheorem.push (C.cls H) sR
  have hband : ∀ e : LiftedCell p K ρ 1, C.lift H cP e ≠ 0 →
      ∀ v ∈ e.1, ∃ s, v ∈ carrier p K ρ (L (s, 0)) := by
    intro e he v hv
    obtain ⟨j, e₀, he₀, hee⟩ := hS.exists_of_lift_ne he
    obtain ⟨u, hu⟩ := hP' e₀ he₀
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.1 (hee ▸ hv)
    refine ⟨(u : ℝ) * (k * (2 * Real.pi)) + (k * j : ℤ) * (2 * Real.pi), ?_⟩
    rw [← hS.zpow_deck (k * j) ((u : ℝ) * (k * (2 * Real.pi)), 0),
      TorusTheorem.carrier_smul hc hf, zpow_mul]
    exact Finset.mem_image_of_mem _ (hu hv₀)
  have hpath : ∀ e : LiftedCell p K ρ 1, C.lift H cR e ≠ 0 →
      ∃ (j : ℤ) (u : unitInterval), ∀ v ∈ e.1, v ∈ carrier p K ρ (((δ ^ k) ^ j) • γ u) := by
    intro e he
    obtain ⟨j, e₀, he₀, hee⟩ := hS.exists_of_lift_ne he
    obtain ⟨u, hu⟩ := hR' e₀ he₀
    refine ⟨j, u, fun v hv => ?_⟩
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.1 (hee ▸ hv)
    rw [TorusTheorem.carrier_smul hc hf]
    exact Finset.mem_image_of_mem _ (hu hv₀)
  obtain ⟨n, hn⟩ := hS.piece.exists_interiorPotential (L 0) (C.lift H z) fun e he => by
    rw [Incidence.dhat_lift, hz]
    by_contra hne
    -- the edge is over the boundary
    obtain ⟨v, hv⟩ : e.1.Nonempty := Finset.card_pos.1 (by rw [e.2.2]; omega)
    obtain ⟨w, hwB, hew⟩ : ∃ w, p w ∈ manifoldBoundary 3 M ∧ e.1 ⊆ carrier p K ρ w := by
      by_cases hPe : C.lift H cP e = 0
      · have hRe : C.lift H cR e ≠ 0 := fun hRe => hne (by
          show (cP - cR) (C.cls H e) = 0
          rw [Finsupp.sub_apply, show cP (C.cls H e) = 0 from hPe,
            show cR (C.cls H e) = 0 from hRe, sub_zero])
        obtain ⟨j, u, hu⟩ := hpath e hRe
        refine ⟨_, ?_, hu⟩
        rw [show p (((δ ^ k) ^ j) • γ u) = p (γ u) from ((δ ^ k) ^ j).2 _]
        exact hS.nbhd_subset (hS.region_subset (hS.path_mem u))
      · obtain ⟨j, e₀, he₀, hee⟩ := hS.exists_of_lift_ne hPe
        obtain ⟨u, hu⟩ := hP' e₀ he₀
        refine ⟨((δ ^ k) ^ j) • ΓP u, ?_, ?_⟩
        · rw [show p (((δ ^ k) ^ j) • ΓP u) = p (L _) from ((δ ^ k) ^ j).2 _, hS.lift]
          exact hS.band_subset (mem_range_self _)
        · rw [hee, TorusTheorem.carrier_smul hc hf]
          exact Finset.image_subset_image hu
    obtain ⟨t, ht, q, hq⟩ :=
      TorusTheorem.exists_boundaryCell hc hf (hS.mem_outside hwB)
    refine he t ((hS.piece.rim_ne_zero_iff (L 0) t).2 (Finset.card_eq_one.2 ⟨q, ?_⟩)) (hew.trans ht)
    ext x
    rw [TorusTheorem.mem_cellCofaces, hq, Finset.mem_singleton]
  refine ⟨n, z, cP, cR, hz, hband, hpath, fun c r hc' => ?_, hn⟩
  exact Incidence.eq_zero_of_dorb_eq_smul (fun m hm => by
    rw [← zpow_mul] at hm
    exact (mul_eq_zero.1 (hS.eq_zero_of_zpow_eq_one hm)).resolve_left hS.ne_zero) hP hc'

end AnnulusLemma
