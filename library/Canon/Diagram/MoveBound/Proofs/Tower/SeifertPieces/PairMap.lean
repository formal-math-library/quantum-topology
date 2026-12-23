/-
The map to the circle of a pair of tori.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceCircleMaps
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFunctional
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.LevelTori
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.PairBound
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Periods

/-!
# The map of a pair of tori

A level with more than one torus has a map to the circle that winds trivially along the fibre,
lifts off two given tori and winds once across the fibre on each of the two.  In a chart of such a
torus it is the functional of the fibre up to sign and up to a map that lifts: the functional is
read from any map that kills the fibre and does not lift.

## Main results

* `LowDimensionalTopology.Tower.IsPeriodicLift.circleHom_loop`: the winding of a loop from the periods.
* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_pairMap`: the map.

This file contains auxiliary lemmas only.
-/

open Set Topology Complex
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The periods of a periodic lift give the winding of every loop. -/
theorem IsPeriodicLift.circleHom_loop {Y : Type*} [TopologicalSpace Y] {c : C(ℂ, Y)}
    {f : C(Y, Circle)} {G : C(ℂ, ℝ)} {q : ℤ × ℤ} (hG : IsPeriodicLift c f G q) {y : Y}
    (γ : Path y y) (w : C(I, ℂ)) (hw : ∀ s, c (w s) = γ s) (m n : ℤ)
    (hend : w 1 = w 0 + (m + n * Complex.I)) :
    circleHom f y (fromPath (qmk γ)) = Multiplicative.ofAdd (m * q.1 + n * q.2) := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map f.continuous)
    ⟨fun s => 2 * Real.pi * G (w s), by fun_prop⟩ (fun s => (hG.1 _).trans (congrArg f (hw s))) _).2
    ?_
  simp only [ContinuousMap.coe_mk, hend, hG.2]
  push_cast
  ring

/-- Two pairs that vanish on one primitive pair are parallel. -/
theorem exists_smul_of_dot_eq_zero {a b : ℤ} (hab : IsCoprime a b) {q : ℤ × ℤ}
    (h : a * q.1 + b * q.2 = 0) : ∃ k : ℤ, q = k • (-b, a) := by
  obtain ⟨m, n, hmn⟩ := hab
  exact ⟨m * q.2 - n * q.1, Prod.ext
    (by simp only [Prod.smul_fst, smul_eq_mul]; linear_combination m * h - q.1 * hmn)
    (by simp only [Prod.smul_snd, smul_eq_mul]; linear_combination n * h - q.2 * hmn)⟩

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}

/-- **The map of a pair of tori.** -/
theorem IsSeifertLevel.exists_pairMap (hX : IsSeifertLevel t X h)
    (hne : ¬ IsConnected (frontier X)) {xa xb : EuclideanSpace ℝ (Fin 3)} (hxa : xa ∈ frontier X)
    (hxb : xb ∈ frontier X)
    (hab : connectedComponentIn (frontier X) xa ≠ connectedComponentIn (frontier X) xb) :
    ∃ F : C(X, Circle),
      (∀ y : X, Circle.fundamentalGroupEquiv (F y) (FundamentalGroup.map F y (h y)) = 1) ∧
      (∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn θ (frontier X \ (connectedComponentIn (frontier X) xa ∪
          connectedComponentIn (frontier X) xb)) ∧
        ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) ∈ frontier X \
            (connectedComponentIn (frontier X) xa ∪ connectedComponentIn (frontier X) xb) →
          F y = Circle.exp (2 * Real.pi * θ y)) ∧
      ∀ x, x = xa ∨ x = xb → ∀ (N : ℕ) (c : ℂ → EuclideanSpace ℝ (Fin 3))
        (d : EuclideanSpace ℝ (Fin 3) → ℂ) (p : ℤ × ℤ) (F₁ : C(X, Circle)) (k : ℤ)
        (θ₁ : EuclideanSpace ℝ (Fin 3) → ℝ),
        IsTorusChart N (connectedComponentIn (frontier X) x) c d → IsCoprime p.1 p.2 → k ≠ 0 →
        (∀ y : X, Circle.fundamentalGroupEquiv (F₁ y) (FundamentalGroup.map F₁ y (h y)) = 1) →
        ContinuousOn θ₁ (connectedComponentIn (frontier X) x) →
        (∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) ∈ connectedComponentIn (frontier X) x →
          F₁ y = Circle.exp (2 * Real.pi * (k * periodFunctional p (d y) + θ₁ y))) →
        ∃ (ε : ℤ) (θ : EuclideanSpace ℝ (Fin 3) → ℝ), (ε = 1 ∨ ε = -1) ∧
          ContinuousOn θ (connectedComponentIn (frontier X) x) ∧
          ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) ∈ connectedComponentIn (frontier X) x →
            F y = Circle.exp (2 * Real.pi * (ε * periodFunctional p (d y) + θ y)) := by
  classical
  have hsubX := hX.polyhedron.isCompact.isClosed.frontier_subset
  set x₀ : X := ⟨xa, hsubX hxa⟩
  obtain ⟨r, n, α, β, φ, E, -, -, -, hφ, hd, hfr, hcomp, hcover, hper, i₀, j₀, hi₀, -, hij⟩ :=
    exists_levelTori hX hne x₀
  obtain ⟨ja, hja⟩ := hcover xa hxa
  obtain ⟨jb, hjb⟩ := hcover xb hxb
  set Sa : Fin n → Set (EuclideanSpace ℝ (Fin 3)) := fun j => Subtype.val '' range (φ j)
  have hCj : ∀ {y j}, y ∈ Sa j → connectedComponentIn (frontier X) y = Sa j := fun {y j} hy => by
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hy
    exact hcomp j a
  have hjab : ja ≠ jb := fun he => hab (by rw [hCj hja, hCj hjb, he])
  obtain ⟨Φ, hΦf, hΦa, hΦb, hΦo⟩ := exists_pair_class (α := α) (β := β) hjab
  obtain ⟨G, hG⟩ := exists_circleMap_of_hom hX.polyhedron hX.isManifold hX.isConnected x₀
    (Φ.comp E.toMonoidHom)
  have hGE : ∀ g, circleHom G x₀ (E.symm g) = Φ g := fun g => by
    rw [hG, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, E.apply_symm_apply]
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
  have := hX.isManifold.pathConnectedSpace
  have hkill : ∀ y : X, circleHom G y (h y) = 1 := fun y => by
    rw [← hX.isFibreClass.natural x₀ y (PathConnectedSpace.somePath x₀ y),
      circleHom_mulEquivOfPath]
    have h1 := congrArg Φ hij
    rw [map_zpow, map_zpow, hΦf, one_zpow] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow, toAdd_one, smul_eq_mul, mul_eq_zero, or_iff_right hi₀] at h2
    rw [← E.symm_apply_apply (h x₀), hGE]
    exact toAdd_eq_zero.1 h2
  -- the loops of a torus
  have hloop : ∀ (j : Fin n) {y : X} (γ : Path y y),
      (∀ s, (γ s : EuclideanSpace ℝ (Fin 3)) ∈ Sa j) →
      ∃ g ∈ (peripheralSubgroup j : Subgroup (BorderedGroup true 0 n α β)),
        circleHom G y (fromPath (qmk γ)) = Φ g := fun j y γ hγ => by
    have hr : ∀ s, γ s ∈ range (φ j) := fun s => by
      obtain ⟨z, hz, hze⟩ := hγ s
      exact Subtype.ext hze ▸ hz
    let ι := (hφ j).isEmbedding.toHomeomorph
    let δ : Path (ι.symm ⟨γ 0, hr 0⟩) (ι.symm ⟨γ 0, hr 0⟩) :=
      { toFun := fun s => ι.symm ⟨γ s, hr s⟩
        continuous_toFun := ι.symm.continuous.comp (γ.continuous.subtype_mk _)
        source' := rfl
        target' := by congr 1; exact Subtype.ext (by simp) }
    obtain ⟨g, hg, hgG⟩ := exists_peripheral_class (hper j) (fromPath (qmk δ))
    refine ⟨g, hg, ?_⟩
    rw [← hGE, hgG]
    exact circleHom_eq_of_values G (G.comp (φ j)) γ δ fun s =>
      congrArg G (congrArg Subtype.val (ι.apply_symm_apply ⟨γ s, hr s⟩)).symm
  -- a lift off the two tori
  have hlift : ∀ j : Fin n, ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ, j ≠ ja → j ≠ jb →
      ContinuousOn θ (Sa j) ∧ ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) ∈ Sa j →
        G y = Circle.exp (2 * Real.pi * θ y) := fun j => by
    by_cases hj : j ≠ ja ∧ j ≠ jb
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
    obtain ⟨c, hc⟩ := IsLatticeCover.exists_of_homeomorph
      ((hφ j).isEmbedding.toHomeomorph.symm)
    let f : C(range (φ j), Circle) := G.comp ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨L, q, hL⟩ := hc.exists_periodicLift f
    have hq : ∀ m k : ℤ, m * q.1 + k * q.2 = 0 := fun m k => by
      let w : C(I, ℂ) := ⟨fun s => (s : ℝ) • ((m : ℂ) + k * Complex.I), by fun_prop⟩
      let γ : Path (c 0) (c 0) :=
        { toFun := fun s => c (w s)
          continuous_toFun := c.continuous.comp w.continuous
          source' := by simp [w]
          target' := by
            show c (((1 : I) : ℝ) • _) = _
            rw [Icc.coe_one, one_smul, ← zero_add (_ + _), hc.apply_add] }
      obtain ⟨g, hg, hgG⟩ := hloop j (γ.map continuous_subtype_val) fun s =>
        mem_image_of_mem _ (c (w s)).2
      obtain ⟨u, v, rfl⟩ := mem_peripheralSubgroup.1 hg
      rw [map_mul, map_zpow, map_zpow, hΦf, hΦo j hj.1 hj.2, one_zpow, one_zpow, one_mul] at hgG
      have h1 := hL.circleHom_loop γ w (fun s => rfl) m k (by simp [w])
      rw [circleHom_eq_of_values f G γ (γ.map continuous_subtype_val) fun s => rfl, hgG] at h1
      exact (ofAdd_eq_one.1 h1.symm)
    obtain ⟨θ, hθ⟩ := hc.periods_eq_zero_iff.1 ((hc.periods_eq hL).trans
      (Prod.ext (by simpa using hq 1 0) (by simpa using hq 0 1)))
    refine ⟨fun z => if hz : z ∈ Sa j then θ ⟨⟨z, hsubX (hfr j hz)⟩, by
      obtain ⟨u, ⟨w, hw⟩, hue⟩ := hz
      exact ⟨w, Subtype.ext ((congrArg Subtype.val hw).trans hue)⟩⟩ else 0,
      fun _ _ => ⟨?_, fun y hy => ?_⟩⟩
    · refine continuousOn_iff_continuous_domRestrict.2 ((θ.continuous.comp
        ((continuous_subtype_val.subtype_mk fun z : Sa j => hsubX (hfr j z.2)).subtype_mk
          fun z => by
            obtain ⟨u, ⟨w, hw⟩, hue⟩ := z.2
            exact ⟨w, Subtype.ext ((congrArg Subtype.val hw).trans hue)⟩)).congr fun z => ?_)
      simp only [Function.comp_apply, Set.domRestrict_apply, dif_pos z.2]
    · simp only [dif_pos hy]
      refine Eq.trans ?_ (hθ _).symm
      rfl
  choose θ hθ using hlift
  refine ⟨G, hkill, ?_, fun x hx N c d p F₁ k θ₁ hc hp hk hkill₁ hθ₁c hF₁ => ?_⟩
  · let J := {j : Fin n // j ≠ ja ∧ j ≠ jb}
    have huniq : ∀ {z i j}, z ∈ Sa i → z ∈ Sa j → i = j := fun {z i j} hi hj => by
      by_contra hne
      exact disjoint_left.1 ((disjoint_image_iff Subtype.val_injective).2 (hd hne)) hi hj
    have hset : frontier X \ (connectedComponentIn (frontier X) xa ∪
        connectedComponentIn (frontier X) xb) = ⋃ j : J, Sa j := by
      rw [hCj hja, hCj hjb]
      refine subset_antisymm ?_ ?_
      · rintro z ⟨hz, hn⟩
        obtain ⟨j, hj⟩ := hcover z hz
        exact mem_iUnion.2 ⟨⟨j, fun e => hn (.inl (e ▸ hj)), fun e => hn (.inr (e ▸ hj))⟩, hj⟩
      · refine iUnion_subset fun j z hz => ⟨hfr j hz, ?_⟩
        rintro (h1 | h1)
        exacts [j.2.1 (huniq hz h1), j.2.2 (huniq hz h1)]
    let Θ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z =>
      if hz : ∃ j : J, z ∈ Sa j then θ hz.choose z else 0
    have hΘ : ∀ (j : J), EqOn Θ (θ j) (Sa j) := fun j z hz => by
      have hex : ∃ i : J, z ∈ Sa i := ⟨j, hz⟩
      simp only [Θ, dif_pos hex]
      rw [huniq hex.choose_spec hz]
    rw [hset]
    refine ⟨Θ, (locallyFinite_of_finite fun j : J => Sa j).continuousOn_iUnion
      (fun j => ((isCompact_range (φ j.1).continuous).image continuous_subtype_val).isClosed)
      fun j => (hθ j.1 j.2.1 j.2.2).1.congr (hΘ j), fun y hy => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rw [hΘ j hj]
    exact (hθ j.1 j.2.1 j.2.2).2 y hj
  -- one of the two tori
  obtain ⟨j, hxj, hjΦ⟩ : ∃ j, x ∈ Sa j ∧ (Φ (periph j)).toAdd ∈ ({1, -1} : Set ℤ) := by
    rcases hx with rfl | rfl
    exacts [⟨ja, hja, by simp [hΦa]⟩, ⟨jb, hjb, by simp [hΦb]⟩]
  have hxF : x ∈ frontier X := by rcases hx with rfl | rfl <;> assumption
  rw [hCj hxj] at hc hθ₁c hF₁ ⊢
  have hTX : Sa j ⊆ X := fun z hz => hsubX (hfr j hz)
  have hcc : connectedComponentIn (frontier X) (c 0) = Sa j := hCj (hc.apply_mem 0)
  let c' : C(ℂ, X) := ⟨fun z => ⟨c z, hTX (hc.apply_mem z)⟩, hc.continuous.subtype_mk _⟩
  obtain ⟨a, b, habc, hline⟩ := hX.isFibreClass.exists_chartPeriod hc hTX hcc
  let cT : C(ℂ, Sa j) := ⟨fun z => ⟨c z, hc.apply_mem z⟩, hc.continuous.subtype_mk _⟩
  have hcT : IsLatticeCover cT :=
    ⟨fun z => by
      obtain ⟨u, hu⟩ := hc.range_eq.superset z.2
      exact ⟨u, Subtype.ext hu⟩, fun z w => Iff.trans Subtype.ext_iff (hc.eq_iff z w)⟩
  let incl : C(Sa j, X) := ⟨fun z => ⟨z.1, hTX z.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨L, q, hL⟩ := hcT.exists_periodicLift (G.comp incl)
  have hperiods : ∀ (H : C(X, Circle)) (M : C(ℂ, ℝ)) (u : ℤ × ℤ),
      IsPeriodicLift cT (H.comp incl) M u → circleHom H (c' 0) (h (c' 0)) = 1 →
        a * u.1 + b * u.2 = 0 := fun H M u hM hH => by
    obtain ⟨l, hl, hlh⟩ := hline 0 (c' 0) rfl
    let w : C(I, ℂ) := ⟨fun s => (s : ℝ) • ((a : ℂ) + b * Complex.I), by fun_prop⟩
    let γ : Path (cT 0) (cT 0) :=
      { toFun := fun s => cT (w s)
        continuous_toFun := cT.continuous.comp w.continuous
        source' := by simp [w]
        target' := by
          show cT (((1 : I) : ℝ) • _) = _
          rw [Icc.coe_one, one_smul, ← zero_add (_ + _), hcT.apply_add] }
    have h1 := hM.circleHom_loop γ w (fun s => rfl) a b (by simp [w])
    rw [circleHom_eq_of_values (H.comp incl) H γ l fun s => congrArg H (Subtype.ext (by
      rw [hl]; simp [incl, γ, cT, w])), hlh, hH] at h1
    exact ofAdd_eq_one.1 h1.symm
  obtain ⟨s, hs⟩ := exists_smul_of_dot_eq_zero habc (hperiods G L q hL (hkill _))
  -- the functional of the fibre
  have hLd : ∀ z, ∃ m : ℤ, periodFunctional p (d (c z)) = periodFunctional p z + m := fun z => by
    obtain ⟨m, m', e⟩ := (hc.eq_iff (d (c z)) z).1 (hc.section_spec _ (hc.apply_mem z)).1
    exact ⟨_, by rw [← periodFunctional_add, ← e, add_sub_cancel]⟩
  obtain ⟨s', hs'⟩ : ∃ s' : ℤ, p = s' • (-b, a) := by
    have hM : IsPeriodicLift cT (F₁.comp incl)
        ⟨fun z => k * periodFunctional p z + θ₁ (c z), (continuous_const.mul
          (periodFunctional p).continuous).add
            (hθ₁c.comp_continuous hc.continuous hc.apply_mem)⟩ (k • p) := by
      refine ⟨fun z => ?_, fun z m m' => ?_⟩
      · show _ = F₁ (incl (cT z))
        rw [hF₁ _ (hc.apply_mem z)]
        obtain ⟨e, he⟩ := hLd z
        refine exp_turn_eq.2 ⟨-(k * e), ?_⟩
        show (k : ℝ) * periodFunctional p z + θ₁ (c z) =
          k * periodFunctional p (d (c z)) + θ₁ (c z) + _
        rw [he]
        push_cast
        ring
      · simp only [ContinuousMap.coe_mk, periodFunctional_add, hc.apply_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        push_cast
        ring
    have h0 := hperiods F₁ _ _ hM (hkill₁ _)
    refine exists_smul_of_dot_eq_zero habc (mul_left_cancel₀ hk ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0
    linear_combination h0
  have hunit : s' = 1 ∨ s' = -1 := Int.isUnit_iff.1 (hp.isUnit_of_dvd'
    ⟨-b, congrArg Prod.fst hs'⟩ ⟨a, congrArg Prod.snd hs'⟩)
  -- a loop across the fibre
  have hone : s = 1 ∨ s = -1 := by
    obtain ⟨v, hv⟩ := exists_torus_loop (hper j) (g := periph j)
      (Subgroup.subset_closure (Set.mem_insert _ _)) (1, 1)
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
    obtain ⟨w, hw, -⟩ := hc.exists_lift
      (γ := fun z : ℂ => ((φ j (δ (projIcc 0 1 zero_le_one z.re)) : X) :
        EuclideanSpace ℝ (Fin 3))) (by fun_prop) fun z => mem_image_of_mem _ (mem_range_self _)
    obtain ⟨m, m', hmm⟩ := (hc.eq_iff (w 1) (w 0)).1 (by
      rw [hw, hw]
      simp)
    let γ : Path (cT (w 0)) (cT (w 0)) :=
      { toFun := fun z => cT (w ((z : ℝ) : ℂ))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := Subtype.ext (by
          show c _ = c _
          rw [hw, hw]
          simp) }
    have h1 := hL.circleHom_loop γ ⟨fun z => w ((z : ℝ) : ℂ), by fun_prop⟩ (fun _ => rfl) m m'
      (by simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, Complex.ofReal_one,
            Complex.ofReal_zero, ← hmm]; ring)
    rw [circleHom_eq_of_values (G.comp incl) (G.comp (φ j)) γ δ fun z => congrArg G (Subtype.ext
      (by
        show c _ = _
        rw [hw]
        simp)), hv G, hGE, hs] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simp only [toAdd_ofAdd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2
    refine Int.isUnit_iff.1 (isUnit_of_dvd_unit ⟨m * -b + m' * a, ?_⟩
      (Int.isUnit_iff.2 hjΦ))
    rw [h2]
    ring
  obtain ⟨ε, hε, hεp⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ q = ε • p := by
    refine ⟨s * s', ?_, ?_⟩
    · rcases hone with e | e <;> rcases hunit with e' | e' <;> simp [e, e']
    · rw [hs, hs', smul_smul, show s * s' * s' = s by rcases hunit with e | e <;> simp [e]]
  refine ⟨ε, fun z => L (d z) - ε * periodFunctional p (d z), hε, ?_, fun y hy => ?_⟩
  · refine hc.continuousOn_of_comp ?_
    rw [show (fun z => L (d z) - ε * periodFunctional p (d z)) ∘ c =
      fun z => L z - ε * periodFunctional p z from funext fun z => ?_]
    · fun_prop
    obtain ⟨m, m', e⟩ := (hc.eq_iff (d (c z)) z).1 (hc.section_spec _ (hc.apply_mem z)).1
    have e' : d (c z) = z + (m + m' * Complex.I) := by rw [← e]; ring
    simp only [Function.comp_apply, e', periodFunctional_add, hL.2, hεp, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    push_cast
    ring
  · rw [add_sub_cancel, hL.1]
    exact congrArg G (Subtype.ext (hc.section_spec _ hy).1.symm)

end LowDimensionalTopology.Tower
