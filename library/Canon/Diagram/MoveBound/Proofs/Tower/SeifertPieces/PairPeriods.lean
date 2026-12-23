/-
The periods of a level with two tori.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceCircleMaps
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.LevelTori
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.LineWinding
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Orders
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.PairBound
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Extension

/-!
# The periods of a level with two tori

On a level with two tori, both with coordinates whose first circle is the fibre, the periods of a
map to the circle are those of a homomorphism of the bordered group: the first numbers are the
value on the fibre, so a multiple of the greatest exceptional order `q`, and the second numbers,
with signs, add up to a fixed multiple of its `q`-th part.  Every such pair of periods occurs.

## Main definitions and results

* `LowDimensionalTopology.Tower.pairPeriods`: the periods on two tori of the maps of a set.
* `LowDimensionalTopology.Tower.exists_pairPeriods`: the periods of a level with two tori.
* `LowDimensionalTopology.Tower.exists_extension_of_mem_pairPeriods`: maps with such periods extend.
* `LowDimensionalTopology.Tower.exists_twist_of_relations`: one twist carries such periods to such periods.
* `LowDimensionalTopology.SeifertBordered.exists_hom_values_iff`: the homomorphisms to the integers.
-/

open Set Complex
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath toPath fundamentalGroupMulEquivOfPath)
open Multiplicative (ofAdd toAdd)

noncomputable section

namespace LowDimensionalTopology.SeifertBordered

open NormalSurfaces.SeifertClass

variable {r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- The values at the fibre and at the circles of the homomorphisms to the integers. -/
theorem exists_hom_values_iff {H : ℤ} {P : Fin n → ℤ} :
    (∃ F : BorderedGroup true 0 n α β →* Multiplicative ℤ,
      F fibre = ofAdd H ∧ ∀ j, F (periph j) = ofAdd (P j)) ↔
    ∃ C : Fin r → ℤ, (∀ i, (α i : ℤ) * C i + β i * H = 0) ∧ ∑ i, C i + ∑ j, P j = 0 := by
  classical
  have hword : ∀ f : Option (Gen true 0 (r + n)) → Multiplicative ℤ,
      FreeGroup.lift f (liftWord (baseWord true 0 (r + n))) =
        (∏ i, f (some (cone (Fin.castAdd n i)))) * ∏ j, f (some (cone (Fin.natAdd r j))) :=
    fun f => by
    rw [← Fin.prod_univ_add fun k => f (some (cone k))]
    simp [baseWord_eq, surfaceWord_eq, coneGen, liftWord, map_list_prod, List.map_ofFn,
      List.prod_ofFn, Function.comp_def]
  constructor
  · rintro ⟨F, hF, hP⟩
    let f : Option (Gen true 0 (r + n)) → Multiplicative ℤ := fun a => F (PresentedGroup.of a)
    have hlift : ∀ W ∈ borderedRels true 0 n α β, FreeGroup.lift f W = 1 := fun W hW => by
      rw [show FreeGroup.lift f = F.comp (PresentedGroup.mk _) from
        FreeGroup.ext_hom _ _ fun a => FreeGroup.lift_apply_of, MonoidHom.comp_apply,
        PresentedGroup.one_of_mem hW, map_one]
    refine ⟨fun i => toAdd (f (some (cone (Fin.castAdd n i)))), fun i => ?_, ?_⟩
    · have h := congrArg toAdd (hlift _ (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
      have hf : f none = ofAdd H := hF
      simp only [map_mul, map_pow, map_zpow, fibreGen, FreeGroup.lift_apply_of, hf, toAdd_mul,
        toAdd_pow, toAdd_zpow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, smul_eq_mul] at h
      exact h
    · have h := congrArg toAdd ((hword f).symm.trans (hlift _ (Or.inr (Set.mem_insert _ _))))
      rw [toAdd_mul, toAdd_prod, toAdd_prod, toAdd_one] at h
      rw [← h]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => (congrArg toAdd (hP j)).symm)
  · rintro ⟨C, hC, hsum⟩
    let f : Option (Gen true 0 (r + n)) → Multiplicative ℤ :=
      fun a => a.elim (ofAdd H) (Sum.elim (Fin.append (ofAdd ∘ C) (ofAdd ∘ P)) fun _ => 1)
    refine ⟨PresentedGroup.toGroup (f := f) (rels := borderedRels true 0 n α β) fun W hW => ?_,
      PresentedGroup.toGroup.of _, fun j => (PresentedGroup.toGroup.of _).trans (by simp [f])⟩
    rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
    · simp only [map_mul, map_inv, map_zpow, fibreGen, FreeGroup.lift_apply_of]
      rw [mul_inv_cancel_comm]
      rcases a with a | a <;> simp [baseSign]
    · rw [hword]
      simp [f, ← ofAdd_sum, ← ofAdd_add, hsum]
    · simp only [map_mul, map_pow, map_zpow, fibreGen, FreeGroup.lift_apply_of]
      simp only [f, Option.elim, Sum.elim_inl, Fin.append_left, Function.comp_apply]
      rw [← ofAdd_nsmul, ← ofAdd_zsmul, ← ofAdd_add, nsmul_eq_mul, smul_eq_mul, hC, ofAdd_zero]

end LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Tower

open SeifertBordered

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The periods on two tori of the maps to the circle that are continuous on a set around them. -/
def pairPeriods {T T₂ : Set E3} (b : C(ℂ, T)) (b₂ : C(ℂ, T₂)) (X : Set E3) :
    Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {k | ∃ (f : E3 → Circle) (g : C(T, Circle)) (g₂ : C(T₂, Circle)), ContinuousOn f X ∧
    (∀ x : T, g x = f x) ∧ (∀ x : T₂, g₂ x = f x) ∧ periods b g = k.1 ∧ periods b₂ g₂ = k.2}

/-- Flat coordinates cover the torus by the plane, whatever map reads them. -/
theorem IsTorusChart.isLatticeCover {N : ℕ} {T : Set E3} {c : ℂ → E3} {d : E3 → ℂ}
    (hc : IsTorusChart N T c d) {b : C(ℂ, T)} (hb : ∀ z, (b z : E3) = c z) : IsLatticeCover b :=
  ⟨fun x => ⟨d x, Subtype.ext ((hb _).trans (hc.section_spec x x.2).1)⟩,
    fun z w => by rw [Subtype.ext_iff, hb, hb, hc.eq_iff]⟩

/-- A torus with a chart is closed. -/
theorem IsTorusChart.isClosed {N : ℕ} {T : Set E3} {c : ℂ → E3} {d : E3 → ℂ}
    (hc : IsTorusChart N T c d) : IsClosed T :=
  hc.image_square ▸ ((isCompact_Icc.reProdIm isCompact_Icc).image hc.continuous).isClosed

/-- A map to the circle on a set gives periods over it. -/
theorem periods_comp_inclusion_mem {T Y : Set E3} (hTY : T ⊆ Y) (b : C(ℂ, T)) (F : C(Y, Circle)) :
    periods b (F.comp ⟨inclusion hTY, continuous_inclusion hTY⟩) ∈ sidePeriods b Y := by
  classical
  refine ⟨fun z => if hz : z ∈ Y then F ⟨z, hz⟩ else 1, _,
    continuousOn_iff_continuous_domRestrict.2 (F.continuous.congr fun z => by simp [z.2]),
    fun z => ?_, rfl⟩
  dsimp only
  rw [dif_pos (hTY z.2)]
  rfl

/-- A map to the circle on a set gives pairs of periods over it. -/
theorem periods_comp_inclusion_mem_pair {T T₂ Y : Set E3} (hTY : T ⊆ Y) (hT₂Y : T₂ ⊆ Y)
    (b : C(ℂ, T)) (b₂ : C(ℂ, T₂)) (F : C(Y, Circle)) :
    (periods b (F.comp ⟨inclusion hTY, continuous_inclusion hTY⟩),
      periods b₂ (F.comp ⟨inclusion hT₂Y, continuous_inclusion hT₂Y⟩)) ∈ pairPeriods b b₂ Y := by
  classical
  refine ⟨fun z => if hz : z ∈ Y then F ⟨z, hz⟩ else 1, _, _,
    continuousOn_iff_continuous_domRestrict.2 (F.continuous.congr fun z => by simp [z.2]),
    fun z => ?_, fun z => ?_, rfl, rfl⟩
  · dsimp only
    rw [dif_pos (hTY z.2)]
    rfl
  · dsimp only
    rw [dif_pos (hT₂Y z.2)]
    rfl

/-- A loop of a torus winds as a combination of the periods. -/
theorem exists_winding_eq {N : ℕ} {T : Set E3} {c : ℂ → E3} {d : E3 → ℂ}
    (hc : IsTorusChart N T c d) {b : C(ℂ, T)} (hb : ∀ z, (b z : E3) = c z) {y : T}
    (l : FundamentalGroup T y) :
    ∃ u w : ℤ, ∀ g : C(T, Circle),
      toAdd (circleHom g y l) = u * (periods b g).1 + w * (periods b g).2 := by
  have hbc := hc.isLatticeCover hb
  obtain ⟨γ, rfl⟩ : ∃ γ : Path y y, fromPath (qmk γ) = l :=
    Path.Homotopic.Quotient.mk_surjective (toPath l)
  obtain ⟨F, hF, -⟩ := hc.exists_lift
    (γ := fun w : ℂ => (γ (projIcc 0 1 zero_le_one w.re) : E3))
    (continuous_subtype_val.comp
      (γ.continuous.comp (continuous_projIcc.comp continuous_re))) fun w => (γ _).2
  obtain ⟨u, w, huw⟩ := (hc.eq_iff (F 1) (F 0)).1 (by rw [hF, hF]; simp)
  refine ⟨u, w, fun g => ?_⟩
  obtain ⟨G, hG, hGper⟩ := hbc.exists_lift_periods g
  refine (congrArg toAdd ((Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map g.continuous)
    ⟨fun s => 2 * Real.pi * G (F ((s : ℝ) : ℂ)), by fun_prop⟩ (fun s => ?_)
    (u * (periods b g).1 + w * (periods b g).2)).2 ?_)).trans (toAdd_ofAdd _)
  · show Circle.exp (2 * Real.pi * G _) = g (γ s)
    rw [hG]
    refine congrArg g (Subtype.ext ?_)
    rw [hb, hF]
    simp
  · have hstep := hGper (F 0) u w
    rw [← huw, add_sub_cancel] at hstep
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one,
      Complex.ofReal_zero, hstep]
    push_cast
    ring

variable {t : ℕ} {X : Set E3} {h : ∀ x : X, FundamentalGroup X x}

/-- The windings on the fibre do not depend on the point. -/
theorem winding_fibre_eq (hX : IsSeifertLevel t X h) (G : C(X, Circle)) (x y : X) :
    circleHom G x (h x) = circleHom G y (h y) := by
  have := isConnected_iff_connectedSpace.1 hX.isConnected
  have := hX.isManifold.pathConnectedSpace
  let p : Path x y := PathConnectedSpace.somePath x y
  rw [← hX.isFibreClass.natural x y p]
  exact (circleHom_mulEquivOfPath G p (h x)).symm

variable {x₀ : X} {r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
  {φ : Fin n → C(Circle × Circle, X)} {e : FundamentalGroup X x₀ ≃* BorderedGroup true 0 n α β}

/-- The coordinates of one torus: the fibre of the level is that of the group, up to sign, and the
periods are its value and, up to sign and a multiple of it, the value at the circle. -/
theorem exists_torus_periods (hX : IsSeifertLevel t X h) {k : Fin n}
    (hper : ∃ p : Path (φ k (1, 1)) x₀, (FundamentalGroup.map (φ k) (1, 1)).range.map
      (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) = peripheralSubgroup k)
    (hpow : ∃ i j : ℤ, i ≠ 0 ∧ e (h x₀) ^ i = fibre ^ j)
    (hk : Topology.IsClosedEmbedding (φ k))
    {F F₀ : BorderedGroup true 0 n α β →* Multiplicative ℤ} (hF : F fibre = 1)
    (hFk : IsUnit (toAdd (F (periph k)))) (hF₀ : F₀ fibre ≠ 1)
    {N : ℕ} {T : Set E3} {c : ℂ → E3} {d : E3 → ℂ} (hc : IsTorusChart N T c d)
    (hTX : T ⊆ X) (hTfr : T ⊆ frontier X) (hTk : Subtype.val '' range (φ k) = T)
    (hTcomp : connectedComponentIn (frontier X) (c 0) = T)
    (hfib : ∀ x : X, (x : E3) = c 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = c (s : ℝ)) ∧ fromPath (qmk l) = h x)
    {b : C(ℂ, T)} (hb : ∀ z, (b z : E3) = c z) :
    ∃ s m m' : ℤ, IsUnit s ∧ IsUnit m ∧ e (h x₀) = fibre ^ m ∧ ∀ G : C(X, Circle),
      periods b (G.comp ⟨inclusion hTX, continuous_inclusion hTX⟩) =
        (m * toAdd (circleHom G x₀ (e.symm fibre)),
          s * toAdd (circleHom G x₀ (e.symm (periph k))) +
            m' * toAdd (circleHom G x₀ (e.symm fibre))) := by
  classical
  set ι : C(T, X) := ⟨inclusion hTX, continuous_inclusion hTX⟩ with hι
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
  have := hX.isManifold.pathConnectedSpace
  obtain ⟨i, j, hi, hij⟩ := hpow
  -- the fibre is a power of that of the group
  have hmemT : ∀ a, (φ k a : E3) ∈ T := fun a => hTk ▸ mem_image_of_mem _ (mem_range_self a)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, e (h x₀) = fibre ^ m := by
    obtain ⟨p, hp⟩ := hper
    obtain ⟨l, hlfr, -, hlh⟩ := hX.isFibreClass.exists_loop (φ k (1, 1))
      (hTfr (hmemT _))
    have hrange : ∀ s, l s ∈ range (φ k) := fun s => by
      have hy : connectedComponentIn (frontier X) (φ k (1, 1) : E3) = T := by
        rw [← hTcomp]
        exact (connectedComponentIn_eq (hTcomp.symm.subset (hmemT _))).symm
      obtain ⟨z, hz, hze⟩ := hTk.superset (hy.subset ((isPreconnected_range
        (continuous_subtype_val.comp l.continuous)).subset_connectedComponentIn
          ⟨0, congrArg Subtype.val l.source⟩ (range_subset_iff.2 hlfr) ⟨s, rfl⟩))
      exact Subtype.ext hze ▸ hz
    choose w hw using hrange
    have hwc : Continuous w := by
      rw [hk.isInducing.continuous_iff]
      simpa [Function.comp_def, hw] using l.continuous
    let lw : Path ((1, 1) : Circle × Circle) (1, 1) :=
      ⟨⟨w, hwc⟩, hk.injective ((hw 0).trans l.source), hk.injective ((hw 1).trans l.target)⟩
    have hmem : e (h x₀) ∈ (peripheralSubgroup k : Subgroup (BorderedGroup true 0 n α β)) := by
      rw [← hp, ← hX.isFibreClass.natural _ _ p, ← hlh]
      refine ⟨_, ⟨fromPath (qmk lw), rfl⟩, ?_⟩
      show e (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (φ k) (1, 1) _)) = _
      refine congrArg e (congrArg _ ?_)
      exact congrArg (fun q => fromPath (qmk q)) (Path.ext (funext fun s => hw s))
    obtain ⟨a, m, ham⟩ := mem_peripheralSubgroup.1 hmem
    refine ⟨m, ?_⟩
    have h1 := congrArg (fun z => toAdd (F z)) hij
    simp only [← ham, map_zpow, map_mul, hF, one_zpow, mul_one, toAdd_zpow, toAdd_one,
      smul_eq_mul, mul_eq_zero, hi, false_or] at h1
    rcases h1 with h1 | h1
    · rw [← ham, h1, zpow_zero, one_mul]
    · exact absurd h1 hFk.ne_zero
  -- the values of the periods
  have hlat := hc.isLatticeCover hb
  obtain ⟨_, ⟨a₀, rfl⟩, hy₀c⟩ := hTk.superset (hc.apply_mem 0)
  set y₀ : X := φ k a₀
  obtain ⟨l₁, hl₁, hl₁h⟩ := hfib y₀ hy₀c
  obtain ⟨l₂, hl₂⟩ := hc.exists_lineLoop hTX 0 1 hy₀c
  -- read on the coordinates
  have hval : ∀ G : C(X, Circle),
      (periods b (G.comp ι)).1 = toAdd (circleHom G x₀ (h x₀)) ∧
      (periods b (G.comp ι)).2 = toAdd (circleHom G y₀ (fromPath (qmk l₂))) := fun G => by
    obtain ⟨H, hH, hHper⟩ := hlat.exists_lift_periods (G.comp ι)
    let cX : ℂ → X := fun z => ι (b z)
    have hGc : ∀ z, Circle.exp (2 * Real.pi * H z) = G (cX z) := fun z => hH z
    constructor
    · rw [winding_fibre_eq hX G x₀ y₀, ← hl₁h, circleHom_line G hGc hHper 1 0 l₁ fun s =>
        Subtype.ext (by simp [cX, hι, hl₁, hb])]
      simp
    · rw [circleHom_line G hGc hHper 0 1 l₂ fun s =>
        Subtype.ext (by simp [cX, hι, hl₂, hb])]
      simp
  -- the second circle is peripheral
  have hl₂k : ∀ s, l₂ s ∈ range (φ k) := fun s => by
    obtain ⟨z, hz, hze⟩ := hTk.superset (hl₂ s ▸ hc.apply_mem _ : (l₂ s : E3) ∈ T)
    exact Subtype.ext hze ▸ hz
  choose v hv using hl₂k
  have hvc : Continuous v := by
    rw [hk.isInducing.continuous_iff]
    simpa [Function.comp_def, hv] using l₂.continuous
  let lv : Path a₀ a₀ := ⟨⟨v, hvc⟩, hk.injective ((hv 0).trans l₂.source),
    hk.injective ((hv 1).trans l₂.target)⟩
  obtain ⟨g₂, hg₂, hg₂G⟩ := exists_peripheral_class hper (fromPath (qmk lv))
  obtain ⟨s, m', hsm⟩ := mem_peripheralSubgroup.1 hg₂
  have hfst : ∀ G : C(X, Circle),
      toAdd (circleHom G x₀ (h x₀)) = m * toAdd (circleHom G x₀ (e.symm fibre)) := fun G => by
    rw [show h x₀ = e.symm fibre ^ m by rw [← map_zpow, ← hm, e.symm_apply_apply], map_zpow,
      toAdd_zpow, smul_eq_mul]
  have hsnd : ∀ G : C(X, Circle), (periods b (G.comp ι)).2 =
      s * toAdd (circleHom G x₀ (e.symm (periph k))) +
        m' * toAdd (circleHom G x₀ (e.symm fibre)) := fun G => by
    rw [(hval G).2]
    have hwind : circleHom G x₀ (e.symm g₂) = circleHom G y₀ (fromPath (qmk l₂)) := by
      refine (hg₂G G).trans ?_
      show circleHom (G.comp (φ k)) a₀ (fromPath (qmk lv)) = _
      rw [circleHom_comp]
      exact congrArg (fun q => circleHom G _ (fromPath (qmk q))) (Path.ext (funext hv))
    rw [← hwind, ← hsm]
    simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul]
  -- and conversely the two classes are combinations of the periods
  have hback : ∀ g ∈ (peripheralSubgroup k : Subgroup (BorderedGroup true 0 n α β)),
      ∃ u w : ℤ, ∀ G : C(X, Circle), toAdd (circleHom G x₀ (e.symm g)) =
        u * (periods b (G.comp ι)).1 + w * (periods b (G.comp ι)).2 := fun g hg => by
    obtain ⟨v, hv⟩ := exists_torus_loop hper hg (a := a₀)
    let κ : C(Circle × Circle, T) := ⟨fun a => ⟨φ k a, hmemT a⟩, by fun_prop⟩
    obtain ⟨u, w, huw⟩ := exists_winding_eq hc hb (FundamentalGroup.map κ a₀ v)
    refine ⟨u, w, fun G => ?_⟩
    rw [← huw (G.comp ι), ← circleHom_comp]
    exact congrArg toAdd (hv G).symm
  obtain ⟨u, w, huw⟩ := hback fibre (mem_peripheralSubgroup.2 ⟨0, 1, by simp⟩)
  obtain ⟨u', w', huw'⟩ := hback (periph k) (mem_peripheralSubgroup.2 ⟨1, 0, by simp⟩)
  -- a homomorphism is a map to the circle
  have hmap : ∀ ψ : BorderedGroup true 0 n α β →* Multiplicative ℤ, ∃ G : C(X, Circle),
      ∀ g, circleHom G x₀ (e.symm g) = ψ g := fun ψ => by
    obtain ⟨G, hG⟩ := exists_circleMap_of_hom hX.polyhedron hX.isManifold hX.isConnected x₀
      (ψ.comp e.toMonoidHom)
    exact ⟨G, fun g => by rw [hG]; simp⟩
  obtain ⟨G, hG⟩ := hmap F
  obtain ⟨G₀, hG₀⟩ := hmap F₀
  have a1 := (hval G).1.trans (hfst G)
  have a2 := hsnd G
  have a3 := huw G
  have a4 := huw' G
  simp only [hG, hF, toAdd_one, mul_zero, add_zero] at a1 a2 a3 a4
  rw [a1, a2, mul_zero, zero_add] at a3 a4
  set P := toAdd (F (periph k))
  have hs : IsUnit s := isUnit_of_mul_isUnit_right (x := w')
    ((mul_right_cancel₀ hFk.ne_zero
      (show (1 : ℤ) * P = w' * s * P by rw [one_mul, mul_assoc]; exact a4)) ▸ isUnit_one)
  have hw : w = 0 := by
    rcases mul_eq_zero.1 a3.symm with h | h
    · exact h
    · exact absurd h (mul_ne_zero hs.ne_zero hFk.ne_zero)
  have b1 := huw G₀
  rw [hw, zero_mul, add_zero, (hval G₀).1.trans (hfst G₀), ← mul_assoc] at b1
  simp only [hG₀] at b1
  refine ⟨s, m, m', hs, isUnit_of_mul_isUnit_right (x := u) ((mul_right_cancel₀
    (fun h0 : toAdd (F₀ fibre) = 0 => hF₀ (Multiplicative.toAdd.injective h0))
    ((one_mul _).trans b1)) ▸ isUnit_one), hm, fun G => ?_⟩
  exact Prod.ext ((hval G).1.trans (hfst G)) (hsnd G)

/-- **The periods of a level with two tori.** -/
theorem exists_pairPeriods (hX : IsSeifertLevel t X h) {T T₂ : Set E3} (hfr : frontier X = T ∪ T₂)
    (hd : Disjoint T T₂) {N N₂ : ℕ} {c c₂ : ℂ → E3} {d d₂ : E3 → ℂ}
    (hc : IsTorusChart N T c d) (hc₂ : IsTorusChart N₂ T₂ c₂ d₂)
    (hfib : ∀ x : X, (x : E3) = c 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = c (s : ℝ)) ∧ fromPath (qmk l) = h x)
    (hfib₂ : ∀ x : X, (x : E3) = c₂ 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = c₂ (s : ℝ)) ∧ fromPath (qmk l) = h x)
    {b : C(ℂ, T)} {b₂ : C(ℂ, T₂)} (hb : ∀ z, (b z : E3) = c z) (hb₂ : ∀ z, (b₂ z : E3) = c₂ z)
    {q : ℕ} (hord : ∀ k, k ∈ fibreOrders h ↔ k ∣ q) :
    ∃ K s s₂ : ℤ, IsUnit s ∧ IsUnit s₂ ∧ ∀ x y : ℤ × ℤ, (x, y) ∈ pairPeriods b b₂ X ↔
      ∃ n : ℤ, x.1 = q * n ∧ y.1 = q * n ∧ s * x.2 + s₂ * y.2 = K * n := by
  classical
  have hclosed := hX.polyhedron.isCompact.isClosed
  have hTX : T ⊆ X := fun z hz => hclosed.frontier_subset (hfr ▸ Or.inl hz)
  have hT₂X : T₂ ⊆ X := fun z hz => hclosed.frontier_subset (hfr ▸ Or.inr hz)
  have hTcl := hc.isClosed
  have hT₂cl := hc₂.isClosed
  have hTpre : IsPreconnected T := hc.range_eq ▸ isPreconnected_range hc.continuous
  have hT₂pre : IsPreconnected T₂ := hc₂.range_eq ▸ isPreconnected_range hc₂.continuous
  -- the components
  have hsub : ∀ S ⊆ frontier X, IsPreconnected S → (S ∩ T).Nonempty → S ⊆ T := fun S hS hSp hSn =>
    ((isPreconnected_iff_subset_of_disjoint_closed.1 hSp T T₂ hTcl hT₂cl (hfr ▸ hS)
      (by rw [hd.inter_eq, inter_empty])).resolve_right fun h2 => by
        obtain ⟨z, hz, hzT⟩ := hSn
        exact disjoint_left.1 hd hzT (h2 hz))
  have hsub₂ : ∀ S ⊆ frontier X, IsPreconnected S → (S ∩ T₂).Nonempty → S ⊆ T₂ :=
    fun S hS hSp hSn =>
    ((isPreconnected_iff_subset_of_disjoint_closed.1 hSp T T₂ hTcl hT₂cl (hfr ▸ hS)
      (by rw [hd.inter_eq, inter_empty])).resolve_left fun h2 => by
        obtain ⟨z, hz, hzT⟩ := hSn
        exact disjoint_left.1 hd (h2 hz) hzT)
  have hcomp : connectedComponentIn (frontier X) (c 0) = T := Subset.antisymm
    (hsub _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
      ⟨c 0, mem_connectedComponentIn (hfr ▸ Or.inl (hc.apply_mem 0)), hc.apply_mem 0⟩)
    (hTpre.subset_connectedComponentIn (hc.apply_mem 0) (hfr ▸ subset_union_left))
  have hcomp₂ : connectedComponentIn (frontier X) (c₂ 0) = T₂ := Subset.antisymm
    (hsub₂ _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
      ⟨c₂ 0, mem_connectedComponentIn (hfr ▸ Or.inr (hc₂.apply_mem 0)), hc₂.apply_mem 0⟩)
    (hT₂pre.subset_connectedComponentIn (hc₂.apply_mem 0) (hfr ▸ subset_union_right))
  have hne : ¬ IsConnected (frontier X) := fun hconn =>
    disjoint_left.1 hd (hsub _ Subset.rfl hconn.isPreconnected
      ⟨c 0, hfr ▸ Or.inl (hc.apply_mem 0), hc.apply_mem 0⟩ (hfr ▸ Or.inr (hc₂.apply_mem 0)))
      (hc₂.apply_mem 0)
  set x₀ : X := ⟨c 0, hTX (hc.apply_mem 0)⟩
  obtain ⟨r, n, α, β, φ, e, hn, hα, hco, hφ, hφd, hφfr, hφcomp, hcov, hper, i, j, hi, -, hij⟩ :=
    exists_levelTori hX hne x₀
  -- two circles
  obtain ⟨a, ha⟩ := hcov (c 0) (hfr ▸ Or.inl (hc.apply_mem 0))
  obtain ⟨a₂, ha₂⟩ := hcov (c₂ 0) (hfr ▸ Or.inr (hc₂.apply_mem 0))
  have himg : ∀ {T : Set E3} {z : E3} {k : Fin n}, connectedComponentIn (frontier X) z = T →
      z ∈ Subtype.val '' range (φ k) → Subtype.val '' range (φ k) = T := by
    rintro T _ k hT ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [← hT, hφcomp]
  have haT := himg hcomp ha
  have haT₂ := himg hcomp₂ ha₂
  have hab : a ≠ a₂ := fun he => disjoint_left.1 hd (hc.apply_mem 0)
    (show c 0 ∈ T₂ by rw [← haT₂, ← he, haT]; exact hc.apply_mem 0)
  have hall : ∀ k, k = a ∨ k = a₂ := fun k => by
    have hk0 : (φ k (1, 1) : E3) ∈ Subtype.val '' range (φ k) :=
      mem_image_of_mem _ (mem_range_self _)
    rcases (hfr.subset (hφfr k hk0) : _ ∈ T ∪ T₂) with h1 | h1
    · rw [← haT] at h1
      obtain ⟨z, hz, hze⟩ := h1
      exact .inl (by_contra fun hne => disjoint_left.1 (hφd hne) (mem_range_self _)
        (Subtype.ext hze ▸ hz))
    · rw [← haT₂] at h1
      obtain ⟨z, hz, hze⟩ := h1
      exact .inr (by_contra fun hne => disjoint_left.1 (hφd hne) (mem_range_self _)
        (Subtype.ext hze ▸ hz))
  obtain rfl : n = 2 := by
    refine le_antisymm ?_ hn
    calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ ≤ ({a, a₂} : Finset (Fin n)).card :=
        Finset.card_le_card fun k _ => by simp [hall k]
      _ ≤ 2 := Finset.card_le_two
  have hsum : ∀ P : Fin 2 → ℤ, ∑ k, P k = P a + P a₂ := fun P => by
    rw [← Finset.sum_pair hab]
    exact Finset.sum_congr (Finset.ext fun k => by simp [hall k]).symm fun _ _ => rfl
  -- two homomorphisms
  obtain ⟨F, hF, hFa, hFb, -⟩ := exists_pair_class (α := α) (β := β) hab
  let L : ℤ := ∏ l, (α l : ℤ)
  obtain ⟨F₀, hF₀, -⟩ := (exists_hom_values_iff (α := α) (β := β) (H := L)
    (P := fun k => if k = a then -∑ l, -β l * ∏ l' ∈ Finset.univ.erase l, (α l' : ℤ) else 0)).2
    ⟨fun l => -β l * ∏ l' ∈ Finset.univ.erase l, (α l' : ℤ), fun l => by
      rw [show L = α l * ∏ l' ∈ Finset.univ.erase l, (α l' : ℤ) from
        (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm]
      ring, by simp⟩
  have hF₀' : F₀ fibre ≠ 1 := by
    rw [hF₀]
    exact fun h1 => Finset.prod_ne_zero_iff.2
      (fun l _ => by have := hα l; positivity) (ofAdd_eq_one.1 h1)
  obtain ⟨s, m, m', hs, hm, hem, hper₁⟩ := exists_torus_periods hX (hper a) ⟨i, j, hi, hij⟩
    (hφ a) hF (by rw [hFa]; exact isUnit_one) hF₀' hc hTX (hfr ▸ subset_union_left) haT hcomp
    hfib hb
  obtain ⟨s₂, m₂, m₂', hs₂, -, hem₂, hper₂⟩ := exists_torus_periods hX (hper a₂) ⟨i, j, hi, hij⟩
    (hφ a₂) hF (by rw [hFb]; exact isUnit_one.neg) hF₀' hc₂ hT₂X (hfr ▸ subset_union_right) haT₂
    hcomp₂ hfib₂ hb₂
  obtain rfl : m = m₂ := by
    have h1 := congrArg (fun z => toAdd (F₀ z)) (hem.symm.trans hem₂)
    simp only [map_zpow, toAdd_zpow, smul_eq_mul] at h1
    exact mul_right_cancel₀
      (fun h0 : toAdd (F₀ fibre) = 0 => hF₀' (Multiplicative.toAdd.injective h0)) h1
  -- the orders
  have hzp : Subgroup.zpowers (e (h x₀)) = Subgroup.zpowers fibre := by
    rcases Int.isUnit_iff.1 hm with rfl | rfl
    · rw [hem, zpow_one]
    · rw [hem, zpow_neg_one, Subgroup.zpowers_inv]
  have := isConnected_iff_connectedSpace.1 hX.isConnected
  have := hX.isManifold.pathConnectedSpace
  have hpath : IsPathConnected X := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hiff := fun k : ℕ => mem_fibreOrders_iff hX.isFibreClass hpath (m := 1) e hzp
    (fun l => by have := hα l; omega) (k := k)
  have hdiv : ∀ l, α l ∣ q := fun l => (hord _).1 ((hiff _).2 (.inr ⟨l, dvd_rfl⟩))
  have hmax : q = 1 ∨ ∃ l, α l = q := ((hiff q).1 ((hord q).2 dvd_rfl)).imp_right
    fun ⟨l, hl⟩ => ⟨l, Nat.dvd_antisymm (hdiv l) hl⟩
  choose Q hQ using hdiv
  -- the pairs
  refine ⟨m * (-∑ l, -β l * Q l + (s * m' + s₂ * m₂') * q) , s, s₂, hs, hs₂,
    fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨f, g, g₂, hf, hgf, hg₂f, hx, hy⟩
    let G : C(X, Circle) := ⟨X.domRestrict f, hf.domRestrict⟩
    have h1 := hper₁ G
    have h2 := hper₂ G
    rw [show G.comp ⟨inclusion hTX, continuous_inclusion hTX⟩ = g from
      ContinuousMap.ext fun z => (hgf z).symm, hx] at h1
    rw [show G.comp ⟨inclusion hT₂X, continuous_inclusion hT₂X⟩ = g₂ from
      ContinuousMap.ext fun z => (hg₂f z).symm, hy] at h2
    obtain ⟨D, hD, hDsum⟩ := (exists_hom_values_iff (α := α) (β := β)
      (H := toAdd (circleHom G x₀ (e.symm fibre)))
      (P := fun k => toAdd (circleHom G x₀ (e.symm (periph k))))).1
      ⟨(circleHom G x₀).comp e.symm.toMonoidHom, rfl, fun k => rfl⟩
    set H := toAdd (circleHom G x₀ (e.symm fibre))
    obtain ⟨k, hk⟩ : (q : ℤ) ∣ H := by
      rcases hmax with rfl | ⟨l, hl⟩
      · simp
      · have hdvd : (α l : ℤ) ∣ β l * H :=
          ⟨-D l, by linear_combination hD l⟩
        exact hl ▸ (hco l).dvd_of_dvd_mul_left hdvd
    have hDk : ∀ l, D l = -β l * Q l * k := fun l => by
      refine mul_left_cancel₀ (show (α l : ℤ) ≠ 0 by have := hα l; omega) ?_
      have hq' : (q : ℤ) = α l * Q l := by exact_mod_cast hQ l
      linear_combination hD l - β l * hk - β l * k * hq'
    rw [Finset.sum_congr rfl (fun l _ => hDk l), ← Finset.sum_mul, hsum] at hDsum
    dsimp only at h1 h2
    subst h1 h2
    refine ⟨m * k, by simp only [hk]; ring, by simp only [hk]; ring, ?_⟩
    simp only
    rcases Int.isUnit_iff.1 hs with rfl | rfl <;> rcases Int.isUnit_iff.1 hs₂ with rfl | rfl <;>
      rcases Int.isUnit_iff.1 hm with rfl | rfl <;> simp only [hk] <;>
      linear_combination hDsum
  · rintro ⟨k, hx, hy, hxy⟩
    -- the values asked for
    set H : ℤ := q * (m * k) with hH
    let P : Fin 2 → ℤ := fun l => if l = a then s * (x.2 - m' * H) else s₂ * (y.2 - m₂' * H)
    obtain ⟨ψ, hψ, hψP⟩ := (exists_hom_values_iff (α := α) (β := β) (H := H) (P := P)).2
      ⟨fun l => -β l * Q l * (m * k), fun l => by
        have hq' : (q : ℤ) = α l * Q l := by exact_mod_cast hQ l
        rw [hH, hq']
        ring, by
        rw [← Finset.sum_mul, hsum]
        simp only [P, if_true, if_neg hab.symm]
        rcases Int.isUnit_iff.1 hs with rfl | rfl <;>
          rcases Int.isUnit_iff.1 hs₂ with rfl | rfl <;>
          rcases Int.isUnit_iff.1 hm with rfl | rfl <;> simp only [hH] <;>
          linear_combination hxy⟩
    obtain ⟨G, hG⟩ := exists_circleMap_of_hom hX.polyhedron hX.isManifold hX.isConnected x₀
      (ψ.comp e.toMonoidHom)
    refine ⟨fun z => if hz : z ∈ X then G ⟨z, hz⟩ else 1,
      G.comp ⟨inclusion hTX, continuous_inclusion hTX⟩,
      G.comp ⟨inclusion hT₂X, continuous_inclusion hT₂X⟩, ?_, fun z => ?_, fun z => ?_, ?_, ?_⟩
    · exact continuousOn_iff_continuous_domRestrict.2
        (G.continuous.congr fun z => by simp [z.2])
    · simp [hTX z.2, inclusion]
    · simp [hT₂X z.2, inclusion]
    · have hmm : m * m = 1 := Int.isUnit_mul_self hm
      rw [hper₁ G, hG]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply, hψ, hψP,
        toAdd_ofAdd, P, if_true]
      refine Prod.ext ?_ ?_
      · simp only [hx, hH]
        linear_combination (q * k) * hmm
      · simp only
        linear_combination (x.2 - m' * H) * Int.isUnit_mul_self hs
    · have hmm : m * m = 1 := Int.isUnit_mul_self hm
      rw [hper₂ G, hG]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply, hψ, hψP,
        toAdd_ofAdd, P, if_neg hab.symm]
      refine Prod.ext ?_ ?_
      · simp only [hy, hH]
        linear_combination (q * k) * hmm
      · simp only
        linear_combination (y.2 - m₂' * H) * Int.isUnit_mul_self hs₂

/-- **Maps with periods of a level extend.**  Maps of two disjoint tori whose periods are those of
a map of a set around them extend over the set. -/
theorem exists_extension_of_mem_pairPeriods {T T₂ Y : Set E3} {b : C(ℂ, T)} {b₂ : C(ℂ, T₂)}
    (hb : IsLatticeCover b) (hb₂ : IsLatticeCover b₂) (hT : IsClosed T) (hT₂ : IsClosed T₂)
    (hd : Disjoint T T₂) (g : C(T, Circle)) (g₂ : C(T₂, Circle))
    (hg : (periods b g, periods b₂ g₂) ∈ pairPeriods b b₂ Y) :
    ∃ F : E3 → Circle, ContinuousOn F Y ∧ (∀ x : T, F x = g x) ∧ ∀ x : T₂, F x = g₂ x := by
  obtain ⟨f, k, k₂, hf, hk, hk₂, hp, hp₂⟩ := hg
  obtain ⟨ψ, hψ⟩ := hb.periods_eq_zero_iff.1
    (show periods b (g / k) = 0 by rw [hb.periods_div, hp, sub_self])
  obtain ⟨ψ₂, hψ₂⟩ := hb₂.periods_eq_zero_iff.1
    (show periods b₂ (g₂ / k₂) = 0 by rw [hb₂.periods_div, hp₂, sub_self])
  obtain ⟨Ψ, hΨ⟩ := ContinuousMap.exists_restrict_eq hT ψ
  obtain ⟨Ψ₂, hΨ₂⟩ := ContinuousMap.exists_restrict_eq hT₂ ψ₂
  obtain ⟨κ, hκ, hκ₂, -⟩ := exists_continuous_zero_one_of_isClosed hT hT₂ hd
  refine ⟨fun x => f x * Circle.exp (2 * Real.pi * ((1 - κ x) * Ψ x + κ x * Ψ₂ x)),
    hf.mul (g := fun x => Circle.exp (2 * Real.pi * ((1 - κ x) * Ψ x + κ x * Ψ₂ x)))
      (by fun_prop), fun x => ?_, fun x => ?_⟩
  · have h1 : Ψ (x : E3) = ψ x := DFunLike.congr_fun hΨ x
    simp only [hκ x.2, Pi.zero_apply, sub_zero, one_mul, zero_mul, add_zero, h1, hψ, ← hk,
      ContinuousMap.div_apply, mul_div_cancel]
  · have h1 : Ψ₂ (x : E3) = ψ₂ x := DFunLike.congr_fun hΨ₂ x
    simp only [hκ₂ x.2, Pi.one_apply, sub_self, one_mul, zero_mul, zero_add, h1, hψ₂, ← hk₂,
      ContinuousMap.div_apply, mul_div_cancel]

/-- **One twist fits both sides.**  Let the pairs over two levels be as in `exists_pairPeriods`
with one coprime first number, and let the first pieces have periods `(p, v)` and `(p, v')` that
pair with periods `(q * p, a)` and `(q * p, a')` of the unions.  A twist `j` of the outer tori that
carries `a'` to `a` gives one twist `k` of the inner tori that carries `v'` to `v` and the pairs
to pairs. -/
theorem exists_twist_of_relations {p q v v' a a' K K' j δ s s₂ s' s₂' : ℤ} (hp : p ≠ 0)
    (hpq : IsCoprime p q) (hδ : IsUnit δ) (hs : IsUnit s) (hs₂ : IsUnit s₂) (hs' : IsUnit s')
    (hs₂' : IsUnit s₂') (hrel : s * (q * v) + s₂ * a = K * p)
    (hrel' : s' * (q * v') + s₂' * a' = K' * p) (hj : j * (q * p) + δ * a' = a) :
    ∃ k ε : ℤ, IsUnit ε ∧ k * p + ε * v' = v ∧ ∀ n B B₂ : ℤ, s' * B + s₂' * B₂ = K' * n →
      s * (k * (q * n) + ε * B) + s₂ * (j * (q * n) + δ * B₂) = K * n := by
  set ε := s * s₂ * δ * s' * s₂' with hε
  obtain ⟨k, hk⟩ : p ∣ v - ε * v' := by
    refine hpq.dvd_of_dvd_mul_left ⟨s * (K - s₂ * δ * s₂' * K' - s₂ * j * q), ?_⟩
    linear_combination s * hrel - (s * s₂ * δ * s₂') * hrel' + (s * s₂) * hj -
      (q * v) * Int.isUnit_mul_self hs + (s * s₂ * δ * a') * Int.isUnit_mul_self hs₂'
  refine ⟨k, ε, ((((hs.mul hs₂).mul hδ).mul hs').mul hs₂'), by linear_combination -hk, ?_⟩
  intro n B B₂ hB
  refine mul_left_cancel₀ hp ?_
  linear_combination -(n * q * s) * hk + n * s₂ * hj + n * hrel +
    (s₂ * δ * s₂' * p) * hB - (n * s₂ * δ * s₂') * hrel' +
    s₂ * δ * s₂' * s' * (p * B - n * q * v') * Int.isUnit_mul_self hs -
    s₂ * δ * (p * B₂ - n * a') * Int.isUnit_mul_self hs₂'

end LowDimensionalTopology.Tower

end
