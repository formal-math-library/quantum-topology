/-
The functions seen at two more points, which vanish at one or both of them.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Functions

/-!
# Functions at the two branches of a node

For points labelled by `Option (Option ι)` on a compact connected Riemann surface let `b` be the
point `none` and `a` the point `some none`.  The functions with poles at the other points and at
`a` which vanish at `b` have the properties needed for extending blocks to a highest weight module
at `a`: any finite jet at `a` of order at most two is taken, and those vanishing twice at `a` have
finite codimension modulo the power series.  Those vanishing at `a` as well are the functions
vanishing at both points.

## Main results

* `CFT.InsertionData.mem_nodeExpansions_iff`.
* `CFT.InsertionData.isExpansionIdeal_vanishingPart`.
* `CFT.InsertionData.finite_quotient_vanishingPart_two`.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open CFT.Propagation

noncomputable section

/-- A subspace which, with a finitely generated one, contains one of finite codimension has
finite codimension. -/
theorem Submodule.finite_quotient_of_le_sup {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    {G W F : Submodule k M} [Module.Finite k (M ⧸ G)] (hF : F.FG) (hle : G ≤ W ⊔ F) :
    Module.Finite k (M ⧸ W) := by
  set N := F.map W.mkQ
  have : Module.Finite k N := Module.Finite.iff_fg.2 (hF.map _)
  have hker : G ≤ LinearMap.ker (N.mkQ ∘ₗ W.mkQ) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    refine hle.trans (sup_le (fun x hx => ?_) (Submodule.le_comap_map _ _))
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 hx]
    exact N.zero_mem
  have : Module.Finite k ((M ⧸ W) ⧸ N) := by
    refine Module.Finite.of_surjective (G.liftQ _ hker) ?_
    intro z
    obtain ⟨y, rfl⟩ := N.mkQ_surjective z
    obtain ⟨x, rfl⟩ := W.mkQ_surjective y
    exact ⟨G.mkQ x, rfl⟩
  exact Module.Finite.of_submodule_quotient N

namespace CFT.InsertionData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- An expansion without poles begins with the value of the function, if it is continuous. -/
theorem coeff_zero_eq_apply {κ : Type*} (P : InsertionData X κ) (j : κ) {f : X → ℂ}
    {c : LaurentSeries ℂ} (hc : c.IsExpansionAtZero (f ∘ (P.coord j).symm))
    (h0 : VanishesBelow 0 c) (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (P.point j)) :
    c.coeff 0 = f (P.point j) := by
  obtain ⟨A, hA, hF, hco⟩ := hc.exists_eq_zpow_mul (N := 0) h0
  have h := hco 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    TopologicalRecursion.constantCoeff_taylorSeries, Nat.cast_zero, add_zero] at h
  obtain ⟨-, hsrc, hzero⟩ := P.2 j
  have hsymm : (P.coord j).symm 0 = P.point j := by rw [← hzero]; exact (P.coord j).left_inv hsrc
  have hcont : ContinuousAt (f ∘ (P.coord j).symm) 0 :=
    (hsymm.symm ▸ hf.continuousAt).comp
      ((P.coord j).continuousAt_symm (hzero ▸ (P.coord j).map_source hsrc))
  rw [← h, ← hsymm]
  refine tendsto_nhds_unique (l := 𝓝[≠] (0 : ℂ)) (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [hF] with s hs
  simpa using hs

variable {ι : Type*}

/-- The series without poles at one more point begins with the value. -/
theorem exists_expansion_none_value [Finite ι] (P : InsertionData X (Option ι)) {f : X → ℂ}
    (hf : ∀ p ∉ range P.forgetNone.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) :
    ∃ e : LaurentSeries ℂ, e.IsExpansionAtZero (f ∘ (P.coord none).symm) ∧
      VanishesBelow 0 e ∧ e.coeff 0 = f (P.point none) := by
  obtain ⟨e, he, he0⟩ := P.exists_expansion_none hf
  exact ⟨e, he, he0, P.coeff_zero_eq_apply none he he0 (hf _ P.point_none_notMem)⟩

variable [Finite ι] (Q : InsertionData X (Option (Option ι)))

/-- A function of the points other than the two, expanded at all. -/
theorem exists_twoPoint_extension {f : X → ℂ} {c : ι → LaurentSeries ℂ}
    (hf : ∀ p ∉ range Q.forgetNone.forgetNone.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p)
    (hc : ∀ i, (c i).IsExpansionAtZero (f ∘ (Q.forgetNone.forgetNone.coord i).symm)) :
    ∃ d ∈ Q.expansions, VanishesBelow 0 (d none) ∧ VanishesBelow 0 (d (some none)) ∧
      (d none).coeff 0 = f (Q.point none) ∧ (d (some none)).coeff 0 = f (Q.point (some none)) ∧
      ∀ i, d (some (some i)) = c i := by
  obtain ⟨ea, hea, hea0, heav⟩ := Q.forgetNone.exists_expansion_none_value hf
  have hf' : ∀ p ∉ range Q.forgetNone.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p := fun p hp =>
    hf p fun h => hp (Q.forgetNone.mem_range_point_iff.2 (.inr h))
  obtain ⟨eb, heb, heb0, hebv⟩ := Q.exists_expansion_none_value hf'
  refine ⟨fun j => j.elim eb fun k => k.elim ea c,
    ⟨f, fun p hp => hf' p fun h => hp (Q.mem_range_point_iff.2 (.inr h)), fun j => ?_⟩,
    heb0, hea0, hebv, heav, fun i => rfl⟩
  rcases j with _ | _ | i
  · exact heb
  · exact hea
  · exact hc i

variable [CompactSpace X] [ConnectedSpace X] [Nonempty ι]

/-- A family is determined by its restriction to the other points. -/
theorem eq_of_restrict_eq {d e : Option (Option ι) → LaurentSeries ℂ} (hd : d ∈ Q.expansions)
    (he : e ∈ Q.expansions) (h : ∀ i, d (some (some i)) = e (some (some i))) : d = e := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact sub_eq_zero.1 (Q.eq_zero_of_apply_eq_zero (sub_mem hd he) (j := some (some i))
    (by rw [Pi.sub_apply, h, sub_self]))

omit [Nonempty ι] in
/-- The functions vanishing at the two points, by their expansions there. -/
theorem mem_nodeExpansions_iff [Nonempty ι] {c : ι → LaurentSeries ℂ} :
    c ∈ Q.forgetNone.forgetNone.nodeExpansions (Q.point (some none)) (Q.point none) ↔
      c ∈ vanishingPart (vanishingPart Q.expansions 1) 1 := by
  constructor
  · rintro ⟨f, hf, hc, hfa, hfb⟩
    obtain ⟨d, hd, hb0, ha0, hbv, hav, hdc⟩ := Q.exists_twoPoint_extension hf hc
    have h1 : ∀ {j}, VanishesBelow 0 (d j) → (d j).coeff 0 = 0 → VanishesBelow 1 (d j) :=
      fun h h0 n hn => by
        rcases (show n < 0 ∨ n = 0 by omega) with hn' | rfl
        exacts [h n hn', h0]
    exact ⟨fun k => d (some k), ⟨d, hd, h1 hb0 (hbv.trans hfb), fun _ => rfl⟩,
      h1 ha0 (hav.trans hfa), hdc⟩
  · rintro ⟨e, ⟨d, hd, hdb, hde⟩, hea, hec⟩
    have h1 := Q.restrict_mem_expansions hd (hdb.mono zero_le_one)
    obtain ⟨f, hf, hc⟩ := Q.forgetNone.restrict_mem_expansions h1
      (show VanishesBelow 0 (d (some none)) from hde none ▸ hea.mono zero_le_one)
    refine ⟨f, hf, fun i => (hde (some i)).trans (hec i) ▸ hc i, ?_, ?_⟩ <;>
      obtain ⟨d', hd', -, -, hbv, hav, hdc⟩ := Q.exists_twoPoint_extension hf hc <;>
      obtain rfl : d' = d := Q.eq_of_restrict_eq hd' hd hdc
    · rw [← hav, hde none, hea 0 zero_lt_one]
    · rw [← hbv, hdb 0 zero_lt_one]

/-- A family with the value `1` at `none` which vanishes twice at `some none`. -/
theorem exists_unit_none : ∃ d ∈ Q.expansions, VanishesBelow 0 (d none) ∧
    (d none).coeff 0 = 1 ∧ VanishesBelow 2 (d (some none)) := by
  have hne : Q.point none ≠ Q.point (some none) := fun h =>
    Option.some_ne_none none (Q.point_injective h).symm
  obtain ⟨f, hf, hm, hfb, hfa⟩ := Q.forgetNone.forgetNone.exists_separating hne
    (fun ⟨i, hi⟩ => Option.some_ne_none _ (Q.point_injective hi))
    Q.forgetNone.point_none_notMem
  choose c hc using fun i => Q.forgetNone.forgetNone.exists_expansion hm i
  obtain ⟨d, hd, hb0, ha0, hbv, hav, -⟩ := Q.exists_twoPoint_extension hf hc
  have ha1 : VanishesBelow 1 (d (some none)) := fun n hn => by
    rcases (show n < 0 ∨ n = 0 by omega) with hn' | rfl
    exacts [ha0 n hn', hav.trans hfa]
  refine ⟨d * d, Q.mul_mem_expansions hd hd, (hb0.mul hb0).mono (by omega), ?_,
    (ha1.mul ha1).mono (by omega)⟩
  have h := hb0.coeff_mul hb0
  rw [add_zero, hbv, hfb, one_mul] at h
  exact h

/-- Every jet of order at most two at `some none` is that of a function vanishing at `none`. -/
theorem exists_vanishingPart_approx (a : LaurentSeries ℂ) {m : ℤ} (hm : m ≤ 2) :
    ∃ c ∈ vanishingPart Q.expansions 1, VanishesBelow m (c none - a) := by
  obtain ⟨c, hc, hca⟩ := Q.forgetNone.exists_expansions_approx a m
  obtain ⟨d, hd, hd0, hdc⟩ := Q.exists_extend_expansions hc
  obtain ⟨e, he, he0, he1, hea⟩ := Q.exists_unit_none
  refine ⟨fun k => (d - (d none).coeff 0 • e) (some k),
    ⟨d - (d none).coeff 0 • e, sub_mem hd (Submodule.smul_mem _ _ he), fun n hn => ?_, fun _ => rfl⟩,
    fun n hn => ?_⟩
  · rw [Pi.sub_apply, Pi.smul_apply, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rcases (show n < 0 ∨ n = 0 by omega) with hn' | rfl
    · rw [hd0 n hn', he0 n hn', mul_zero, sub_zero]
    · rw [he1, mul_one, sub_self]
  · have h := hca n hn
    simp only [Pi.sub_apply, Pi.smul_apply, HahnSeries.coeff_sub, HahnSeries.coeff_smul,
      hea n (lt_of_lt_of_le hn hm), smul_eq_mul, mul_zero, sub_zero, hdc] at h ⊢
    exact h

/-- The functions vanishing at `none` have what extending blocks to `some none` needs. -/
theorem isExpansionIdeal_vanishingPart [Fintype ι] :
    IsExpansionIdeal (vanishingPart Q.expansions 1) := by
  have hle : vanishingPart Q.expansions 1 ≤ Q.forgetNone.expansions := fun c ⟨d, hd, hd1, hdc⟩ => by
    rw [show c = fun k => d (some k) from funext fun k => (hdc k).symm]
    exact Q.restrict_mem_expansions hd (hd1.mono zero_le_one)
  refine ⟨fun c ⟨d, hd, hd1, hdc⟩ c' ⟨e, he, he1, hec⟩ =>
      ⟨d * e, Q.mul_mem_expansions hd he, (hd1.mul he1).mono (by omega), fun k => by
        rw [Pi.mul_apply, Pi.mul_apply, hdc, hec]⟩,
    fun c hc c' hc' => Q.forgetNone.sum_residuePairing_eq_zero (hle hc) (hle hc'),
    fun c hc h => Q.forgetNone.eq_zero_of_apply_eq_zero (hle hc) h,
    fun a => Q.exists_vanishingPart_approx a (by omega)⟩

/-- The functions vanishing at `none` and twice at `some none` have finite codimension modulo the
power series. -/
theorem finite_quotient_vanishingPart_two :
    Module.Finite ℂ ((ι → LaurentSeries ℂ) ⧸
      (vanishingPart (vanishingPart Q.expansions 1) 2 ⊔ powerTuples ι)) := by
  classical
  have hab : Q.point (some none) ≠ Q.point none := fun h =>
    Option.some_ne_none none (Q.point_injective h)
  have := Q.forgetNone.forgetNone.finite_quotient_nodeExpansions_sup_powerTuples hab
    Q.forgetNone.point_none_notMem
    (fun ⟨i, hi⟩ => Option.some_ne_none _ (Q.point_injective hi))
  obtain ⟨e, he, he1⟩ :=
    Q.exists_vanishingPart_approx (HahnSeries.single (1 : ℤ) (1 : ℂ)) le_rfl
  refine Submodule.finite_quotient_of_le_sup
    (G := Q.forgetNone.forgetNone.nodeExpansions (Q.point (some none)) (Q.point none) ⊔
      powerTuples ι)
    (F := ℂ ∙ fun i => e (some i)) (Submodule.fg_span_singleton _)
    (sup_le (fun c hc => ?_) (le_sup_right.trans le_sup_left))
  obtain ⟨d, hd, hd1, hdc⟩ := (Q.mem_nodeExpansions_iff).1 hc
  set r := (d none).coeff 1
  rw [show c = (fun i => (d - r • e) (some i)) + r • fun i => e (some i) by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hdc i, sub_add_cancel]]
  refine Submodule.add_mem_sup (Submodule.mem_sup_left ⟨d - r • e,
    sub_mem hd (Submodule.smul_mem _ _ he), fun n hn => ?_, fun i => rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have h := he1 n hn
  rw [HahnSeries.coeff_sub, sub_eq_zero] at h
  rw [Pi.sub_apply, Pi.smul_apply, HahnSeries.coeff_sub, HahnSeries.coeff_smul, h, smul_eq_mul]
  rcases (show n < 1 ∨ n = 1 by omega) with hn' | rfl
  · rw [hd1 n hn', HahnSeries.coeff_single_of_ne hn'.ne, mul_zero, sub_zero]
  · rw [HahnSeries.coeff_single_same, mul_one, sub_self]

end CFT.InsertionData
