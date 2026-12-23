/-
The functions with poles at marked points, seen at one more marked point.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Separation
import Canon.Lemmas.ConformalBlock.Finiteness.Residues
import Canon.Lemmas.ConformalBlock.Propagation.Algebraic
import Canon.Lemmas.StableMappingClass.Moduli.Covers.OrderFiniteness

/-!
# Functions seen at one more point

For marked points labelled by `Option ι` on a compact connected Riemann surface the expansions of
the functions holomorphic off the points are closed under products, have residues of sum zero,
are determined by the expansion at the point `none`, and take every finite jet there.  Forgetting
`none`, the functions holomorphic there are the functions of the remaining points, and those
vanishing to second order still have finite codimension modulo the power series.

## Main results

* `CFT.InsertionData.isExpansionSpace_expansions`.
* `CFT.InsertionData.finite_quotient_secondOrder`.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace LaurentSeries

/-- The order of a function with a non-zero expansion is that of the expansion. -/
theorem IsExpansionAtZero.meromorphicOrderAt_eq {c : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) (hc : c ≠ 0) :
    meromorphicOrderAt F 0 = (c.order : WithTop ℤ) := by
  obtain ⟨A, hA, hF, hco⟩ := h.exists_eq_zpow_mul (N := c.order)
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  refine (meromorphicOrderAt_eq_int_iff h.meromorphicAt).2 ⟨A, hA, ?_, ?_⟩
  · have h0 := hco 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      TopologicalRecursion.constantCoeff_taylorSeries, Nat.cast_zero, add_zero] at h0
    rw [h0]
    exact HahnSeries.coeff_order_eq_zero.not.2 hc
  · filter_upwards [hF] with s hs
    rw [hs, sub_zero, smul_eq_mul]

/-- A function with zero expansion has infinite order. -/
theorem IsExpansionAtZero.meromorphicOrderAt_eq_top {F : ℂ → ℂ}
    (h : (0 : LaurentSeries ℂ).IsExpansionAtZero F) : meromorphicOrderAt F 0 = ⊤ := by
  rw [meromorphicOrderAt_eq_top_iff]
  filter_upwards [h] with s hs
  have h0 : HasSum (fun _ : ℤ => (0 : ℂ)) (F s) := by simpa using hs
  exact h0.unique hasSum_zero

end LaurentSeries

namespace CFT.Propagation

/-- The families of `O` which vanish below `m` at `none`, restricted to the other points. -/
def vanishingPart {ι : Type*} (O : Submodule ℂ (Option ι → LaurentSeries ℂ)) (m : ℤ) :
    Submodule ℂ (ι → LaurentSeries ℂ) where
  carrier := {c | ∃ d ∈ O, VanishesBelow m (d none) ∧ ∀ i, d (some i) = c i}
  zero_mem' := ⟨0, zero_mem _, VanishesBelow.zero m, fun _ => rfl⟩
  add_mem' := fun ⟨d, hd, hd2, hdc⟩ ⟨e, he, he2, hec⟩ =>
    ⟨d + e, add_mem hd he, fun n hn => by
      rw [Pi.add_apply, HahnSeries.coeff_add, hd2 n hn, he2 n hn, add_zero],
      fun i => by rw [Pi.add_apply, Pi.add_apply, hdc, hec]⟩
  smul_mem' r _ := fun ⟨d, hd, hd2, hdc⟩ =>
    ⟨r • d, Submodule.smul_mem _ r hd, fun n hn => by
      rw [Pi.smul_apply, HahnSeries.coeff_smul, hd2 n hn, smul_zero],
      fun i => by rw [Pi.smul_apply, Pi.smul_apply, hdc]⟩

end CFT.Propagation

namespace CFT.InsertionData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}

section

variable {κ : Type*} (P : InsertionData X κ)

/-- The order at a marked point, read in the coordinate. -/
theorem order_point (f : X → ℂ) (j : κ) :
    RiemannSurface.order f (P.point j) = meromorphicOrderAt (f ∘ (P.coord j).symm) 0 := by
  obtain ⟨hφ, hsrc, hzero⟩ := P.2 j
  rw [order_eq_meromorphicOrderAt_of_mem_atlas f hφ hsrc, hzero]

/-- A function holomorphic off the points with expansions at them is meromorphic. -/
theorem meromorphicOn_of_expansion [Finite κ] {f : X → ℂ}
    (hf : ∀ p ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p)
    {c : κ → LaurentSeries ℂ} (hc : ∀ j, (c j).IsExpansionAtZero (f ∘ (P.coord j).symm)) :
    RiemannSurface.MeromorphicOn f univ := by
  intro x _
  by_cases hx : x ∈ range P.point
  · classical
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨hφ, hsrc, hzero⟩ := P.2 j
    set e := chartAt ℂ (P.point j)
    have hχ : (P.coord j ∘ e.symm) (e (P.point j)) = 0 := by
      rw [Function.comp_apply, e.left_inv (mem_chart_source ℂ _), hzero]
    have hm : _root_.MeromorphicAt (f ∘ (P.coord j).symm)
        ((P.coord j ∘ e.symm) (e (P.point j))) := by rw [hχ]; exact (hc j).meromorphicAt
    refine (hm.comp_analyticAt (P.analyticAt_coord_chart_symm j)).congr ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.continuousAt_symm
      (mem_chart_target ℂ _)).preimage_mem_nhds ((P.coord j).open_source.mem_nhds
        (show e.symm (e (P.point j)) ∈ (P.coord j).source by
          rw [e.left_inv (mem_chart_source ℂ _)]; exact hsrc)))] with w hw
    exact congrArg f ((P.coord j).left_inv hw)
  · refine (analyticAt_chart (mem_chart_source ℂ x) ?_).meromorphicAt
    exact eventually_of_mem ((finite_range P.point).isClosed.isOpen_compl.mem_nhds hx) hf

/-- A family of `P.expansions` vanishing at one point vanishes. -/
theorem eq_zero_of_apply_eq_zero [CompactSpace X] [ConnectedSpace X] [Finite κ]
    {c : κ → LaurentSeries ℂ} (hc : c ∈ P.expansions) {j : κ} (hj : c j = 0) : c = 0 := by
  obtain ⟨f, hf, hfc⟩ := hc
  have htop : RiemannSurface.order f (P.point j) = ⊤ := by
    rw [order_point]
    exact (hj ▸ hfc j).meromorphicOrderAt_eq_top
  funext i
  by_contra hi
  have h := order_eq_top_of_mem_connectedComponent (P.meromorphicOn_of_expansion hf hfc) htop
    (y := P.point i) (by simp [PreconnectedSpace.connectedComponent_eq_univ])
  rw [order_point, (hfc i).meromorphicOrderAt_eq hi] at h
  exact WithTop.coe_ne_top h

end

/-- The data of the points `some i`. -/
def forgetNone (P : InsertionData X (Option ι)) : InsertionData X ι :=
  ⟨(Function.Embedding.some.trans P.1.1, fun i => P.coord (some i)), fun i => P.2 (some i)⟩

variable (P : InsertionData X (Option ι))

/-- The point `none` is not one of the others. -/
theorem point_none_notMem : P.point none ∉ range P.forgetNone.point := fun ⟨i, hi⟩ =>
  Option.some_ne_none i (P.point_injective hi)

/-- The points are `none` and the others. -/
theorem mem_range_point_iff {p : X} :
    p ∈ range P.point ↔ p = P.point none ∨ p ∈ range P.forgetNone.point := by
  constructor
  · rintro ⟨_ | i, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩

/-- A function of the remaining points has an expansion without poles at `none`. -/
theorem exists_expansion_none [Finite ι] {f : X → ℂ}
    (hf : ∀ p ∉ range P.forgetNone.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) :
    ∃ e : LaurentSeries ℂ, e.IsExpansionAtZero (f ∘ (P.coord none).symm) ∧
      Propagation.VanishesBelow 0 e := by
  obtain ⟨hφ, hsrc, hzero⟩ := P.2 none
  have hsymm0 : (P.coord none).symm 0 = P.point none := by
    rw [← hzero]; exact (P.coord none).left_inv hsrc
  have han : AnalyticAt ℂ (f ∘ (P.coord none).symm) 0 := by
    have h := analyticAt_chart (x := P.point none) (mem_chart_source ℂ _)
      (eventually_of_mem ((finite_range P.forgetNone.point).isClosed.isOpen_compl.mem_nhds
        P.point_none_notMem) hf)
    refine ((h.comp_of_eq (P.analyticAt_chart_coord_symm none)
      (by rw [Function.comp_apply, hsymm0]))).congr ?_
    filter_upwards [((P.coord none).continuousAt_symm
      (hzero ▸ (P.coord none).map_source hsrc)).preimage_mem_nhds
        ((chartAt ℂ (P.point none)).open_source.mem_nhds
          (hsymm0.symm ▸ mem_chart_source ℂ _))] with s hs
    exact congrArg f ((chartAt ℂ (P.point none)).left_inv hs)
  exact LaurentSeries.exists_isExpansionAtZero_of_analyticAt han

/-- The families of the remaining points are those without poles at `none`. -/
theorem exists_extend_expansions [Finite ι] {c : ι → LaurentSeries ℂ}
    (hc : c ∈ P.forgetNone.expansions) :
    ∃ d ∈ P.expansions, Propagation.VanishesBelow 0 (d none) ∧ ∀ i, d (some i) = c i := by
  obtain ⟨f, hf, hfc⟩ := hc
  obtain ⟨e, he, he0⟩ := P.exists_expansion_none hf
  refine ⟨fun j => j.elim e c, ⟨f, fun p hp => hf p fun h => hp (P.mem_range_point_iff.2 (.inr h)),
    fun j => ?_⟩, he0, fun i => rfl⟩
  cases j with
  | none => exact he
  | some i => exact hfc i

/-- A function without pole at `none` is a function of the remaining points. -/
theorem restrict_mem_expansions [Finite ι] {d : Option ι → LaurentSeries ℂ}
    (hd : d ∈ P.expansions) (h0 : Propagation.VanishesBelow 0 (d none)) :
    (fun i => d (some i)) ∈ P.forgetNone.expansions := by
  classical
  obtain ⟨f, hf, hfc⟩ := hd
  obtain ⟨A, hA, hfA, -⟩ := (hfc none).exists_eq_zpow_mul (N := 0) h0
  obtain ⟨hφ, hsrc, hzero⟩ := P.2 none
  set φ := P.coord none
  refine ⟨Function.update f (P.point none) (A 0), fun p hp => ?_, fun i => ?_⟩
  · rcases eq_or_ne p (P.point none) with rfl | hne
    · have heq : Function.update f (P.point none) (A 0) =ᶠ[𝓝 (P.point none)] A ∘ φ := by
        have hA' : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 → f (φ.symm s) = A s := by
          filter_upwards [eventually_nhdsWithin_iff.1 hfA] with s hs hs0
          simpa using hs hs0
        have ht : Tendsto φ (𝓝 (P.point none)) (𝓝 0) := hzero ▸ (φ.continuousAt hsrc).tendsto
        filter_upwards [φ.open_source.mem_nhds hsrc,
          ht.eventually hA'] with y hy hy'
        rcases eq_or_ne y (P.point none) with rfl | hyne
        · rw [Function.update_self, Function.comp_apply, hzero]
        · rw [Function.update_of_ne hyne, Function.comp_apply]
          have h := hy' fun h => hyne (φ.injOn hy hsrc (h.trans hzero.symm))
          rwa [φ.left_inv hy] at h
      exact ((mdifferentiableAt_iff_differentiableAt.2 (hzero.symm ▸ hA.differentiableAt)).comp _
        ((contMDiffAt_of_mem_maximalAtlas (n := ω) hφ hsrc).mdifferentiableAt
          (by simp))).congr_of_eventuallyEq heq
    · refine (hf p fun h => (P.mem_range_point_iff.1 h).elim hne hp).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hne] with y hy
      exact Function.update_of_ne hy _ _
  · refine (hfc (some i)).of_eventuallyEq ?_
    obtain ⟨hψ, hsrci, hzeroi⟩ := P.2 (some i)
    have hsymm : (P.coord (some i)).symm 0 = P.point (some i) := by
      rw [← hzeroi]; exact (P.coord (some i)).left_inv hsrci
    have hne : (P.coord (some i)).symm 0 ≠ P.point none := by
      rw [hsymm]; exact fun h => Option.some_ne_none i (P.point_injective h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (((P.coord (some i)).continuousAt_symm
      (hzeroi ▸ (P.coord (some i)).map_source hsrci)).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hne))] with s hs
    exact (Function.update_of_ne hs _ _).symm

section Compact

variable [CompactSpace X] [ConnectedSpace X] [Fintype ι] [Nonempty ι]

omit [Fintype ι] in
/-- A function with any given order at `none`, and poles only at the marked points. -/
theorem exists_expansions_order (n : ℤ) :
    ∃ c ∈ P.expansions, Propagation.VanishesBelow n (c none) ∧ (c none).coeff n ≠ 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  set b : ℤ := 2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) + 1
  set D : X →₀ ℤ :=
    Finsupp.single (P.point none) (-n) + Finsupp.single (P.point (some i)) (b + |n|) with hDdef
  have hne : P.point (some i) ≠ P.point none :=
    fun h => Option.some_ne_none i (P.point_injective h)
  have hD : ∀ y, D y =
      (if y = P.point none then -n else 0) + if y = P.point (some i) then b + |n| else 0 :=
    fun y => by
      rw [hDdef, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      simp only [eq_comm]
  have hdeg : b ≤ componentDegree (P.point none) D := by
    simp [hDdef, componentDegree, PreconnectedSpace.connectedComponent_eq_univ]
    linarith [le_abs_self n]
  obtain ⟨f, hf, hfD, hfQ⟩ := hasSharpSeries (X := X) (P.point none) D hdeg
  obtain ⟨u, huo, hum, hud, -⟩ := exists_holomorphic_representative hf
  choose c hc using fun j => P.exists_expansion hum j
  refine ⟨c, ⟨u, fun p hp => hud p ((le_trans ?_ (hfD p))), hc⟩, ?_⟩
  · rw [hD, if_neg fun (h : p = P.point none) => hp ⟨none, h.symm⟩,
      if_neg fun (h : p = P.point (some i)) => hp ⟨some i, h.symm⟩]
    simp
  have hord : meromorphicOrderAt (u ∘ (P.coord none).symm) 0 = (n : WithTop ℤ) := by
    rw [← P.order_point, huo, hfQ, hD, if_pos rfl, if_neg hne.symm, add_zero, neg_neg]
  have hne0 : c none ≠ 0 := fun h0 => by
    have h1 := hc none
    rw [h0] at h1
    rw [h1.meromorphicOrderAt_eq_top] at hord
    exact WithTop.top_ne_coe hord
  rw [(hc none).meromorphicOrderAt_eq hne0, WithTop.coe_inj] at hord
  subst hord
  exact ⟨fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm,
    HahnSeries.coeff_order_eq_zero.not.2 hne0⟩

omit [Fintype ι] in
/-- Every finite jet at `none` is that of a function with poles at the marked points. -/
theorem exists_expansions_approx (a : LaurentSeries ℂ) (m : ℤ) :
    ∃ c ∈ P.expansions, Propagation.VanishesBelow m (c none - a) := by
  suffices h : ∀ (d : ℕ) (a : LaurentSeries ℂ) (n : ℤ), n + d = m →
      Propagation.VanishesBelow n a → ∃ c ∈ P.expansions, Propagation.VanishesBelow m (c none - a) by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, zero_mem _, by simpa using Propagation.VanishesBelow.zero m⟩
    · refine h (m - min a.order m).toNat a (min a.order m) (by omega) fun k hk => ?_
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hk (min_le_left _ _))
  intro d
  induction d with
  | zero =>
    intro a n hn ha
    refine ⟨0, zero_mem _, fun k hk => ?_⟩
    rw [Pi.zero_apply, HahnSeries.coeff_sub, ha k (by omega), HahnSeries.coeff_zero, sub_zero]
  | succ d ih =>
    intro a n hn ha
    obtain ⟨c, hc, hcn, hcne⟩ := P.exists_expansions_order n
    set r := a.coeff n / (c none).coeff n with hr
    obtain ⟨e, he, hev⟩ := ih (a - r • c none) (n + 1) (by omega) fun k hk => by
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases (show k < n ∨ k = n by omega) with hk' | rfl
      · rw [ha k hk', hcn k hk', mul_zero, sub_zero]
      · rw [hr, div_mul_cancel₀ _ hcne, sub_self]
    refine ⟨e + r • c, add_mem he (Submodule.smul_mem _ r hc), fun k hk => ?_⟩
    rw [show (e + r • c) none - a = e none - (a - r • c none) by
      simp only [Pi.add_apply, Pi.smul_apply]; abel]
    exact hev k hk

/-- The expansions of the functions holomorphic off the points satisfy what propagation needs. -/
theorem isExpansionSpace_expansions : Propagation.IsExpansionSpace P.expansions where
  mul_mem _ hc _ hd := P.mul_mem_expansions hc hd
  const_mem := P.one_mem_expansions
  residue _ hc _ hd := P.sum_residuePairing_eq_zero hc hd
  eq_zero _ hc h := P.eq_zero_of_apply_eq_zero hc h
  approx a := P.exists_expansions_approx a 0

/-- The families vanishing to second order at `none` have finite codimension modulo the power
series. -/
theorem finite_quotient_secondOrder :
    Module.Finite ℂ ((ι → LaurentSeries ℂ) ⧸
      (Propagation.vanishingPart P.expansions 2 ⊔ powerTuples ι)) := by
  classical
  have := P.forgetNone.finite_quotient_expansions_sup_powerTuples
  obtain ⟨e, he, he1⟩ := P.exists_expansions_approx (HahnSeries.single (1 : ℤ) (1 : ℂ)) 2
  set W := Propagation.vanishingPart P.expansions 2 ⊔ powerTuples ι
  set F : Submodule ℂ (ι → LaurentSeries ℂ) := Submodule.span ℂ {1, fun i => e (some i)}
  set U := P.forgetNone.expansions ⊔ powerTuples ι
  have hle : U ≤ W ⊔ F := by
    refine sup_le (fun c hc => ?_) (le_sup_right.trans le_sup_left)
    obtain ⟨d, hd, hd0, hdc⟩ := P.exists_extend_expansions hc
    set a₀ := (d none).coeff 0
    set a₁ := (d none).coeff 1
    rw [show c = (fun i => (d - a₀ • 1 - a₁ • e) (some i)) + (a₀ • 1 + a₁ • fun i => e (some i)) by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, ← hdc i]
      abel]
    refine add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨d - a₀ • 1 - a₁ • e,
      sub_mem (sub_mem hd (Submodule.smul_mem _ _ P.one_mem_expansions)) (Submodule.smul_mem _ _ he),
      fun n hn => ?_, fun i => rfl⟩)) (Submodule.mem_sup_right (add_mem (Submodule.smul_mem _ _
        (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _
        (Submodule.subset_span (by simp)))))
    have he' : (e none).coeff n = if n = 1 then 1 else 0 := by
      have h := he1 n hn
      rw [HahnSeries.coeff_sub, sub_eq_zero, HahnSeries.coeff_single] at h
      convert h using 2
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, HahnSeries.coeff_sub,
      HahnSeries.coeff_smul, smul_eq_mul, he', HahnSeries.coeff_one]
    rcases (show n < 0 ∨ n = 0 ∨ n = 1 by omega) with hn' | rfl | rfl
    · rw [hd0 n hn', if_neg hn'.ne, if_neg (by omega)]; simp
    · simp [a₀]
    · simp [a₁]
  obtain ⟨t, ht⟩ := (Module.finite_def.1 this : (⊤ : Submodule ℂ (_ ⧸ U)).FG)
  have hmap : U.map W.mkQ ≤ F.map W.mkQ := by
    refine (Submodule.map_mono hle).trans ?_
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  choose lift hlift using fun q => U.mkQ_surjective q
  refine Module.finite_def.2 ?_
  have htop : (⊤ : Submodule ℂ ((ι → LaurentSeries ℂ) ⧸ W)) =
      F.map W.mkQ ⊔ Submodule.span ℂ ((fun q => W.mkQ (lift q)) '' (t : Set _)) := by
    refine (top_unique fun q _ => ?_).symm
    obtain ⟨v, rfl⟩ := W.mkQ_surjective q
    have hv : U.mkQ v ∈ Submodule.span ℂ (t : Set _) := ht.symm ▸ Submodule.mem_top
    have hspan : (t : Set ((ι → LaurentSeries ℂ) ⧸ U)) = U.mkQ '' (lift '' (t : Set _)) := by
      rw [Set.image_image]; simp [hlift]
    rw [hspan, ← Submodule.map_span] at hv
    obtain ⟨w, hw, hwv⟩ := hv
    have hvw : v - w ∈ U := (Submodule.Quotient.eq U).1 hwv.symm
    rw [show W.mkQ v = W.mkQ (v - w) + W.mkQ w by rw [← map_add, sub_add_cancel]]
    refine add_mem (Submodule.mem_sup_left (hmap (Submodule.mem_map_of_mem hvw)))
      (Submodule.mem_sup_right ?_)
    rw [← Set.image_image W.mkQ lift, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hw
  rw [htop]
  exact (Submodule.FG.map _ (Submodule.fg_span (Set.toFinite _))).sup
    (Submodule.fg_span ((Finset.finite_toSet t).image _))

end Compact

end CFT.InsertionData
