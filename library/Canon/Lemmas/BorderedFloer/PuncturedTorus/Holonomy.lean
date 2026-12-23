import Canon.Lemmas.BorderedFloer.PuncturedTorus.Charts
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Homotopy
import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The holonomy of a closed curve in the punctured torus

The transitions between the charts of the plane without the lattice are the coordinate changes of
a covering whose sheets are numbered by the free group on two generators.  A sheet along a map into
the plane without the lattice is a lift to this covering, seen as a function to the free group.
Over a period of a closed curve the sheet is multiplied by an element of the free group, whose
conjugacy class depends only on the free homotopy class of the curve: the holonomy.

## Main definitions

* `BorderedFloer.PuncturedTorus.IsSheet`: sheets along a map.
* `BorderedFloer.PuncturedTorus.holonomy`: the conjugacy class of a closed curve.

## Main results

* `BorderedFloer.PuncturedTorus.exists_isSheet`: sheets exist over simply connected spaces.
* `BorderedFloer.PuncturedTorus.holonomy_eq_of_isFreelyHomotopic`: homotopy invariance.
-/

open Set Filter Topology Bundle

noncomputable section

namespace BorderedFloer.PuncturedTorus

variable {A : Type*} [TopologicalSpace A] {γ γ' : A → ℝ × ℝ} {v v' : A → FreeGroup (Fin 2)}

/-- A sheet along a map into the plane without the lattice: a function to the free group that,
corrected by the transition into any fixed chart, is constant near every parameter at which the
map is in that chart. -/
def IsSheet (γ : A → ℝ × ℝ) (v : A → FreeGroup (Fin 2)) : Prop :=
  ∀ a i, γ a ∈ Chart.domain i → ∀ᶠ b in 𝓝 a,
    v b * transition (chartAt (γ b)) i = v a * transition (chartAt (γ a)) i

/-- The discrete topology on the sheets. -/
@[reducible] private def sheetTopology : TopologicalSpace (FreeGroup (Fin 2)) := ⊥

attribute [local instance] sheetTopology

/-- The sheets form a discrete space. -/
private theorem sheet_discrete : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩

attribute [local instance] sheet_discrete

/-- The covering of the plane without the lattice given by the transitions. -/
private def sheetCore :
    FiberBundleCore Chart {x : ℝ × ℝ // ∀ q, x ≠ latticePoint q} (FreeGroup (Fin 2)) where
  baseSet i := Subtype.val ⁻¹' i.domain
  isOpen_baseSet i := (Chart.isOpen_domain i).preimage continuous_subtype_val
  indexAt x := chartAt x.1
  mem_baseSet_at x := mem_chartAt_domain x.2
  coordChange i j _ g := g * transition i j
  coordChange_self i _ _ g := by simp
  continuousOn_coordChange i j :=
    ((continuous_of_discreteTopology (f := fun g => g * transition i j)).comp
      continuous_snd).continuousOn
  coordChange_comp i j k x hx g := by
    rw [mul_assoc, transition_mul hx.1.1 hx.1.2 hx.2]

/-- Sheets exist along every map from a simply connected, locally path connected space. -/
theorem exists_isSheet [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hc : Continuous γ) (ha : ∀ a q, γ a ≠ latticePoint q) : ∃ v, IsSheet γ v := by
  let Z := sheetCore
  have hcover : IsCoveringMap (π (FreeGroup (Fin 2)) Z.Fiber) := FiberBundle.isCoveringMap
  obtain ⟨a₀⟩ : Nonempty A := PathConnectedSpace.nonempty
  let f : C(A, {x : ℝ × ℝ // ∀ q, x ≠ latticePoint q}) :=
    ⟨fun a => ⟨γ a, ha a⟩, hc.subtype_mk ha⟩
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcover.existsUnique_continuousMap_lifts f a₀
    (⟨f a₀, (1 : FreeGroup (Fin 2))⟩ : Z.TotalSpace) rfl
  have hs' : ∀ a, (s a).1.1 = γ a := fun a => congrArg Subtype.val (congrFun hs a)
  refine ⟨fun a => (s a).2, fun a i hi => ?_⟩
  have hsrc : s a ∈ (Z.localTriv i).source := by
    rw [Z.mem_localTriv_source]
    change (s a).1.1 ∈ i.domain
    rwa [hs' a]
  have hcont : ContinuousAt (fun b => (Z.localTriv i (s b)).2) a :=
    continuous_snd.continuousAt.comp
      (((Z.localTriv i).continuousOn.continuousAt
        ((Z.localTriv i).open_source.mem_nhds hsrc)).comp s.continuous.continuousAt)
  have hco : ∀ b, (Z.localTriv i (s b)).2 =
      (id (s b).2 : FreeGroup (Fin 2)) * transition (chartAt (γ b)) i := fun b => by
    rw [← hs' b]
    rfl
  have h := hcont.eventually
    ((isOpen_discrete {(Z.localTriv i (s a)).2}).mem_nhds (mem_singleton _))
  filter_upwards [h] with b hb
  have hb' : (Z.localTriv i (s b)).2 = (Z.localTriv i (s a)).2 := hb
  exact (hco b).symm.trans (hb'.trans (hco a))

/-- A sheet composed with a continuous map is a sheet. -/
theorem IsSheet.comp {B : Type*} [TopologicalSpace B] (h : IsSheet γ v) {g : B → A}
    (hg : Continuous g) : IsSheet (fun b => γ (g b)) fun b => v (g b) := fun b i hi =>
  (hg.tendsto b).eventually (h (g b) i hi)

/-- Sheets along two maps that differ by a lattice vector differ by a fixed element on a connected
space. -/
theorem IsSheet.mul_inv_eq [PreconnectedSpace A] (h : IsSheet γ v) (h' : IsSheet γ' v') {q : ℤ × ℤ}
    (hq : ∀ a, γ' a = γ a + latticePoint q) (ha : ∀ a k, γ a ≠ latticePoint k) (a b : A) :
    v' a * (v a)⁻¹ = v' b * (v b)⁻¹ := by
  have hloc : IsLocallyConstant fun c => v' c * (v c)⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun c => ?_
    have hi := mem_chartAt_domain (ha c)
    filter_upwards [h c _ hi, h' c ((chartAt (γ c)).translate q)
      (by rw [hq]; exact Chart.mem_domain_translate.2 hi)] with d hd hd'
    simp only [hq, chartAt_add, transition_translate, transition_self, mul_one] at hd hd'
    rw [← hd, ← hd']
    group
  exact hloc.apply_eq_of_preconnectedSpace a b

/-- A sheet seen in one chart is constant on a connected set of parameters sent into the chart. -/
theorem IsSheet.eq_on_chart (h : IsSheet γ v) {s : Set A} (hs : IsPreconnected s) {i : Chart}
    (hi : ∀ a ∈ s, γ a ∈ i.domain) {a b : A} (ha : a ∈ s) (hb : b ∈ s) :
    v a * transition (chartAt (γ a)) i = v b * transition (chartAt (γ b)) i := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hloc : IsLocallyConstant fun c : s => v c * transition (chartAt (γ c)) i :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun c =>
      (continuous_subtype_val.tendsto c).eventually (h c.1 i (hi c c.2))
  exact hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

variable {α β : ℝ → ℝ × ℝ} {w : ℝ → FreeGroup (Fin 2)}

/-- Over a period a sheet along a closed curve is multiplied on the left by one element. -/
theorem IsSheet.apply_add_one (h : IsSheet α w) (hα : IsClosedCurve α) (t : ℝ) :
    w (t + 1) = w 1 * (w 0)⁻¹ * w t := by
  obtain ⟨p, hp⟩ := hα.2.1
  have h' : IsSheet (fun s => α (s + 1)) fun s => w (s + 1) :=
    h.comp (continuous_id.add continuous_const)
  have := h.mul_inv_eq h' hp hα.2.2 t 0
  rw [zero_add] at this
  rw [← this]
  group

/-- A closed curve has a sheet. -/
theorem exists_isSheet_of_isClosedCurve (h : IsClosedCurve α) : ∃ w, IsSheet α w :=
  exists_isSheet h.1 h.2.2

open Classical in
/-- The holonomy of a closed curve: the conjugacy class by whose members the sheets along the
curve are multiplied over a period. -/
def holonomy (α : ℝ → ℝ × ℝ) : ConjClasses (FreeGroup (Fin 2)) :=
  if h : ∃ w, IsSheet α w then ConjClasses.mk (h.choose 1 * (h.choose 0)⁻¹) else ConjClasses.mk 1

/-- Any sheet computes the holonomy. -/
theorem holonomy_eq (h : IsSheet α w) (hα : IsClosedCurve α) :
    holonomy α = ConjClasses.mk (w 1 * (w 0)⁻¹) := by
  have hex : ∃ w, IsSheet α w := ⟨w, h⟩
  rw [holonomy, dif_pos hex, ConjClasses.mk_eq_mk_iff_isConj]
  refine isConj_iff.2 ⟨w 0 * (hex.choose 0)⁻¹, ?_⟩
  have := hex.choose_spec.mul_inv_eq (q := 0) h (fun t => by simp) hα.2.2 1 0
  calc w 0 * (hex.choose 0)⁻¹ * (hex.choose 1 * (hex.choose 0)⁻¹) * (w 0 * (hex.choose 0)⁻¹)⁻¹
      = (w 1 * (hex.choose 1)⁻¹) * hex.choose 1 * (w 0)⁻¹ := by rw [this]; group
    _ = w 1 * (w 0)⁻¹ := by group

/-- Freely homotopic curves have one holonomy. -/
theorem holonomy_eq_of_isFreelyHomotopic (h : IsFreelyHomotopic α β) :
    holonomy α = holonomy β := by
  obtain ⟨hα, hβ⟩ := isClosedCurve_of_isFreelyHomotopic h
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  obtain ⟨q, hq⟩ := exists_displacement hF fun u hu => (hc u hu).1
  let cl : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hcl : ∀ u, cl u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let G : ℝ × ℝ → ℝ × ℝ := fun x => F (cl x.1) x.2
  have hG : Continuous G :=
    hF.comp (((continuous_const.max (continuous_const.min continuous_id)).comp
      continuous_fst).prodMk continuous_snd)
  have hGoff : ∀ x k, G x ≠ latticePoint k := fun x k => (hc _ (hcl x.1)).2 x.2 k
  obtain ⟨V, hV⟩ := exists_isSheet hG hGoff
  have hshift : IsSheet (fun x : ℝ × ℝ => G (x.1, x.2 + 1)) fun x => V (x.1, x.2 + 1) :=
    hV.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  have key := hV.mul_inv_eq hshift (q := q) (fun x => hq _ (hcl x.1) x.2) hGoff (0, 0) (1, 0)
  simp only [zero_add] at key
  have s0 : IsSheet α fun t => V (0, t) := by
    have := hV.comp (g := fun t : ℝ => ((0 : ℝ), t)) (continuous_const.prodMk continuous_id)
    simpa [G, cl, h0] using this
  have s1 : IsSheet (fun t => β t + latticePoint p) fun t => V (1, t) := by
    have := hV.comp (g := fun t : ℝ => ((1 : ℝ), t)) (continuous_const.prodMk continuous_id)
    simpa [G, cl, h1] using this
  obtain ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve hβ
  rw [holonomy_eq s0 hα, holonomy_eq hw hβ, key, ConjClasses.mk_eq_mk_iff_isConj]
  refine isConj_iff.2 ⟨w 0 * (V (1, 0))⁻¹, ?_⟩
  have := hw.mul_inv_eq s1 (fun t => rfl) hβ.2.2 1 0
  calc w 0 * (V (1, 0))⁻¹ * (V (1, 1) * (V (1, 0))⁻¹) * (w 0 * (V (1, 0))⁻¹)⁻¹
      = (V (1, 0) * (w 0)⁻¹)⁻¹ * (V (1, 1) * (w 1)⁻¹) * w 1 * (w 0)⁻¹ := by group
    _ = w 1 * (w 0)⁻¹ := by rw [this]; group

/-- A curve run backwards has the inverse holonomy. -/
theorem holonomy_reverse (h : IsSheet α w) (hα : IsClosedCurve α) :
    holonomy (fun t => α (-t)) = ConjClasses.mk (w 1 * (w 0)⁻¹)⁻¹ := by
  have hw : IsSheet (fun t => α (-t)) fun t => w (-t) := h.comp continuous_neg
  rw [holonomy_eq hw (isClosedCurve_reverse hα)]
  have := h.apply_add_one hα (-1)
  rw [neg_add_cancel] at this
  simp only [neg_zero]
  congr 1
  calc w (-1) * (w 0)⁻¹ = (w 0 * (w (-1))⁻¹)⁻¹ := by group
    _ = (w 1 * (w 0)⁻¹)⁻¹ := by congr 1; nth_rw 1 [this]; group

/-- A curve run `n` times round has the `n`-th power as holonomy. -/
theorem holonomy_comp_mul (h : IsSheet α w) (hα : IsClosedCurve α) (n : ℕ) :
    holonomy (fun t => α (n * t)) = ConjClasses.mk ((w 1 * (w 0)⁻¹) ^ n) := by
  have hw : IsSheet (fun t => α (n * t)) fun t => w (n * t) :=
    h.comp (continuous_const.mul continuous_id)
  rw [holonomy_eq hw (isClosedCurve_comp_mul hα n), mul_one, mul_zero]
  have hn : ∀ m : ℕ, w (m : ℝ) = (w 1 * (w 0)⁻¹) ^ m * w 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, h.apply_add_one hα, ih, pow_succ']; group
  rw [hn, mul_inv_cancel_right]

end BorderedFloer.PuncturedTorus
