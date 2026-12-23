import Canon.CobordismLow.DimensionOne.Proofs.Open.KnotPath
import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereSlices

/-!
# A parameter through the values of one list over the boundary

Outside the band of small radius each path has values of the parameter before and after those of
its crossings.  Such values can be chosen continuously in the boundary point, and a smooth
increasing function of a real variable and the boundary point takes the integers to them and to the
values at the crossings.

## Main definitions

* `CobordismLow.DimensionOne.IsListParameter`: such a function.

## Main results

* `CobordismLow.DimensionOne.IsListInverse.exists_isListParameter`: each list has a parameter.
-/

open CategoryTheory Simplicial Set Filter Topology Canon.Bordism
open scoped ContDiff

namespace CobordismLow.DimensionOne

/-- Increasing knots with two more on each side. -/
def paddedKnots {len : ℕ} (a' a : ℝ) (u : Fin len → ℝ) (b b' : ℝ) (i : Fin (len + 2 + 2)) : ℝ :=
  if (i : ℕ) = 0 then a' else if (i : ℕ) = 1 then a else
    if h : (i : ℕ) - 2 < len then u ⟨i - 2, h⟩ else if (i : ℕ) = len + 2 then b else b'

/-- Padded knots increase. -/
theorem strictMono_paddedKnots {len : ℕ} {a' a b b' : ℝ} {u : Fin len → ℝ} (hu : StrictMono u)
    (ha' : a' < a) (ha : ∀ j, a < u j) (hb : ∀ j, u j < b) (hb' : b < b') (hlen : 0 < len) :
    StrictMono (paddedKnots a' a u b b') := by
  refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
  simp only [paddedKnots, Fin.val_castSucc, Fin.val_succ]
  have := i.2
  split_ifs <;> first
    | (exfalso; omega)
    | exact ha'
    | exact hb'
    | exact ha _
    | exact hb _
    | exact hu (Fin.mk_lt_mk.2 (by omega))

/-- Between two points outside a connected set and on one side of it, a continuous function takes
each value between its values at a point outside that set. -/
theorem exists_apply_eq_of_band {g : ℝ → ℝ} {K : Set ℝ} {x₀ x₁ y p q v : ℝ}
    (hg : ContinuousOn g (Icc x₀ x₁)) (hK : OrdConnected K) (hy : y ∈ K)
    (hp : p ∈ Icc x₀ x₁) (hq : q ∈ Icc x₀ x₁) (hv : v ∈ Icc (g p) (g q)) (hpq : p ≤ q)
    (hpK : p ∉ K) (hqK : q ∉ K) (hside : q ≤ y ∨ y ≤ p) :
    ∃ z ∈ Icc p q, z ∉ K ∧ g z = v := by
  obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc hpq (hg.mono (Icc_subset_Icc hp.1 hq.2)) hv
  refine ⟨z, hz, fun hzK ↦ ?_, hzv⟩
  rcases hside with h | h
  · exact hqK (hK.out hzK hy ⟨hz.2, h⟩)
  · exact hpK (hK.out hy hzK ⟨h, hz.1⟩)

variable {d : Index} {l : ℕ} {D D' : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len}
  {σw σs : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d}
  {τ : (Δ[l + 1] : SSet.{0}) ⟶ nerve (Lists.Family d.1 (d.2.unop 0).len)} {N : ℕ}
  {h : ((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1) → ℝ}
  {β : Fin d.1} {c : List (Lists.Pt (d.2.unop 0).len)}

variable (D') in
/-- A parameter through given values: it takes one, two and so on to them, and its first and last
values lie over times outside the band. -/
structure IsListParameter (O : Set (ℝ × BoundaryPoints (l + 1)))
    (Γ : ℝ × BoundaryPoints (l + 1) → (Fin N → ℝ) × (Fin 1 → ℝ)) {n : ℕ}
    (u : Fin n → C(BoundaryPoints (l + 1), ℝ)) (P : ℝ × BoundaryPoints (l + 1) → ℝ) : Prop where
  smooth : IsSmoothAlongFibres P univ
  mem : ∀ q, (P q, q.2) ∈ O
  strictMonoOn : ∀ s, StrictMonoOn (fun v ↦ P (v, s)) (Icc (0 : ℝ) (n + 1))
  exists_deriv : ∃ k : C(ℝ × BoundaryPoints (l + 1), ℝ), (∀ q, 0 < k q) ∧
    ∀ v ∈ Icc (0 : ℝ) (n + 1), ∀ s, HasDerivAt (fun v' ↦ P (v', s)) (k (v, s)) v
  knot : ∀ (j : Fin n) s, P ((j : ℝ) + 1, s) = u j s
  start : ∀ s, (Γ (P (0, s), s)).2 0 ∉ timeBand D' s
  stop : ∀ s, (Γ (P ((n : ℝ) + 1, s), s)).2 0 ∉ timeBand D' s

/-- Near the ends of a path are points outside the band, before and after all crossings. -/
theorem IsListPath.exists_outside_band {f : Fin (l + 2)} {t : Canon.TopologicalSimplex l}
    {γ : ℝ → Canon.Bordism.Ambient 1} {x₀ x₁ : ℝ} {x : Fin c.length → ℝ}
    (hx : IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x) (H : IsSphereShrinking σw σs D D')
    (hlen : 0 < c.length) :
    (∃ z ∈ Ioo x₀ x₁, (∀ j, z < x j) ∧ (γ z).2 0 ∉ timeBand D' (facePoint f t)) ∧
      ∃ z ∈ Ioo x₀ x₁, (∀ j, x j < z) ∧ (γ z).2 0 ∉ timeBand D' (facePoint f t) := by
  obtain ⟨-, -, h₀, h₁⟩ := hx.band H
  have hg : ContinuousOn (fun z ↦ (γ z).2 0) (Icc x₀ x₁) :=
    ((continuous_apply 0).comp continuous_snd).comp_continuousOn hx.isFramingPath.continuousOn
  have hlo : ∀ᶠ z in 𝓝[>] x₀, (∀ j, z < x j) ∧ (γ z).2 0 ∉ timeBand D' (facePoint f t) :=
    (eventually_all.2 fun j ↦
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hx.mem_Ioo j).1)).and
      (Filter.Eventually.filter_mono (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT hx.lt))
        ((hg x₀ (left_mem_Icc.2 hx.lt.le)).eventually (isClosed_Icc.isOpen_compl.mem_nhds h₀)))
  have hhi : ∀ᶠ z in 𝓝[<] x₁, (∀ j, x j < z) ∧ (γ z).2 0 ∉ timeBand D' (facePoint f t) :=
    (eventually_all.2 fun j ↦
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (hx.mem_Ioo j).2)).and
      (Filter.Eventually.filter_mono (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT hx.lt))
        ((hg x₁ (right_mem_Icc.2 hx.lt.le)).eventually (isClosed_Icc.isOpen_compl.mem_nhds h₁)))
  obtain ⟨z, hz, hz₀⟩ := (hlo.and self_mem_nhdsWithin).exists
  obtain ⟨z', hz', hz₁⟩ := (hhi.and self_mem_nhdsWithin).exists
  exact ⟨⟨z, ⟨hz₀, (hz.1 ⟨0, hlen⟩).trans (hx.mem_Ioo _).2⟩, hz⟩,
    z', ⟨(hx.mem_Ioo _).1.trans (hz'.1 ⟨0, hlen⟩), hz₁⟩, hz'⟩

namespace IsListInverse

variable {O : Set (ℝ × BoundaryPoints (l + 1))}
  {Γ : ℝ × BoundaryPoints (l + 1) → (Fin N → ℝ) × (Fin 1 → ℝ)}
  (I : IsListInverse D D' σw σs τ h β c O Γ) (H : IsSphereShrinking σw σs D D')
  (hpath : ∀ s, ∃ f t γ x₀ x₁ x, facePoint f t = s ∧
    IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x)

include I H hpath

/-- In an open set on one side of a crossing a value over a time outside the band can be chosen
continuously in the boundary point. -/
theorem exists_continuous_notMem_band {V : Set (ℝ × BoundaryPoints (l + 1))} (hV : IsOpen V)
    (hVc : ∀ s, OrdConnected {v | (v, s) ∈ V})
    (hne : ∀ {f t γ x₀ x₁ x}, IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x → ∃ z ∈ Ioo x₀ x₁,
      (h (projLinear 1 N (γ z), facePoint f t), facePoint f t) ∈ V ∧
        (γ z).2 0 ∉ timeBand D' (facePoint f t))
    (hside : ∀ {f t γ x₀ x₁ x}, IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x → ∃ j,
      (∀ z ∈ Ioo x₀ x₁, (h (projLinear 1 N (γ z), facePoint f t), facePoint f t) ∈ V → z ≤ x j) ∨
      ∀ z ∈ Ioo x₀ x₁, (h (projLinear 1 N (γ z), facePoint f t), facePoint f t) ∈ V → x j ≤ z) :
    ∃ a : C(BoundaryPoints (l + 1), ℝ), ∀ s,
      (a s, s) ∈ O ∧ (a s, s) ∈ V ∧ (Γ (a s, s)).2 0 ∉ timeBand D' s := by
  have hin : IsOpen ({p | p.1.2 0 ∈ timeBand D' p.2} :
      Set (((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1)))ᶜ := by
    refine isOpen_compl_iff.2 ?_
    exact IsClosed.inter
      (s₁ := ({p | D'.centre 0 p.2 - D'.radius p.2 ≤ p.1.2 0} :
        Set (((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1))))
      (s₂ := {p | p.1.2 0 ≤ D'.centre (Fin.last _) p.2 + D'.radius p.2})
      (isClosed_le (by fun_prop) (by fun_prop)) (isClosed_le (by fun_prop) (by fun_prop))
  refine exists_continuous_mem_slice
    (V := {p | p ∈ O ∧ p ∈ V ∧ (Γ p).2 0 ∉ timeBand D' p.2}) ?_ (fun s ↦ ?_)
    fun s ↦ ⟨fun p ⟨hp, hpV, hpb⟩ q ⟨hq, hqV, hqb⟩ v hv ↦ ?_⟩
  · have := (I.smooth.continuousOn.prodMk continuousOn_snd).isOpen_inter_preimage I.isOpen hin
    convert this.inter hV using 1
    ext p
    exact ⟨fun ⟨hp, hpV, hpb⟩ ↦ ⟨⟨hp, hpb⟩, hpV⟩, fun ⟨⟨hp, hpb⟩, hpV⟩ ↦ ⟨hp, hpV, hpb⟩⟩
  · obtain ⟨f, t, γ, x₀, x₁, x, rfl, hx⟩ := hpath s
    obtain ⟨z, hz, hzV, hzb⟩ := hne hx
    exact ⟨_, (I.mem hx z hz).1, hzV, by rwa [hx.time_inverse I hz]⟩
  · obtain ⟨f, t, γ, x₀, x₁, x, rfl, hx⟩ := hpath s
    obtain ⟨z, hz, rfl⟩ := I.exists_eq hx hp
    obtain ⟨z', hz', rfl⟩ := I.exists_eq hx hq
    obtain ⟨hK, hxK, -, -⟩ := hx.band H
    rw [hx.time_inverse I hz] at hpb
    rw [hx.time_inverse I hz'] at hqb
    obtain ⟨j, hj⟩ := hside hx
    obtain ⟨z'', hz'', hzK, rfl⟩ := exists_apply_eq_of_band hx.continuousOn hK
      (hxK j) (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hz') hv
      ((hx.increasing.le_iff_le (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hz')).1
        (hv.1.trans hv.2)) (fun h ↦ hpb h.2) (fun h ↦ hqb h.2)
      (hj.imp (fun k ↦ k z' hz' hqV) fun k ↦ k z hz hpV)
    have hm : z'' ∈ Ioo x₀ x₁ := ⟨hz.1.trans_le hz''.1, hz''.2.trans_lt hz'.2⟩
    exact ⟨(I.mem hx _ hm).1, (hVc _).out hpV hqV hv, by
      rw [hx.time_inverse I hm]
      exact fun h ↦ hzK ⟨Ioo_subset_Icc_self hm, h⟩⟩

/-- Two values before and two after those of the crossings can be chosen continuously, the inner
ones over times outside the band. -/
theorem exists_outer_values (hlen : 0 < c.length)
    (u : Fin c.length → C(BoundaryPoints (l + 1), ℝ))
    (hu : ∀ {f t γ x₀ x₁ x}, IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x → ∀ j,
      u j (facePoint f t) = h (projLinear 1 N (γ (x j)), facePoint f t)) :
    ∃ a' a b b' : C(BoundaryPoints (l + 1), ℝ), ∀ s,
      ((a' s, s) ∈ O ∧ a' s < a s ∧ (∀ j, a s < u j s) ∧ (Γ (a s, s)).2 0 ∉ timeBand D' s) ∧
      ((b' s, s) ∈ O ∧ b s < b' s ∧ (∀ j, u j s < b s) ∧ (Γ (b s, s)).2 0 ∉ timeBand D' s) := by
  obtain ⟨a, ha⟩ := I.exists_continuous_notMem_band H hpath
    (V := {p | ∀ j, p.1 < u j p.2})
    (by simp only [ofPred_forall]; exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_fst (by fun_prop))
    (fun s ↦ ⟨fun p _ q hq v hv j ↦ hv.2.trans_lt (hq j)⟩)
    (fun {f t γ x₀ x₁ x} hx ↦ by
      obtain ⟨⟨z, hz, hzx, hzb⟩, -⟩ := hx.exists_outside_band H hlen
      refine ⟨z, hz, fun j ↦ ?_, hzb⟩
      rw [hu hx]
      exact hx.increasing (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self (hx.mem_Ioo j)) (hzx j))
    fun {f t γ x₀ x₁ x} hx ↦ ⟨⟨0, hlen⟩, Or.inl fun z hz hzV ↦
      ((hx.increasing.lt_iff_lt (Ioo_subset_Icc_self hz)
        (Ioo_subset_Icc_self (hx.mem_Ioo _))).1 (by rw [← hu hx]; exact hzV _)).le⟩
  obtain ⟨b, hb⟩ := I.exists_continuous_notMem_band H hpath
    (V := {p | ∀ j, u j p.2 < p.1})
    (by simp only [ofPred_forall]; exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt (by fun_prop) continuous_fst)
    (fun s ↦ ⟨fun p hp q _ v hv j ↦ (hp j).trans_le hv.1⟩)
    (fun {f t γ x₀ x₁ x} hx ↦ by
      obtain ⟨-, z, hz, hzx, hzb⟩ := hx.exists_outside_band H hlen
      refine ⟨z, hz, fun j ↦ ?_, hzb⟩
      rw [hu hx]
      exact hx.increasing (Ioo_subset_Icc_self (hx.mem_Ioo j)) (Ioo_subset_Icc_self hz) (hzx j))
    fun {f t γ x₀ x₁ x} hx ↦ ⟨⟨0, hlen⟩, Or.inr fun z hz hzV ↦
      ((hx.increasing.lt_iff_lt (Ioo_subset_Icc_self (hx.mem_Ioo _))
        (Ioo_subset_Icc_self hz)).1 (by rw [← hu hx]; exact hzV _)).le⟩
  have hord : ∀ s, OrdConnected {v | (v, s) ∈ O} := fun s ↦ by
    obtain ⟨f, t, γ, x₀, x₁, x, rfl, hx⟩ := hpath s
    exact I.ordConnected hx
  obtain ⟨a', ha'⟩ := exists_continuous_mem_slice (V := O ∩ {p | p.1 < a p.2})
    (I.isOpen.inter (isOpen_lt continuous_fst (by fun_prop))) (fun s ↦ by
      obtain ⟨f, t, γ, x₀, x₁, x, rfl, hx⟩ := hpath s
      obtain ⟨z, hz, hza⟩ := I.exists_eq hx (ha _).1
      have hm : (x₀ + z) / 2 ∈ Ioo x₀ x₁ := ⟨by linarith [hz.1], by linarith [hz.1, hz.2]⟩
      refine ⟨_, (I.mem hx _ hm).1, ?_⟩
      rw [mem_ofPred_eq, ← hza]
      exact hx.increasing (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self hz) (by linarith [hz.1]))
    fun s ↦ (hord s).inter (ordConnected_Iio (a := a s))
  obtain ⟨b', hb'⟩ := exists_continuous_mem_slice (V := O ∩ {p | b p.2 < p.1})
    (I.isOpen.inter (isOpen_lt (by fun_prop) continuous_fst)) (fun s ↦ by
      obtain ⟨f, t, γ, x₀, x₁, x, rfl, hx⟩ := hpath s
      obtain ⟨z, hz, hzb⟩ := I.exists_eq hx (hb _).1
      have hm : (z + x₁) / 2 ∈ Ioo x₀ x₁ := ⟨by linarith [hz.1, hz.2], by linarith [hz.2]⟩
      refine ⟨_, (I.mem hx _ hm).1, ?_⟩
      rw [mem_ofPred_eq, ← hzb]
      exact hx.increasing (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hm) (by linarith [hz.2]))
    fun s ↦ (hord s).inter (ordConnected_Ioi (a := b s))
  exact ⟨a', a, b, b', fun s ↦ ⟨⟨(ha' s).1, (ha' s).2, (ha s).2⟩,
    (hb' s).1, (hb' s).2, (hb s).2⟩⟩

/-- A parameter exists through the values at the crossings. -/
theorem exists_isListParameter (hlen : 0 < c.length)
    (u : Fin c.length → C(BoundaryPoints (l + 1), ℝ))
    (hu : ∀ {f t γ x₀ x₁ x}, IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x → ∀ j,
      u j (facePoint f t) = h (projLinear 1 N (γ (x j)), facePoint f t)) :
    ∃ P, IsListParameter D' O Γ u P := by
  obtain ⟨a', a, b, b', hab⟩ := I.exists_outer_values H hpath hlen u hu
  let K : BoundaryPoints (l + 1) → Fin (c.length + 2 + 2) → ℝ := fun s ↦
    paddedKnots (a' s) (a s) (fun j ↦ u j s) (b s) (b' s)
  have hKc : Continuous K := continuous_pi fun i ↦ by
    simp only [K, paddedKnots]
    split_ifs <;> fun_prop
  have hord : ∀ s, OrdConnected {v | (v, s) ∈ O} ∧ StrictMono fun j ↦ u j s := fun s ↦ by
    obtain ⟨f, t, γ, x₀, x₁, x, rfl, hx⟩ := hpath s
    refine ⟨I.ordConnected hx, fun i j hij ↦ ?_⟩
    simp only [hu hx]
    exact hx.increasing (Ioo_subset_Icc_self (hx.mem_Ioo i)) (Ioo_subset_Icc_self (hx.mem_Ioo j))
      (hx.strictMono hij)
  have hKm : ∀ s, StrictMono (K s) := fun s ↦
    strictMono_paddedKnots (hord s).2 (hab s).1.2.1 (hab s).1.2.2.1 (hab s).2.2.2.1 (hab s).2.2.1
      hlen
  have hk : ∀ s (i : Fin (c.length + 2 + 2)), knotPath (K s) i = K s i := fun s i ↦
    knotPath_knot (K s) i
  have hK₁ : ∀ s, knotPath (K s) 1 = a s := fun s ↦ by
    simpa [K, paddedKnots] using hk s ⟨1, by omega⟩
  have hKb : ∀ s, knotPath (K s) ((c.length : ℝ) + 2) = b s := fun s ↦ by
    simpa [K, paddedKnots] using hk s ⟨c.length + 2, by omega⟩
  set M : ℝ := c.length + 3
  have hmem : ∀ s v, v ∈ Icc 0 M → (knotPath (K s) v, s) ∈ O := fun s v hv ↦ by
    have h₀ : knotPath (K s) 0 = a' s := by simpa [K, paddedKnots] using hk s 0
    have h₁ : knotPath (K s) M = b' s := by
      simpa [M, K, paddedKnots, show ¬ c.length + 1 < c.length by omega] using
        hk s ⟨c.length + 3, by omega⟩
    exact (hord s).1.out (hab s).1.1 (hab s).2.1
      ⟨h₀ ▸ (strictMono_knotPath (hKm s)).monotone hv.1,
        h₁ ▸ (strictMono_knotPath (hKm s)).monotone hv.2⟩
  have hloc : ∀ v ∈ Icc (-(1 / 2) : ℝ) (c.length + 3 / 2), squash M (v + 1) = v + 1 := fun v hv ↦
    squash_eq ⟨by linarith [hv.1], by simp only [M]; linarith [hv.2]⟩
  have hin : ∀ v ∈ Icc (0 : ℝ) (c.length + 1), v ∈ Icc (-(1 / 2) : ℝ) (c.length + 3 / 2) :=
    fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hkp := isSmoothAlongFibres_knotPath (n := c.length + 2) hKc
  refine ⟨fun q ↦ knotPath (K q.2) (squash M (q.1 + 1)), ⟨hkp.comp
    (IsSmoothAlongFibres.of_contDiff (g := fun v ↦ squash M (v + 1))
      ((contDiff_squash M).comp (contDiff_id.add contDiff_const))) isOpen_univ isOpen_univ
    fun _ _ ↦ trivial, fun q ↦ hmem _ _ (squash_mem (by positivity) _), fun s v hv v' hv' hlt ↦ ?_,
    ?_, fun j s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩⟩
  · simp only [hloc v (hin v hv), hloc v' (hin v' hv')]
    exact strictMono_knotPath (hKm s) (by linarith)
  · have hden : Continuous fun q : ℝ × BoundaryPoints (l + 1) ↦
        deriv (knotPath (K q.2)) (squash M (q.1 + 1)) := by
      simp only [← show ∀ s v, fibreDeriv (fun q : ℝ × BoundaryPoints (l + 1) ↦
        knotPath (K q.2) q.1) (v, s) 1 = deriv (knotPath (K s)) v from
          fun _ _ ↦ fderiv_apply_one_eq_deriv]
      exact ((continuousOn_univ.1 (hkp.fibreDeriv isOpen_univ).continuousOn).comp
        (((contDiff_squash M).continuous.comp (continuous_fst.add continuous_const)).prodMk
          continuous_snd)).clm_apply continuous_const
    refine ⟨⟨_, hden⟩, fun q ↦ deriv_knotPath_pos (hKm q.2) _, fun v hv s ↦ ?_⟩
    simp only [ContinuousMap.coe_mk, hloc v (hin v hv)]
    refine HasDerivAt.congr_of_eventuallyEq ((((contDiff_knotPath (K s)).differentiable (by simp))
      _).hasDerivAt.comp_add_const v 1) ?_
    filter_upwards [Icc_mem_nhds (show -(1 / 2 : ℝ) < v by linarith [hv.1])
      (show v < (c.length : ℝ) + 3 / 2 by linarith [hv.2])] with v' hv'
    rw [hloc v' hv']
  · have hj : ((j : ℕ) : ℝ) + 1 ≤ c.length := by exact_mod_cast j.2
    simp only [hloc _ (hin ((j : ℝ) + 1) ⟨by positivity, by linarith⟩)]
    rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]
    simpa [K, paddedKnots, j.2] using hk s ⟨j + 2, by omega⟩
  · have h0 := hloc _ (hin 0 (left_mem_Icc.2 (by positivity)))
    rw [zero_add] at h0
    simp only [zero_add, h0, hK₁]
    exact (hab s).1.2.2.2
  · simp only [hloc _ (hin _ (right_mem_Icc.2 (by positivity : (0 : ℝ) ≤ c.length + 1)))]
    rw [show (c.length : ℝ) + 1 + 1 = c.length + 2 by ring, hKb]
    exact (hab s).2.2.2.2

end IsListInverse

end CobordismLow.DimensionOne
