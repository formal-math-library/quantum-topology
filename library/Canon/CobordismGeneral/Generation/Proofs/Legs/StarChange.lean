import Canon.CobordismGeneral.Generation.Proofs.Analysis.InclDeriv
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarFrames
import Canon.CobordismGeneral.Sites.Proofs.Patches.Transition

/-!
# The shrink across an axis under a change of coordinates

Two maps with the same points in one member, both with a time the coordinate of the axis and with
the same axis, differ by a change of coordinates which keeps the axis.  Blown up across the axis it
changes the coordinates of the shrink, through scale zero, and takes the blown differences, the
axis vectors and the frames of the one map to those of the other.

## Main definitions

* `CobordismGeneral.Generation.IsMemberChange`: the changes of coordinates in one member.
* `CobordismGeneral.Generation.blownChange`: the change of the shrunk coordinates.

## Main results

* `CobordismGeneral.Generation.exists_isMemberChange`.
* `CobordismGeneral.Generation.IsMemberChange.inclLinear_axisBlow`.
* `CobordismGeneral.Generation.IsMemberChange.fibreDeriv_blownChange_blowFrame`.
-/

open Canon.Bordism Set Filter Function
open CobordismLow.Sites (dotMap dotMap_apply)
open CobordismGeneral.Sites (IsPatchOf)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n m N N' : ℕ}

/-- Vectors which agree in `ℝ^∞ × ℝ^n` have the same inner products. -/
theorem dotMap_eq_of_inclLinear_eq {a b : (Fin N → ℝ) × Coord n} {a' b' : (Fin N' → ℝ) × Coord n}
    (ha : inclLinear n N' a' = inclLinear n N a) (hb : inclLinear n N' b' = inclLinear n N b) :
    dotMap a' b' = dotMap a b := by
  have hsum : ∀ (M L : ℕ) (_ : M ≤ L) (x y : (Fin M → ℝ) × Coord n),
      ∑ i, x.1 i * y.1 i =
        ∑ i ∈ Finset.range L, (inclLinear n M x).1 i * (inclLinear n M y).1 i := by
    intro M L hML x y
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hML) fun i _ hi ↦ by
      simp [inclLinear, show ¬i < M from fun h ↦ hi (Finset.mem_range.2 h)]]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [inclLinear]
  have h₂ : ∀ (M : ℕ) (x : (Fin M → ℝ) × Coord n), (inclLinear n M x).2 = x.2 := fun M x ↦ rfl
  rw [dotMap_apply, dotMap_apply, hsum N' (max N N') (le_max_right _ _),
    hsum N (max N N') (le_max_left _ _), ha, hb, ← h₂ N', ← h₂ N' b', ha, hb, h₂, h₂]

variable {P : Type} (p x : Fin n) (φ : Coord n × P → (Fin N → ℝ) × Coord n)
  (φ' : Coord n × P → (Fin N' → ℝ) × Coord n) (dom dom' : Set (Coord n × P)) (s : P)

/-- A change of coordinates between two maps in one member: it takes points of the domain to
points with the same image and keeps the axis and the coordinate along it. -/
structure IsMemberChange (ψ : Coord n → Coord n) : Prop where
  /-- It is smooth on the domain. -/
  smooth : ContDiffOn ℝ ∞ ψ {v | (v, s) ∈ dom}
  /-- It maps into the other domain. -/
  mapsTo : ∀ v, (v, s) ∈ dom → (ψ v, s) ∈ dom'
  /-- It keeps the images. -/
  point_eq : ∀ v, (v, s) ∈ dom → inclLinear n N' (φ' (ψ v, s)) = inclLinear n N (φ (v, s))
  /-- It keeps the coordinate along the axis. -/
  apply_self : ∀ v, (v, s) ∈ dom → ψ v p = v p
  /-- It keeps the axis. -/
  apply_single : ∀ X, (Pi.single p X, s) ∈ dom → ψ (Pi.single p X) = Pi.single p X

/-- A change of coordinates, blown up across the axis: the change of the shrunk coordinates. -/
def blownChange (ψ : Coord n → Coord n) (q : Coord n × P × ℝ) : Coord n :=
  Pi.single p (q.1 p) + axisBlow p (fun z : Coord n × P ↦ ψ z.1) q

/-- **Two patches of a whole family with the same axis differ by changes of coordinates.** -/
theorem exists_isMemberChange {k : Fin n → ℕ} {a : SimplexCategory}
    {σ : BordismFamily n m k a.len}
    {dom dom' : Set (Coord n × Canon.TopologicalSimplex a.len)}
    {φ : Coord n × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord n}
    {φ' : Coord n × Canon.TopologicalSimplex a.len → (Fin N' → ℝ) × Coord n}
    (h : IsPatchOf σ.total univ dom φ) (h' : IsPatchOf σ.total univ dom' φ')
    (hpen : ∀ q ∈ dom, (φ q).2 x = q.1 p) (hpen' : ∀ q ∈ dom', (φ' q).2 x = q.1 p)
    (haxis : ∀ s X, (Pi.single p X, s) ∈ dom → (Pi.single p X, s) ∈ dom' ∧
      inclLinear n N' (φ' (Pi.single p X, s)) = inclLinear n N (φ (Pi.single p X, s)))
    (s : Canon.TopologicalSimplex a.len) : ∃ ψ, IsMemberChange p φ φ' dom dom' s ψ := by
  have hex : ∀ v, (v, s) ∈ dom → ∃ w, (w, s) ∈ dom' ∧
      inclLinear n N' (φ' (w, s)) = inclLinear n N (φ (v, s)) := fun v hv ↦ by
    have hmem := (h.mem_inter hv).2
    obtain ⟨⟨w, t⟩, hw, e⟩ : inclPoint N (φ (v, s), s) ∈
        (fun q ↦ inclPoint N' (φ' q, q.2)) '' dom' := by
      rw [h'.image_eq]
      exact ⟨trivial, hmem⟩
    simp only [inclPoint_eq, Prod.mk.injEq] at e
    obtain ⟨e₁, rfl⟩ := e
    exact ⟨w, hw, e₁⟩
  classical
  let ψ : Coord n → Coord n := fun v ↦ if hv : (v, s) ∈ dom then (hex v hv).choose else v
  have hψ : ∀ v (hv : (v, s) ∈ dom), (ψ v, s) ∈ dom' ∧
      inclLinear n N' (φ' (ψ v, s)) = inclLinear n N (φ (v, s)) := fun v hv ↦ by
    simp only [ψ, dif_pos hv]
    exact (hex v hv).choose_spec
  have huniq : ∀ v w, (v, s) ∈ dom → (w, s) ∈ dom' →
      inclLinear n N' (φ' (w, s)) = inclLinear n N (φ (v, s)) → ψ v = w := fun v w hv hw e ↦
    congrArg Prod.fst (h'.injOn (x₁ := (ψ v, s)) (x₂ := (w, s)) (hψ v hv).1 hw (Prod.ext
      ((LeftInverse.injective projLinear_inclLinear) ((hψ v hv).2.trans e.symm)) rfl))
  refine ⟨ψ, fun v hv ↦ ?_, fun v hv ↦ (hψ v hv).1, fun v hv ↦ (hψ v hv).2, fun v hv ↦ ?_,
    fun X hX ↦ huniq _ _ hX (haxis s X hX).1 (haxis s X hX).2⟩
  · obtain ⟨ψ₀, hψ₀, -, hev⟩ := h'.exists_transition h hv (hψ v hv).1
      (by simp only [inclPoint_eq, (hψ v hv).2])
    refine (hψ₀.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hev, (h.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hv] with w hw hwd
    refine huniq w _ hwd hw.1 ?_
    have e := hw.2
    simp only [inclPoint_eq, Prod.mk.injEq] at e
    exact e.1
  · have e : (φ' (ψ v, s)).2 = (φ (v, s)).2 := congrArg Prod.snd (hψ v hv).2
    exact (hpen' _ (hψ v hv).1).symm.trans ((congrFun e x).trans (hpen _ hv))

namespace IsMemberChange

variable {p x φ φ' dom dom' s} {ψ : Coord n → Coord n}
  (hψ : IsMemberChange p φ φ' dom dom' s ψ)
include hψ

variable {u : Coord n} {r : ℝ}

omit hψ in
/-- The blown change is defined over the domain in the member. -/
theorem mem_blowDom_slice (hu : (u, s, r) ∈ blowDom p dom) :
    (u, s, r) ∈ blowDom p ({v | (v, s) ∈ dom} ×ˢ (univ : Set P)) :=
  ⟨⟨hu.1, trivial⟩, hu.2, trivial⟩

variable [TopologicalSpace P] (hdom : IsOpen dom)
include hdom

omit hψ in
/-- The domain in the member is open. -/
theorem isOpen_slice : IsOpen ({v | (v, s) ∈ dom} ×ˢ (univ : Set P)) :=
  (hdom.preimage (Continuous.prodMk_left s)).prod isOpen_univ

/-- The change is smooth along fibres, read on all members. -/
theorem isSmoothAlongFibres :
    IsSmoothAlongFibres (fun z : Coord n × P ↦ ψ z.1) ({v | (v, s) ∈ dom} ×ˢ univ) :=
  isSmoothAlongFibres_iff_forall.2 fun _ ↦ IsContDiffAlongFibres.of_contDiffOn
    (hdom.preimage (Continuous.prodMk_left s)) (hψ.smooth.of_le (mod_cast le_top))

/-- Its derivative keeps the component along the axis. -/
theorem fibreDeriv_self {v : Coord n} (hv : (v, s) ∈ dom) (w : Coord n) :
    fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (v, s) w p = w p :=
  (hψ.isSmoothAlongFibres hdom).fibreDeriv_section (isOpen_slice hdom)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) p)
    (ι := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) p)
    (fun q hq ↦ hψ.apply_self q.1 hq.1) (q := (v, s)) ⟨hv, trivial⟩ w

/-- The blown change adds nothing along the axis. -/
theorem axisBlow_self (hu : (u, s, r) ∈ blowDom p dom) :
    axisBlow p (fun z : Coord n × P ↦ ψ z.1) (u, s, r) p = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [axisBlow_zero, hψ.fibreDeriv_self hdom hu.1, axisCross_self]
  · rw [axisBlow_of_ne p hr]
    simp [hψ.apply_self _ hu.1, hψ.apply_self _ hu.2]

/-- The coordinate along the axis is kept. -/
theorem blownChange_self (hu : (u, s, r) ∈ blowDom p dom) :
    blownChange p ψ (u, s, r) p = u p := by
  simp [blownChange, hψ.axisBlow_self hdom hu]

/-- The part across the axis is the blown change. -/
theorem axisCross_blownChange (hu : (u, s, r) ∈ blowDom p dom) :
    axisCross p (blownChange p ψ (u, s, r)) =
      axisBlow p (fun z : Coord n × P ↦ ψ z.1) (u, s, r) := by
  rw [blownChange, map_add, axisCross_single, zero_add,
    axisCross_eq_self p (hψ.axisBlow_self hdom hu)]

/-- Scaled, the blown change is the change at the scaled point. -/
theorem axisScale_blownChange (hu : (u, s, r) ∈ blowDom p dom) :
    axisScale p r (blownChange p ψ (u, s, r)) = ψ (axisScale p r u) := by
  have e := smul_axisBlow p (φ := fun z : Coord n × P ↦ ψ z.1) (u := u) (s := s) (r := r)
  simp only [hψ.apply_single _ hu.1] at e
  rw [axisScale_apply, hψ.axisCross_blownChange hdom hu, hψ.blownChange_self hdom hu, add_comm, e]

/-- It maps into the other domain. -/
theorem blownChange_mem (hu : (u, s, r) ∈ blowDom p dom) :
    (blownChange p ψ (u, s, r), s, r) ∈ blowDom p dom' := by
  constructor
  · change (Pi.single p (blownChange p ψ (u, s, r) p), s) ∈ dom'
    rw [hψ.blownChange_self hdom hu, ← hψ.apply_single _ hu.1]
    exact hψ.mapsTo _ hu.1
  · change (axisScale p r (blownChange p ψ (u, s, r)), s) ∈ dom'
    rw [hψ.axisScale_blownChange hdom hu]
    exact hψ.mapsTo _ hu.2

/-- The blown change is smooth along fibres, through scale zero. -/
theorem isSmoothAlongFibres_blownChange :
    IsSmoothAlongFibres (blownChange p ψ)
      (blowDom p ({v | (v, s) ∈ dom} ×ˢ (univ : Set P))) :=
  ((IsSmoothAlongFibres.of_contDiff (g := fun u : Coord n ↦ axisPart p u)
    (axisPart p).contDiff).add (isSmoothAlongFibres_axisBlow p (isOpen_slice hdom)
      (hψ.isSmoothAlongFibres hdom))).congr (isOpen_blowDom p (isOpen_slice hdom))
        fun q _ ↦ by simp [blownChange, axisPart_apply]

/-- The blown change is continuous in the scale. -/
theorem continuousAt_blownChange {t : ℝ} (hu : (u, s, t) ∈ blowDom p dom) :
    ContinuousAt (fun r ↦ blownChange p ψ (u, s, r)) t :=
  ((hψ.isSmoothAlongFibres_blownChange hdom).continuousOn.continuousAt
    ((isOpen_blowDom p (isOpen_slice hdom)).mem_nhds (mem_blowDom_slice hu))).comp
      (f := fun r ↦ (u, s, r)) (by fun_prop)

/-- Scaled, the derivative of the blown change is that of the change at the scaled point. -/
theorem axisScale_fibreDeriv_blownChange (hu : (u, s, r) ∈ blowDom p dom) (w : Coord n) :
    axisScale p r (fibreDeriv (blownChange p ψ) (u, s, r) w) =
      fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (axisScale p r u, s) (axisScale p r w) := by
  have h₁ := (axisScale p r).hasFDerivAt.comp u
    ((hψ.isSmoothAlongFibres_blownChange hdom).hasFDerivAt (q := (u, s, r)) (mem_blowDom_slice hu))
  have h₂ : HasFDerivAt (fun e ↦ ψ (axisScale p r e))
      ((fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (axisScale p r u, s)).comp (axisScale p r)) u :=
    HasFDerivAt.comp (g := ψ) u ((hψ.isSmoothAlongFibres hdom).hasFDerivAt
      (q := (axisScale p r u, s)) ⟨hu.2, trivial⟩) (axisScale p r).hasFDerivAt
  refine DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq ?_)) w
  filter_upwards [((isOpen_blowDom p hdom).preimage (Continuous.prodMk_left (s, r))).mem_nhds hu]
    with e he
  exact hψ.axisScale_blownChange hdom he

variable (hφ : IsSmoothAlongFibres φ dom) (hφ' : IsSmoothAlongFibres φ' dom')
include hφ hφ'

/-- It keeps the derivatives. -/
theorem inclLinear_fibreDeriv {v : Coord n} (hv : (v, s) ∈ dom) (w : Coord n) :
    inclLinear n N' (fibreDeriv φ' (ψ v, s) (fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (v, s) w)) =
      inclLinear n N (fibreDeriv φ (v, s) w) := by
  have h₁ : HasFDerivAt (fun e ↦ φ' (ψ e, s))
      ((fibreDeriv φ' (ψ v, s)).comp (fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (v, s))) v :=
    HasFDerivAt.comp (g := fun e ↦ φ' (e, s)) v
      (hφ'.hasFDerivAt (q := (ψ v, s)) (hψ.mapsTo v hv))
      ((hψ.isSmoothAlongFibres hdom).hasFDerivAt (q := (v, s)) ⟨hv, trivial⟩)
  exact inclLinear_congr_of_hasFDerivAt h₁ (hφ.hasFDerivAt (q := (v, s)) hv)
    (eventually_of_mem ((hdom.preimage (Continuous.prodMk_left s)).mem_nhds hv) hψ.point_eq) w

/-- **The blown differences have the same images**, also at scale zero. -/
theorem inclLinear_axisBlow (hu : (u, s, r) ∈ blowDom p dom) :
    inclLinear n N' (axisBlow p φ' (blownChange p ψ (u, s, r), s, r)) =
      inclLinear n N (axisBlow p φ (u, s, r)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [axisBlow_zero, axisBlow_zero, hψ.axisCross_blownChange hdom hu, axisBlow_zero,
      hψ.blownChange_self hdom hu]
    conv_lhs => arg 2; arg 1; arg 2; arg 1; rw [← hψ.apply_single _ hu.1]
    exact hψ.inclLinear_fibreDeriv hdom hφ hφ' hu.1 _
  · rw [axisBlow_of_ne p hr, axisBlow_of_ne p hr, hψ.axisScale_blownChange hdom hu,
      hψ.blownChange_self hdom hu, map_smul, map_smul, map_sub, map_sub, hψ.point_eq _ hu.2,
      ← hψ.point_eq _ hu.1, hψ.apply_single _ hu.1]

variable (hdom' : IsOpen dom')
  (hX : ∀ q ∈ dom, (φ q).2 x = q.1 p) (hX' : ∀ q ∈ dom', (φ' q).2 x = q.1 p)
  (hinj : ∀ q ∈ dom, Injective (fibreDeriv φ q))
  (hinj' : ∀ q ∈ dom', Injective (fibreDeriv φ' q))
include hdom' hX hX' hinj hinj'

omit hdom' hX hX' hinj' in
/-- Its derivative is onto. -/
theorem surjective_fibreDeriv {v : Coord n} (hv : (v, s) ∈ dom) :
    Surjective (fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (v, s)) :=
  (LinearMap.injective_iff_surjective
    (f := (fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (v, s)).toLinearMap)).1 fun a b e ↦
      hinj _ hv ((LeftInverse.injective projLinear_inclLinear) (by
        rw [← hψ.inclLinear_fibreDeriv hdom hφ hφ' hv, ← hψ.inclLinear_fibreDeriv hdom hφ hφ' hv]
        exact congrArg _ (congrArg _ e)))

/-- **It keeps the axis vectors.** -/
theorem fibreDeriv_axisVector {v : Coord n} (hv : (v, s) ∈ dom)
    (ha : (Pi.single p (v p), s) ∈ dom) :
    fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (v, s) (axisVector p x φ (v, s)) =
      axisVector p x φ' (ψ v, s) := by
  set L := fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (v, s)
  have hpen := fibreDeriv_axisTime p x hdom hφ hX hv
  have hpen' := fibreDeriv_axisTime p x hdom' hφ' hX' (hψ.mapsTo v hv)
  refine eq_axisVector p x hpen' (hinj' _ (hψ.mapsTo v hv)) ?_ fun w' hw' ↦ ?_
  · rw [hψ.fibreDeriv_self hdom hv, axisVector_self p x hpen (hinj _ hv)]
  · obtain ⟨w, rfl⟩ := hψ.surjective_fibreDeriv hdom hφ hφ' hinj hv w'
    have hw : w p = 0 := (hψ.fibreDeriv_self hdom hv w).symm.trans hw'
    have hpush : inclLinear n N' (axisPush p φ' (ψ v, s)) =
        inclLinear n N (axisPush p φ (v, s)) := by
      have h₁ : fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (Pi.single p (v p), s)
          (Pi.single p 1) = Pi.single p 1 := by
        have hl : HasDerivAt (fun t : ℝ ↦ (Pi.single p (v p + t) : Coord n)) (Pi.single p 1) 0 := by
          refine hasDerivAt_pi.2 fun i ↦ ?_
          rcases eq_or_ne i p with rfl | hi
          · simpa using (hasDerivAt_id (0 : ℝ)).const_add (v i)
          · simpa [hi] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        have hd := HasFDerivAt.comp_hasDerivAt_of_eq (l := ψ) (0 : ℝ)
          ((hψ.isSmoothAlongFibres hdom).hasFDerivAt (q := (Pi.single p (v p), s)) ⟨ha, trivial⟩)
          hl (by simp)
        refine hd.unique (hl.congr_of_eventuallyEq ?_)
        have hc : Continuous fun t : ℝ ↦ ((Pi.single p (v p + t) : Coord n), s) :=
          Continuous.prodMk ((continuous_single (A := fun _ : Fin n ↦ ℝ) p).comp
            (by fun_prop : Continuous fun t : ℝ ↦ v p + t)) continuous_const
        filter_upwards [(hdom.preimage hc).mem_nhds (x := 0) (by simpa using ha)] with t ht
        exact hψ.apply_single _ ht
      change inclLinear n N' (fibreDeriv φ' (Pi.single p (ψ v p), s) (Pi.single p 1)) = _
      rw [hψ.apply_self v hv, axisPush, ← hψ.inclLinear_fibreDeriv hdom hφ hφ' ha, h₁,
        hψ.apply_single _ ha]
    rw [dotMap_eq_of_inclLinear_eq (hψ.inclLinear_fibreDeriv hdom hφ hφ' hv w)
        (hψ.inclLinear_fibreDeriv hdom hφ hφ' hv _),
      dotMap_eq_of_inclLinear_eq (hψ.inclLinear_fibreDeriv hdom hφ hφ' hv w) hpush]
    exact dotMap_axisVector p x hpen (hinj _ hv) hw

variable {k : ℕ} {K K' : Coord n × P → Fin k → Coord n}

/-- **The blown change takes the blown frames to each other**, through scale zero, where the
change takes the frames to each other. -/
theorem fibreDeriv_blownChange_blowFrame (hK : ContinuousOn K dom) (hK' : ContinuousOn K' dom')
    (hKK : ∀ v i, (v, s) ∈ dom →
      fibreDeriv (fun z : Coord n × P ↦ ψ z.1) (v, s) (K (v, s) i) = K' (ψ v, s) i)
    (hu : (u, s, r) ∈ blowDom p dom) (i : Fin k) :
    fibreDeriv (blownChange p ψ) (u, s, r) (blowFrame p x φ K (u, s, r) i) =
      blowFrame p x φ' K' (blownChange p ψ (u, s, r), s, r) i := by
  have hne : ∀ t, t ≠ 0 → (u, s, t) ∈ blowDom p dom →
      fibreDeriv (blownChange p ψ) (u, s, t) (blowFrame p x φ K (u, s, t) i) =
        blowFrame p x φ' K' (blownChange p ψ (u, s, t), s, t) i := fun t ht hut ↦ by
    have hS : Injective (axisScale p t) := fun a b e ↦ by
      simpa [axisScale_axisScale, inv_mul_cancel₀ ht] using congrArg (axisScale p t⁻¹) e
    apply hS
    rw [hψ.axisScale_fibreDeriv_blownChange hdom hut,
      axisScale_blowFrame p x hdom hφ hX hinj hut,
      axisScale_blowFrame p x hdom' hφ' hX' hinj' (hψ.blownChange_mem hdom hut),
      hψ.axisScale_blownChange hdom hut, map_add, map_smul, map_smul, hKK _ i hut.2,
      hψ.fibreDeriv_axisVector hdom hφ hφ' hdom' hX hX' hinj hinj' hut.2
        (by rw [axisScale_self]; exact hut.1),
      ← hKK _ i hut.2, hψ.fibreDeriv_self hdom hut.2]
  rcases eq_or_ne r 0 with rfl | hr
  · have hB := isOpen_blowDom p hdom
    have hl : Continuous fun t : ℝ ↦ (u, s, t) := by fun_prop
    refine ((ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (f := fun t ↦ fibreDeriv (blownChange p ψ) (u, s, t)
        (blowFrame p x φ K (u, s, t) i))
      (g := fun t ↦ blowFrame p x φ' K' (blownChange p ψ (u, s, t), s, t) i) ?_ ?_).1
      (eventually_nhdsWithin_iff.2 (eventually_of_mem ((hB.preimage hl).mem_nhds hu)
        fun t hut ht ↦ hne t ht hut))).eq_of_nhds
    · have hD := ((hψ.isSmoothAlongFibres_blownChange hdom).fibreDeriv
        (isOpen_blowDom p (isOpen_slice hdom))).continuousOn.continuousAt
          ((isOpen_blowDom p (isOpen_slice hdom)).mem_nhds (mem_blowDom_slice hu))
      exact (hD.comp (f := fun t ↦ (u, s, t)) hl.continuousAt).clm_apply
        (((continuous_apply i).continuousAt.comp
          ((continuousOn_blowFrame p x hdom hφ hX hinj hK).continuousAt (hB.mem_nhds hu))).comp
            (f := fun t ↦ (u, s, t)) hl.continuousAt)
    · exact ((continuous_apply i).continuousAt.comp
        ((continuousOn_blowFrame p x hdom' hφ' hX' hinj' hK').continuousAt
          ((isOpen_blowDom p hdom').mem_nhds (hψ.blownChange_mem hdom hu)))).comp
            (f := fun t ↦ (blownChange p ψ (u, s, t), s, t))
            ((hψ.continuousAt_blownChange hdom hu).prodMk (by fun_prop))
  · exact hne r hr hu

end IsMemberChange

end CobordismGeneral.Generation
