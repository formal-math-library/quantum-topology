/-
The framed manifold S^(k-1) × ℝ^(d+1) inside ℝ^n, and the embeddings that cubes induce on it.
-/
import Canon.FactorizationHomology.FramedOperad
import Canon.Lemmas.ChainFactorization.CollarGeometry
import Canon.Lemmas.FactorizationHomology.FramedEmbedding
import Canon.Lemmas.FactorizationHomology.FramedManifold

/-!
# Collars of `ℝ^d` in `ℝ^n`

`ℝ^n ∖ ℝ^d` is `S^(n-d-1) × ℝ^(d+1)` by the normal direction, minus the logarithm of the
distance from `ℝ^d`, which grows towards `ℝ^d`, and the first `d` coordinates.  Embeddings of
cubes in the factor `ℝ^(d+1)` act on it.

## Main definitions

* `ChainFactorization.collar h k`: the part over `k` cubes, framed as a part of `ℝ^n`.
* `ChainFactorization.collarEmbedding h e`: the embedding given by an embedding of cubes; its
  map of points and its homotopy of framings are `Collar.map` and `Collar.path`.
-/

open Topology FactorizationHomology
open scoped unitInterval ContDiff

noncomputable section

namespace ChainFactorization

namespace Collar

open SliceExtension

variable {d n : ℕ} (h : d ≤ n)

/-- The point with given negated logarithm of the distance and given first `d` coordinates, in
the direction of `x`. -/
def place (w : Fin (d + 1) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  pad (fun j => w j.succ) + Real.exp (-w 0 - logRadius d x) • rest d n x

theorem rest_place (w : Fin (d + 1) → ℝ) (x : Fin n → ℝ) :
    rest d n (place w x) = Real.exp (-w 0 - logRadius d x) • rest d n x := by
  rw [place, map_add, map_smul, rest_pad, rest_rest, zero_add]

theorem rest_place_ne_zero (w : Fin (d + 1) → ℝ) {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    rest d n (place w x) ≠ 0 := by
  rw [rest_place]
  exact smul_ne_zero (Real.exp_ne_zero _) hx

theorem direction_place (w : Fin (d + 1) → ℝ) {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    direction d (place w x) = direction d x :=
  direction_eq_of_rest hx (Real.exp_pos _) (rest_place w x)

theorem logRadius_place (w : Fin (d + 1) → ℝ) {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    logRadius d (place w x) = -w 0 := by
  rw [logRadius_eq_of_rest hx (rest_place w x), sub_add_cancel]

theorem coords_place (w : Fin (d + 1) → ℝ) {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    coords h (place w x) = w := by
  funext j
  induction j using Fin.cases with
  | zero => rw [coords, Fin.cons_zero, logRadius_place w hx, neg_neg]
  | succ j =>
    rw [coords, Fin.cons_succ, place, map_add, map_smul, restrict_pad, restrict_rest,
      smul_zero, add_zero]

theorem place_coords (x : Fin n → ℝ) : place (coords h x) x = x := by
  rw [place]
  simp [coords, pad_restrict_add_rest]

theorem place_place (w w' : Fin (d + 1) → ℝ) {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    place w (place w' x) = place w x := by
  rw [place, rest_place, logRadius_place w' hx, smul_smul, ← Real.exp_add,
    sub_add_sub_cancel, ← place]

theorem continuousOn_place :
    ContinuousOn (fun p : (Fin (d + 1) → ℝ) × (Fin n → ℝ) => place p.1 p.2)
      {p | rest d n p.2 ≠ 0} := by
  refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) (ContinuousOn.fun_smul ?_ ?_)
  · refine Real.continuous_exp.comp_continuousOn (ContinuousOn.sub ?_ ?_)
    · exact ((continuous_apply 0).comp_continuousOn continuous_fst.continuousOn).neg
    · exact continuousOn_logRadius.comp continuous_snd.continuousOn fun _ hp => hp
  · exact ((rest d n).continuous.comp continuous_snd).continuousOn

/-- The move of the cube with the number `c`. -/
def shift (d : ℕ) (c : ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (4 * c) 0

/-- The part of `ℝ^n ∖ ℝ^d` over `k` cubes. -/
def region (k : ℕ) : Set (Fin n → ℝ) :=
  {x | rest d n x ≠ 0 ∧ ∃ c : Fin k, coords h x - shift d c ∈ Cube (d + 1)}

theorem isOpen_region (k : ℕ) : IsOpen (region h k) := by
  have h₀ : IsOpen {x : Fin n → ℝ | rest d n x ≠ 0} :=
    isOpen_ne_fun (rest d n).continuous continuous_const
  have h₁ : region h k = ⋃ c : Fin k, {x : Fin n → ℝ | rest d n x ≠ 0} ∩
      (fun x => coords h x - shift d c) ⁻¹' Cube (d + 1) := by
    ext x
    simp [region]
  rw [h₁]
  exact isOpen_iUnion fun c =>
    ((continuousOn_coords h).sub continuousOn_const).isOpen_inter_preimage
    h₀ (RectMap.isOpen_cube _)

/-- A point of the line lies over one cube only. -/
theorem eq_of_sub_shift_mem {k : ℕ} {w : Fin (d + 1) → ℝ} {c c' : Fin k}
    (hc : w - shift d c ∈ Cube (d + 1)) (hc' : w - shift d c' ∈ Cube (d + 1)) : c = c' := by
  have h₁ : |w 0 - 4 * (c : ℕ)| < 1 := by simpa [shift] using hc 0
  have h₂ : |w 0 - 4 * (c' : ℕ)| < 1 := by simpa [shift] using hc' 0
  obtain ⟨h₃, h₄⟩ := abs_lt.1 h₁
  obtain ⟨h₅, h₆⟩ := abs_lt.1 h₂
  refine Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.1 ?_) (Nat.lt_succ_iff.1 ?_))
  · exact_mod_cast (show ((c : ℕ) : ℝ) < (c' : ℕ) + 1 by linarith)
  · exact_mod_cast (show ((c' : ℕ) : ℝ) < (c : ℕ) + 1 by linarith)

end Collar

variable {d n : ℕ}

/-- The disjoint union of `k` copies of `S^(n-d-1) × ℝ^(d+1)` as an open part of `ℝ^n ∖ ℝ^d`
with the framing restricted from `ℝ^n`: the points off `ℝ^d` for which minus the logarithm of
their distance from `ℝ^d`, followed by their first `d` coordinates, lies in one of the cubes,
the cube with the number `c` being moved up by `4 c` in the first coordinate.

See more: ayala-francis-tanaka-stratified p.5
See more: ayala-francis-tanaka-stratified p.44
Convention: the open cube stands for ℝ^(d+1), its first coordinate, the radial one, increasing towards ℝ^d; for d = n the sphere is empty, and so is the manifold. -/
def collar (h : d ≤ n) (k : ℕ) : FramedManifold n :=
  (FramedManifold.lin (1 : GLn n)).restrict {y | y.2 ∈ Collar.region h k}
    ((Collar.isOpen_region h k).preimage continuous_snd)

namespace Collar

open SliceExtension

variable (h : d ≤ n)

variable {h} {k l : ℕ}

theorem mem_support_collar {y : Inf n} :
    y ∈ (collar h k).support ↔ y.1 = 0 ∧ y.2 ∈ region h k :=
  (FramedManifold.mem_support_restrict_iff _ _ _).trans
    (and_congr_left' FrGraph.mem_support_lin_iff)

theorem mem_graph_collar {y u : Inf n} {w : Fin n → ℝ} :
    (y, u, w) ∈ (collar h k).graph ↔ (y.1 = 0 ∧ u.1 = 0 ∧ w = u.2) ∧ y.2 ∈ region h k :=
  Iff.rfl

variable (h k) in
/-- The coordinates in `ℝ^n` of a point. -/
def val (p : (collar h k).support) : Fin n → ℝ :=
  (p : Inf n).2

theorem val_mem (p : (collar h k).support) : val h k p ∈ region h k :=
  (mem_support_collar.1 p.2).2

theorem rest_val_ne_zero (p : (collar h k).support) : rest d n (val h k p) ≠ 0 :=
  (val_mem p).1

theorem continuous_val : Continuous (val h k) :=
  continuous_snd.comp continuous_subtype_val

theorem ext_val {p q : (collar h k).support} (hpq : val h k p = val h k q) : p = q :=
  Subtype.ext (Prod.ext ((mem_support_collar.1 p.2).1.trans (mem_support_collar.1 q.2).1.symm)
    hpq)

variable (h k) in
/-- The point of the cubes under a point. -/
def cubePoint (p : (collar h k).support) : Fin k × Cube (d + 1) :=
  ⟨(val_mem p).2.choose, ⟨_, (val_mem p).2.choose_spec⟩⟩

theorem cubePoint_eq {p : (collar h k).support} {c : Fin k} {z : Cube (d + 1)}
    (hp : coords h (val h k p) = shift d c + (z : Fin (d + 1) → ℝ)) : cubePoint h k p = (c, z) := by
  have h₁ : (cubePoint h k p).1 = c := eq_of_sub_shift_mem (val_mem p).2.choose_spec
    (by rw [hp, add_sub_cancel_left]; exact z.2)
  refine Prod.ext h₁ (Subtype.ext ?_)
  change coords h (val h k p) - shift d ((cubePoint h k p).1 : ℕ) = z
  rw [h₁, hp, add_sub_cancel_left]

theorem shift_add_cubePoint (p : (collar h k).support) :
    shift d ((cubePoint h k p).1 : ℕ) + ((cubePoint h k p).2 : Fin (d + 1) → ℝ) =
      coords h (val h k p) :=
  add_sub_cancel _ _

theorem continuous_coords_val :
    Continuous fun p : (collar h k).support => coords h (val h k p) :=
  (continuousOn_coords h).comp_continuous continuous_val rest_val_ne_zero

theorem continuous_cubePoint : Continuous (cubePoint h k) := by
  have h₁ : IsLocallyConstant fun p => (cubePoint h k p).1 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_
    have h₂ : ∀ᶠ q in 𝓝 p,
        coords h (val h k q) - shift d ((cubePoint h k p).1 : ℕ) ∈ Cube (d + 1) :=
      ((continuous_coords_val.sub continuous_const).continuousAt).eventually
        ((RectMap.isOpen_cube _).mem_nhds (val_mem p).2.choose_spec)
    filter_upwards [h₂] with q hq
    exact eq_of_sub_shift_mem (val_mem q).2.choose_spec hq
  refine h₁.continuous.prodMk (Continuous.subtype_mk ?_ _)
  exact continuous_coords_val.sub
    ((IsLocallyConstant.comp h₁ fun c : Fin k => shift d (c : ℕ)).continuous)

/-- The point over a point of the cubes, in the direction of a given one. -/
def mk (a : Fin l × Cube (d + 1)) (p : (collar h k).support) : (collar h l).support :=
  ⟨(0, place (shift d (a.1 : ℕ) + (a.2 : Fin (d + 1) → ℝ)) (val h k p)), mem_support_collar.2
    ⟨rfl, rest_place_ne_zero _ (rest_val_ne_zero p), a.1, by
      rw [coords_place h _ (rest_val_ne_zero p), add_sub_cancel_left]
      exact a.2.2⟩⟩

theorem val_mk (a : Fin l × Cube (d + 1)) (p : (collar h k).support) :
    val h l (mk a p) = place (shift d (a.1 : ℕ) + (a.2 : Fin (d + 1) → ℝ)) (val h k p) :=
  rfl

theorem cubePoint_mk (a : Fin l × Cube (d + 1)) (p : (collar h k).support) :
    cubePoint h l (mk a p) = a :=
  cubePoint_eq (coords_place h _ (rest_val_ne_zero p))

theorem mk_cubePoint (p : (collar h k).support) : mk (cubePoint h k p) p = p :=
  ext_val (by rw [val_mk, shift_add_cubePoint, place_coords])

theorem mk_mk {m : ℕ} (a : Fin m × Cube (d + 1)) (b : Fin l × Cube (d + 1))
    (p : (collar h k).support) : mk a (mk b p) = mk a p :=
  ext_val (place_place _ _ (rest_val_ne_zero p))

theorem continuous_mk :
    Continuous fun q : (Fin l × Cube (d + 1)) × (collar h k).support => mk q.1 q.2 := by
  refine Continuous.subtype_mk (continuous_const.prodMk ?_) _
  refine continuousOn_place.comp_continuous
    (f := fun q : (Fin l × Cube (d + 1)) × (collar h k).support =>
      (shift d (q.1.1 : ℕ) + (q.1.2 : Fin (d + 1) → ℝ), val h k q.2))
    ((Continuous.add ?_ (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_val.comp continuous_snd)) fun q => rest_val_ne_zero q.2
  exact (continuous_of_discreteTopology (f := fun c : Fin l => shift d (c : ℕ))).comp
    (continuous_fst.comp continuous_fst)

/-- The map of points given by a map of cubes. -/
def map (j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1))) :
    C((collar h k).support, (collar h l).support) where
  toFun p := mk (j (cubePoint h k p)) p
  continuous_toFun := by
    have h₁ : Continuous fun p : (collar h k).support => (j (cubePoint h k p), p) :=
      (j.continuous.comp continuous_cubePoint).prodMk continuous_id
    have h₂ := Continuous.comp continuous_mk h₁
    exact h₂

theorem map_apply (j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1)))
    (p : (collar h k).support) : map j p = mk (j (cubePoint h k p)) p :=
  rfl

theorem cubePoint_map (j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1)))
    (p : (collar h k).support) : cubePoint h l (map j p) = j (cubePoint h k p) :=
  cubePoint_mk _ p

theorem continuous_mk_comp {X : Type*} [TopologicalSpace X] {a : X → Fin l × Cube (d + 1)}
    (ha : Continuous a) {g : X → (collar h k).support} (hg : Continuous g) :
    Continuous fun x => mk (a x) (g x) := by
  have h₁ := Continuous.comp (continuous_mk (h := h) (k := k) (l := l)) (ha.prodMk hg)
  exact h₁

theorem isOpenEmbedding_map {j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1))}
    (hj : IsOpenEmbedding j) :
    IsOpenEmbedding (map j : (collar h k).support → (collar h l).support) := by
  have hinj : Function.Injective (map j : (collar h k).support → (collar h l).support) :=
    fun p q hpq => by
      have h₁ : cubePoint h k p = cubePoint h k q := hj.injective (by
        rw [← cubePoint_map j p, hpq, cubePoint_map])
      rw [← mk_cubePoint p, ← mk_mk _ (j (cubePoint h k p)) p, ← map_apply j p, hpq, map_apply,
        mk_mk, h₁, mk_cubePoint]
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (map j).continuous hinj fun V hV => ?_
  let O : Set (collar h l).support := cubePoint h l ⁻¹' Set.range j
  let e := hj.isEmbedding.toHomeomorph
  let inv : O → (collar h k).support := fun q =>
    mk (e.symm (⟨cubePoint h l q.1, q.2⟩ : Set.range j)) q.1
  have h₀ : Continuous fun q : O => (⟨cubePoint h l q.1, q.2⟩ : Set.range j) :=
    ((continuous_cubePoint (h := h) (k := l)).comp continuous_subtype_val).subtype_mk _
  have hinv : Continuous inv :=
    continuous_mk_comp (e.symm.continuous.comp h₀) continuous_subtype_val
  have h₂ : map j '' V = Subtype.val '' (inv ⁻¹' V) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨map j p, cubePoint h k p, (cubePoint_map j p).symm⟩, ?_, rfl⟩
      have h₃ : e.symm ⟨_, ⟨cubePoint h k p, (cubePoint_map j p).symm⟩⟩ = cubePoint h k p := by
        rw [Homeomorph.symm_apply_eq]
        exact Subtype.ext (cubePoint_map j p)
      change mk _ (map j p) ∈ V
      rw [h₃]
      change mk _ (mk _ p) ∈ V
      rw [mk_mk, mk_cubePoint]
      exact hp
    · rintro ⟨⟨q, hq⟩, hV', rfl⟩
      refine ⟨_, hV', ?_⟩
      have h₄ : j (e.symm ⟨_, hq⟩) = cubePoint h l q :=
        congrArg Subtype.val (e.apply_symm_apply ⟨_, hq⟩)
      change mk (j (cubePoint h k (mk _ _))) (mk _ _) = _
      rw [cubePoint_mk, mk_mk, h₄, mk_cubePoint]
  rw [h₂]
  exact (hj.isOpen_range.preimage continuous_cubePoint).isOpenMap_subtype_val _
    (hV.preimage hinv)

theorem normalInner_direction_val (p : (collar h k).support) :
    normalInner d (direction d (val h k p)) (direction d (val h k p)) = 1 :=
  normalInner_direction (rest_val_ne_zero p)

variable (h k) in
/-- The action of invertible matrices at the direction of a point. -/
def radialAt (p : (collar h k).support) : GLn (d + 1) →* GLn n :=
  radialGL h (normalInner_direction_val p)

theorem radialAt_mk (a : Fin l × Cube (d + 1)) (p : (collar h k).support) :
    radialAt h l (mk a p) = radialAt h k p := by
  refine MonoidHom.ext fun A => Units.ext ?_
  change radialCLM h (direction d (val h l (mk a p))) A = radialCLM h (direction d (val h k p)) A
  rw [val_mk, direction_place _ (rest_val_ne_zero p)]

theorem continuous_logRadius_val :
    Continuous fun p : (collar h k).support => logRadius d (val h k p) :=
  continuousOn_logRadius.comp_continuous continuous_val rest_val_ne_zero

theorem continuous_radialAt :
    Continuous fun q : (collar h k).support × GLn (d + 1) => radialAt h k q.1 q.2 := by
  have hθ : Continuous fun p : (collar h k).support => direction d (val h k p) :=
    (Real.continuous_exp.comp continuous_logRadius_val.neg).smul
      ((rest d n).continuous.comp continuous_val)
  have h₁ : Continuous fun q : (collar h k).support × GLn (d + 1) =>
      (direction d (val h k q.1), (q.2 : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ))) :=
    (hθ.comp continuous_fst).prodMk (Units.continuous_val.comp continuous_snd)
  have h₂ : Continuous fun q : (collar h k).support × GLn (d + 1) =>
      (direction d (val h k q.1), ((q.2⁻¹ : GLn (d + 1)) :
        (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ))) :=
    (hθ.comp continuous_fst).prodMk (Units.continuous_coe_inv.comp continuous_snd)
  have h₃ := Continuous.comp (continuous_radialCLM h) h₁
  have h₄ := Continuous.comp (continuous_radialCLM h) h₂
  exact Units.continuous_iff.2 ⟨h₃, h₄⟩

/-- The homotopy of framings given by a map of cubes and a homotopy of framings: scaling to unit
distance, the homotopy acting at the direction, and scaling to the distance of the image. -/
def path (j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1)))
    (γ : C((Fin k × Cube (d + 1)) × I, GLn (d + 1))) :
    C((collar h k).support × I, GLn n) where
  toFun q := scaleGL d n ((q.2 : ℝ) * logRadius d (val h l (map j q.1))) *
    radialAt h k q.1 (γ (cubePoint h k q.1, q.2)) *
      (scaleGL d n ((q.2 : ℝ) * logRadius d (val h k q.1)))⁻¹
  continuous_toFun := by
    have ht : Continuous fun q : (collar h k).support × I => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have h₁ : Continuous fun q : (collar h k).support × I => map j q.1 :=
      (map j).continuous.comp continuous_fst
    have h₂ : Continuous fun q : (collar h k).support × I =>
        (q.1, γ (cubePoint h k q.1, q.2)) :=
      continuous_fst.prodMk (γ.continuous.comp
        ((continuous_cubePoint.comp continuous_fst).prodMk continuous_snd))
    have h₃ := Continuous.comp continuous_radialAt h₂
    have h₄ := Continuous.comp continuous_logRadius_val h₁
    have h₅ : Continuous fun q : (collar h k).support × I => logRadius d (val h k q.1) :=
      continuous_logRadius_val.comp continuous_fst
    have h₆ := Continuous.comp (continuous_scaleGL (d := d) (n := n)) (ht.mul h₄)
    have h₇ := Continuous.comp (continuous_scaleGL (d := d) (n := n)) (ht.mul h₅)
    exact (h₆.mul h₃).mul h₇.inv

theorem path_apply (j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1)))
    (γ : C((Fin k × Cube (d + 1)) × I, GLn (d + 1))) (p : (collar h k).support) (t : I) :
    path j γ (p, t) = scaleGL d n ((t : ℝ) * logRadius d (val h l (map j p))) *
      radialAt h k p (γ (cubePoint h k p, t)) *
        (scaleGL d n ((t : ℝ) * logRadius d (val h k p)))⁻¹ :=
  rfl

/-! ### Differentials -/

variable (h)

theorem contDiff_radiusSq : ContDiff ℝ ∞ (radiusSq d : (Fin n → ℝ) → ℝ) := by
  unfold radiusSq normalInner
  fun_prop

theorem contDiffAt_logRadius {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    ContDiffAt ℝ ∞ (logRadius d) x :=
  (contDiff_radiusSq.contDiffAt.log (radiusSq_pos_iff.2 hx).ne').div_const 2

theorem contDiffAt_coords {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    ContDiffAt ℝ ∞ (coords h) x := by
  refine contDiffAt_pi.2 fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simp only [coords, Fin.cons_zero]
    exact (contDiffAt_logRadius hx).neg
  | succ i =>
    simp only [coords, Fin.cons_succ]
    exact ((ContinuousLinearMap.proj i).comp (restrict h)).contDiff.contDiffAt

theorem hasFDerivAt_neg_logRadius {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    HasFDerivAt (fun y => -logRadius d y) (((ContinuousLinearMap.proj 0).comp
      (toRadial h (direction d x))).comp (scaleCLM d n (-logRadius d x))) x := by
  let A : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i => (ContinuousLinearMap.proj i).comp (rest d n)
  have h₁ : HasFDerivAt (radiusSq d) (∑ i, (A i x • A i + A i x • A i)) x := by
    change HasFDerivAt (fun y => ∑ i, A i y * A i y) _ x
    exact HasFDerivAt.fun_sum fun i _ => (A i).hasFDerivAt.mul (A i).hasFDerivAt
  have h₂ := ((h₁.log (radiusSq_pos_iff.2 hx).ne').mul_const (2⁻¹ : ℝ)).fun_neg
  refine (h₂.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by simp [logRadius, div_eq_mul_inv])
  have h₃ : rest d n (scaleCLM d n (-logRadius d x) v) =
      Real.exp (-logRadius d x) • rest d n v := by
    rw [scaleCLM_apply, map_add, map_smul, rest_rest, sub_smul, one_smul, add_sub_cancel]
  have h₄ : Real.exp (-logRadius d x) * Real.exp (-logRadius d x) = (radiusSq d x)⁻¹ := by
    rw [← Real.exp_add, ← neg_add, ← two_mul, Real.exp_neg, exp_two_logRadius hx]
  simp only [smul_apply, sum_apply,
    add_apply, neg_apply, ContinuousLinearMap.comp_apply, A,
    ContinuousLinearMap.proj_apply, smul_eq_mul, toRadial_zero, normalInner, h₃,
    Finset.mul_sum, Pi.smul_apply, direction]
  rw [neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, rest_rest, Pi.smul_apply, smul_eq_mul, ← h₄]
  ring

theorem hasFDerivAt_coords {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    HasFDerivAt (coords h)
      ((toRadial h (direction d x)).comp (scaleCLM d n (-logRadius d x))) x := by
  refine hasFDerivAt_pi'.2 fun i => ?_
  induction i using Fin.cases with
  | zero => simpa [coords, ContinuousLinearMap.comp_assoc] using hasFDerivAt_neg_logRadius h hx
  | succ i =>
    simp only [coords, Fin.cons_succ]
    refine (((ContinuousLinearMap.proj i).comp (restrict h)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp [toRadial_succ, scaleCLM_apply, restrict_rest]

variable {h}

theorem contDiffAt_place {G : (Fin n → ℝ) → Fin (d + 1) → ℝ} {x : Fin n → ℝ}
    (hx : rest d n x ≠ 0) (hG : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (fun y => place (G y) y) x :=
  ((pad (d := d) (n := n)).contDiff.contDiffAt.comp x
      (contDiffAt_pi.2 fun j => contDiffAt_pi.1 hG j.succ)).add
    ((((contDiffAt_pi.1 hG 0).neg.sub (contDiffAt_logRadius hx)).exp).smul
      (rest d n).contDiff.contDiffAt)

theorem hasFDerivAt_place {x : Fin n → ℝ} (hx : rest d n x ≠ 0)
    {G : (Fin n → ℝ) → Fin (d + 1) → ℝ} {L : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)}
    (hG : HasFDerivAt G
      (L.comp ((toRadial h (direction d x)).comp (scaleCLM d n (-logRadius d x)))) x) :
    HasFDerivAt (fun y => place (G y) y)
      (scaleCLM d n (-G x 0) * radialCLM h (direction d x) L *
        scaleCLM d n (-logRadius d x)) x := by
  have hS := hasFDerivAt_neg_logRadius h hx
  have h₁ := (pad (d := d) (n := n)).hasFDerivAt.comp x
    (hasFDerivAt_pi.2 fun j : Fin d => hasFDerivAt_pi'.1 hG j.succ)
  have h₂ := (((hasFDerivAt_pi'.1 hG 0).fun_neg.fun_add hS).exp).smul (rest d n).hasFDerivAt
  refine (h₁.add h₂).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h₃ : rest d n x = Real.exp (logRadius d x) • direction d x := by
    rw [direction, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  set u := scaleCLM d n (-logRadius d x) v with hu
  set w := toRadial h (direction d x) u with hw
  have hu₁ : rest d n u = Real.exp (-logRadius d x) • rest d n v := by
    rw [hu, scaleCLM_apply, map_add, map_smul, rest_rest, sub_smul, one_smul, add_sub_cancel]
  have hu₂ : u = pad (fun j => w j.succ) + Real.exp (-logRadius d x) • rest d n v := by
    rw [← hu₁]
    simp only [hw, toRadial_succ]
    exact (pad_restrict_add_rest h u).symm
  have h₄ : ∀ s : ℝ, ∀ z : Fin d → ℝ, scaleCLM d n s (pad z) = pad z := fun s z => by
    simp [scaleCLM_apply, rest_pad]
  have h₅ : ∀ s : ℝ, scaleCLM d n s (rest d n v) = Real.exp s • rest d n v := fun s => by
    rw [scaleCLM_apply, rest_rest, sub_smul, one_smul, add_sub_cancel]
  have h₆ : ∀ s : ℝ, scaleCLM d n s (direction d x) = Real.exp s • direction d x := fun s => by
    rw [scaleCLM_apply, rest_direction, sub_smul, one_smul, add_sub_cancel]
  have h₇ : pad (n := n) (fun j : Fin d => (L w - w) j.succ) =
      pad (fun j => L w j.succ) - pad (fun j => w j.succ) := by
    rw [← map_sub]
    rfl
  simp only [mul_apply_eq_comp, radialCLM_apply, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ← hu, ← hw]
  rw [ofRadial_apply, h₇, rest_direction]
  simp only [hu₂, map_add, map_sub, map_smul, h₄, h₅, h₆, Real.exp_add]
  change pad (fun j : Fin d => L w j.succ) + _ = _
  rw [h₃, Pi.sub_apply]
  simp only [Real.exp_neg]
  match_scalars <;> field_simp <;> ring_nf
  field_simp

/-! ### The embedding -/

open Classical in
variable (h k l) in
/-- The map of points, extended by zero to `ℝ^n`. -/
def extended (j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1))) (x : Fin n → ℝ) : Fin n → ℝ :=
  if hx : x ∈ region h k then val h l (map j ⟨(0, x), mem_support_collar.2 ⟨rfl, hx⟩⟩) else 0

theorem extended_val (j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1)))
    (p : (collar h k).support) : extended h k l j (val h k p) = val h l (map j p) := by
  rw [extended, dif_pos (val_mem p)]
  exact congrArg (fun q => val h l (map j q)) (ext_val rfl)

theorem exists_chart (e : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l))
    (p : (collar h k).support) :
    ContDiffAt ℝ ∞ (extended h k l e.map) (val h k p) ∧
      HasFDerivAt (extended h k l e.map)
        ((path e.map e.path (p, 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (val h k p) := by
  have hx : rest d n (val h k p) ≠ 0 := rest_val_ne_zero p
  set a := cubePoint h k p with ha
  obtain ⟨r, f, hf, hF⟩ := (isEmb1_inl_iff.1 e.2).2.2 a.1
  let g : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun z => (f z).2
  have hg : ∀ z : Cube (d + 1), ((e.map (a.1, z)).2 : Fin (d + 1) → ℝ) = g z :=
    fun z => congrArg Prod.snd (hF z).1
  have hg₁ : ContDiffAt ℝ ∞ g a.2 :=
    (hf.contDiffAt ((RectMap.isOpen_cube _).mem_nhds a.2.2)).snd
  have hg₂ : HasFDerivAt g
      ((e.path (a, 1) : GLn (d + 1)) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) a.2 :=
    (hg₁.differentiableAt (by simp)).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v =>
      (e.path_one_apply_of_hasFDerivAt a.1 a.2 (hg₁.differentiableAt (by simp)).hasFDerivAt hg
        v).symm)
  let G : (Fin n → ℝ) → Fin (d + 1) → ℝ := fun y =>
    shift d ((e.map a).1 : ℕ) + g (coords h y - shift d (a.1 : ℕ))
  have ha₂ : coords h (val h k p) - shift d (a.1 : ℕ) = a.2 :=
    sub_eq_iff_eq_add'.2 (shift_add_cubePoint p).symm
  have hG₁ : ContDiffAt ℝ ∞ G (val h k p) := by
    have hc : ContDiffAt ℝ ∞ (fun y : Fin n → ℝ => coords h y - shift d (a.1 : ℕ)) (val h k p) :=
      (contDiffAt_coords h hx).sub contDiffAt_const
    have hg₁' : ContDiffAt ℝ ∞ g (coords h (val h k p) - shift d (a.1 : ℕ)) := by
      rw [ha₂]
      exact hg₁
    exact contDiffAt_const.add (ContDiffAt.comp (g := g) (val h k p) hg₁' hc)
  have hG₂ := (HasFDerivAt.comp (val h k p) (ha₂.symm ▸ hg₂)
    ((hasFDerivAt_coords h hx).sub_const (shift d (a.1 : ℕ)))).const_add
      (shift d ((e.map a).1 : ℕ))
  have hGp : G (val h k p) =
      shift d ((e.map a).1 : ℕ) + ((e.map a).2 : Fin (d + 1) → ℝ) := by
    change _ + g _ = _
    rw [ha₂, ← hg]
  have hev : extended h k l e.map =ᶠ[𝓝 (val h k p)] fun y => place (G y) y := by
    have h₁ : ∀ᶠ q in 𝓝 p, (cubePoint h k q).1 = a.1 ∧
        (e.map (cubePoint h k q)).1 = (e.map a).1 :=
      ((continuous_fst.comp continuous_cubePoint).continuousAt.eventually
        ((isOpen_discrete {a.1}).mem_nhds rfl)).and
      ((continuous_fst.comp (e.map.continuous.comp continuous_cubePoint)).continuousAt.eventually
        ((isOpen_discrete {(e.map a).1}).mem_nhds rfl))
    obtain ⟨W, hW, hWo, hWp⟩ := eventually_nhds_iff.1 h₁
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hWo
    have hinc : Continuous fun y : Fin n → ℝ => (((0 : ℕ → ℝ), y) : Inf n) :=
      continuous_const.prodMk continuous_id
    have hp₀ : (((0 : ℕ → ℝ), val h k p) : Inf n) = p :=
      Prod.ext (mem_support_collar.1 p.2).1.symm rfl
    have hOp : val h k p ∈ (fun y : Fin n → ℝ => (((0 : ℕ → ℝ), y) : Inf n)) ⁻¹' O := by
      change (((0 : ℕ → ℝ), val h k p) : Inf n) ∈ O
      rw [hp₀]
      exact hWp
    filter_upwards [(hO.preimage hinc).mem_nhds hOp,
      (isOpen_region h k).mem_nhds (val_mem p)] with y hyO hy
    obtain ⟨hc, hc'⟩ := hW ⟨(0, y), mem_support_collar.2 ⟨rfl, hy⟩⟩ hyO
    rw [extended, dif_pos hy, map_apply, val_mk, hc']
    refine congrArg (fun w => place w y) (congrArg (shift d _ + ·) ?_)
    set q : (collar h k).support := ⟨(0, y), mem_support_collar.2 ⟨rfl, hy⟩⟩
    have h₂ : coords h y - shift d (a.1 : ℕ) = ((cubePoint h k q).2 : Fin (d + 1) → ℝ) := by
      rw [← hc]
      exact sub_eq_iff_eq_add'.2 (shift_add_cubePoint q).symm
    rw [h₂, ← hg, ← hc]
  refine ⟨(contDiffAt_place hx hG₁).congr_of_eventuallyEq hev,
    ((hasFDerivAt_place hx hG₂).congr_of_eventuallyEq hev).congr_fderiv ?_⟩
  have h₃ : -G (val h k p) 0 = logRadius d (val h l (map e.map p)) := by
    rw [hGp, map_apply, val_mk, logRadius_place _ hx, ha]
  change scaleCLM d n (-G (val h k p) 0) *
      radialCLM h (direction d (val h k p)) _ * scaleCLM d n (-logRadius d (val h k p)) =
    scaleCLM d n ((((1 : I) : ℝ)) * logRadius d (val h l (map e.map p))) *
      radialCLM h (direction d (val h k p)) _ *
        scaleCLM d n (-((((1 : I) : ℝ)) * logRadius d (val h k p)))
  rw [h₃, Set.Icc.coe_one, one_mul, one_mul]

/-- The embedding of the parts of `ℝ^n ∖ ℝ^d` given by an embedding of cubes. -/
theorem isEmb1 (e : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l)) :
    IsEmb1 (Sum.inr (collar h k)) (Sum.inr (collar h l)) (map e.map)
      (path e.map e.path) := by
  refine ⟨isOpenEmbedding_map e.isOpenEmbedding_map, fun p => ?_, fun r U f g hU hf hg => ?_⟩
  · rw [path_apply, e.path_zero]
    simp [scaleGL_zero]
  · have hv : ∀ y : U, (f y).2 = val h k (g y) := fun y => (congrArg Prod.snd (hg y)).symm
    refine ⟨0, fun y => (0, extended h k l e.map (f y).2), fun y hy => ?_, fun y => ⟨?_, ?_⟩⟩
    · refine ((contDiffAt_const (c := (0 : Fin 0 → ℝ))).prodMk ?_).contDiffWithinAt
      have hd₀ : ContDiffAt ℝ ∞ (fun y' => (f y').2) y :=
        (hf.contDiffAt (hU.mem_nhds hy)).snd
      have he₀ : ContDiffAt ℝ ∞ (extended h k l e.map) ((fun y' => (f y').2) y) := by
        dsimp only
        rw [hv ⟨y, hy⟩]
        exact (exists_chart e (g ⟨y, hy⟩)).1
      exact he₀.comp y hd₀
    · rw [toInf_zero]
      dsimp only
      rw [hv y, extended_val]
      exact Prod.ext (mem_support_collar.1 (map e.map (g y)).2).1 rfl
    · intro v w hw
      obtain ⟨⟨-, -, hw⟩, -⟩ := mem_graph_collar.1 hw
      have hd : HasFDerivAt (fun y' => (((0 : Fin 0 → ℝ)), extended h k l e.map (f y').2))
          ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod
            (((path e.map e.path (g y, 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp
              ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y)))) y.1 := by
        have hd₁ := ((hf.contDiffAt (hU.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt.snd
        have he₁ : HasFDerivAt (extended h k l e.map)
            ((path e.map e.path (g y, 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
            ((fun y' => (f y').2) (y : Fin n → ℝ)) := by
          dsimp only
          rw [hv y]
          exact (exists_chart e (g y)).2
        have hd₂ := HasFDerivAt.comp y.1 he₁ hd₁
        exact (hasFDerivAt_const (0 : Fin 0 → ℝ) y.1).prodMk hd₂
      rw [hd.fderiv, toInf_zero]
      exact mem_graph_collar.2 ⟨⟨(mem_support_collar.1 (map e.map (g y)).2).1, rfl, by
        simp only [hw]
        rfl⟩, val_mem (map e.map (g y))⟩

end Collar

/-- An embedding of unions of `(d + 1)`-cubes with its homotopy of framings, acting on
`S^(n-d-1) × ℝ^(d+1)` in the factor `ℝ^(d+1)`: a point keeps its normal direction and its other
coordinates are moved by the embedding; the homotopy of framings acts on the span of `ℝ^d` and
the direction and is conjugated by the scalings of the normal coordinates.

See more: ayala-francis-tanaka-stratified p.5
See more: ayala-francis-tanaka-stratified p.44
Convention: the open cube stands for ℝ^(d+1), and embeddings carry their homotopies of framings. -/
def collarEmbedding (h : d ≤ n) {k l : ℕ} (e : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l)) :
    Emb1 (Sum.inr (collar h k) : Piece n) (Sum.inr (collar h l)) :=
  ⟨(Collar.map e.map, Collar.path e.map e.path), Collar.isEmb1 e⟩

end ChainFactorization
