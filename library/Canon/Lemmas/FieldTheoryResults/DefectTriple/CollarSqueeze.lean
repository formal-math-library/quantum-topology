/-
Plain cubes in a marked cube against cubes in the collar of the axis.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CollarInCube

/-!
# Plain cubes in a marked cube are cubes in the collar

Moving points off the axis along their normal directions carries the configurations in a marked
cube into the window of the collar, by a homotopy through injective maps.  So composition with
the embedding of the collar is a homotopy equivalence from the embeddings of cubes in the collar
to those of plain cubes in one marked cube.

## Main results

* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_collarEmb`: the homotopy equivalence.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization
open ChainFactorization.SliceExtension
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- The Euclidean distance from the axis. -/
def normalRadius (d : ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (Collar.radiusSq d x)

/-- The distance from the axis is continuous. -/
theorem continuous_normalRadius : Continuous (normalRadius (n := n) d) :=
  Collar.continuous_radiusSq.sqrt

/-- Off the axis the distance is positive. -/
theorem normalRadius_pos {x : Fin n → ℝ} (hx : rest d n x ≠ 0) : 0 < normalRadius d x :=
  Real.sqrt_pos.2 (Collar.radiusSq_pos_iff.2 hx)

/-- The distance is the exponential of the logarithmic radius. -/
theorem normalRadius_eq_exp {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    normalRadius d x = Real.exp (Collar.logRadius d x) := by
  rw [normalRadius, ← Collar.exp_two_logRadius hx, two_mul, Real.exp_add,
    Real.sqrt_mul_self (Real.exp_pos _).le]

/-- A normal coordinate is at most the distance. -/
theorem abs_rest_le_normalRadius (x : Fin n → ℝ) (i : Fin n) :
    |rest d n x i| ≤ normalRadius d x := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => rest d n x j * rest d n x j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- The window consists of the points of the cube at distances between `e⁻²` and one. -/
theorem mem_collarWindow_iff (h : d ≤ n) {x : Fin n → ℝ} (hx : x ∈ Cube n)
    (h0 : rest d n x ≠ 0) :
    x ∈ collarWindow h ↔ Real.exp (-2) < normalRadius d x ∧ normalRadius d x < 1 := by
  have hs : Collar.logRadius d (Collar.scaleCLM d n 1 x) = Collar.logRadius d x + 1 := by
    rw [Collar.logRadius_eq_of_rest h0 (rest_scaleCLM 1 x)]
    ring
  have hi : ∀ (c : Fin 1) (j : Fin d),
      |(Collar.coords h (Collar.scaleCLM d n 1 x) - Collar.shift d c) j.succ| < 1 := fun c j => by
    simpa [Collar.coords, Collar.shift, SliceExtension.restrict_apply, Collar.scaleCLM_apply,
      rest_apply] using hx (Fin.castLE h j)
  have h0' : rest d n (Collar.scaleCLM d n 1 x) ≠ 0 := by
    rw [rest_scaleCLM]
    exact smul_ne_zero (Real.exp_ne_zero _) h0
  have hone : Real.exp 0 = 1 := Real.exp_zero
  rw [normalRadius_eq_exp h0, ← hone, Real.exp_lt_exp, Real.exp_lt_exp]
  constructor
  · rintro ⟨-, -, c, hc⟩
    have h1 := hc 0
    simp [Collar.coords, Collar.shift, Fin.val_eq_zero, hs, abs_lt] at h1
    constructor <;> linarith
  · intro hL
    refine ⟨hx, h0', 0, fun j => ?_⟩
    induction j using Fin.cases with
    | zero =>
      simp [Collar.coords, Collar.shift, hs, abs_lt]
      constructor <;> linarith
    | succ j => exact hi 0 j

/-- The distances from the axis are moved into those of the window. -/
def squeezeRadius (t : I) (r : ℝ) : ℝ :=
  (1 - (t : ℝ)) * r + t * (Real.exp (-2) + (1 - Real.exp (-2)) * (r / (1 + r)))

/-- Moved distances at the end lie in the window's. -/
theorem squeezeRadius_one_mem {r : ℝ} (hr : 0 < r) :
    squeezeRadius 1 r ∈ Ioo (Real.exp (-2)) 1 := by
  have he : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h1 : 0 < r / (1 + r) := div_pos hr (by linarith)
  have h2 : r / (1 + r) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  simp only [squeezeRadius, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  constructor <;> nlinarith

/-- A combination of two numbers in an interval lies in it. -/
theorem combination_mem_Ioo {a b u v : ℝ} (t : I) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    (1 - (t : ℝ)) * u + t * v ∈ Ioo a b := by
  refine (convex_Ioo a b) hu hv (sub_nonneg.2 t.2.2) t.2.1 ?_
  ring

/-- Moved distances are combinations of the first and the last. -/
theorem squeezeRadius_eq (t : I) (r : ℝ) :
    squeezeRadius t r = (1 - (t : ℝ)) * r + t * squeezeRadius 1 r := by
  simp [squeezeRadius]

/-- Moved distances are positive. -/
theorem squeezeRadius_pos (t : I) {r : ℝ} (hr : 0 < r) : 0 < squeezeRadius t r := by
  rw [squeezeRadius_eq]
  refine convex_Ioi (0 : ℝ) hr
    ((Real.exp_pos _).trans (squeezeRadius_one_mem hr).1) (sub_nonneg.2 t.2.2) t.2.1 ?_
  ring

/-- Moving distances is injective. -/
theorem strictMonoOn_squeezeRadius (t : I) : StrictMonoOn (squeezeRadius t) (Ioi 0) := by
  intro r hr s hs hrs
  have he : 0 < 1 - Real.exp (-2) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have h1 : r / (1 + r) < s / (1 + s) := by
    rw [div_lt_div_iff₀ (by linarith [mem_Ioi.1 hr]) (by linarith [mem_Ioi.1 hs])]
    linarith
  unfold squeezeRadius
  rcases t.2.1.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 he) h,
      mul_le_mul_of_nonneg_left hrs.le (sub_nonneg.2 t.2.2)]

/-- A point moved along its normal direction. -/
def squeeze (d : ℕ) (t : I) (x : Fin n → ℝ) : Fin n → ℝ :=
  x + (squeezeRadius t (normalRadius d x) / normalRadius d x - 1) • rest d n x

/-- The normal part of a moved point. -/
theorem rest_squeeze (t : I) (x : Fin n → ℝ) :
    rest d n (squeeze d t x) =
      (squeezeRadius t (normalRadius d x) / normalRadius d x) • rest d n x := by
  rw [squeeze, map_add, map_smul, rest_rest, sub_smul, one_smul, add_sub_cancel]

/-- The distance of a moved point. -/
theorem normalRadius_squeeze (t : I) {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    normalRadius d (squeeze d t x) = squeezeRadius t (normalRadius d x) := by
  have hr := normalRadius_pos hx
  have h1 : Collar.radiusSq d (squeeze d t x) =
      (squeezeRadius t (normalRadius d x) / normalRadius d x) ^ 2 * Collar.radiusSq d x := by
    simp only [Collar.radiusSq, Collar.normalInner, rest_squeeze, Finset.mul_sum, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [normalRadius, h1, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_pos (squeezeRadius_pos t hr) hr).le, ← normalRadius,
    div_mul_cancel₀ _ hr.ne']

/-- Moved points lie off the axis. -/
theorem rest_squeeze_ne_zero (t : I) {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    rest d n (squeeze d t x) ≠ 0 := by
  rw [rest_squeeze]
  exact smul_ne_zero (div_pos (squeezeRadius_pos t (normalRadius_pos hx))
    (normalRadius_pos hx)).ne' hx

/-- Moved points stay in the cube. -/
theorem squeeze_mem_cube (t : I) {x : Fin n → ℝ} (hx : x ∈ Cube n) (h0 : rest d n x ≠ 0) :
    squeeze d t x ∈ Cube n := by
  intro i
  have hr := normalRadius_pos h0
  have hle := abs_rest_le_normalRadius (d := d) x i
  rw [squeeze, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [rest_apply] at hle ⊢
  split_ifs at hle ⊢ with hi
  · simpa using hx i
  · have h1 : x i + (squeezeRadius t (normalRadius d x) / normalRadius d x - 1) * x i =
        (1 - (t : ℝ)) * x i + t * (squeezeRadius 1 (normalRadius d x) * (x i / normalRadius d x)) := by
      rw [squeezeRadius_eq t]
      field_simp
      ring
    rw [h1]
    have hg := squeezeRadius_one_mem hr
    have h2 : |squeezeRadius 1 (normalRadius d x) * (x i / normalRadius d x)| < 1 := by
      rw [abs_mul, abs_div, abs_of_pos hr, abs_of_pos ((Real.exp_pos _).trans hg.1)]
      calc squeezeRadius 1 (normalRadius d x) * (|x i| / normalRadius d x)
          ≤ squeezeRadius 1 (normalRadius d x) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hr).2 hle) ((Real.exp_pos _).trans hg.1).le
        _ < 1 := by rw [mul_one]; exact hg.2
    exact abs_lt.2 (combination_mem_Ioo t (abs_lt.1 (hx i)) (abs_lt.1 h2))

/-- Moving points is injective off the axis. -/
theorem squeeze_injOn (t : I) : InjOn (squeeze (n := n) d t) {x | rest d n x ≠ 0} := by
  intro x hx y hy hxy
  have hr : normalRadius d x = normalRadius d y := by
    have h := congrArg (normalRadius d) hxy
    rw [normalRadius_squeeze t hx, normalRadius_squeeze t hy] at h
    exact (strictMonoOn_squeezeRadius t).injOn (normalRadius_pos hx) (normalRadius_pos hy) h
  have h1 := congrArg (rest d n) hxy
  rw [rest_squeeze, rest_squeeze, hr] at h1
  have h2 : rest d n x = rest d n y := smul_right_injective _
    (div_pos (squeezeRadius_pos t (normalRadius_pos hy)) (normalRadius_pos hy)).ne' h1
  simp only [squeeze, hr, h2] at hxy
  exact add_right_cancel hxy

variable {k : ℕ} (h : d ≤ n)

/-- The points of a configuration of plain cubes in a marked one are off the axis. -/
theorem rest_configs_ne_zero (x : configs (plainUnion d n k) (markedOne d n)) (c : Fin k) :
    rest d n (x.1 c).2.1 ≠ 0 := fun h0 =>
  Bool.false_ne_true ((x.2.2 c).1 ⟨rfl, (mem_axis_iff _).2 h0⟩)

/-- A configuration moved along the normal directions. -/
def squeezeConfig (q : I × configs (plainUnion d n k) (markedOne d n)) :
    configs (plainUnion d n k) (markedOne d n) :=
  ⟨fun c => (0, ⟨squeeze d q.1 (q.2.1 c).2.1,
      squeeze_mem_cube q.1 (q.2.1 c).2.2 (rest_configs_ne_zero q.2 c)⟩),
    fun c c' hcc => q.2.2.1 (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subtype.ext
      (squeeze_injOn q.1 (rest_configs_ne_zero q.2 c) (rest_configs_ne_zero q.2 c')
        (congrArg Subtype.val (congrArg Prod.snd hcc))))),
    fun c => iff_of_false
      (fun hm => rest_squeeze_ne_zero q.1 (rest_configs_ne_zero q.2 c)
        ((mem_axis_iff _).1 hm.2))
      Bool.false_ne_true⟩

/-- Moving configurations is continuous. -/
theorem continuous_squeezeConfig :
    Continuous (squeezeConfig (d := d) (n := n) (k := k)) := by
  refine continuous_induced_rng.2 (continuous_pi fun c => continuous_const.prodMk
    (Continuous.subtype_mk ?_ _))
  have hx : Continuous fun q : I × configs (plainUnion d n k) (markedOne d n) => (q.2.1 c).2.1 :=
    (continuous_snd_configs c).comp continuous_snd
  have hr : Continuous fun q : I × configs (plainUnion d n k) (markedOne d n) =>
      normalRadius d (q.2.1 c).2.1 := continuous_normalRadius.comp hx
  have ht : Continuous fun q : I × configs (plainUnion d n k) (markedOne d n) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hpos := fun q : I × configs (plainUnion d n k) (markedOne d n) =>
    normalRadius_pos (rest_configs_ne_zero q.2 c)
  refine hx.add (((Continuous.div ?_ hr fun q => (hpos q).ne').sub continuous_const).smul
    ((rest d n).continuous.comp hx))
  exact ((continuous_const.sub ht).mul hr).add (ht.mul (continuous_const.add
    (continuous_const.mul (hr.div (continuous_const.add hr) fun q => by linarith [hpos q]))))

/-- Nothing moves at the start. -/
theorem squeezeConfig_zero (x : configs (plainUnion d n k) (markedOne d n)) :
    squeezeConfig (0, x) = x := by
  refine Subtype.ext (funext fun c => Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
    (Subtype.ext ?_))
  change squeeze d 0 (x.1 c).2.1 = _
  simp [squeeze, squeezeRadius, (normalRadius_pos (rest_configs_ne_zero x c)).ne']

/-- Moved configurations end in the window. -/
theorem squeezeConfig_one_mem (x : configs (plainUnion d n k) (markedOne d n)) (c : Fin k) :
    ((squeezeConfig (1, x)).1 c).2.1 ∈ collarWindow h := by
  refine (mem_collarWindow_iff h ((squeezeConfig (1, x)).1 c).2.2
    (rest_configs_ne_zero _ c)).2 ?_
  change Real.exp (-2) < normalRadius d (squeeze d 1 _) ∧ normalRadius d (squeeze d 1 _) < 1
  rw [normalRadius_squeeze 1 (rest_configs_ne_zero x c)]
  exact squeezeRadius_one_mem (normalRadius_pos (rest_configs_ne_zero x c))

/-- Configurations in the window stay in it. -/
theorem squeezeConfig_mem (t : I)
    (x : ConfigsIn (plainUnion d n k) (markedOne d n) (collarWindow h)) (c : Fin k) :
    ((squeezeConfig (t, x.1)).1 c).2.1 ∈ collarWindow h := by
  refine (mem_collarWindow_iff h ((squeezeConfig (t, x.1)).1 c).2.2
    (rest_configs_ne_zero _ c)).2 ?_
  have h0 := rest_configs_ne_zero x.1 c
  have h1 := (mem_collarWindow_iff h (x.1.1 c).2.2 h0).1 (x.2 c)
  change Real.exp (-2) < normalRadius d (squeeze d t _) ∧ normalRadius d (squeeze d t _) < 1
  rw [normalRadius_squeeze t h0, squeezeRadius_eq]
  exact combination_mem_Ioo t h1 (squeezeRadius_one_mem (normalRadius_pos h0))

/-- Configurations in the window are configurations in the marked cube up to homotopy. -/
theorem exists_homotopyEquiv_configs_window :
    ∃ e : ContinuousMap.HomotopyEquiv
        (ConfigsIn (plainUnion d n k) (markedOne d n) (collarWindow h))
        (configs (plainUnion d n k) (markedOne d n)), ∀ x, e.toFun x = x.1 := by
  let ψ : C(configs (plainUnion d n k) (markedOne d n),
      ConfigsIn (plainUnion d n k) (markedOne d n) (collarWindow h)) :=
    ⟨fun x => ⟨squeezeConfig (1, x), squeezeConfig_one_mem h x⟩,
      (continuous_squeezeConfig.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, ψ, ⟨ContinuousMap.Homotopy.symm
    { toFun := fun q => ⟨squeezeConfig (q.1, q.2.1), squeezeConfig_mem h q.1 q.2⟩
      continuous_toFun := (continuous_squeezeConfig.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (squeezeConfig_zero x.1)
      map_one_left := fun _ => rfl }⟩, ⟨ContinuousMap.Homotopy.symm
    { toFun := squeezeConfig
      continuous_toFun := continuous_squeezeConfig
      map_zero_left := squeezeConfig_zero
      map_one_left := fun _ => rfl }⟩⟩, fun _ => rfl⟩

/-- The composite with the embedding of the collar, as a marked embedding. -/
def inMarkedCube : C(Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h 1)),
    plainUnion d n k ⟶ markedOne d n) :=
  ⟨fun g => (collarHomeomorph h k g).1,
    continuous_subtype_val.comp (collarHomeomorph h k).continuous⟩

/-- **Cubes in the collar are plain cubes in a marked cube up to homotopy.** -/
theorem exists_homotopyEquiv_collarEmb :
    ∃ E : ContinuousMap.HomotopyEquiv (Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h 1)))
        (plainUnion d n k ⟶ markedOne d n), ∀ g, E.toFun g = inMarkedCube h g := by
  obtain ⟨eW, heW⟩ := exists_homotopyEquiv_configsIn (b := markedOne d n)
    (isPlainOpen_collarWindow h k)
  obtain ⟨eC, heC⟩ := exists_homotopyEquiv_configs_window (k := k) h
  obtain ⟨eM, heM⟩ := exists_homotopyEquiv_configs (plainUnion d n k) (markedOne d n)
  let E := (((collarHomeomorph h k).toHomotopyEquiv.trans eW).trans eC).trans eM.symm
  have hE : E.toFun.Homotopic (inMarkedCube h) := by
    have h1 : E.toFun = (eM.invFun.comp eM.toFun).comp (inMarkedCube h) :=
      ContinuousMap.ext fun g => by
        change eM.invFun (eC.toFun (eW.toFun (collarHomeomorph h k g))) =
          eM.invFun (eM.toFun (inMarkedCube h g))
        rw [heC, heW, heM]
        rfl
    rw [h1]
    simpa only [ContinuousMap.id_comp] using
      eM.left_inv.comp (ContinuousMap.Homotopic.refl (inMarkedCube h))
  exact ⟨⟨inMarkedCube h, E.invFun,
    (((ContinuousMap.Homotopic.refl E.invFun).comp hE.symm).trans E.left_inv),
    ((hE.symm.comp (.refl E.invFun)).trans E.right_inv)⟩, fun _ => rfl⟩

end FieldTheoryResults.DefectTriple

end
