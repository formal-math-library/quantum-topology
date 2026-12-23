/-
The levelled children of a cap and the handle less them.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkChild
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Levelled
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterPlane

/-!
# The children of a cap

A child of a cap is a levelled twisted child in a halved parallel copy of the handle, its disc
halved, leaving a collar, and turned so that its circle is read in a given parameter. These
are disjoint levelled handle maps with backs allowed in a Whitehead stage, and the handle less
them is the planar part together with the copies of the rest of the twisted handle and of the
collar.

## Main definitions

* `DiscEmbedding.CapModel.IsDiscTurn`, `DiscEmbedding.CapModel.turnHandle`: turns of the disc.
* `DiscEmbedding.CapModel.capChild`, `DiscEmbedding.CapModel.capPattern`: the children.
* `DiscEmbedding.CapModel.collaredBody`: what is left of a copy of the handle.

## Main results

* `DiscEmbedding.CapModel.exists_loopTurn`: the turn reading a parameter of the circle.
* `DiscEmbedding.CapModel.isLevelled_capChild`, `DiscEmbedding.CapModel.allows_capPattern`,
  `DiscEmbedding.CapModel.disjoint_capChild`: the children of a Whitehead stage.
* `DiscEmbedding.CapModel.handleModel_capChild`: the handle less the children.
-/

open Set Metric Function Complex Topology
open scoped ComplexConjugate

noncomputable section

namespace DiscEmbedding

namespace CapModel

open BingWhitehead (SolidTorus StageKind parallel)
open StageHandle

/-! ### Turns of the disc -/

/-- A bijection of the plane keeping the radii, such as a cone over a map of the circle. -/
structure IsDiscTurn (φ : ℂ → ℂ) : Prop where
  continuous : Continuous φ
  bijective : Bijective φ
  norm_eq : ∀ z, ‖φ z‖ = ‖z‖

/-- A turn of the disc on the handle. -/
def turnHandle (φ : ℂ → ℂ) (z : ℂ × ℂ) : ℂ × ℂ := (φ z.1, z.2)

/-- A turn of the disc on the solid torus. -/
def turnTorus {φ : ℂ → ℂ} (h : IsDiscTurn φ) : C(SolidTorus ℂ, SolidTorus ℂ) where
  toFun p := (⟨φ p.1, mem_closedBall_zero_iff.2
    ((h.norm_eq _).trans_le (mem_closedBall_zero_iff.1 p.1.2))⟩, p.2)
  continuous_toFun :=
    ((h.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd

theorem turnHandle_mem_iff {φ : ℂ → ℂ} (h : IsDiscTurn φ) {z : ℂ × ℂ} :
    turnHandle φ z ∈ closedBall (0 : ℂ × ℂ) 1 ↔ z ∈ closedBall (0 : ℂ × ℂ) 1 := by
  simp [turnHandle, Prod.norm_def, h.norm_eq]

theorem image_turnHandle_open {φ : ℂ → ℂ} (h : IsDiscTurn φ) :
    turnHandle φ '' (closedBall 0 1 ∩ {z | ‖z.1‖ < 1}) = closedBall 0 1 ∩ {z | ‖z.1‖ < 1} := by
  refine subset_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    exact ⟨(turnHandle_mem_iff h).2 hz, (h.norm_eq _).trans_lt hz1⟩
  · obtain ⟨x, hx⟩ := h.bijective.surjective y.1
    have he : turnHandle φ (x, y.2) = y := Prod.ext hx rfl
    refine ⟨(x, y.2), ⟨(turnHandle_mem_iff h).1 (he.symm ▸ hy.1), ?_⟩, he⟩
    show ‖x‖ < 1
    rw [← h.norm_eq, hx]
    exact hy.2

/-- A turn of the disc is a levelled handle map. -/
theorem isLevelled_turnHandle {φ : ℂ → ℂ} (h : IsDiscTurn φ) :
    IsLevelled (turnHandle φ) (turnTorus h) where
  isHandleMap :=
    { continuousOn := ((h.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      injOn := fun _ _ _ _ he =>
        Prod.ext (h.bijective.injective (Prod.ext_iff.1 he).1) (Prod.ext_iff.1 he).2
      mapsTo := fun _ hz => (turnHandle_mem_iff h).2 hz
      norm_fst_lt := fun z _ hz => (h.norm_eq z.1).trans_lt hz
      norm_snd_eq_one_iff := fun _ _ => Iff.rfl
      back := fun _ => rfl
      exists_isOpen := ⟨{z | ‖z.1‖ < 1}, isOpen_lt continuous_fst.norm continuous_const, by
        rw [image_turnHandle_open h, inter_comm]⟩ }
  norm_le_half _ _ hb := hb
  radial _ _ _ := rfl

/-- Points of `[-π, π]` at the same place of the circle in a parameter growing by `1` are equal
or both ends. -/
theorem eq_or_ends_of_exp_eq {f : ℝ → ℝ} (hf : StrictMonoOn f (Icc (-Real.pi) Real.pi))
    (h1 : f Real.pi = f (-Real.pi) + 1) {a a' : ℝ} (ha : a ∈ Icc (-Real.pi) Real.pi)
    (ha' : a' ∈ Icc (-Real.pi) Real.pi)
    (h : exp ((2 * Real.pi * f a : ℝ) * I) = exp ((2 * Real.pi * f a' : ℝ) * I)) :
    a = a' ∨ |a| = Real.pi ∧ |a'| = Real.pi := by
  have hπ : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
  have hlo : (-Real.pi) ∈ Icc (-Real.pi) Real.pi := ⟨le_rfl, hπ⟩
  have hhi : Real.pi ∈ Icc (-Real.pi) Real.pi := ⟨hπ, le_rfl⟩
  have hb : ∀ {x}, x ∈ Icc (-Real.pi) Real.pi → f x ∈ Icc (f (-Real.pi)) (f (-Real.pi) + 1) :=
    fun hx => ⟨hf.monotoneOn hlo hx hx.1, h1 ▸ hf.monotoneOn hx hhi hx.2⟩
  have hend : ∀ {x x'}, x ∈ Icc (-Real.pi) Real.pi → x' ∈ Icc (-Real.pi) Real.pi →
      1 ≤ f x - f x' → |x| = Real.pi ∧ |x'| = Real.pi := fun {x x'} hx hx' hd => by
    obtain rfl : x = Real.pi := hf.injOn hx hhi (by linarith [(hb hx).2, (hb hx').1])
    obtain rfl : x' = -Real.pi := hf.injOn hx' hlo (by linarith [(hb hx').1])
    rw [abs_neg, abs_of_pos Real.pi_pos]
    exact ⟨rfl, rfl⟩
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  have hk' : f a = f a' + k := by
    have := congrArg Complex.im hk
    simp at this
    nlinarith [Real.pi_pos]
  rcases lt_trichotomy k 0 with h0 | rfl | h0
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    exact Or.inr (hend ha' ha (by linarith)).symm
  · exact Or.inl (hf.injOn ha ha' (by simpa using hk'))
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
    exact Or.inr (hend ha ha' (by linarith))

/-- The two ends are at the same place. -/
theorem exp_eq_of_ends {f : ℝ → ℝ} (h1 : f Real.pi = f (-Real.pi) + 1) {a a' : ℝ}
    (h : a = a' ∨ |a| = Real.pi ∧ |a'| = Real.pi) :
    exp ((2 * Real.pi * f a : ℝ) * I) = exp ((2 * Real.pi * f a' : ℝ) * I) := by
  have key : exp ((2 * Real.pi * f Real.pi : ℝ) * I) =
      exp ((2 * Real.pi * f (-Real.pi) : ℝ) * I) :=
    exp_eq_exp_iff_exists_int.2 ⟨1, by rw [h1]; push_cast; ring⟩
  obtain rfl | ⟨h, h'⟩ := h
  · rfl
  rcases (abs_eq Real.pi_pos.le).1 h with rfl | rfl <;>
    rcases (abs_eq Real.pi_pos.le).1 h' with rfl | rfl <;> first | rfl | exact key | exact key.symm

/-- A parameter growing by `1` over `[-π, π]` reaches every place of the circle. -/
theorem exists_exp_eq_of_norm {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (h1 : f Real.pi = f (-Real.pi) + 1) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ a ∈ Icc (-Real.pi) Real.pi, exp ((2 * Real.pi * f a : ℝ) * I) = u := by
  set t := u.arg / (2 * Real.pi)
  set k : ℤ := ⌈f (-Real.pi) - t⌉
  have hk : t + k ∈ Icc (f (-Real.pi)) (f Real.pi) := by
    rw [h1]
    constructor <;>
      linarith [Int.le_ceil (f (-Real.pi) - t), Int.ceil_lt_add_one (f (-Real.pi) - t)]
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc (by linarith [Real.pi_pos]) hc hk
  refine ⟨a, ha, ?_⟩
  conv_rhs => rw [← norm_mul_exp_arg_mul_I u, hu, ofReal_one, one_mul]
  rw [he, exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [t]
  push_cast
  field_simp

/-- **A change of the parameter of the circle**, coned. -/
theorem exists_circleTurn {f g : ℝ → ℝ} (hfc : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hf : StrictMonoOn f (Icc (-Real.pi) Real.pi)) (hf1 : f Real.pi = f (-Real.pi) + 1)
    (hgc : ContinuousOn g (Icc (-Real.pi) Real.pi))
    (hg : StrictMonoOn g (Icc (-Real.pi) Real.pi)) (hg1 : g Real.pi = g (-Real.pi) + 1) :
    ∃ φ, IsDiscTurn φ ∧ ∀ a ∈ Icc (-Real.pi) Real.pi,
      φ (exp ((2 * Real.pi * f a : ℝ) * I)) = exp ((2 * Real.pi * g a : ℝ) * I) := by
  classical
  let place : (ℝ → ℝ) → Icc (-Real.pi) Real.pi → sphere (0 : ℂ) 1 := fun h a =>
    ⟨exp ((2 * Real.pi * h a : ℝ) * I), mem_sphere_zero_iff_norm.2 (norm_exp_ofReal_mul_I _)⟩
  have hpc : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc (-Real.pi) Real.pi) → Continuous (place h) :=
    fun hh => (continuous_exp.comp ((continuous_ofReal.comp (continuous_const.mul
      (continuousOn_iff_continuous_domRestrict.1 hh))).mul continuous_const)).subtype_mk _
  have hps : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc (-Real.pi) Real.pi) →
      h Real.pi = h (-Real.pi) + 1 → Surjective (place h) := fun hh h1 u => by
    obtain ⟨a, ha, he⟩ := exists_exp_eq_of_norm hh h1 (mem_sphere_zero_iff_norm.1 u.2)
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  have hiff : ∀ a a', place f a = place f a' ↔ place g a = place g a' := fun a a' =>
    ⟨fun h => Subtype.ext (exp_eq_of_ends hg1
        (eq_or_ends_of_exp_eq hf hf1 a.2 a'.2 (congrArg Subtype.val h))),
      fun h => Subtype.ext (exp_eq_of_ends hf1
        (eq_or_ends_of_exp_eq hg hg1 a.2 a'.2 (congrArg Subtype.val h)))⟩
  let γ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun u =>
    place g (surjInv (hps hfc hf1) u)
  have hγ : ∀ a, γ (place f a) = place g a := fun a =>
    (hiff _ _).1 (surjInv_eq (hps hfc hf1) _)
  have hq : IsQuotientMap (place f) :=
    (hpc hfc).isClosedMap.isQuotientMap (hpc hfc) (hps hfc hf1)
  have hγc : Continuous γ :=
    hq.continuous_iff.2 ((hpc hgc).congr fun a => (hγ a).symm)
  have hγb : Bijective γ := by
    refine ⟨fun u v h => ?_, fun u => ?_⟩
    · obtain ⟨a, rfl⟩ := hps hfc hf1 u
      obtain ⟨a', rfl⟩ := hps hfc hf1 v
      rw [hγ, hγ] at h
      exact (hiff a a').2 h
    · obtain ⟨a, rfl⟩ := hps hgc hg1 u
      exact ⟨_, hγ a⟩
  let G : ℂ → ℂ := fun u => if h : u ∈ sphere (0 : ℂ) 1 then γ ⟨u, h⟩ else 0
  have hG : ∀ {u : ℂ} (h : u ∈ sphere (0 : ℂ) 1), G u = γ ⟨u, h⟩ := fun h => dif_pos h
  have hGc : ContinuousOn G (sphere (0 : ℂ) 1) := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp hγc).congr fun u => (hG u.2).symm)
  have hunit : ∀ {z : ℂ}, z ≠ 0 → ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1 := fun hz => by
    simp [hz]
  have hnorm : ∀ z : ℂ, ‖‖z‖ • G (‖z‖⁻¹ • z)‖ = ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [norm_smul, norm_norm, hG (hunit hz), mem_sphere_zero_iff_norm.1 (γ _).2, mul_one]
  refine ⟨fun z => ‖z‖ • G (‖z‖⁻¹ • z), ⟨?_, ⟨?_, ?_⟩, hnorm⟩, fun a ha => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, norm_zero, zero_smul, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hnorm]
      simpa using (continuous_norm (E := ℂ)).tendsto 0
    · refine ContinuousOn.continuousAt (s := {0}ᶜ) ?_ (isOpen_compl_singleton.mem_nhds hz)
      exact continuous_norm.continuousOn.smul (hGc.comp
        ((continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul
          continuousOn_id) fun x hx => hunit hx)
  · intro z w h
    have hn : ‖z‖ = ‖w‖ := by rw [← hnorm z, ← hnorm w]; exact congrArg norm h
    rcases eq_or_ne z 0 with rfl | hz
    · exact (norm_eq_zero.1 (by rw [← hn, norm_zero])).symm
    have hw : w ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 hz)
    have h' : γ ⟨_, hunit hz⟩ = γ ⟨_, hunit hw⟩ := Subtype.ext <| by
      rw [← hG, ← hG]
      exact smul_right_injective ℂ (norm_ne_zero_iff.2 hw) (by simpa only [hn] using h)
    have h'' := congrArg Subtype.val (hγb.injective h')
    simp only [hn] at h''
    exact smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 hw)) h''
  · intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    obtain ⟨u, hu⟩ := hγb.surjective ⟨_, hunit hy⟩
    refine ⟨‖y‖ • (u : ℂ), ?_⟩
    have hn : ‖‖y‖ • (u : ℂ)‖ = ‖y‖ := by
      rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 u.2, mul_one]
    simp only [hn, inv_smul_smul₀ (norm_ne_zero_iff.2 hy), hG u.2, Subtype.coe_eta, hu,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]
  · simp only [norm_exp_ofReal_mul_I, inv_one, one_smul]
    exact (hG (place f ⟨a, ha⟩).2).trans (congrArg Subtype.val (hγ ⟨a, ha⟩))

/-- **The turn reading a parameter of the circle of the child.** -/
theorem exists_loopTurn {s : ℝ → ℝ} (hc : ContinuousOn s (Icc (-Real.pi) Real.pi))
    (hs : StrictMonoOn s (Icc (-Real.pi) Real.pi)) (h1 : s Real.pi = s (-Real.pi) + 1) :
    ∃ φ, IsDiscTurn φ ∧ ∀ a ∈ Icc (-Real.pi) Real.pi,
      φ (exp ((2 * Real.pi * s a : ℝ) * I)) = loopPoint a := by
  obtain ⟨φ, hφ, hφs⟩ := exists_circleTurn hc hs h1 (g := fun a => a / (2 * Real.pi))
    (continuous_id.div_const _).continuousOn
    (fun a _ b _ hab => div_lt_div_of_pos_right hab Real.two_pi_pos)
    (by have := Real.pi_ne_zero; field_simp; ring)
  refine ⟨fun z => I * conj (φ z), ⟨continuous_const.mul (continuous_conj.comp hφ.continuous),
    ⟨fun z w h => hφ.bijective.injective ((starRingEnd ℂ).injective (mul_left_cancel₀ I_ne_zero h)),
      fun y => ?_⟩, fun z => by simp [hφ.norm_eq]⟩, fun a ha => ?_⟩
  · obtain ⟨z, hz⟩ := hφ.bijective.surjective (conj (-I * y))
    exact ⟨z, by simp [hz, ← mul_assoc]⟩
  · show I * conj (φ _) = _
    rw [hφs a ha, loopPoint, ← exp_conj,
      show 2 * Real.pi * (a / (2 * Real.pi)) = a by
        field_simp [Real.pi_ne_zero]]
    simp [mul_comm]

/-! ### The children -/

variable {N : ℕ} (n : Fin N → ℤ) {φ : Fin N → ℂ → ℂ}

/-- A halved parallel copy of the handle. -/
def capPlace (N : ℕ) (j : Fin N) : ℂ × ℂ → ℂ × ℂ := parallelHandle N j ∘ halfHandle

/-- The children of a cap: levelled twisted children of twists `n`, halved and turned by `φ`. -/
def capChild (φ : Fin N → ℂ → ℂ) (j : Fin N) : ℂ × ℂ → ℂ × ℂ :=
  capPlace N j ∘ levelKink (n j) ∘ halfHandle ∘ turnHandle (φ j)

/-- The handle less a halved child: the rest of the twisted handle and the collar. -/
def collaredBody (n : ℤ) : Set (ℂ × ℂ) :=
  levelBody n ∪ levelKink n '' (closedBall 0 1 ∩ {z | 1 / 2 ≤ ‖z.1‖})

/-- Their backs. -/
def capPattern (hφ : ∀ j, IsDiscTurn (φ j)) (j : Fin N) : C(SolidTorus ℂ, SolidTorus ℂ) :=
  ((parallel N j).comp halfTorus).comp
    ((kinkPattern (n j)).comp (halfTorus.comp (turnTorus (hφ j))))

theorem isLevelled_capPlace (j : Fin N) :
    IsLevelled (capPlace N j) ((parallel N j).comp halfTorus) :=
  IsLevelled.comp
    { isHandleMap := isHandleMap_parallelHandle j
      norm_le_half := fun _ _ h => h
      radial := fun _ _ _ => rfl } isLevelled_halfHandle

variable {n} (hn : ∀ j, n j = 1 ∨ n j = -1) (hφ : ∀ j, IsDiscTurn (φ j))
include hn

/-- **The children are levelled handle maps.** -/
theorem isLevelled_capChild (j : Fin N) : IsLevelled (capChild n φ j) (capPattern n hφ j) :=
  (isLevelled_capPlace j).comp ((isLevelled_levelKink (hn j)).comp
    (isLevelled_halfHandle.comp (isLevelled_turnHandle (hφ j))))

/-- **Their backs may be used in a Whitehead stage.** -/
theorem allows_capPattern (j : Fin N) : StageKind.whitehead.Allows (capPattern n hφ j) := by
  obtain ⟨c, hc, hc', Θ, hΘ⟩ := allows_kinkPattern (hn j)
  have h : StageKind.whitehead.Allows
      (halfTorus.comp ((kinkPattern (n j)).comp (halfTorus.comp (turnTorus (hφ j))))) :=
    ⟨c, hc, hc', fun x => Θ (halfTorus (turnTorus (hφ j) (x, 0))).1, fun x t ht => hΘ _ t ht⟩
  exact h.parallel (K := .whitehead) j

include hφ

theorem mapsTo_levelKink_turn (j : Fin N) :
    MapsTo (levelKink (n j) ∘ halfHandle ∘ turnHandle (φ j)) (closedBall 0 1) (closedBall 0 1) :=
  ((isLevelled_levelKink (hn j)).comp
    (isLevelled_halfHandle.comp (isLevelled_turnHandle (hφ j)))).isHandleMap.mapsTo

/-- The children lie over the open disc. -/
theorem norm_capChild_fst_lt (j : Fin N) {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) :
    ‖(capChild n φ j z).1‖ < 1 :=
  norm_parallelDisc_lt j
    (handle_bound (isHandleMap_halfHandle.mapsTo (mapsTo_levelKink_turn hn hφ j hz))).1

/-- The children are disjoint. -/
theorem disjoint_capChild {i j : Fin N} (h : i ≠ j) :
    Disjoint (capChild n φ i '' closedBall 0 1) (capChild n φ j '' closedBall 0 1) := by
  have hsub : ∀ k, capChild n φ k '' closedBall 0 1 ⊆ parallelHandle N k '' closedBall 0 1 :=
    fun k => by
      rw [capChild, capPlace, image_comp, image_comp (parallelHandle N k)]
      exact image_mono ((image_mono (mapsTo_levelKink_turn hn hφ k).image_subset).trans
        isHandleMap_halfHandle.mapsTo.image_subset)
  exact (disjoint_parallelHandle h).mono (hsub i) (hsub j)

omit hφ in
theorem collaredBody_subset (j : Fin N) : collaredBody (n j) ⊆ closedBall 0 1 :=
  union_subset (fun _ h => h.1) ((image_mono inter_subset_left).trans
    (isLevelled_levelKink (hn j)).isHandleMap.mapsTo.image_subset)

/-- The open part of a child is the copy of the handle less the rest and the collar. -/
theorem image_capChild_open (j : Fin N) :
    capChild n φ j '' (closedBall 0 1 ∩ {z | ‖z.1‖ < 1}) =
      capPlace N j '' (closedBall 0 1 \ collaredBody (n j)) := by
  rw [capChild, image_comp]
  refine congrArg (capPlace N j '' ·) (subset_antisymm ?_ fun y hy => ?_)
  · rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    have hm := isHandleMap_halfHandle.mapsTo ((turnHandle_mem_iff (hφ j)).2 hz)
    have hlt : ‖(halfHandle (turnHandle (φ j) z)).1‖ < 1 / 2 := by
      simp only [turnHandle, halfHandle, (hφ j).norm_eq, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (by norm_num)]
      have h1 : ‖z.1‖ < 1 := hz1
      linarith
    refine ⟨levelKink_mem _ hm, fun h => ?_⟩
    rcases h with h | ⟨v, ⟨hv, hv2⟩, he⟩
    · linarith [(levelKink_mem_levelBody_iff hm).1 h]
    · rw [(isLevelled_levelKink (hn j)).isHandleMap.injOn hv hm he] at hv2
      exact (not_le.2 hlt) hv2
  · obtain ⟨v, hv, rfl⟩ :=
      (handle_subset_levelled _ hy.1).resolve_left fun h => hy.2 (Or.inl h)
    have hlt : ‖v.1‖ < 1 / 2 := not_le.1 fun h => hy.2 (Or.inr ⟨v, ⟨hv, h⟩, rfl⟩)
    obtain ⟨x, hx⟩ := (hφ j).bijective.surjective ((2 : ℝ) • v.1)
    have hxn : ‖x‖ < 1 := by
      rw [← (hφ j).norm_eq, hx, norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    refine ⟨(x, v.2), ⟨mem_handle hxn.le (handle_bound hv).2, hxn⟩, ?_⟩
    refine congrArg (levelKink (n j)) (Prod.ext ?_ rfl)
    simp [turnHandle, halfHandle, hx]

/-- **The handle less the children**: the planar part and the copies of the rest of the twisted
handles and of the collars. -/
theorem handleModel_capChild : handleModel (capChild n φ) =
    outerDisc N ×ˢ closedBall 0 1 ∪ ⋃ j, capPlace N j '' collaredBody (n j) := by
  have hfst : ∀ (j : Fin N) (u : ℂ × ℂ),
      (capPlace N j u).1 = parallelDisc N j ((1 / 2 : ℝ) • u.1) := fun j u => rfl
  have hhalf : ∀ {u : ℂ × ℂ}, u ∈ closedBall (0 : ℂ × ℂ) 1 → ‖(1 / 2 : ℝ) • u.1‖ ≤ 1 / 2 :=
    fun hu => by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [(handle_bound hu).1]
  rw [handleModel]
  simp only [image_capChild_open hn hφ]
  ext w
  constructor
  · rintro ⟨hw, hnot⟩
    by_cases ho : w.1 ∈ outerDisc N
    · exact Or.inl ⟨ho, mem_closedBall_zero_iff.2 (handle_bound hw).2⟩
    · obtain ⟨j, a, ha, hae⟩ : ∃ j, w.1 ∈ parallelDisc N j '' ball 0 (1 / 2) := by
        by_contra h
        exact ho ⟨mem_closedBall_zero_iff.2 (handle_bound hw).1,
          fun j hj => h ⟨j, hj⟩⟩
      have he : capPlace N j ((2 : ℝ) • a, w.2) = w := Prod.ext (by
        rw [hfst, smul_smul]
        norm_num
        exact hae) rfl
      have hu : ((2 : ℝ) • a, w.2) ∈ closedBall (0 : ℂ × ℂ) 1 := mem_handle (by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith [mem_ball_zero_iff.1 ha]) (handle_bound hw).2
      exact Or.inr (mem_iUnion.2 ⟨j, _, by_contra fun hb =>
        hnot (mem_iUnion.2 ⟨j, _, ⟨hu, hb⟩, he⟩), he⟩)
  · rintro (⟨ho, hw2⟩ | hb)
    · refine ⟨mem_handle (mem_closedBall_zero_iff.1 ho.1) (mem_closedBall_zero_iff.1 hw2),
        fun h => ?_⟩
      obtain ⟨j, u, ⟨hu, hub⟩, rfl⟩ := mem_iUnion.1 h
      refine ho.2 j ⟨_, mem_ball_zero_iff.2 ((hhalf hu).lt_of_ne fun he => hub (Or.inl ?_)),
        (hfst j u).symm⟩
      obtain ⟨z, hz, rfl⟩ :=
        (handle_subset_levelled _ hu).resolve_left fun h => hub (Or.inl h)
      refine (levelKink_mem_levelBody_iff hz).2
        ((handle_bound hz).1.antisymm (not_lt.1 fun hlt => ?_))
      have := (isLevelled_levelKink (hn j)).isHandleMap.norm_fst_lt z hz hlt
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at he
      linarith
    · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hb
      have hu1 := collaredBody_subset hn j hu
      refine ⟨(isLevelled_capPlace j).isHandleMap.mapsTo hu1, fun h => ?_⟩
      obtain ⟨i, v, ⟨hv, hvb⟩, he⟩ := mem_iUnion.1 h
      obtain rfl : i = j := by_contra fun hij => parallelDisc_ne hij
        ((hhalf hv).trans (by norm_num)) ((hhalf hu1).trans (by norm_num)) (Prod.ext_iff.1 he).1
      exact hvb ((isLevelled_capPlace i).isHandleMap.injOn hv hu1 he ▸ hu)

end CapModel

end DiscEmbedding
