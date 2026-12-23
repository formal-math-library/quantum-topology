import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.CobordismProgram.Fold.Proofs.Position

/-!
# Frames pulled back along changes of the first position

Let a change of the first position multiply it by `c` at a point and let `e` be a frame there,
whose last vector has a positive first position if `c = 0`.  With `dᵢ` the first positions,
`D = max d_N 0 ^ 2 + c ^ 2` and `rᵢ = dᵢ max d_N 0 / D` the vectors `eᵢ - rᵢ e_N` and `c e_N` are
images of a frame of the pullback: this frame is continuous through `c = 0`, where its last
vector is vertical and the others are tangent to the wall, and `-c` gives its mirror image.

## Main definitions

* `CobordismProgram.Fold.foldFrame c e`: the pulled back frame.
* `CobordismProgram.Fold.Rule D`: a kind of field with a frame, pulled back compatibly.
* `CobordismProgram.Fold.frameRule`, `labelRule`: frames, and frames with labels.

## Main results

* `CobordismProgram.Fold.isAdmissible_foldFrame`: it is a frame of the pulled back space.
-/

open Set Canon.Bordism
open CobordismGeneral (labelType)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Fold

variable {n : ℕ}

/-- The first position of a vector. -/
def height (e : Ambient n) : ℝ :=
  e.1 0

/-- The vertical unit vector. -/
def heightUnit (n : ℕ) : Ambient n :=
  (Pi.single 0 1, 0)

/-- The positive part of the height of the last vector. -/
def crossing (e : Fin (n + 1) → Ambient (n + 1)) : ℝ :=
  max (height (e (Fin.last n))) 0

/-- The square by which the coefficients are divided. -/
def foldWeight (c : ℝ) (e : Fin (n + 1) → Ambient (n + 1)) : ℝ :=
  crossing e ^ 2 + c ^ 2

/-- The multiple of the last vector taken off the vector of index `i`. -/
def foldShear (c : ℝ) (e : Fin (n + 1) → Ambient (n + 1)) (i : Fin (n + 1)) : ℝ :=
  height (e i) * crossing e / foldWeight c e

/-- The pulled back frame. -/
def foldFrame (c : ℝ) (e : Fin (n + 1) → Ambient (n + 1)) (i : Fin (n + 1)) :
    Ambient (n + 1) :=
  if i = Fin.last n then
    c • e i + ((1 - c) * height (e i)) • heightUnit (n + 1)
  else
    e i - foldShear c e i • e (Fin.last n) +
      (height (e i) * (c - c ^ 2) / foldWeight c e) • heightUnit (n + 1)

/-- The frame with multiples of the last vector taken off the others. -/
def shearFrame (s : ℝ) (e : Fin (n + 1) → Ambient (n + 1)) (i : Fin (n + 1)) :
    Ambient (n + 1) :=
  if i = Fin.last n then e i else e i - (s * foldShear 1 e i) • e (Fin.last n)

/-- The coefficients are finite where the change is regular or the last vector crosses. -/
theorem foldWeight_pos {c : ℝ} {e : Fin (n + 1) → Ambient (n + 1)}
    (h : c ≠ 0 ∨ 0 < height (e (Fin.last n))) : 0 < foldWeight c e := by
  unfold foldWeight crossing
  rcases h with h | h
  · positivity
  · have := lt_max_of_lt_left (c := (0 : ℝ)) h
    positivity

/-- The derivative of the change carries the pulled back frame to combinations of the frame. -/
theorem positionLinear_foldFrame {c : ℝ} {e : Fin (n + 1) → Ambient (n + 1)}
    (h : c ≠ 0 ∨ 0 < height (e (Fin.last n))) (i : Fin (n + 1)) :
    positionLinear (n + 1) c (foldFrame c e i) =
      if i = Fin.last n then c • e i else e i - foldShear c e i • e (Fin.last n) := by
  have hw := (foldWeight_pos h).ne'
  have hm : crossing e * height (e (Fin.last n)) = crossing e ^ 2 := by
    rcases le_total (height (e (Fin.last n))) 0 with h' | h' <;> simp [crossing, h', sq]
  rw [foldFrame]
  split_ifs with hi
  · refine Prod.ext (funext fun j ↦ ?_) (by simp [positionLinear_apply, heightUnit])
    rcases eq_or_ne j 0 with rfl | hj
    · simp [positionLinear_apply, heightUnit, height]
      left; ring
    · simp [positionLinear_apply, heightUnit, hj]
  · refine Prod.ext (funext fun j ↦ ?_) (by simp [positionLinear_apply, heightUnit])
    rcases eq_or_ne j 0 with rfl | hj
    · simp [positionLinear_apply, heightUnit, foldShear]
      change c * (height (e i) - height (e i) * crossing e / foldWeight c e *
        height (e (Fin.last n)) + height (e i) * (c - c ^ 2) / foldWeight c e) =
          height (e i) - height (e i) * crossing e / foldWeight c e * height (e (Fin.last n))
      have hfw : foldWeight c e = crossing e ^ 2 + c ^ 2 := rfl
      field_simp
      linear_combination (height (e i) * (1 - c)) * hm + (height (e i) * (c - 1)) * hfw
    · simp [positionLinear_apply, heightUnit, hj]

/-- Independence survives shears along the last vector. -/
theorem eq_zero_of_sum_shear {V : Type*} [AddCommGroup V] [Module ℝ V] {e : Fin (n + 1) → V}
    (he : LinearIndependent ℝ e) (r g : Fin (n + 1) → ℝ) {c : ℝ}
    (h : ∑ i, g i • (if i = Fin.last n then c • e i else e i - r i • e (Fin.last n)) = 0) :
    (∀ i ≠ Fin.last n, g i = 0) ∧ g (Fin.last n) * c = 0 := by
  classical
  set t := g (Fin.last n) * c - ∑ i ∈ Finset.univ.erase (Fin.last n), g i * r i
  have key : ∑ i, (if i = Fin.last n then t else g i) • e i = 0 := by
    rw [← h, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))]
    have e₁ : ∀ i ∈ Finset.univ.erase (Fin.last n),
        g i • (if i = Fin.last n then c • e i else e i - r i • e (Fin.last n)) =
          g i • e i - (g i * r i) • e (Fin.last n) := fun i hi ↦ by
      rw [if_neg (Finset.ne_of_mem_erase hi), smul_sub, smul_smul]
    have e₂ : ∀ i ∈ Finset.univ.erase (Fin.last n),
        (if i = Fin.last n then t else g i) • e i = g i • e i := fun i hi ↦ by
      rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_congr rfl e₁, Finset.sum_congr rfl e₂, Finset.sum_sub_distrib, ← Finset.sum_smul,
      if_pos rfl, if_pos rfl, smul_smul, sub_smul]
    abel
  have hz := Fintype.linearIndependent_iff.1 he _ key
  have hg : ∀ i ≠ Fin.last n, g i = 0 := fun i hi ↦ by simpa [hi] using hz i
  refine ⟨hg, ?_⟩
  have := hz (Fin.last n)
  rw [if_pos rfl] at this
  rw [← this]
  simp only [t]
  rw [Finset.sum_eq_zero fun i hi ↦ by rw [hg i (Finset.ne_of_mem_erase hi), zero_mul], sub_zero]

/-- **The pulled back frame is a frame of the pulled back space.** -/
theorem isAdmissible_foldFrame {c : ℝ} {e : Fin (n + 1) → Ambient (n + 1)}
    {W : Submodule ℝ (Ambient (n + 1))} (h : c ≠ 0 ∨ 0 < height (e (Fin.last n)))
    (he : (frameType (n + 1) (n + 1)).IsAdmissible W e) :
    (frameType (n + 1) (n + 1)).IsAdmissible (W.comap (positionLinear (n + 1) c))
      (foldFrame c e) := by
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg ↦ ?_, fun i ↦ ?_⟩
  · have h' := congrArg (positionLinear (n + 1) c) hg
    simp only [map_sum, map_smul, map_zero, positionLinear_foldFrame h] at h'
    obtain ⟨hlt, hlast⟩ := eq_zero_of_sum_shear he.1 _ g h'
    intro i
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    swap
    · exact hlt i hi
    rcases mul_eq_zero.1 hlast with h0 | h0
    · exact h0
    rw [Finset.sum_eq_single (Fin.last n) (fun i _ hi ↦ by rw [hlt i hi, zero_smul])
      (by simp), foldFrame, if_pos rfl] at hg
    have := congrArg height hg
    simp [height, heightUnit, h0] at this
    exact this.resolve_right (h.resolve_left (not_not.2 h0)).ne'
  · rw [Submodule.mem_comap, positionLinear_foldFrame h]
    split_ifs
    · exact W.smul_mem _ (he.2 i)
    · exact W.sub_mem (he.2 i) (W.smul_mem _ (he.2 _))

/-- Sheared frames are frames. -/
theorem isAdmissible_shearFrame (s : ℝ) {e : Fin (n + 1) → Ambient (n + 1)}
    {W : Submodule ℝ (Ambient (n + 1))} (he : (frameType (n + 1) (n + 1)).IsAdmissible W e) :
    (frameType (n + 1) (n + 1)).IsAdmissible W (shearFrame s e) := by
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hlt, hlast⟩ := eq_zero_of_sum_shear he.1 (fun i ↦ s * foldShear 1 e i) g (c := 1)
      (by simpa [shearFrame, apply_ite] using hg)
    intro i
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · simpa using hlast
    · exact hlt i hi
  · unfold shearFrame
    split_ifs
    · exact he.2 i
    · exact W.sub_mem (he.2 i) (W.smul_mem _ (he.2 _))

theorem shearFrame_zero (e : Fin (n + 1) → Ambient (n + 1)) : shearFrame 0 e = e :=
  funext fun i ↦ by simp [shearFrame]

theorem shearFrame_one (e : Fin (n + 1) → Ambient (n + 1)) : shearFrame 1 e = foldFrame 1 e :=
  funext fun i ↦ by simp [shearFrame, foldFrame]

/-- The pulled back frame is continuous where the coefficients are finite. -/
theorem continuousOn_foldFrame :
    ContinuousOn (fun x : ℝ × (Fin (n + 1) → Ambient (n + 1)) ↦ foldFrame x.1 x.2)
      {x | x.1 ≠ 0 ∨ 0 < height (x.2 (Fin.last n))} := by
  refine continuousOn_pi.2 fun i ↦ ?_
  by_cases hi : i = Fin.last n
  · simp only [foldFrame, hi, if_true, height]
    fun_prop
  · simp only [foldFrame, hi, if_false, foldShear, height, crossing]
    have hw : ∀ x ∈ {x : ℝ × (Fin (n + 1) → Ambient (n + 1)) |
        x.1 ≠ 0 ∨ 0 < (x.2 (Fin.last n)).1 0}, foldWeight x.1 x.2 ≠ 0 :=
      fun x hx ↦ (foldWeight_pos hx).ne'
    have hwc : Continuous fun x : ℝ × (Fin (n + 1) → Ambient (n + 1)) ↦ foldWeight x.1 x.2 := by
      simp only [foldWeight, crossing, height]
      fun_prop
    refine ContinuousOn.add (ContinuousOn.sub (by fun_prop) (ContinuousOn.smul
      (ContinuousOn.div (by fun_prop) hwc.continuousOn hw) (by fun_prop))) (ContinuousOn.smul
      (ContinuousOn.div (by fun_prop) hwc.continuousOn hw) continuousOn_const)

/-- A kind of field with a frame that pulls back along changes of the first position. -/
structure Rule (D : FieldType (n + 1)) where
  /-- The frame of a value. -/
  frame : C(D.Value, Fin (n + 1) → Ambient (n + 1))
  /-- The value pulled back along a change of rate `c`. -/
  fold : C({x : ℝ × D.Value // x.1 ≠ 0 ∨ 0 < height (frame x.2 (Fin.last n))}, D.Value)
  /-- The path to the value pulled back along the identity. -/
  path : C(I × D.Value, D.Value)
  frame_fold : ∀ x, frame (fold x) = foldFrame x.1.1 (frame x.1.2)
  isAdmissible_frame : ∀ {W v}, D.IsAdmissible W v →
    (frameType (n + 1) (n + 1)).IsAdmissible W (frame v)
  isAdmissible_fold : ∀ {W} {x}, D.IsAdmissible W x.1.2 →
    D.IsAdmissible (W.comap (positionLinear (n + 1) x.1.1)) (fold x)
  isAdmissible_path : ∀ {W v} (t : I), D.IsAdmissible W v → D.IsAdmissible W (path (t, v))
  path_zero : ∀ v, path (0, v) = v
  path_one : ∀ v, path (1, v) = fold ⟨(1, v), Or.inl one_ne_zero⟩
  frame_path : ∀ t v, frame (path (t, v)) = shearFrame t (frame v)

/-- The shear is continuous. -/
theorem continuous_shearFrame :
    Continuous fun x : I × (Fin (n + 1) → Ambient (n + 1)) ↦ shearFrame (x.1 : ℝ) x.2 := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = Fin.last n
  · simp only [shearFrame, hi, if_true]
    fun_prop
  · simp only [shearFrame, hi, if_false, foldShear, height, crossing]
    refine Continuous.sub (by fun_prop) (Continuous.smul (Continuous.mul (by fun_prop)
      (Continuous.div (by fun_prop) ?_ fun x ↦ (foldWeight_pos (Or.inl one_ne_zero)).ne'))
      (by fun_prop))
    simp only [foldWeight, crossing, height]
    fun_prop

/-- Frames as a rule. -/
def frameRule (n : ℕ) : Rule (frameType (n + 1) (n + 1)) where
  frame := ContinuousMap.id _
  fold := ⟨fun x ↦ foldFrame x.1.1 x.1.2, continuousOn_foldFrame.comp_continuous
    continuous_subtype_val fun x ↦ x.2⟩
  path := ⟨fun x ↦ shearFrame x.1 x.2, continuous_shearFrame⟩
  frame_fold _ := rfl
  isAdmissible_frame h := h
  isAdmissible_fold {_ x} h := isAdmissible_foldFrame x.2 h
  isAdmissible_path t h := isAdmissible_shearFrame t h
  path_zero v := shearFrame_zero v
  path_one v := shearFrame_one v
  frame_path _ _ := rfl

/-- A frame with a label pulled back, the label moved by `θ`. -/
def foldLabelled (n : ℕ) {L : Type} [TopologicalSpace L] (θ : C(ℝ × L, L)) :
    C({x : ℝ × ((Fin (n + 1) → Ambient (n + 1)) × L) //
      x.1 ≠ 0 ∨ 0 < height (x.2.1 (Fin.last n))}, (Fin (n + 1) → Ambient (n + 1)) × L) :=
  ⟨fun x ↦ (foldFrame x.1.1 x.1.2.1, θ (x.1.1, x.1.2.2)),
    (continuousOn_foldFrame.comp_continuous
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))) fun x ↦ x.2).prodMk
      (θ.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))⟩

/-- Frames with labels as a rule: the label is moved by a map of the rate that is the identity at
rate one. -/
def labelRule (n : ℕ) {L : Type} [TopologicalSpace L] (θ : C(ℝ × L, L))
    (hθ : ∀ l, θ (1, l) = l) : Rule (labelType (n + 1) L) where
  frame := (⟨fun v ↦ v.1, continuous_fst⟩ :
    C((labelType (n + 1) L).Value, Fin (n + 1) → Ambient (n + 1)))
  fold := foldLabelled n θ
  path := ⟨fun x ↦ (shearFrame x.1 x.2.1, x.2.2), (continuous_shearFrame.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  frame_fold _ := rfl
  isAdmissible_frame h := h
  isAdmissible_fold {_ x} h := isAdmissible_foldFrame x.2 h
  isAdmissible_path t h := isAdmissible_shearFrame t h
  path_zero v := Prod.ext (shearFrame_zero v.1) rfl
  path_one v := Prod.ext (shearFrame_one v.1) (hθ v.2).symm
  frame_path _ _ := rfl

end CobordismProgram.Fold
