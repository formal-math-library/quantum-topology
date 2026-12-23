/-
Extending smooth functions on the boxes from all the face hyperplanes.
-/
import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes
import Canon.HigherFusion.Ribbon.Tube

/-!
# Smooth functions on a family of boxes from its face hyperplanes

Compatible smooth functions on a family of boxes, one for each face hyperplane of the parameters,
agree there with one smooth function.  The error at a hyperplane is carried off it along the
directions towards each other vertex, rescaling the box, with weights the squares of the
coordinates: the directions preserve the other hyperplanes, and the weight of a vertex vanishes
on the hyperplane opposite to it, so the values on the hyperplanes treated before are kept.

## Main definitions

* `HigherFusion.boxMove J σ x`: the point moved to another parameter with the box rescaled.

## Main results

* `HigherFusion.exists_boxExtension`
-/

open scoped ContDiff
open Set HigherBord

noncomputable section

namespace HigherFusion

/-- A point of a family of boxes moved to the parameter `s`, keeping its place relative to the
box. -/
def boxMove (J : Cell) (x : SpacePoint J.dim) (s : ExtSimplex J.dim) : SpacePoint J.dim :=
  (fun i => (J.I i).a 0 s + (x.1 i - (J.I i).a 0 x.2) /
    ((J.I i).b (Fin.last _) x.2 - (J.I i).a 0 x.2) *
      ((J.I i).b (Fin.last _) s - (J.I i).a 0 s), s)

variable {J : Cell}

/-- A family of boxes has positive widths. -/
theorem box_width_pos (i : Fin 3) (s : ExtSimplex J.dim) :
    0 < (J.I i).b (Fin.last _) s - (J.I i).a 0 s :=
  sub_pos.2 (((J.I i).lt 0 s).trans_le ((J.I i).b_mono _ _ (Fin.le_last _) s))

/-- Moved points of a box stay in the box. -/
theorem boxMove_mem {x : SpacePoint J.dim} (hx : x ∈ boxFamily J.I) (s : ExtSimplex J.dim) :
    boxMove J x s ∈ boxFamily J.I := fun i => by
  have hw := box_width_pos (J := J) i x.2
  have h₀ : 0 < (x.1 i - (J.I i).a 0 x.2) / ((J.I i).b (Fin.last _) x.2 - (J.I i).a 0 x.2) :=
    div_pos (sub_pos.2 (hx i).1) hw
  have h₁ : (x.1 i - (J.I i).a 0 x.2) / ((J.I i).b (Fin.last _) x.2 - (J.I i).a 0 x.2) < 1 :=
    (div_lt_one hw).2 (by linarith [(hx i).2])
  have h₂ := mul_pos h₀ (box_width_pos (J := J) i s)
  have h₃ := mul_lt_mul_of_pos_right h₁ (box_width_pos (J := J) i s)
  simp only [boxMove]
  constructor <;> linarith

/-- A point moved to its own parameter stays. -/
theorem boxMove_self (x : SpacePoint J.dim) : boxMove J x x.2 = x := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp [boxMove, div_mul_cancel₀ _ (box_width_pos (J := J) i x.2).ne']

/-- Moving along a smooth self-map of the parameters is smooth on the box. -/
theorem contDiffOn_boxMove {σ : ExtSimplex J.dim → ExtSimplex J.dim}
    (hσ : ExtSimplex.IsSmooth fun s => (σ s).1) :
    ContDiffOn ℝ ∞ (fun v => ((boxMove J (spaceRetract v) (σ (spaceRetract v).2)).1,
      (σ (spaceRetract v).2).1)) (spaceRetract ⁻¹' boxFamily J.I) := by
  obtain ⟨G, hG, hGσ⟩ := hσ
  have hr := (contDiff_retractToSimplex J.dim).comp (contDiff_snd (E := Fin 3 → ℝ))
  have hs : ∀ {g : ExtSimplex J.dim → ℝ}, ExtSimplex.IsSmooth g →
      ContDiff ℝ ∞ (fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) => g (spaceRetract v).2) ∧
      ContDiff ℝ ∞ (fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) =>
        g (σ (spaceRetract v).2)) := fun {g} hg => by
    obtain ⟨H, hH, hg⟩ := hg
    refine ⟨?_, ?_⟩
    · simpa [Function.comp_def, spaceRetract, hg] using hH.comp hr
    · have e : ∀ s : ExtSimplex J.dim, H (G s.1) = g (σ s) := fun s => by rw [hGσ, hg]
      simpa [Function.comp_def, spaceRetract, e] using hH.comp (hG.comp hr)
  refine ContDiffOn.prodMk (contDiffOn_pi.2 fun i => ?_) ?_
  · obtain ⟨ha, ha'⟩ := hs ((J.I i).smooth_a 0)
    obtain ⟨hb, hb'⟩ := hs ((J.I i).smooth_b (Fin.last _))
    have ht : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) => (spaceRetract v).1 i :=
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    exact (ha'.add (((ht.sub ha).div (hb.sub ha) fun v => (box_width_pos i _).ne').mul
      (hb'.sub ha'))).contDiffOn
  · simpa [Function.comp_def, spaceRetract, hGσ] using (hG.comp hr).contDiffOn

/-- **Extension from all face hyperplanes.**  Smooth functions on a family of boxes, agreeing two
by two on the intersections of their hyperplanes, agree on their hyperplanes with one smooth
function. -/
theorem exists_boxExtension (g : Fin (J.dim + 1) → SpacePoint J.dim → ℝ)
    (hg : ∀ j, ContDiffOn ℝ ∞ (fun v => g j (spaceRetract v))
      (spaceRetract ⁻¹' boxFamily J.I))
    (hcompat : ∀ i j, ∀ x ∈ boxFamily J.I, x.2.1 i = 0 → x.2.1 j = 0 → g i x = g j x) :
    ∃ D : SpacePoint J.dim → ℝ,
      ContDiffOn ℝ ∞ (fun v => D (spaceRetract v)) (spaceRetract ⁻¹' boxFamily J.I) ∧
      ∀ j, ∀ x ∈ boxFamily J.I, x.2.1 j = 0 → D x = g j x := by
  suffices h : ∀ F : Finset (Fin (J.dim + 1)), ∃ D : SpacePoint J.dim → ℝ,
      ContDiffOn ℝ ∞ (fun v => D (spaceRetract v)) (spaceRetract ⁻¹' boxFamily J.I) ∧
      ∀ j ∈ F, ∀ x ∈ boxFamily J.I, x.2.1 j = 0 → D x = g j x by
    obtain ⟨D, hD, h⟩ := h Finset.univ
    exact ⟨D, hD, fun j => h j (Finset.mem_univ j)⟩
  classical
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, contDiffOn_const, by simp⟩
  | insert j F hj ih =>
    obtain ⟨D, hD, hDg⟩ := ih
    let q : ExtSimplex J.dim → ℝ := fun s => ∑ i, s.1 i ^ 2
    have hq : ∀ s, 0 < q s := fun s => by
      refine (Finset.sum_nonneg fun i _ => sq_nonneg (s.1 i)).lt_of_ne fun h0 => ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (s.1 i)).1 h0.symm
      exact one_ne_zero (s.2.symm.trans (Finset.sum_eq_zero fun i hi => by
        simpa using this i hi))
    let m : Fin (J.dim + 1) → SpacePoint J.dim → SpacePoint J.dim :=
      fun k x => boxMove J x (faceProjection {j} k x.2)
    have hσ : ∀ k, ExtSimplex.IsSmooth fun s : ExtSimplex J.dim => (faceProjection {j} k s).1 :=
      fun k => by
        refine ⟨fun v i => (if i ∈ ({j} : Finset _) then 0 else v i) +
          if i = k then ∑ i ∈ {j}, v i else 0, contDiff_pi.2 fun i => ?_, fun s => rfl⟩
        split_ifs <;> fun_prop
    let e : SpacePoint J.dim → ℝ := fun x => g j x - D x
    let w : SpacePoint J.dim → ℝ := fun x =>
      ∑ k ∈ Finset.univ.erase j, x.2.1 k ^ 2 / q x.2 * e (m k x)
    refine ⟨fun x => D x + w x, hD.add ?_, fun i hi x hx hxi => ?_⟩
    · refine ContDiffOn.sum fun k _ => ContDiffOn.mul ?_ ?_
      · have hr := (contDiff_retractToSimplex J.dim).comp (contDiff_snd (E := Fin 3 → ℝ))
        have hsq : ∀ i, ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) =>
            (spaceRetract v).2.1 i ^ 2 := fun i => ((contDiff_apply ℝ ℝ i).comp hr).pow 2
        exact ((hsq k).div (ContDiff.sum fun i _ => hsq i) fun v => (hq _).ne').contDiffOn
      · have hm := contDiffOn_boxMove (hσ k)
        have hmaps : MapsTo (fun v => ((m k (spaceRetract v)).1, (m k (spaceRetract v)).2.1))
            (spaceRetract ⁻¹' boxFamily J.I) (spaceRetract ⁻¹' boxFamily J.I) := fun v hv => by
          simpa [spaceRetract, retractToSimplex_val] using boxMove_mem hv _
        refine ((((hg j).sub hD).comp hm hmaps)).congr fun v _ => ?_
        simp [spaceRetract, retractToSimplex_val, e, m, boxMove]
    · have hproj : ∀ k, k ≠ j → (faceProjection {j} k x.2).1 j = 0 := fun k hk =>
        faceProjection_apply_mem (by simpa using hk) _ (Finset.mem_singleton_self j)
      rcases eq_or_ne i j with rfl | hij
      · have hm : ∀ k ∈ Finset.univ.erase i, m k x = x := fun k hk => by
          refine (congrArg (boxMove J x) (ExtSimplex.ext (funext fun a => ?_))).trans
            (boxMove_self x)
          change (if a ∈ ({i} : Finset _) then 0 else x.2.1 a) +
            (if a = k then ∑ a ∈ {i}, x.2.1 a else 0) = x.2.1 a
          rcases eq_or_ne a i with rfl | ha
          · simp [hxi]
          · simp [ha, hxi]
        have h1 : ∑ k ∈ Finset.univ.erase i, x.2.1 k ^ 2 / q x.2 = 1 := by
          rw [← Finset.sum_div, Finset.sum_erase _ (by simp [hxi]), div_self (hq x.2).ne']
        have h2 : w x = e x := by
          simp only [w]
          rw [Finset.sum_congr rfl fun k hk => congrArg (fun y =>
            x.2.1 k ^ 2 / q x.2 * e y) (hm k hk), ← Finset.sum_mul, h1, one_mul]
        simp only [h2, e, add_sub_cancel]
      · have hiF : i ∈ F := (Finset.mem_insert.1 hi).resolve_left hij
        have hw : w x = 0 := Finset.sum_eq_zero fun k hk => by
          have hkj := (Finset.mem_erase.1 hk).1
          rcases eq_or_ne k i with rfl | hki
          · simp [hxi]
          · have hmi : (m k x).2.1 i = 0 := by
              change (if i ∈ ({j} : Finset _) then 0 else x.2.1 i) +
                (if i = k then ∑ a ∈ {j}, x.2.1 a else 0) = 0
              simp [hij, hki.symm, hxi]
            have hb : m k x ∈ boxFamily J.I := boxMove_mem hx _
            simp only [e]
            rw [hDg i hiF _ hb hmi, ← hcompat i j _ hb hmi (hproj k hkj), sub_self, mul_zero]
        simp only [hw, add_zero]
        exact hDg i hiF x hx hxi

end HigherFusion
