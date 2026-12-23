/-
Globally piecewise affine maps between real vector spaces.
-/
import Canon.PL.Groupoid
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Order.Lattice

/-!
# Piecewise affine maps

A map between real normed spaces is piecewise affine when it is continuous and takes at every
point the value of one of finitely many affine maps. These maps are closed under composition,
pairing, the linear operations, minima and maxima, so they give explicit piecewise linear
homeomorphisms by formulas.

## Main definitions and results

* `DefectTQFT.IsPiecewiseAffine f`.
* `DefectTQFT.IsPiecewiseAffine.isAffineSelectionAt`: such maps are piecewise linear.
* `DefectTQFT.IsPiecewiseAffine.if_le`: gluing along the zero set of a difference.
-/

open Set Filter Topology

namespace DefectTQFT

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous map that takes at each point the value of one of finitely many affine maps. -/
structure IsPiecewiseAffine (f : E → F) : Prop where
  continuous : Continuous f
  exists_finset : ∃ A : Finset (E →ᵃ[ℝ] F), ∀ x, ∃ a ∈ A, f x = a x

namespace IsPiecewiseAffine

variable {f g : E → F}

/-- A piecewise affine map is piecewise linear near every point. -/
theorem isAffineSelectionAt (hf : IsPiecewiseAffine f) (x : E) :
    PL.IsAffineSelectionAt (fun y : E => y) f x := by
  obtain ⟨A, hA⟩ := hf.exists_finset
  exact ⟨univ, univ_mem, A, fun y _ => hA y⟩

/-- A continuous affine map is piecewise affine. -/
theorem of_affine (a : E →ᵃ[ℝ] F) (ha : Continuous a) : IsPiecewiseAffine a :=
  ⟨ha, {a}, fun _ => ⟨a, Finset.mem_singleton_self a, rfl⟩⟩

/-- A continuous linear map is piecewise affine. -/
theorem of_clm (l : E →L[ℝ] F) : IsPiecewiseAffine l :=
  of_affine l.toLinearMap.toAffineMap l.continuous

/-- The identity is piecewise affine. -/
theorem id : IsPiecewiseAffine fun x : E => x :=
  of_clm (ContinuousLinearMap.id ℝ E)

/-- A constant is piecewise affine. -/
theorem const (c : F) : IsPiecewiseAffine fun _ : E => c :=
  of_affine (AffineMap.const ℝ E c) continuous_const

/-- Composites of piecewise affine maps are piecewise affine. -/
theorem comp {h : F → G} (hh : IsPiecewiseAffine h) (hf : IsPiecewiseAffine f) :
    IsPiecewiseAffine fun x => h (f x) := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  obtain ⟨B, hB⟩ := hh.exists_finset
  refine ⟨hh.continuous.comp hf.continuous,
    Finset.image₂ (fun b a => b.comp a) B A, fun x => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA x
  obtain ⟨b, hb, hhb⟩ := hB (f x)
  exact ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, by rw [hhb, hfa]; rfl⟩

/-- Pairs of piecewise affine maps are piecewise affine. -/
theorem prodMk {h : E → G} (hf : IsPiecewiseAffine f) (hh : IsPiecewiseAffine h) :
    IsPiecewiseAffine fun x => (f x, h x) := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  obtain ⟨B, hB⟩ := hh.exists_finset
  refine ⟨hf.continuous.prodMk hh.continuous,
    Finset.image₂ (fun a b => a.prod b) A B, fun x => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA x
  obtain ⟨b, hb, hhb⟩ := hB x
  exact ⟨a.prod b, Finset.mem_image₂_of_mem ha hb, by rw [hfa, hhb]; rfl⟩

/-- The first projection is piecewise affine. -/
theorem fst : IsPiecewiseAffine fun x : E × F => x.1 :=
  of_clm (ContinuousLinearMap.fst ℝ E F)

/-- The second projection is piecewise affine. -/
theorem snd : IsPiecewiseAffine fun x : E × F => x.2 :=
  of_clm (ContinuousLinearMap.snd ℝ E F)

/-- A sum of piecewise affine maps is piecewise affine. -/
theorem add (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g) :
    IsPiecewiseAffine fun x => f x + g x :=
  (of_clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)).comp (hf.prodMk hg)

/-- The negative of a piecewise affine map is piecewise affine. -/
theorem neg (hf : IsPiecewiseAffine f) : IsPiecewiseAffine fun x => -f x :=
  (of_clm (-ContinuousLinearMap.id ℝ F)).comp hf

/-- A difference of piecewise affine maps is piecewise affine. -/
theorem sub (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g) :
    IsPiecewiseAffine fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A multiple of a piecewise affine map by a constant is piecewise affine. -/
theorem const_smul (hf : IsPiecewiseAffine f) (c : ℝ) : IsPiecewiseAffine fun x => c • f x :=
  (of_clm (c • ContinuousLinearMap.id ℝ F)).comp hf

/-- A map into a finite product is piecewise affine when all its components are. -/
theorem pi {ι : Type*} [Fintype ι] {f : E → ι → ℝ}
    (hf : ∀ i, IsPiecewiseAffine fun x => f x i) : IsPiecewiseAffine f := by
  classical
  choose A hA using fun i => (hf i).exists_finset
  refine ⟨continuous_pi fun i => (hf i).continuous,
    (Fintype.piFinset A).image fun a => AffineMap.pi a, fun x => ?_⟩
  choose a ha hfa using fun i => hA i x
  exact ⟨AffineMap.pi a, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 ha),
    funext fun i => hfa i⟩

/-- A component of a piecewise affine map into a finite product is piecewise affine. -/
theorem apply {ι : Type*} [Fintype ι] {f : E → ι → ℝ} (hf : IsPiecewiseAffine f) (i : ι) :
    IsPiecewiseAffine fun x => f x i :=
  (of_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)).comp hf

/-- Two piecewise affine maps glued where a piecewise affine function changes sign, when they
agree where it vanishes. -/
theorem if_le {u v : E → ℝ} (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g)
    (hu : Continuous u) (hv : Continuous v) (h : ∀ x, u x = v x → f x = g x) :
    IsPiecewiseAffine fun x => if u x ≤ v x then f x else g x := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  obtain ⟨B, hB⟩ := hg.exists_finset
  refine ⟨Continuous.if_le hf.continuous hg.continuous hu hv h, A ∪ B, fun x => ?_⟩
  by_cases hx : u x ≤ v x
  · obtain ⟨a, ha, hfa⟩ := hA x
    exact ⟨a, Finset.mem_union_left B ha, by rw [if_pos hx, hfa]⟩
  · obtain ⟨b, hb, hgb⟩ := hB x
    exact ⟨b, Finset.mem_union_right A hb, by rw [if_neg hx, hgb]⟩

section Real

variable {f g : E → ℝ}

/-- A constant multiple of a piecewise affine function is piecewise affine. -/
theorem const_mul (hf : IsPiecewiseAffine f) (c : ℝ) : IsPiecewiseAffine fun x => c * f x :=
  hf.const_smul c

/-- A piecewise affine function times a constant is piecewise affine. -/
theorem mul_const (hf : IsPiecewiseAffine f) (c : ℝ) : IsPiecewiseAffine fun x => f x * c := by
  simpa only [mul_comm _ c] using hf.const_mul c

/-- A maximum of piecewise affine functions is piecewise affine. -/
theorem max (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g) :
    IsPiecewiseAffine fun x => Max.max (f x) (g x) := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  obtain ⟨B, hB⟩ := hg.exists_finset
  refine ⟨hf.continuous.max hg.continuous, A ∪ B, fun x => ?_⟩
  rcases max_choice (f x) (g x) with h | h <;> rw [h]
  · obtain ⟨a, ha, hfa⟩ := hA x
    exact ⟨a, Finset.mem_union_left B ha, hfa⟩
  · obtain ⟨b, hb, hgb⟩ := hB x
    exact ⟨b, Finset.mem_union_right A hb, hgb⟩

/-- A minimum of piecewise affine functions is piecewise affine. -/
theorem min (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g) :
    IsPiecewiseAffine fun x => Min.min (f x) (g x) := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  obtain ⟨B, hB⟩ := hg.exists_finset
  refine ⟨hf.continuous.min hg.continuous, A ∪ B, fun x => ?_⟩
  rcases min_choice (f x) (g x) with h | h <;> rw [h]
  · obtain ⟨a, ha, hfa⟩ := hA x
    exact ⟨a, Finset.mem_union_left B ha, hfa⟩
  · obtain ⟨b, hb, hgb⟩ := hB x
    exact ⟨b, Finset.mem_union_right A hb, hgb⟩

end Real

end IsPiecewiseAffine

end DefectTQFT
