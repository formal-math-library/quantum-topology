import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Attaching cells of one dimension to a space

Cells of one dimension attached to a space along maps of their boundary spheres: the attached
space exists, contains the first space as a closed subspace, is Hausdorff when that one is, and
maps out of it are the compatible families of maps.

## Main definitions

* `CobordismGeneral.StructureGroup.IsCellAttachment j Φ`: the map `j` and the characteristic maps
  `Φ` present the target as the source of `j` with cells attached.

## Main results

* `CobordismGeneral.StructureGroup.exists_cellAttachment`: cells can be attached along any maps.
* `CobordismGeneral.StructureGroup.IsCellAttachment.exists_open_extension`: disjoint open sets
  extend over the cells.
* `CobordismGeneral.StructureGroup.IsCellAttachment.t2Space`: the result is Hausdorff.
* `CobordismGeneral.StructureGroup.IsCellAttachment.exists_desc`: the maps out of it.
* `CobordismGeneral.StructureGroup.IsCellAttachment.isPushout`: an attachment is a pushout of the
  inclusion of the spheres into the balls.
-/

open Function Set Metric Topology CategoryTheory Limits

namespace CobordismGeneral.StructureGroup

/-- The space `S'` is `S`, included by `j`, with cells of dimension `m` attached, their
characteristic maps being `Φ`: the boundaries go to `S`, the open cells are disjoint from `S` and
from each other, they and `S` cover `S'`, and `S'` has the weak topology. -/
structure IsCellAttachment {m : ℕ} {S S' : Type} [TopologicalSpace S] [TopologicalSpace S']
    (j : C(S, S')) {ι : Type} (Φ : ι → C(closedBall (0 : Fin m → ℝ) 1, S')) : Prop where
  /-- The first space is included injectively. -/
  injective : Injective j
  /-- The boundary of a cell lands in the first space, continuously. -/
  frontier : ∀ i, ∃ a : C(sphere (0 : Fin m → ℝ) 1, S),
    ∀ s, j (a s) = Φ i ⟨s, sphere_subset_closedBall s.2⟩
  /-- The open cells avoid the first space. -/
  notMem_range : ∀ i (y : closedBall (0 : Fin m → ℝ) 1), ‖(y : Fin m → ℝ)‖ < 1 →
    Φ i y ∉ range j
  /-- The open cells are disjoint and embedded. -/
  eq_of_apply_eq : ∀ i i' (y y' : closedBall (0 : Fin m → ℝ) 1),
    ‖(y : Fin m → ℝ)‖ < 1 → ‖(y' : Fin m → ℝ)‖ < 1 → Φ i y = Φ i' y' → i = i' ∧ y = y'
  /-- The first space and the cells cover. -/
  exists_preimage : ∀ x, x ∈ range j ∨ ∃ i y, Φ i y = x
  /-- The topology is the weak one. -/
  isClosed_of : ∀ A : Set S', IsClosed (j ⁻¹' A) → (∀ i, IsClosed (Φ i ⁻¹' A)) → IsClosed A

namespace IsCellAttachment

variable {m : ℕ} {S S' B : Type} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace B]
  {j : C(S, S')} {ι : Type} {Φ : ι → C(closedBall (0 : Fin m → ℝ) 1, S')}

/-- A point of a closed cell is in the open cell or on the boundary. -/
theorem norm_lt_one_or_eq_one (y : closedBall (0 : Fin m → ℝ) 1) :
    ‖(y : Fin m → ℝ)‖ < 1 ∨ ‖(y : Fin m → ℝ)‖ = 1 :=
  lt_or_eq_of_le (mem_closedBall_zero_iff.1 y.2)

/-- The boundary of a cell lies in the image of the first space. -/
theorem mem_range_of_norm_eq_one (h : IsCellAttachment j Φ) (i : ι)
    {y : closedBall (0 : Fin m → ℝ) 1} (hy : ‖(y : Fin m → ℝ)‖ = 1) : Φ i y ∈ range j :=
  (h.frontier i).elim fun a ha => ⟨a ⟨y, mem_sphere_zero_iff_norm.2 hy⟩, ha _⟩

/-- A set is open when its traces on the first space and on every cell are open. -/
theorem isOpen_of (h : IsCellAttachment j Φ) {A : Set S'} (hj : IsOpen (j ⁻¹' A))
    (hΦ : ∀ i, IsOpen (Φ i ⁻¹' A)) : IsOpen A := by
  refine isClosed_compl_iff.1 (h.isClosed_of _ ?_ fun i => ?_)
  · simpa only [preimage_compl, isClosed_compl_iff] using hj
  · simpa only [preimage_compl, isClosed_compl_iff] using hΦ i

/-- Maps continuous on the first space and on every cell are continuous. -/
theorem continuous_of (h : IsCellAttachment j Φ) {g : S' → B} (hj : Continuous (g ∘ j))
    (hΦ : ∀ i, Continuous (g ∘ Φ i)) : Continuous g :=
  continuous_def.2 fun _ hU => h.isOpen_of (hj.isOpen_preimage _ hU)
    fun i => (hΦ i).isOpen_preimage _ hU

/-- The first space is a closed subspace. -/
theorem isClosedEmbedding (h : IsCellAttachment j Φ) : IsClosedEmbedding j := by
  refine .of_continuous_injective_isClosedMap j.continuous h.injective fun C hC =>
    h.isClosed_of _ (by rwa [preimage_image_eq C h.injective]) fun i => ?_
  obtain ⟨a, ha⟩ := h.frontier i
  have hsph : IsClosedEmbedding (inclusion (sphere_subset_closedBall :
      sphere (0 : Fin m → ℝ) 1 ⊆ closedBall 0 1)) :=
    (continuous_inclusion _).isClosedEmbedding (inclusion_injective _)
  convert hsph.isClosedMap _ (hC.preimage a.continuous) using 1
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨c, hc, hcy⟩
    have hy : ‖(y : Fin m → ℝ)‖ = 1 := (norm_lt_one_or_eq_one y).resolve_left fun hy =>
      h.notMem_range i y hy ⟨c, hcy⟩
    refine ⟨⟨y, mem_sphere_zero_iff_norm.2 hy⟩, ?_, rfl⟩
    rwa [mem_preimage, ← h.injective (hcy.trans (ha ⟨y, mem_sphere_zero_iff_norm.2 hy⟩).symm)]
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨a s, hs, ha s⟩

/-- A subset of an open cell has trace itself on that cell and is disjoint from everything
else. -/
theorem preimage_image_interior (h : IsCellAttachment j Φ) (i : ι)
    {W : Set (closedBall (0 : Fin m → ℝ) 1)} (hW : ∀ y ∈ W, ‖(y : Fin m → ℝ)‖ < 1) :
    j ⁻¹' (Φ i '' W) = ∅ ∧ Φ i ⁻¹' (Φ i '' W) = W ∧
      ∀ i', i' ≠ i → Φ i' ⁻¹' (Φ i '' W) = ∅ := by
  have key : ∀ i' y' y, y ∈ W → Φ i y = Φ i' y' → i = i' ∧ y = y' := fun i' y' y hy hyy' => by
    refine h.eq_of_apply_eq i i' y y' (hW y hy) ?_ hyy'
    exact (norm_lt_one_or_eq_one y').resolve_right fun hy' =>
      h.notMem_range i y (hW y hy) (hyy' ▸ h.mem_range_of_norm_eq_one i' hy')
  refine ⟨eq_empty_iff_forall_notMem.2 ?_, Subset.antisymm ?_ (subset_preimage_image _ _),
    fun i' hi => eq_empty_iff_forall_notMem.2 ?_⟩
  · rintro s ⟨y, hy, hys⟩
    exact h.notMem_range i y (hW y hy) ⟨s, hys.symm⟩
  · rintro y' ⟨y, hy, hyy'⟩
    rwa [← (key i y' y hy hyy').2]
  · rintro y' ⟨y, hy, hyy'⟩
    exact hi (key i' y' y hy hyy').1.symm

/-- An open subset of an open cell is open. -/
theorem isOpen_image (h : IsCellAttachment j Φ) (i : ι)
    {W : Set (closedBall (0 : Fin m → ℝ) 1)} (hW : ∀ y ∈ W, ‖(y : Fin m → ℝ)‖ < 1)
    (hWo : IsOpen W) : IsOpen (Φ i '' W) := by
  obtain ⟨hj, hi, hi'⟩ := h.preimage_image_interior i hW
  refine h.isOpen_of (hj ▸ isOpen_empty) fun i' => ?_
  rcases eq_or_ne i' i with rfl | hne
  · rwa [hi]
  · simp [hi' i' hne]

/-- A closed subset of a closed cell inside the open cell is closed. -/
theorem isClosed_image (h : IsCellAttachment j Φ) (i : ι)
    {W : Set (closedBall (0 : Fin m → ℝ) 1)} (hW : ∀ y ∈ W, ‖(y : Fin m → ℝ)‖ < 1)
    (hWc : IsClosed W) : IsClosed (Φ i '' W) := by
  obtain ⟨hj, hi, hi'⟩ := h.preimage_image_interior i hW
  refine h.isClosed_of _ (hj ▸ isClosed_empty) fun i' => ?_
  rcases eq_or_ne i' i with rfl | hne
  · rwa [hi]
  · simp [hi' i' hne]

/-- An open subset of the first space is the trace of the open set that adds, in every cell, the
radial collar over it. -/
theorem exists_open_extension (h : IsCellAttachment j Φ) {U V : Set S} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) :
    ∃ U' V' : Set S', IsOpen U' ∧ IsOpen V' ∧ Disjoint U' V' ∧ j ⁻¹' U' = U ∧ j ⁻¹' V' = V := by
  choose a ha using h.frontier
  let nz : Set (closedBall (0 : Fin m → ℝ) 1) := {y | 1 / 2 < ‖(y : Fin m → ℝ)‖}
  have hnz : IsOpen nz := isOpen_lt continuous_const (by fun_prop)
  let ρ : nz → sphere (0 : Fin m → ℝ) 1 := fun y => ⟨‖(y.1 : Fin m → ℝ)‖⁻¹ • (y.1 : Fin m → ℝ),
    by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) y.2).ne']⟩
  have hval : Continuous fun y : nz => (y.1 : Fin m → ℝ) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hρ : Continuous ρ := Continuous.subtype_mk ((hval.norm.inv₀ fun y =>
    (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) y.2).ne').smul hval) _
  let col (U : Set S) (i : ι) : Set (closedBall (0 : Fin m → ℝ) 1) :=
    Subtype.val '' {y : nz | a i (ρ y) ∈ U}
  have hcol : ∀ U i, IsOpen U → IsOpen (col U i) := fun U i hU =>
    hnz.isOpenMap_subtype_val _ (hU.preimage ((a i).continuous.comp hρ))
  have hbd : ∀ (U : Set S) (i : ι) (y : closedBall (0 : Fin m → ℝ) 1),
      ‖(y : Fin m → ℝ)‖ = 1 → (y ∈ col U i ↔ ∃ c ∈ U, j c = Φ i y) := by
    intro U i y hy
    have hy' : y ∈ nz := show (1 / 2 : ℝ) < _ by rw [hy]; norm_num
    have hρy : ρ ⟨y, hy'⟩ = ⟨y, mem_sphere_zero_iff_norm.2 hy⟩ := Subtype.ext (by simp [ρ, hy])
    constructor
    · rintro ⟨⟨z, hz⟩, hzU, rfl⟩
      exact ⟨_, hzU, by rw [show ρ ⟨z, hz⟩ = _ from hρy, ha]⟩
    · rintro ⟨c, hc, hcy⟩
      refine ⟨⟨y, hy'⟩, ?_, rfl⟩
      change a i (ρ _) ∈ U
      rw [hρy, ← h.injective (hcy.trans (ha i ⟨y, mem_sphere_zero_iff_norm.2 hy⟩).symm)]
      exact hc
  let ext (U : Set S) : Set S' :=
    j '' U ∪ ⋃ i, Φ i '' {y | ‖(y : Fin m → ℝ)‖ < 1 ∧ y ∈ col U i}
  have hin : ∀ U, j ⁻¹' ext U = U := fun U => by
    refine Subset.antisymm ?_ fun c hc => Or.inl (mem_image_of_mem j hc)
    rintro c (⟨c', hc', hcc⟩ | hc)
    · rwa [← h.injective hcc]
    · obtain ⟨i, y, hy, hyc⟩ := mem_iUnion.1 hc
      exact absurd ⟨c, hyc.symm⟩ (h.notMem_range i y hy.1)
  have hon : ∀ U i, Φ i ⁻¹' ext U = col U i := fun U i => Set.ext fun y => by
    rcases norm_lt_one_or_eq_one y with hy | hy
    · refine ⟨?_, fun hyU => Or.inr (mem_iUnion.2 ⟨i, y, ⟨hy, hyU⟩, rfl⟩)⟩
      rintro (⟨c, -, hc⟩ | hc)
      · exact absurd ⟨c, hc⟩ (h.notMem_range i y hy)
      · obtain ⟨i', y', hy', hyy'⟩ := mem_iUnion.1 hc
        obtain ⟨rfl, rfl⟩ := h.eq_of_apply_eq i' i y' y hy'.1 hy hyy'
        exact hy'.2
    · rw [hbd U i y hy]
      refine ⟨?_, fun ⟨c, hc, hcy⟩ => Or.inl ⟨c, hc, hcy⟩⟩
      rintro (⟨c, hc, hcy⟩ | hc)
      · exact ⟨c, hc, hcy⟩
      · obtain ⟨i', y', hy', hyy'⟩ := mem_iUnion.1 hc
        exact absurd (hyy' ▸ h.mem_range_of_norm_eq_one i hy) (h.notMem_range i' y' hy'.1)
  refine ⟨ext U, ext V, h.isOpen_of (by rwa [hin]) fun i => by rw [hon]; exact hcol U i hU,
    h.isOpen_of (by rwa [hin]) fun i => by rw [hon]; exact hcol V i hV,
    disjoint_left.2 fun x hxU hxV => ?_, hin U, hin V⟩
  rcases h.exists_preimage x with ⟨c, rfl⟩ | ⟨i, y, rfl⟩
  · exact disjoint_left.1 hUV ((hin U).subset hxU) ((hin V).subset hxV)
  · obtain ⟨⟨z, hz⟩, hzU, rfl⟩ := (hon U i).subset hxU
    obtain ⟨⟨w, hw⟩, hwV, hwz⟩ := (hon V i).subset hxV
    subst hwz
    exact disjoint_left.1 hUV hzU hwV

/-- A point outside the first space is in an open cell. -/
theorem exists_interior_preimage (h : IsCellAttachment j Φ) {x : S'} (hx : x ∉ range j) :
    ∃ (i : ι) (y : closedBall (0 : Fin m → ℝ) 1), ‖(y : Fin m → ℝ)‖ < 1 ∧ Φ i y = x := by
  obtain ⟨i, y, rfl⟩ := (h.exists_preimage x).resolve_left hx
  exact ⟨i, y, (norm_lt_one_or_eq_one y).resolve_right fun hy =>
    hx (h.mem_range_of_norm_eq_one i hy), rfl⟩

/-- Attaching cells to a Hausdorff space gives a Hausdorff space. -/
theorem t2Space (h : IsCellAttachment j Φ) [T2Space S] : T2Space S' := by
  have mixed : ∀ (i : ι) (y : closedBall (0 : Fin m → ℝ) 1) (c : S), ‖(y : Fin m → ℝ)‖ < 1 →
      ∃ U V : Set S', IsOpen U ∧ IsOpen V ∧ Φ i y ∈ U ∧ j c ∈ V ∧ Disjoint U V := by
    intro i y c hy
    obtain ⟨r, hr, hr1⟩ := exists_between hy
    let Wc : Set (closedBall (0 : Fin m → ℝ) 1) := {z | ‖(z : Fin m → ℝ)‖ ≤ r}
    have hWc : ∀ z ∈ Wc, ‖(z : Fin m → ℝ)‖ < 1 := fun z hz => lt_of_le_of_lt hz hr1
    refine ⟨Φ i '' {z | ‖(z : Fin m → ℝ)‖ < r}, (Φ i '' Wc)ᶜ,
      h.isOpen_image i (fun z hz => lt_trans hz hr1) (isOpen_lt (by fun_prop) continuous_const),
      (h.isClosed_image i hWc (isClosed_le (by fun_prop) continuous_const)).isOpen_compl,
      mem_image_of_mem _ hr, ?_, disjoint_compl_right.mono_left
        (image_mono fun z (hz : _ < r) => (le_of_lt hz : _ ≤ r))⟩
    rintro ⟨z, hz, hzc⟩
    exact h.notMem_range i z (hWc z hz) ⟨c, hzc.symm⟩
  refine ⟨fun x x' hne => ?_⟩
  by_cases hx : x ∈ range j <;> by_cases hx' : x' ∈ range j
  · obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hx'
    obtain ⟨U, V, hU, hV, hc, hc', hUV⟩ := t2_separation fun hcc : c = c' => hne (congrArg j hcc)
    obtain ⟨U', V', hU', hV', hUV', hjU, hjV⟩ := h.exists_open_extension hU hV hUV
    exact ⟨U', V', hU', hV', hjU.ge hc, hjV.ge hc', hUV'⟩
  · obtain ⟨c, rfl⟩ := hx
    obtain ⟨i, y, hy, rfl⟩ := h.exists_interior_preimage hx'
    obtain ⟨U, V, hU, hV, hmy, hmc, hUV⟩ := mixed i y c hy
    exact ⟨V, U, hV, hU, hmc, hmy, hUV.symm⟩
  · obtain ⟨c, rfl⟩ := hx'
    obtain ⟨i, y, hy, rfl⟩ := h.exists_interior_preimage hx
    exact mixed i y c hy
  · obtain ⟨i, y, hy, rfl⟩ := h.exists_interior_preimage hx
    obtain ⟨i', y', hy', rfl⟩ := h.exists_interior_preimage hx'
    have hint : IsOpen {z : closedBall (0 : Fin m → ℝ) 1 | ‖(z : Fin m → ℝ)‖ < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    rcases eq_or_ne i i' with rfl | hii
    · obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ :=
        t2_separation fun e : y = y' => hne (congrArg (Φ i) e)
      refine ⟨_, _, h.isOpen_image i (fun z hz => hz.2) (hU.inter hint),
        h.isOpen_image i (fun z hz => hz.2) (hV.inter hint), mem_image_of_mem _ ⟨hyU, hy⟩,
        mem_image_of_mem _ ⟨hyV, hy'⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
      obtain ⟨-, rfl⟩ := h.eq_of_apply_eq i i w z hw.2 hz.2 hwz
      exact disjoint_left.1 hUV hz.1 hw.1
    · refine ⟨_, _, h.isOpen_image i (fun z hz => hz) hint, h.isOpen_image i' (fun z hz => hz) hint,
        mem_image_of_mem _ hy, mem_image_of_mem _ hy', disjoint_left.2 ?_⟩
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
      exact hii (h.eq_of_apply_eq i' i w z hw hz hwz).1.symm

/-- A map on the first space and maps on the cells that agree with it on the boundaries are the
restrictions of one map. -/
theorem exists_desc (h : IsCellAttachment j Φ) (f : C(S, B))
    (g : ι → C(closedBall (0 : Fin m → ℝ) 1, B))
    (hfg : ∀ i (y : closedBall (0 : Fin m → ℝ) 1) c, j c = Φ i y → f c = g i y) :
    ∃ H : C(S', B), (∀ c, H (j c) = f c) ∧ ∀ i y, H (Φ i y) = g i y := by
  classical
  let H : S' → B := fun x =>
    if hx : x ∈ range j then f hx.choose
    else g (h.exists_interior_preimage hx).choose (h.exists_interior_preimage hx).choose_spec.choose
  have hj : ∀ c, H (j c) = f c := fun c => by
    have hx : j c ∈ range j := mem_range_self c
    simp only [H, dif_pos hx, h.injective hx.choose_spec]
  have hΦ : ∀ i y, H (Φ i y) = g i y := fun i y => by
    rcases norm_lt_one_or_eq_one y with hy | hy
    · have hx := h.notMem_range i y hy
      simp only [H, dif_neg hx]
      generalize_proofs hi hy'
      obtain ⟨he, hye⟩ := h.eq_of_apply_eq hi.choose i hy'.choose y hy'.choose_spec.1 hy
        hy'.choose_spec.2
      rw [hye, he]
    · obtain ⟨c, hc⟩ := h.mem_range_of_norm_eq_one i hy
      rw [← hc, hj, hfg i y c hc]
  refine ⟨⟨H, h.continuous_of (f.continuous.congr fun c => (hj c).symm)
    fun i => (g i).continuous.congr fun y => (hΦ i y).symm⟩, hj, hΦ⟩

/-- An attachment of cells is the pushout of the inclusion of the spheres into the balls along
the attaching maps, in the category of topological spaces. -/
theorem isPushout (h : IsCellAttachment j Φ) (a : ι → C(sphere (0 : Fin m → ℝ) 1, S))
    (ha : ∀ i s, j (a i s) = Φ i ⟨s, sphere_subset_closedBall s.2⟩) :
    IsPushout (TopCat.ofHom ⟨fun p : Σ _ : ι, sphere (0 : Fin m → ℝ) 1 => a p.1 p.2,
        continuous_sigma fun i => (a i).continuous⟩)
      (TopCat.ofHom ⟨Sigma.map id fun _ => inclusion (sphere_subset_closedBall :
          sphere (0 : Fin m → ℝ) 1 ⊆ closedBall 0 1),
        Continuous.sigma_map fun _ => continuous_inclusion _⟩)
      (TopCat.ofHom j)
      (TopCat.ofHom ⟨fun p : Σ _ : ι, closedBall (0 : Fin m → ℝ) 1 => Φ p.1 p.2,
        continuous_sigma fun i => (Φ i).continuous⟩) := by
  have hd : ∀ (B : TopCat.{0}) (f : C(S, B))
      (g : C((Σ _ : ι, closedBall (0 : Fin m → ℝ) 1), B)),
      (∀ i t, f (a i t) = g ⟨i, ⟨t, sphere_subset_closedBall t.2⟩⟩) →
      ∃ H : C(S', B), (∀ c, H (j c) = f c) ∧ ∀ i y, H (Φ i y) = g ⟨i, y⟩ := fun B f g hfg =>
    h.exists_desc f (fun i => ⟨fun y => g ⟨i, y⟩, g.continuous.comp continuous_sigmaMk⟩) fun i y c hc => by
      have hy : ‖(y : Fin m → ℝ)‖ = 1 := (norm_lt_one_or_eq_one y).resolve_left fun hy =>
        h.notMem_range i y hy ⟨c, hc⟩
      rw [h.injective (hc.trans (ha i ⟨y, mem_sphere_zero_iff_norm.2 hy⟩).symm)]
      exact hfg i ⟨y, mem_sphere_zero_iff_norm.2 hy⟩
  choose H hH using hd
  refine ⟨⟨TopCat.ext fun p => ha p.1 p.2⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => TopCat.ofHom (H s.pt s.inl.hom s.inr.hom fun i t =>
      ConcreteCategory.congr_hom s.condition ⟨i, t⟩))
    (fun s => TopCat.ext fun c => (hH _ _ _ _).1 c)
    (fun s => TopCat.ext fun p => (hH _ _ _ _).2 p.1 p.2)
    fun s g h₁ h₂ => TopCat.ext fun x => ?_⟩⟩
  rcases h.exists_preimage x with ⟨c, rfl⟩ | ⟨i, y, rfl⟩
  · exact (ConcreteCategory.congr_hom h₁ c).trans ((hH _ _ _ _).1 c).symm
  · exact (ConcreteCategory.congr_hom h₂ ⟨i, y⟩).trans ((hH _ _ _ _).2 i y).symm

end IsCellAttachment

/-- **Cells can be attached** along any family of maps of spheres. -/
theorem exists_cellAttachment {m : ℕ} {S ι : Type} [TopologicalSpace S]
    (a : ι → C(sphere (0 : Fin m → ℝ) 1, S)) :
    ∃ (S' : Type) (_ : TopologicalSpace S') (j : C(S, S'))
      (Φ : ι → C(closedBall (0 : Fin m → ℝ) 1, S')),
      IsCellAttachment j Φ ∧ ∀ (i : ι) (s : sphere (0 : Fin m → ℝ) 1),
        Φ i ⟨s, sphere_subset_closedBall s.2⟩ = j (a i s) := by
  classical
  let D := closedBall (0 : Fin m → ℝ) 1
  let Int := {y : D // ‖(y : Fin m → ℝ)‖ < 1}
  let q : S ⊕ (Σ _ : ι, D) → S ⊕ ι × Int := Sum.elim Sum.inl fun p =>
    if h : ‖(p.2 : Fin m → ℝ)‖ < 1 then Sum.inr (p.1, ⟨p.2, h⟩)
    else Sum.inl (a p.1 ⟨p.2, mem_sphere_zero_iff_norm.2
      (le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (not_lt.1 h))⟩)
  let _ : TopologicalSpace (S ⊕ ι × Int) :=
    TopologicalSpace.coinduced q inferInstance
  have hq : Continuous q := continuous_coinduced_rng
  refine ⟨S ⊕ ι × Int, inferInstance, ⟨q ∘ Sum.inl, hq.comp continuous_inl⟩,
    fun i => ⟨fun y => q (Sum.inr ⟨i, y⟩), hq.comp (continuous_inr.comp continuous_sigmaMk)⟩,
    ?_, fun i s => ?_⟩
  · exact
    { injective := Sum.inl_injective
      frontier := fun i => ⟨a i, fun s => by simp [q, mem_sphere_zero_iff_norm.1 s.2]⟩
      notMem_range := fun i y hy ⟨c, hc⟩ => by simp [q, hy] at hc
      eq_of_apply_eq := fun i i' y y' hy hy' h => by
        have h' : q (Sum.inr ⟨i, y⟩) = q (Sum.inr ⟨i', y'⟩) := h
        simp only [q, Sum.elim_inr, dif_pos hy, dif_pos hy', Sum.inr.injEq, Prod.mk.injEq] at h'
        exact ⟨h'.1, congrArg Subtype.val h'.2⟩
      exists_preimage := fun x => by
        rcases x with c | ⟨i, y⟩
        · exact Or.inl ⟨c, rfl⟩
        · exact Or.inr ⟨i, y.1, by simp [q, y.2]⟩
      isClosed_of := fun A hA hΦ => isClosed_coinduced.2 <|
        isClosed_sum_iff.2 ⟨hA, isClosed_sigma_iff.2 hΦ⟩ }
  · simp [q, mem_sphere_zero_iff_norm.1 s.2]

end CobordismGeneral.StructureGroup
