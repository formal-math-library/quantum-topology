/-
Surfaces cut into disks along finitely many bands.
-/
import Canon.FactorizationHomology.Models.ComponentsConnected
import Canon.HomologyTheories.Proofs.Line.Disks
import Canon.HomologyTheories.Proofs.Surface.BandShrink
import Canon.HomologyTheories.Proofs.Surface.Basic
import Canon.Lemmas.FactorizationHomology.OrthantModels
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Bands

A surface has bands when it contains finitely many disjoint open copies of the plane, the bands,
whose cores, the images of the first axis, are closed lines with finitely many planes as their
common complement.  Once the bands are thinned so that their strips are closed, the height above
the cores is a collar-gluing of the surface whose pieces are the strips and the complement of the
cores.

## Main definition

* `HomologyTheories.HasBands X`

## Main result

* `HomologyTheories.HasBands.hasDiskGluing`
-/

open Set Topology FactorizationHomology

namespace HomologyTheories

/-- The space `X` has bands: finitely many open embeddings of the plane with disjoint images,
under which the first axis has closed image, such that the complement of the images of the first
axis is a finite disjoint union of planes. -/
def HasBands (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → X), (∀ i, IsOpenEmbedding (β i)) ∧
    Pairwise (fun i j => Disjoint (range (β i)) (range (β j))) ∧
    (∀ i, IsClosed (β i '' (univ ×ˢ {0}))) ∧
    ∃ m, Nonempty (↥(⋃ i, β i '' (univ ×ˢ {0}))ᶜ ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2))

/-- Having bands is invariant under homeomorphisms. -/
theorem HasBands.congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (hX : HasBands X) : HasBands Y := by
  obtain ⟨k, β, hβ, hd, hc, m, ⟨e⟩⟩ := hX
  refine ⟨k, fun i => h ∘ β i, fun i => h.isOpenEmbedding.comp (hβ i), fun i j hij => ?_,
    fun i => ?_, m, ⟨(Homeomorph.setCongr ?_).trans ((h.image _).symm.trans e)⟩⟩
  · simpa only [range_comp, disjoint_image_iff h.injective] using hd hij
  · rw [image_comp]
    exact h.isClosedMap _ (hc i)
  · rw [Homeomorph.image_compl, image_iUnion]
    exact congrArg compl (iUnion_congr fun i => image_comp h (β i) _)

/-- The extension of a function along an open embedding by a constant is continuous when the
function takes this constant outside a set with closed image. -/
private theorem continuous_extend_const {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] {B : P → X} (hB : IsOpenEmbedding B) {g : P → Y} (hg : Continuous g)
    {S : Set P} (hS : IsClosed (B '' S)) {c : Y} (hc : ∀ q ∉ S, g q = c) :
    Continuous (Function.extend B g fun _ => c) := continuous_iff_continuousAt.2 fun x => by
  by_cases hx : x ∈ range B
  · obtain ⟨q, rfl⟩ := hx
    rw [← hB.continuousAt_iff, Function.extend_comp hB.injective]
    exact hg.continuousAt
  · refine (continuousAt_const (y := c)).congr ?_
    filter_upwards [hS.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
    by_cases hy' : y ∈ range B
    · obtain ⟨q, rfl⟩ := hy'
      rw [hB.injective.extend_apply, hc q fun hq => hy ⟨q, hq, rfl⟩]
    · exact (Function.extend_apply' g (fun _ : X => c) y hy').symm

/-- The height above the first axis in finitely many planes: `-1` on the axis, `1` from distance
`1` on. -/
private noncomputable def stripHeight {ι : Type*} (q : ι × ℝ × ℝ) : ℝ :=
  min 1 (2 * |q.2.2| - 1)

section stripHeight

variable {ι : Type*}

/-- The zeros of the height are the lines at the heights `±1/2`. -/
private theorem stripHeight_eq_zero_iff (q : ι × ℝ × ℝ) :
    stripHeight q = 0 ↔ q.2.2 ∈ ({-(1 / 2), 1 / 2} : Set ℝ) := by
  rw [stripHeight, min_eq_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · norm_num at h
    · exact ((abs_eq (by norm_num)).1 (show |q.2.2| = 1 / 2 by linarith)).symm
  · rintro (h | h) <;> rw [h] <;> norm_num [abs_of_pos, abs_of_neg]

/-- The height lies in `(-1, 1)` strictly between the axis and distance `1`. -/
private theorem stripHeight_mem_Ioo_iff (q : ι × ℝ × ℝ) :
    stripHeight q ∈ Ioo (-1 : ℝ) 1 ↔ 0 < |q.2.2| ∧ |q.2.2| < 1 := by
  simp only [stripHeight, mem_Ioo, lt_min_iff, min_lt_iff]
  constructor
  · rintro ⟨⟨-, h⟩, h' | h'⟩ <;> constructor <;> linarith
  · exact fun h => ⟨⟨by norm_num, by linarith [h.1]⟩, Or.inr (by linarith [h.2])⟩

/-- Over `(-1, 1)` the planes are the product with the lines of height `0`, the height being the
first coordinate. -/
private theorem exists_homeomorph_stripHeight_preimage_Ioo (ι : Type*) [TopologicalSpace ι] :
    ∃ τ : ((stripHeight : ι × ℝ × ℝ → ℝ) ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ
        Ioo (-1 : ℝ) 1 × ((stripHeight : ι × ℝ × ℝ → ℝ) ⁻¹' {(0 : ℝ)}),
      ∀ q, ((τ q).1 : ℝ) = stripHeight q.1 := by
  have hsign : ∀ q : ι × ℝ × ℝ, stripHeight q ∈ Ioo (-1 : ℝ) 1 →
      stripHeight (q.1, q.2.1, q.2.2 / (2 * |q.2.2|)) = 0 := fun q hq => by
    refine (stripHeight_eq_zero_iff _).2 ?_
    rcases lt_or_gt_of_ne (abs_pos.1 ((stripHeight_mem_Ioo_iff q).1 hq).1) with h | h
    · refine Or.inl (show q.2.2 / (2 * |q.2.2|) = -(1 / 2) from ?_)
      rw [abs_of_neg h]
      field_simp [h.ne]
    · refine Or.inr (show q.2.2 / (2 * |q.2.2|) = 1 / 2 from ?_)
      rw [abs_of_pos h]
      field_simp [h.ne']
  have hscale : ∀ (r : Ioo (-1 : ℝ) 1) (q : ι × ℝ × ℝ), stripHeight q = 0 →
      |q.2.2 * (r + 1)| = ((r : ℝ) + 1) / 2 := fun r q hq => by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < r + 1 by linarith [r.2.1])]
    rcases (stripHeight_eq_zero_iff q).1 hq with h | h <;> rw [h] <;> norm_num <;> ring
  exact ⟨{
    toFun := fun q =>
      (⟨stripHeight q.1, q.2⟩, ⟨(q.1.1, q.1.2.1, q.1.2.2 / (2 * |q.1.2.2|)), hsign q q.2⟩)
    invFun := fun p =>
      ⟨(p.2.1.1, p.2.1.2.1, p.2.1.2.2 * (p.1 + 1)), (stripHeight_mem_Ioo_iff _).2 (by
        rw [hscale p.1 p.2 p.2.2]
        constructor <;> linarith [p.1.2.1, p.1.2.2])⟩
    left_inv := fun q => by
      have h := (stripHeight_mem_Ioo_iff _).1 q.2
      refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
      simp only [stripHeight]
      rw [min_eq_right (by linarith [h.2])]
      field_simp [h.1.ne']
      ring
    right_inv := fun p => by
      have hr : (0 : ℝ) < p.1 + 1 := by linarith [p.1.2.1]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
      · simp only [stripHeight]
        rw [hscale p.1 p.2 p.2.2, min_eq_right (by linarith [p.1.2.2])]
        ring
      · simp only
        rw [hscale p.1 p.2 p.2.2]
        field_simp
    continuous_toFun := by
      refine (Continuous.subtype_mk (by unfold stripHeight; fun_prop) _).prodMk
        (Continuous.subtype_mk ?_ _)
      refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
      exact (by fun_prop : Continuous fun q :
          ((stripHeight : ι × ℝ × ℝ → ℝ) ⁻¹' Ioo (-1 : ℝ) 1) => q.1.2.2).div
        (by fun_prop) fun q => mul_ne_zero two_ne_zero ((stripHeight_mem_Ioo_iff _).1 q.2).1.ne'
    continuous_invFun := by fun_prop }, fun q => rfl⟩

end stripHeight

/-- An open embedding of finitely many planes whose closed strips have closed image in the surface,
with finitely many planes as the complement of the cores, gives a collar-gluing of the surface
from disks. -/
private theorem hasDiskGluing_of_strips {X : Type*} [TopologicalSpace X]
    (hX : IsCollarGluing.IsManifold 2 X) {k : ℕ} {B : Fin k × ℝ × ℝ → X}
    (hB : IsOpenEmbedding B)
    (hstrip : IsClosed (B '' (univ ×ˢ univ ×ˢ Icc (-1 : ℝ) 1))) {m : ℕ}
    (e : ↥(B '' (univ ×ˢ univ ×ˢ {0}))ᶜ ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2)) :
    HasDiskGluing X := by
  let f : C(X, ℝ) := ⟨Function.extend B stripHeight fun _ => 1,
    continuous_extend_const hB (by unfold stripHeight; fun_prop) hstrip fun q hq => by
      have : 1 < |q.2.2| := not_le.1 fun h => hq ⟨trivial, trivial, abs_le.1 h⟩
      exact min_eq_left (by linarith)⟩
  have hfB : ∀ q, f (B q) = stripHeight q := fun q =>
    hB.injective.extend_apply stripHeight (fun _ => (1 : ℝ)) q
  have hf : ∀ x, x ∉ range B → f x = 1 := fun x hx =>
    Function.extend_apply' stripHeight (fun _ => (1 : ℝ)) x hx
  have hmem : ∀ x, f x ∈ Icc (-1 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ range B
    · obtain ⟨q, rfl⟩ := hx
      rw [hfB]
      exact ⟨le_min (by norm_num) (by linarith [abs_nonneg q.2.2]), min_le_left _ _⟩
    · rw [hf x hx]
      norm_num
  -- the part of the surface over a set of heights below `1` lies in the planes
  have hpre : ∀ S : Set ℝ, S ⊆ Iio 1 → f ⁻¹' S = B '' (stripHeight ⁻¹' S) := fun S hS => by
    refine subset_antisymm (fun x hx => ?_) ?_
    · obtain ⟨q, rfl⟩ : x ∈ range B := by_contra fun h =>
        lt_irrefl (1 : ℝ) (hS (hf x h ▸ hx : (1 : ℝ) ∈ S))
      exact ⟨q, show stripHeight q ∈ S from hfB q ▸ hx, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact show f _ ∈ S from (hfB q).symm ▸ hq
  let σ : ∀ S : Set ℝ, S ⊆ Iio 1 →
      ((stripHeight : Fin k × ℝ × ℝ → ℝ) ⁻¹' S) ≃ₜ (f ⁻¹' S) := fun S hS =>
    (hB.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr (hpre S hS).symm)
  have h0 : ({0} : Set ℝ) ⊆ Iio 1 := by simp
  -- the level `0` is a finite union of lines
  let L : ((stripHeight : Fin k × ℝ × ℝ → ℝ) ⁻¹' {(0 : ℝ)}) ≃ₜ
      (Fin k × ({-(1 / 2), 1 / 2} : Set ℝ)) × ℝ :=
    { toFun := fun q => ((q.1.1, ⟨q.1.2.2, (stripHeight_eq_zero_iff _).1 q.2⟩), q.1.2.1)
      invFun := fun p => ⟨(p.1.1, p.2, p.1.2), (stripHeight_eq_zero_iff _).2 p.1.2.2⟩
      left_inv := fun q => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨c, ⟨hline⟩⟩ := exists_homeomorph_fin_prod_of_finite_prod
    (X := Fin k × ({-(1 / 2), 1 / 2} : Set ℝ)) (Homeomorph.refl ℝ)
  let Λ : (f ⁻¹' {(0 : ℝ)}) ≃ₜ Fin c × ℝ := ((σ _ h0).symm.trans L).trans hline
  obtain ⟨τ₀, hτ₀⟩ := exists_homeomorph_stripHeight_preimage_Ioo (Fin k)
  let τ := (σ _ Ioo_subset_Iio_self).symm.trans
    (τ₀.trans ((Homeomorph.refl _).prodCongr (σ _ h0)))
  have hτ : ∀ x, ((τ x).1 : ℝ) = f x := fun x => by
    obtain ⟨q, rfl⟩ := (σ _ Ioo_subset_Iio_self).surjective x
    refine .trans ?_ (hfB q.1).symm
    simp [τ, hτ₀]
  refine ⟨f, isCollarGluing_of_homeomorph f hX hmem ?_ τ hτ, ?_, ⟨m, ⟨?_⟩⟩, ⟨c, ⟨Λ⟩⟩⟩
  · obtain ⟨ε⟩ := nonempty_homeomorph_euclidean_one (Homeomorph.refl ℝ)
    exact (((isFinitaryManifold_fin_prod_euclidean c 1).of_homeomorph
      ((Homeomorph.refl (Fin c)).prodCongr ε.symm)).of_homeomorph Λ.symm).isManifold.2.2
  · -- the lower piece: the open strips
    obtain ⟨δ⟩ := nonempty_homeomorph_Ioo (show (-1 : ℝ) < 1 by norm_num)
    have hI : ∀ q : Fin k × ℝ × ℝ,
        stripHeight q ∈ Ico (-1 : ℝ) 1 ↔ q.2.2 ∈ Ioo (-1 : ℝ) 1 := fun q => by
      simp only [stripHeight, mem_Ico, mem_Ioo, le_min_iff, min_lt_iff, ← abs_lt]
      exact ⟨fun h => h.2.elim (fun h => absurd h (lt_irrefl _)) fun h => by linarith,
        fun h => ⟨⟨by norm_num, by linarith [abs_nonneg q.2.2]⟩, Or.inr (by linarith)⟩⟩
    let P : ((stripHeight : Fin k × ℝ × ℝ → ℝ) ⁻¹' Ico (-1 : ℝ) 1) ≃ₜ
        Fin k × ℝ × Ioo (-1 : ℝ) 1 :=
      { toFun := fun q => (q.1.1, q.1.2.1, ⟨q.1.2.2, (hI _).1 q.2⟩)
        invFun := fun p => ⟨(p.1, p.2.1, p.2.2), (hI _).2 p.2.2.2⟩
        left_inv := fun q => rfl
        right_inv := fun p => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨k, ⟨(σ _ Ico_subset_Iio_self).symm.trans (P.trans ((Homeomorph.refl (Fin k)).prodCongr
      (((Homeomorph.refl ℝ).prodCongr δ).trans euclideanTwoHomeo.symm)))⟩⟩
  · -- the upper piece: the complement of the cores
    refine (Homeomorph.setCongr ?_).trans e
    ext x
    by_cases hx : x ∈ range B
    · obtain ⟨q, rfl⟩ := hx
      rw [mem_compl_iff, hB.injective.mem_set_image, mem_preimage, hfB]
      simp only [stripHeight, mem_Ioc, mem_prod, mem_univ, true_and, mem_singleton_iff,
        lt_min_iff]
      rw [← ne_eq, ← abs_pos]
      exact ⟨fun h => by linarith [h.1.2], fun h => ⟨⟨by norm_num, by linarith⟩, min_le_left _ _⟩⟩
    · refine iff_of_true ?_ fun h => hx (image_subset_range _ _ h)
      rw [mem_preimage, hf x hx]
      norm_num

open TopologicalSpace in
/-- A surface with bands has a collar-gluing from disks: the pieces are the open strips of the
thinned bands and the complement of the cores. -/
theorem HasBands.hasDiskGluing {X : Type*} [TopologicalSpace X] (h : HasBands X)
    (hX : IsCollarGluing.IsManifold 2 X) : HasDiskGluing X := by
  obtain ⟨k, β, hβ, hd, hcore, m, ⟨e⟩⟩ := h
  obtain ⟨hT, hS, ⟨hC⟩⟩ := id hX
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) X
  choose γ hγ hγc hγr hγs using fun i => exists_band_isClosed_strip (hβ i) (hcore i)
  have hB : IsOpenEmbedding fun q : Fin k × ℝ × ℝ => γ q.1 q.2 := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hγ i).continuous) ?_
      (isOpenMap_prod_of_discrete_left.2 fun i => (hγ i).isOpenMap)
    rintro ⟨i, a⟩ ⟨j, b⟩ (hab : γ i a = γ j b)
    obtain rfl : i = j := by_contra fun hij => Set.disjoint_left.1 (hd hij)
      (hγr i (mem_range_self a)) (hab ▸ hγr j (mem_range_self b))
    exact Prod.ext rfl ((hγ i).injective hab)
  have himage : ∀ S : Set ℝ, (fun q : Fin k × ℝ × ℝ => γ q.1 q.2) '' (univ ×ˢ univ ×ˢ S) =
      ⋃ i, γ i '' (univ ×ˢ S) := fun S => by
    ext x
    simp only [mem_image, mem_prod, mem_univ, true_and, mem_iUnion, Prod.exists]
  refine hasDiskGluing_of_strips hX hB ?_ ((Homeomorph.setCongr ?_).trans e)
  · rw [himage]
    exact isClosed_iUnion_of_finite fun i => hγs i _ (isClosed_univ.prod isClosed_Icc) subset_rfl
  · rw [himage]
    refine congrArg (fun s => (⋃ i, s i)ᶜ) (funext fun i => ?_)
    ext x
    simp [mem_image, hγc]

end HomologyTheories
