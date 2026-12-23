import Canon.AlgebraicTopology.Operad.RectilinearCubes
import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.AlgebraicTopology.Operad.LittleDisks.Variants
import Canon.Lemmas.FoundationalLemmas.RectilinearCubes.Bounds
import Canon.Lemmas.FoundationalLemmas.RectilinearCubes.Centres

/-!
# Tests for the little cubes operad of rectilinear embeddings

The cube `(-1, 1)^k` and the images of the maps `x ↦ a x + b` are described by inequalities, and
the rectilinear embeddings are shown to be the open embeddings of `□^k × S` in `□^k` with
rectilinear components.  In the operad the unit is the identity map, composition composes the
maps, the symmetric groups permute the cubes and act freely, and the maps preserve the order of
the coordinates.  For `k = 0` there are no operations with two inputs; for `k = 1` the two halves
of the interval are an operation, overlapping intervals and a translation that leaves the
interval are not, and a little interval slides continuously; for `k ≥ 1` there are operations
with any number of inputs; their centres are arbitrary tuples of distinct points of the cube,
two intervals cannot be interchanged continuously and two squares can, and the embeddings of one
cube are not open among the coefficients.  The case `k = 1` is compared with the rectilinear
embeddings of intervals, and the operad is identified with the little cubes operad of the unit cube.
-/

namespace Operad

namespace rectilinearLittleCubes

/-! ### The cube and the maps -/

/-- The open cube `(-1, 1)^k` is the set of the points with all coordinates of absolute value
less than `1`. -/
theorem mem_openCube_iff {k : ℕ} {x : Fin k → ℝ} : x ∈ openCube k ↔ ∀ i, |x i| < 1 := by
  simp [openCube, abs_lt]

/-- The centre of the cube lies in it. -/
theorem zero_mem_openCube (k : ℕ) : (0 : Fin k → ℝ) ∈ openCube k :=
  mem_openCube_iff.2 fun i => by simp

/-- A map `x ↦ a x + b` with all `aᵢ > 0` sends the open cube onto the open box with centre `b`
and sides `2 aᵢ`. -/
theorem rectilinearMap_image_openCube {k : ℕ} (c : (Fin k → ℝ) × (Fin k → ℝ))
    (hc : ∀ i, 0 < c.1 i) :
    rectilinearMap c '' openCube k =
      Set.univ.pi fun i => Set.Ioo (c.2 i - c.1 i) (c.2 i + c.1 i) := by
  ext y
  simp only [Set.mem_image, openCube, Set.mem_univ_pi, Set.mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have := hx i
    simp only [rectilinearMap]
    constructor <;> nlinarith [hc i]
  · intro hy
    refine ⟨fun i => (y i - c.2 i) / c.1 i, fun i => ?_, ?_⟩
    · have := hy i
      rw [lt_div_iff₀ (hc i), div_lt_iff₀ (hc i)]
      constructor <;> linarith
    · funext i
      have := (hc i).ne'
      simp only [rectilinearMap]
      field_simp
      ring

/-- In one variable: the map `t ↦ a t + b` with `a > 0` sends `(-1, 1)` into itself exactly when
`|b| + a ≤ 1`. -/
theorem mapsTo_Ioo_iff {a b : ℝ} (ha : 0 < a) :
    Set.MapsTo (fun t : ℝ => a * t + b) (Set.Ioo (-1) 1) (Set.Ioo (-1) 1) ↔ |b| + a ≤ 1 := by
  rw [← le_sub_iff_add_le, abs_le]
  refine (FoundationalLemmas.RectilinearCubes.mapsTo_Ioo_iff ha).trans ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A map `x ↦ a x + b` with all `aᵢ > 0` sends the open cube into itself exactly when
`|bᵢ| + aᵢ ≤ 1` for all `i`: the box with centre `b` and sides `2 aᵢ` lies in the closed cube. -/
theorem mapsTo_openCube_iff {k : ℕ} (c : (Fin k → ℝ) × (Fin k → ℝ)) (hc : ∀ i, 0 < c.1 i) :
    Set.MapsTo (rectilinearMap c) (openCube k) (openCube k) ↔ ∀ i, |c.2 i| + c.1 i ≤ 1 := by
  constructor
  · intro h i
    refine (mapsTo_Ioo_iff (hc i)).1 fun t ht => ?_
    have hx : (fun j => if j = i then t else 0) ∈ openCube k := by
      refine Set.mem_univ_pi.2 fun j => ?_
      by_cases hj : j = i
      · simpa [hj] using ht
      · simp [hj]
    simpa [rectilinearMap] using Set.mem_univ_pi.1 (h hx) i
  · intro h x hx
    exact Set.mem_univ_pi.2 fun i =>
      (mapsTo_Ioo_iff (hc i)).2 (h i) (Set.mem_univ_pi.1 hx i)

/-- A map `x ↦ a x + b` with all `aᵢ > 0` that sends the open cube into the closed cube sends it
into the open cube. -/
theorem mapsTo_openCube_iff_closed {k : ℕ} (c : (Fin k → ℝ) × (Fin k → ℝ))
    (hc : ∀ i, 0 < c.1 i) :
    Set.MapsTo (rectilinearMap c) (openCube k) (openCube k) ↔
      Set.MapsTo (rectilinearMap c) (openCube k) (Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1) :=
  FoundationalLemmas.RectilinearCubes.mapsTo_openCube_iff_closed c hc

/-- The map with the coefficients `(1, 0)` is the identity. -/
theorem rectilinearMap_one_zero (k : ℕ) :
    rectilinearMap ((1 : Fin k → ℝ), (0 : Fin k → ℝ)) = id := by
  funext x i
  simp [rectilinearMap]

/-- A map `x ↦ a x + b` with all `aᵢ ≠ 0` is a homeomorphism of `ℝ^k`, so an open embedding. -/
theorem isOpenEmbedding_rectilinearMap {k : ℕ} (c : (Fin k → ℝ) × (Fin k → ℝ))
    (hc : ∀ i, c.1 i ≠ 0) : Topology.IsOpenEmbedding (rectilinearMap c) :=
  (Homeomorph.piCongrRight fun i =>
    (Homeomorph.mulLeft₀ (c.1 i) (hc i)).trans (Homeomorph.addRight (c.2 i))).isOpenEmbedding

/-! ### Rectilinear embeddings are the open embeddings with rectilinear components -/

/-- A rectilinear embedding, given by its coefficients, is an open embedding of `□^k × S` in
`□^k`, for a discrete space `S` of indices. -/
theorem exists_isOpenEmbedding {k : ℕ} {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    {c : S → (Fin k → ℝ) × (Fin k → ℝ)} (hc : IsRectEmbedding c) :
    ∃ F : openCube k × S → openCube k, Topology.IsOpenEmbedding F ∧
      ∀ x s, (F (x, s) : Fin k → ℝ) = rectilinearMap (c s) x := by
  have hopen : IsOpen (openCube k) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  refine ⟨fun p => ⟨rectilinearMap (c p.2) p.1, hc.2.1 p.2 p.1.2⟩, ?_, fun _ _ => rfl⟩
  have hfib : ∀ s, Topology.IsOpenEmbedding fun x : openCube k =>
      (⟨rectilinearMap (c s) x, hc.2.1 s x.2⟩ : openCube k) := fun s =>
    (Topology.IsOpenEmbedding.of_comp_iff _ hopen.isOpenEmbedding_subtypeVal).1
      ((isOpenEmbedding_rectilinearMap (c s) fun i => (hc.1 s i).ne').comp
        hopen.isOpenEmbedding_subtypeVal)
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_right.2 fun s => (hfib s).continuous) ?_
    (isOpenMap_prod_of_discrete_right.2 fun s => (hfib s).isOpenMap)
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hval : rectilinearMap (c s) x = rectilinearMap (c t) y := congrArg Subtype.val h
  have hst : s = t := by
    by_contra hne
    exact Set.disjoint_left.1 (hc.2.2 hne) ⟨x, x.2, rfl⟩ ⟨y, y.2, hval.symm⟩
  subst hst
  exact Prod.ext (Subtype.ext (hc.injective_rectilinearMap s hval)) rfl

/-- Conversely, a map of `□^k × S` to `□^k` that is injective and whose restriction to every
component `□^k × {s}` is of the form `x ↦ a x + b` with all `aᵢ > 0` is a rectilinear embedding
with exactly one family of coefficients. -/
theorem existsUnique_isRectEmbedding {k : ℕ} {S : Type*} (F : openCube k × S → openCube k)
    (hF : Function.Injective F)
    (hrect : ∀ s, ∃ a b : Fin k → ℝ, (∀ i, 0 < a i) ∧
      ∀ x : openCube k, (F (x, s) : Fin k → ℝ) = fun i => a i * x.1 i + b i) :
    ∃! c : S → (Fin k → ℝ) × (Fin k → ℝ), IsRectEmbedding c ∧
      ∀ (x : openCube k) (s : S), (F (x, s) : Fin k → ℝ) = rectilinearMap (c s) x := by
  choose a b ha hab using hrect
  refine ⟨fun s => (a s, b s), ⟨⟨ha, fun s x hx => ?_, fun s t hst => ?_⟩, fun x s => hab s x⟩, ?_⟩
  · have := hab s ⟨x, hx⟩
    change rectilinearMap (a s, b s) x ∈ openCube k
    rw [show rectilinearMap (a s, b s) x = (F (⟨x, hx⟩, s) : Fin k → ℝ) from (hab s ⟨x, hx⟩).symm]
    exact (F (⟨x, hx⟩, s)).2
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 : F (⟨y, hy⟩, t) = F (⟨x, hx⟩, s) :=
      Subtype.ext (((hab t ⟨y, hy⟩).trans hxy).trans (hab s ⟨x, hx⟩).symm)
    exact hst (congrArg Prod.snd (hF h1)).symm
  · rintro c' ⟨-, hc'⟩
    funext s
    have h0 := (hc' ⟨0, zero_mem_openCube k⟩ s).symm.trans (hab s ⟨0, zero_mem_openCube k⟩)
    have hhalf : (fun _ => 1 / 2 : Fin k → ℝ) ∈ openCube k :=
      mem_openCube_iff.2 fun i => by rw [abs_of_pos] <;> norm_num
    have h1 := (hc' ⟨_, hhalf⟩ s).symm.trans (hab s ⟨_, hhalf⟩)
    have hb : (c' s).2 = b s := by
      funext i
      simpa [rectilinearMap] using congrFun h0 i
    have ha' : (c' s).1 = a s := by
      funext i
      have := congrFun h1 i
      simp only [rectilinearMap, hb] at this
      linarith
    exact Prod.ext ha' hb

/-- The coefficient form of a rectilinear embedding: all `aᵢ` are positive, the open boxes with
centres `b` and sides `2 aᵢ` lie in the closed cube, and the boxes of distinct indices are
disjoint. -/
theorem isRectEmbedding_iff {k : ℕ} {S : Type*} (c : S → (Fin k → ℝ) × (Fin k → ℝ)) :
    IsRectEmbedding c ↔ (∀ s i, 0 < (c s).1 i) ∧ (∀ s i, |(c s).2 i| + (c s).1 i ≤ 1) ∧
      Pairwise fun s t =>
        Disjoint (Set.univ.pi fun i => Set.Ioo ((c s).2 i - (c s).1 i) ((c s).2 i + (c s).1 i))
          (Set.univ.pi fun i => Set.Ioo ((c t).2 i - (c t).1 i) ((c t).2 i + (c t).1 i)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun s => (mapsTo_openCube_iff (c s) (h1 s)).1 (h2 s), fun s t hst => ?_⟩
    have hd : Disjoint (rectilinearMap (c s) '' openCube k) (rectilinearMap (c t) '' openCube k) :=
      h3 hst
    rwa [rectilinearMap_image_openCube _ (h1 s), rectilinearMap_image_openCube _ (h1 t)] at hd
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun s => (mapsTo_openCube_iff (c s) (h1 s)).2 (h2 s), fun s t hst => ?_⟩
    change Disjoint (rectilinearMap (c s) '' openCube k) (rectilinearMap (c t) '' openCube k)
    rw [rectilinearMap_image_openCube _ (h1 s), rectilinearMap_image_openCube _ (h1 t)]
    exact h3 hst

/-! ### The operad -/

/-- The unit of the little cubes operad is the identity map of the cube. -/
theorem rectilinearMap_one (k : ℕ) :
    rectilinearMap ((rectilinearLittleCubes k).one.1 0) = id :=
  rectilinearMap_one_zero k

/-- Composition in the little cubes operad composes the embeddings: the cube of the composite
with the index `(i, l)` is the `l`-th cube of `dᵢ` followed by the `i`-th cube of `c`. -/
theorem rectilinearMap_comp {k n : ℕ} (js : Fin n → ℕ) (c : (rectilinearLittleCubes k).ops n)
    (d : ∀ i, (rectilinearLittleCubes k).ops (js i)) (i : Fin n) (l : Fin (js i)) :
    rectilinearMap (((rectilinearLittleCubes k).comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩)) =
      rectilinearMap (c.1 i) ∘ rectilinearMap ((d i).1 l) := by
  change rectilinearMap ((fun p : Σ i, Fin (js i) => rectilinearComp (c.1 p.1) ((d p.1).1 p.2))
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, l⟩))) = _
  rw [Equiv.symm_apply_apply, rectilinearMap_rectilinearComp]

/-- Example of a composite for `k = 1`: the right half of the right half of the interval is its
last quarter, the map `x ↦ x / 4 + 3 / 4`. -/
theorem rectilinearMap_comp_right_half (js : Fin 2 → ℕ) (c : (rectilinearLittleCubes 1).ops 2)
    (d : ∀ i, (rectilinearLittleCubes 1).ops (js i)) (l : Fin (js 1))
    (hc : c.1 1 = (fun _ => 1 / 2, fun _ => 1 / 2))
    (hd : (d 1).1 l = (fun _ => 1 / 2, fun _ => 1 / 2)) :
    rectilinearMap (((rectilinearLittleCubes 1).comp js c d).1 (finSigmaFinEquiv ⟨1, l⟩)) =
      fun x _ => 1 / 4 * x 0 + 3 / 4 := by
  rw [rectilinearMap_comp, hc, hd]
  funext x i
  rw [Subsingleton.elim i 0]
  simp only [Function.comp_apply, rectilinearMap]
  ring

/-- The order of composition: the left half inside the right half of the interval is `(0, 1 / 2)`,
the map `x ↦ x / 4 + 1 / 4`, and not the right half inside the left half, `(-1 / 2, 0)`. -/
theorem rectilinearMap_comp_left_in_right (js : Fin 2 → ℕ) (c : (rectilinearLittleCubes 1).ops 2)
    (d : ∀ i, (rectilinearLittleCubes 1).ops (js i)) (l : Fin (js 1))
    (hc : c.1 1 = (fun _ => 1 / 2, fun _ => 1 / 2))
    (hd : (d 1).1 l = (fun _ => 1 / 2, fun _ => -1 / 2)) :
    rectilinearMap (((rectilinearLittleCubes 1).comp js c d).1 (finSigmaFinEquiv ⟨1, l⟩)) =
      fun x _ => 1 / 4 * x 0 + 1 / 4 := by
  rw [rectilinearMap_comp, hc, hd]
  funext x i
  rw [Subsingleton.elim i 0]
  simp only [Function.comp_apply, rectilinearMap]
  ring

/-- A bijection of the indices permutes the cubes of an operation. -/
theorem relabel_val {k m n : ℕ} (e : Fin m ≃ Fin n) (c : (rectilinearLittleCubes k).ops m)
    (s : Fin m) : ((rectilinearLittleCubes k).relabel e c).1 (e s) = c.1 s := by
  change c.1 (e.symm (e s)) = c.1 s
  rw [Equiv.symm_apply_apply]

/-- The cubes of an operation of the little cubes operad are distinct. -/
theorem injective_val {k n : ℕ} (c : (rectilinearLittleCubes k).ops n) :
    Function.Injective c.1 := by
  intro s t h
  by_contra hne
  have hd : Disjoint (rectilinearMap (c.1 s) '' openCube k)
      (rectilinearMap (c.1 t) '' openCube k) := c.2.2.2 hne
  rw [h] at hd
  exact Set.disjoint_left.1 hd ⟨0, zero_mem_openCube k, rfl⟩ ⟨0, zero_mem_openCube k, rfl⟩

/-- The symmetric groups act freely on the operations of the little cubes operad. -/
theorem isSigmaFree (k : ℕ) : (rectilinearLittleCubes k).IsSigmaFree := by
  intro n g c h
  ext s
  have h1 : c.1 (g.symm (g s)) = c.1 (g s) := congrFun (congrArg Subtype.val h) (g s)
  rw [Equiv.symm_apply_apply] at h1
  exact congrArg Fin.val (injective_val c h1).symm

/-- The maps of an operation of the little cubes operad preserve the order of every coordinate:
they are not reflections. -/
theorem monotone_rectilinearMap {k n : ℕ} (c : (rectilinearLittleCubes k).ops n) (s : Fin n) :
    Monotone (rectilinearMap (c.1 s)) := by
  intro x y hxy i
  have h1 := c.2.1 s i
  have h2 := hxy i
  simp only [rectilinearMap]
  nlinarith

/-- For `k = 0` the cube is a point, and two copies of a point do not embed in it: the little
`0`-cubes operad has no operations with two or more inputs. -/
theorem isEmpty_ops_zero (n : ℕ) : IsEmpty ((rectilinearLittleCubes 0).ops (n + 2)) := by
  refine ⟨fun c => ?_⟩
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  have hpt : ∀ s, rectilinearMap (c.1 s) 0 = (0 : Fin 0 → ℝ) := fun s => Subsingleton.elim _ _
  exact Set.disjoint_left.1 (c.2.2.2 h01) ⟨0, zero_mem_openCube 0, hpt 0⟩
    ⟨0, zero_mem_openCube 0, hpt 1⟩

/-- For `k = 0` the identity is the only operation with one input. -/
theorem eq_one_of_ops_zero (c : (rectilinearLittleCubes 0).ops 1) :
    c = (rectilinearLittleCubes 0).one :=
  Subtype.ext (funext fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- The two halves of the interval `(-1, 1)` are an operation with two inputs of the little
`1`-cubes operad: the maps `x ↦ x / 2 - 1 / 2` onto `(-1, 0)` and `x ↦ x / 2 + 1 / 2` onto
`(0, 1)`. -/
theorem exists_halves : ∃ c : (rectilinearLittleCubes 1).ops 2,
    c.1 0 = (fun _ => 1 / 2, fun _ => -1 / 2) ∧ c.1 1 = (fun _ => 1 / 2, fun _ => 1 / 2) ∧
      rectilinearMap (c.1 0) '' openCube 1 = {x | x 0 ∈ Set.Ioo (-1 : ℝ) 0} ∧
        rectilinearMap (c.1 1) '' openCube 1 = {x | x 0 ∈ Set.Ioo (0 : ℝ) 1} := by
  have hc : IsRectEmbedding
      (![(fun _ => 1 / 2, fun _ => -1 / 2), (fun _ => 1 / 2, fun _ => 1 / 2)] :
        Fin 2 → (Fin 1 → ℝ) × (Fin 1 → ℝ)) := by
    refine (isRectEmbedding_iff _).2 ⟨?_, ?_, ?_⟩
    · intro s i
      fin_cases s <;> norm_num
    · intro s i
      fin_cases s <;> norm_num [abs_of_pos, abs_of_neg]
    · intro s t hst
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      have h1 := Set.mem_univ_pi.1 hx 0
      have h2 := Set.mem_univ_pi.1 hx' 0
      fin_cases s <;> fin_cases t <;> simp at hst <;> norm_num at h1 h2 <;>
        linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨⟨_, hc⟩, rfl, rfl, ?_, ?_⟩
  · rw [rectilinearMap_image_openCube _ fun i => by norm_num]
    ext x
    simp only [Set.mem_univ_pi, Fin.forall_fin_one, Set.mem_ofPred_eq]
    norm_num
  · rw [rectilinearMap_image_openCube _ fun i => by norm_num]
    ext x
    simp only [Set.mem_univ_pi, Fin.forall_fin_one, Set.mem_ofPred_eq]
    norm_num

/-- The left half of the interval is an operation with one input of the little `1`-cubes
operad. -/
theorem exists_left_half :
    ∃ c : (rectilinearLittleCubes 1).ops 1, c.1 0 = (fun _ => 1 / 2, fun _ => -1 / 2) := by
  refine ⟨⟨fun _ => (fun _ => 1 / 2, fun _ => -1 / 2), (isRectEmbedding_iff _).2
    ⟨fun _ _ => by norm_num, fun _ _ => by norm_num [abs_of_neg],
      fun s t h => (h (Subsingleton.elim s t)).elim⟩⟩, rfl⟩

/-- Two overlapping intervals are not an operation of the little `1`-cubes operad: the maps
`x ↦ x / 2 - 1 / 4` and `x ↦ x / 2 + 1 / 4` both take the value `0`. -/
theorem not_exists_overlapping : ¬ ∃ c : (rectilinearLittleCubes 1).ops 2,
    c.1 0 = (fun _ => 1 / 2, fun _ => -1 / 4) ∧ c.1 1 = (fun _ => 1 / 2, fun _ => 1 / 4) := by
  rintro ⟨c, h0, h1⟩
  have hd : Disjoint (rectilinearMap (c.1 0) '' openCube 1)
      (rectilinearMap (c.1 1) '' openCube 1) := c.2.2.2 (show (0 : Fin 2) ≠ 1 by decide)
  rw [h0, h1] at hd
  have m0 : (0 : Fin 1 → ℝ) ∈
      rectilinearMap ((fun _ => 1 / 2, fun _ => -1 / 4) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ''
        openCube 1 := by
    refine ⟨fun _ => 1 / 2, mem_openCube_iff.2 fun _ => by rw [abs_of_pos] <;> norm_num, ?_⟩
    funext i
    norm_num [rectilinearMap]
  have m1 : (0 : Fin 1 → ℝ) ∈
      rectilinearMap ((fun _ => 1 / 2, fun _ => 1 / 4) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ''
        openCube 1 := by
    refine ⟨fun _ => -1 / 2, mem_openCube_iff.2 fun _ => by rw [abs_of_neg] <;> norm_num, ?_⟩
    funext i
    norm_num [rectilinearMap]
  exact Set.disjoint_left.1 hd m0 m1

/-- An interval that leaves the cube is not an operation of the little `1`-cubes operad: the
translation `x ↦ x + 1 / 2` takes `3 / 4` to `5 / 4`. -/
theorem not_exists_translation :
    ¬ ∃ c : (rectilinearLittleCubes 1).ops 1, c.1 0 = (fun _ => 1, fun _ => 1 / 2) := by
  rintro ⟨c, h0⟩
  have hm := c.2.2.1 0
  rw [h0] at hm
  have hx : (fun _ => 3 / 4 : Fin 1 → ℝ) ∈ openCube 1 :=
    mem_openCube_iff.2 fun _ => by rw [abs_of_pos] <;> norm_num
  have := mem_openCube_iff.1 (hm hx) 0
  norm_num [rectilinearMap] at this

/-- For `k ≥ 1` the little `k`-cubes operad has operations with any number `n` of inputs: `n`
little cubes side by side along the first coordinate, the `s`-th of them with the first side
`(2 s / n - 1, (2 s + 2) / n - 1)` and the other sides `(-1, 1)`. -/
theorem exists_ops_sideBySide (k n : ℕ) : ∃ c : (rectilinearLittleCubes (k + 1)).ops n,
    ∀ s : Fin n, c.1 s = (fun i => if i = 0 then 1 / (n : ℝ) else 1,
      fun i => if i = 0 then (2 * (s : ℝ) + 1) / n - 1 else 0) := by
  refine ⟨⟨fun s => (fun i => if i = 0 then 1 / (n : ℝ) else 1,
    fun i => if i = 0 then (2 * (s : ℝ) + 1) / n - 1 else 0),
    (isRectEmbedding_iff _).2 ⟨fun s i => ?_, fun s i => ?_, fun s t hst => ?_⟩⟩, fun _ => rfl⟩
  · have hn : (0 : ℝ) < n := Nat.cast_pos.2 s.pos
    by_cases hi : i = 0
    · simp only [hi, if_true]
      positivity
    · simp only [hi, if_false]
      exact one_pos
  · have hn : (0 : ℝ) < n := Nat.cast_pos.2 s.pos
    have hu : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 hn
    have hun : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
    have hs : (s : ℝ) + 1 ≤ n := by exact_mod_cast s.2
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    by_cases hi : i = 0
    · simp only [hi, if_true]
      have e1 : (2 * (s : ℝ) + 1) / n - 1 = (2 * s + 1) * (n : ℝ)⁻¹ - 1 := by ring
      have e2 : 1 / (n : ℝ) = (n : ℝ)⁻¹ := one_div _
      rw [e1, e2]
      have h3 : |(2 * (s : ℝ) + 1) * (n : ℝ)⁻¹ - 1| ≤ 1 - (n : ℝ)⁻¹ := by
        refine abs_le.2 ⟨?_, ?_⟩
        · nlinarith [mul_nonneg hs0 hu.le]
        · nlinarith [mul_le_mul_of_nonneg_right hs hu.le]
      linarith
    · simp [hi]
  · have hn : (0 : ℝ) < n := Nat.cast_pos.2 s.pos
    have hu : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 hn
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 := Set.mem_univ_pi.1 hx 0
    have h2 := Set.mem_univ_pi.1 hx' 0
    simp only [if_true, Set.mem_Ioo] at h1 h2
    have e : ∀ r : Fin n, (2 * (r : ℝ) + 1) / n - 1 = (2 * r + 1) * (n : ℝ)⁻¹ - 1 := fun r => by
      ring
    have e2 : 1 / (n : ℝ) = (n : ℝ)⁻¹ := one_div _
    rw [e, e2] at h1 h2
    rcases lt_or_gt_of_ne hst with hlt | hlt
    · have hst' : (s : ℝ) + 1 ≤ t := by exact_mod_cast hlt
      nlinarith [mul_le_mul_of_nonneg_right hst' hu.le, h1.2, h2.1]
    · have hst' : (t : ℝ) + 1 ≤ s := by exact_mod_cast hlt
      nlinarith [mul_le_mul_of_nonneg_right hst' hu.le, h2.2, h1.1]

/-! ### The operations as embeddings -/

/-- The operations with `n` inputs are exactly the open embeddings of `□^k × {1, …, n}` in `□^k`
with rectilinear components: every operation gives one, and every injective map of this shape
comes from exactly one operation. -/
theorem existsUnique_ops_of_embedding (k n : ℕ) :
    (∀ c : (rectilinearLittleCubes k).ops n, ∃ F : openCube k × Fin n → openCube k,
      Topology.IsOpenEmbedding F ∧
        ∀ x s, (F (x, s) : Fin k → ℝ) = rectilinearMap (c.1 s) x) ∧
    ∀ F : openCube k × Fin n → openCube k, Function.Injective F →
      (∀ s, ∃ a b : Fin k → ℝ, (∀ i, 0 < a i) ∧
        ∀ x : openCube k, (F (x, s) : Fin k → ℝ) = fun i => a i * x.1 i + b i) →
      ∃! c : (rectilinearLittleCubes k).ops n,
        ∀ (x : openCube k) (s : Fin n), (F (x, s) : Fin k → ℝ) = rectilinearMap (c.1 s) x := by
  refine ⟨fun c => exists_isOpenEmbedding c.2, fun F hF hrect => ?_⟩
  obtain ⟨c, ⟨hc, hval⟩, huniq⟩ := existsUnique_isRectEmbedding F hF hrect
  exact ⟨⟨c, hc⟩, hval, fun d hd => Subtype.ext (huniq d.1 ⟨d.2, hd⟩)⟩

/-- The operations with `n` inputs are the families of coefficients with positive factors whose
boxes, with centres `b` and sides `2 aᵢ`, lie in the closed cube and are pairwise disjoint; the
cube with the index `s` is mapped onto the box with that index. -/
theorem exists_ops_iff (k n : ℕ) :
    (∀ c : Fin n → (Fin k → ℝ) × (Fin k → ℝ),
      (∃ d : (rectilinearLittleCubes k).ops n, d.1 = c) ↔
        (∀ s i, 0 < (c s).1 i) ∧ (∀ s i, |(c s).2 i| + (c s).1 i ≤ 1) ∧
          Pairwise fun s t =>
            Disjoint (Set.univ.pi fun i => Set.Ioo ((c s).2 i - (c s).1 i) ((c s).2 i + (c s).1 i))
              (Set.univ.pi fun i =>
                Set.Ioo ((c t).2 i - (c t).1 i) ((c t).2 i + (c t).1 i))) ∧
    ∀ (d : (rectilinearLittleCubes k).ops n) (s : Fin n),
      rectilinearMap (d.1 s) '' openCube k =
        Set.univ.pi fun i => Set.Ioo ((d.1 s).2 i - (d.1 s).1 i) ((d.1 s).2 i + (d.1 s).1 i) :=
  ⟨fun c => ⟨fun ⟨d, hd⟩ => hd ▸ (isRectEmbedding_iff d.1).1 d.2,
      fun h => ⟨⟨c, (isRectEmbedding_iff c).2 h⟩, rfl⟩⟩,
    fun d s => rectilinearMap_image_openCube _ (d.2.1 s)⟩

/-! ### The topology -/

/-- The space of the operations with `n` inputs of the little cubes operad is a subspace of the
space of the coefficients. -/
theorem isEmbedding_val (k n : ℕ) :
    Topology.IsEmbedding fun c : (rectilinearLittleCubes k).ops n => c.1 :=
  Topology.IsEmbedding.subtypeVal

/-- Sliding a little interval of half the length of `(-1, 1)` from the left end to the right end
is a continuous path of operations of the little `1`-cubes operad. -/
theorem exists_continuous_path :
    ∃ γ : Set.Icc (-1 / 2 : ℝ) (1 / 2) → (rectilinearLittleCubes 1).ops 1,
      Continuous γ ∧ ∀ t, (γ t).1 0 = (fun _ => 1 / 2, fun _ => (t : ℝ)) := by
  refine ⟨fun t => ⟨fun _ => (fun _ => 1 / 2, fun _ => (t : ℝ)), (isRectEmbedding_iff _).2
    ⟨fun _ _ => by norm_num, fun _ _ => ?_, fun s u h => (h (Subsingleton.elim s u)).elim⟩⟩,
    ?_, fun _ => rfl⟩
  · have h1 := t.2.1
    have h2 := t.2.2
    have h3 : |(t : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, h2⟩
    change |(t : ℝ)| + 1 / 2 ≤ 1
    linarith
  · refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The centres of the cubes of an operation are distinct points of the open cube that depend
continuously on it, and every such tuple of points occurs: the operations lie over the
configurations of points in the cube. -/
theorem centres (k n : ℕ) :
    (∀ c : (rectilinearLittleCubes k).ops n, Function.Injective (fun s => (c.1 s).2) ∧
      ∀ s, (c.1 s).2 ∈ openCube k) ∧
      (∀ s, Continuous fun c : (rectilinearLittleCubes k).ops n => (c.1 s).2) ∧
        ∀ p : Fin n → Fin k → ℝ, (∀ s, p s ∈ openCube k) → Function.Injective p →
          ∃ c : (rectilinearLittleCubes k).ops n, ∀ s, (c.1 s).2 = p s :=
  ⟨fun c => ⟨FoundationalLemmas.RectilinearCubes.centre_injective c,
      FoundationalLemmas.RectilinearCubes.centre_mem_openCube c⟩,
    FoundationalLemmas.RectilinearCubes.continuous_centre,
    FoundationalLemmas.RectilinearCubes.exists_ops_centre⟩

/-- Two intervals cannot be interchanged continuously: the operations with two inputs of the
little `1`-cubes operad form a space that is not connected. -/
theorem not_preconnectedSpace_one_two :
    ¬ PreconnectedSpace ((rectilinearLittleCubes 1).ops 2) :=
  FoundationalLemmas.RectilinearCubes.not_preconnectedSpace_ops_one_two

/-- For `k ≥ 2` two cubes can be interchanged by a path of operations. -/
theorem exists_joined_swap (k : ℕ) :
    ∃ c : (rectilinearLittleCubes (k + 2)).ops 2,
      Joined c ((rectilinearLittleCubes (k + 2)).relabel (Equiv.swap 0 1) c) :=
  FoundationalLemmas.RectilinearCubes.exists_joined_swap k

/-- For `k ≥ 1` the embeddings of one cube are not open among the coefficients, since containment
in the cube is a closed condition. -/
theorem not_isOpen_isRectEmbedding (k : ℕ) :
    ¬ IsOpen {c : Fin 1 → (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | IsRectEmbedding c} :=
  FoundationalLemmas.RectilinearCubes.not_isOpen_isRectEmbedding k

/-- For `k ≥ 1` the operations with one input are not an open set of coefficients. -/
theorem not_isOpen_range_val (k : ℕ) :
    ¬ IsOpen (Set.range fun c : (rectilinearLittleCubes (k + 1)).ops 1 => c.1) := by
  have h : (Set.range fun c : (rectilinearLittleCubes (k + 1)).ops 1 => c.1) =
      {c | IsRectEmbedding c} := Subtype.range_val
  exact h ▸ not_isOpen_isRectEmbedding k

/-! ### The case of intervals -/

/-- For `k = 1` the rectilinear embeddings are the rectilinear embeddings of intervals in the
sense of `Operad.IsIntervalRect`, with the coefficients `(a, b)` of the single coordinate. -/
theorem isRectEmbedding_one_iff {S : Type*} (c : S → (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    IsRectEmbedding c ↔ IsIntervalRect fun s => ((c s).1 0, (c s).2 0) := by
  have hmem : ∀ x : Fin 1 → ℝ, x ∈ openCube 1 ↔ x 0 ∈ Set.Ioo (-1 : ℝ) 1 := fun x => by
    simp [openCube, Fin.forall_fin_one]
  have hmap : ∀ (s : S) (x : Fin 1 → ℝ),
      rectilinearMap (c s) x 0 = rectMap ((c s).1 0, (c s).2 0) (x 0) := fun _ _ => rfl
  have himage : ∀ (s : S) (y : ℝ), y ∈ rectMap ((c s).1 0, (c s).2 0) '' Set.Ioo (-1) 1 ↔
      (fun _ => y : Fin 1 → ℝ) ∈ rectilinearMap (c s) '' openCube 1 := by
    intro s y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun _ => t, (hmem _).2 ht, ?_⟩
      funext i
      rw [Subsingleton.elim i 0, hmap]
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x 0, (hmem x).1 hx, (hmap s x).symm.trans (congrFun hxy 0)⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun s => ⟨h1 s 0, fun t ht => ?_⟩, fun s t hst => Set.disjoint_left.2 fun y hy hy' =>
      Set.disjoint_left.1 (h3 hst) ((himage s y).1 hy) ((himage t y).1 hy')⟩
    have := (hmem _).1 (h2 s ((hmem fun _ => t).2 ht))
    rwa [hmap] at this
  · rintro ⟨h1, h3⟩
    refine ⟨fun s i => ?_, fun s x hx => ?_, fun s t hst => Set.disjoint_left.2 fun y hy hy' => ?_⟩
    · rw [Subsingleton.elim i 0]
      exact (h1 s).1
    · rw [hmem, hmap]
      exact (h1 s).2 ((hmem x).1 hx)
    · have hy0 : y = fun _ => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hy0] at hy hy'
      exact Set.disjoint_left.1 (h3 hst) ((himage s _).2 hy) ((himage t _).2 hy')

/-! ### Comparison with the little cubes in the unit cube -/

/-- The little cube in the unit cube `[0, 1]^k` that corresponds to the map `x ↦ a x + b` of the
cube `(-1, 1)^k` under the change of coordinate `t = (x + 1) / 2`: its corners are
`(b - a + 1) / 2` and `(b + a + 1) / 2`. -/
noncomputable def toLittleCube {k : ℕ} (c : (Fin k → ℝ) × (Fin k → ℝ)) (h1 : ∀ i, 0 < c.1 i)
    (h2 : ∀ i, |c.2 i| + c.1 i ≤ 1) : LittleCube k where
  lo i := (c.2 i - c.1 i + 1) / 2
  hi i := (c.2 i + c.1 i + 1) / 2
  zero_le_lo i := by
    have := neg_abs_le (c.2 i)
    have := h2 i
    linarith
  lo_lt_hi i := by
    have := h1 i
    linarith
  hi_le_one i := by
    have := le_abs_self (c.2 i)
    have := h2 i
    linarith

/-- The coefficients `a = hi - lo`, `b = hi + lo - 1` of the map of the cube `(-1, 1)^k` that
corresponds to a little cube in the unit cube under the change of coordinate `t = (x + 1) / 2`. -/
def ofLittleCube {k : ℕ} (c : LittleCube k) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (fun i => c.hi i - c.lo i, fun i => c.hi i + c.lo i - 1)

/-- The factors `a = hi - lo` of a little cube are positive. -/
theorem ofLittleCube_pos {k : ℕ} (c : LittleCube k) (i : Fin k) : 0 < (ofLittleCube c).1 i :=
  sub_pos.2 (c.lo_lt_hi i)

/-- The coefficients of a little cube satisfy `|b| + a ≤ 1`: its image stays in the cube. -/
theorem ofLittleCube_le {k : ℕ} (c : LittleCube k) (i : Fin k) :
    |(ofLittleCube c).2 i| + (ofLittleCube c).1 i ≤ 1 := by
  have h1 := c.zero_le_lo i
  have h2 := c.hi_le_one i
  have h3 : |c.hi i + c.lo i - 1| ≤ 1 - (c.hi i - c.lo i) := abs_le.2 ⟨by linarith, by linarith⟩
  change |c.hi i + c.lo i - 1| + (c.hi i - c.lo i) ≤ 1
  linarith

/-- The corners recomputed from the coefficients of a little cube are its corners. -/
theorem toLittleCube_ofLittleCube {k : ℕ} (c : LittleCube k) :
    toLittleCube (ofLittleCube c) (ofLittleCube_pos c) (ofLittleCube_le c) = c :=
  LittleCube.ext (funext fun i => by simp only [toLittleCube, ofLittleCube]; ring)
    (funext fun i => by simp only [toLittleCube, ofLittleCube]; ring)

/-- The coefficients recomputed from the corners of a rectilinear map are its coefficients. -/
theorem ofLittleCube_toLittleCube {k : ℕ} (c : (Fin k → ℝ) × (Fin k → ℝ)) (h1 : ∀ i, 0 < c.1 i)
    (h2 : ∀ i, |c.2 i| + c.1 i ≤ 1) : ofLittleCube (toLittleCube c h1 h2) = c :=
  Prod.ext (funext fun i => by simp only [toLittleCube, ofLittleCube]; ring)
    (funext fun i => by simp only [toLittleCube, ofLittleCube]; ring)

/-- The open box of the little cube is the image of the cube `(-1, 1)^k` under the map
`x ↦ a x + b`, in the coordinate `t = (x + 1) / 2`. -/
theorem mem_openBox_toLittleCube_iff {k : ℕ} (c : (Fin k → ℝ) × (Fin k → ℝ))
    (h1 : ∀ i, 0 < c.1 i) (h2 : ∀ i, |c.2 i| + c.1 i ≤ 1) (y : Fin k → ℝ) :
    y ∈ (toLittleCube c h1 h2).openBox ↔
      (fun i => 2 * y i - 1) ∈ rectilinearMap c '' openCube k := by
  rw [rectilinearMap_image_openCube c h1]
  simp only [LittleCube.openBox, toLittleCube, Set.mem_univ_pi, Set.mem_Ioo]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- The change of coordinate turns composition of rectilinear maps into composition of little
cubes. -/
theorem toLittleCube_rectilinearComp {k : ℕ} (c d : (Fin k → ℝ) × (Fin k → ℝ))
    (hc1 : ∀ i, 0 < c.1 i) (hc2 : ∀ i, |c.2 i| + c.1 i ≤ 1) (hd1 : ∀ i, 0 < d.1 i)
    (hd2 : ∀ i, |d.2 i| + d.1 i ≤ 1) (h1 : ∀ i, 0 < (rectilinearComp c d).1 i)
    (h2 : ∀ i, |(rectilinearComp c d).2 i| + (rectilinearComp c d).1 i ≤ 1) :
    toLittleCube (rectilinearComp c d) h1 h2 =
      (toLittleCube c hc1 hc2).comp (toLittleCube d hd1 hd2) :=
  LittleCube.ext
    (funext fun i => by simp only [toLittleCube, rectilinearComp, LittleCube.comp]; ring)
    (funext fun i => by simp only [toLittleCube, rectilinearComp, LittleCube.comp]; ring)

/-- The change of coordinate turns composition of little cubes into composition of rectilinear
maps. -/
theorem ofLittleCube_comp {k : ℕ} (c d : LittleCube k) :
    ofLittleCube (c.comp d) = rectilinearComp (ofLittleCube c) (ofLittleCube d) :=
  Prod.ext (funext fun i => by simp only [ofLittleCube, rectilinearComp, LittleCube.comp]; ring)
    (funext fun i => by simp only [ofLittleCube, rectilinearComp, LittleCube.comp]; ring)

/-- The operations of the little cubes operad of rectilinear embeddings of `(-1, 1)^k`, as
operations of the little cubes operad of the unit cube. -/
noncomputable def toLittleCubesFun (k n : ℕ) (c : (rectilinearLittleCubes k).ops n) :
    (littleCubes k).ops n :=
  ⟨fun r => toLittleCube (c.1 r) (c.2.1 r) ((mapsTo_openCube_iff _ (c.2.1 r)).1 (c.2.2.1 r)),
    fun _ _ hrs => Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1 (c.2.2.2 hrs)
      ((mem_openBox_toLittleCube_iff _ _ _ y).1 hy) ((mem_openBox_toLittleCube_iff _ _ _ y).1 hy')⟩

/-- The operations of the little cubes operad of the unit cube, as operations of the little
cubes operad of rectilinear embeddings of `(-1, 1)^k`. -/
def ofLittleCubesFun (k n : ℕ) (c : (littleCubes k).ops n) : (rectilinearLittleCubes k).ops n :=
  ⟨fun r => ofLittleCube (c.1 r), fun r i => ofLittleCube_pos (c.1 r) i,
    fun r => (mapsTo_openCube_iff _ (ofLittleCube_pos (c.1 r))).2 (ofLittleCube_le (c.1 r)),
    fun r s hrs => Set.disjoint_left.2 fun y hy hy' => by
      have hy2 : (fun i => 2 * ((y i + 1) / 2) - 1) = y := funext fun i => by ring
      have key : ∀ t, y ∈ rectilinearMap (ofLittleCube (c.1 t)) '' openCube k →
          (fun i => (y i + 1) / 2) ∈ (c.1 t).openBox := fun t ht => by
        have := (mem_openBox_toLittleCube_iff (ofLittleCube (c.1 t)) (ofLittleCube_pos _)
          (ofLittleCube_le _) fun i => (y i + 1) / 2).2 (by rw [hy2]; exact ht)
        rwa [toLittleCube_ofLittleCube] at this
      exact Set.disjoint_left.1 (c.2 hrs) (key r hy) (key s hy')⟩

/-- Passing from coefficients to corners is continuous on operations. -/
theorem continuous_toLittleCubesFun (k n : ℕ) : Continuous (toLittleCubesFun k n) := by
  refine Continuous.subtype_mk (continuous_pi fun r => continuous_induced_rng.2 ?_) _
  have h1 : Continuous fun c : (rectilinearLittleCubes k).ops n => c.1 r :=
    (continuous_apply r).comp continuous_subtype_val
  exact (by fun_prop : Continuous fun c : (Fin k → ℝ) × (Fin k → ℝ) =>
    ((fun i => (c.2 i - c.1 i + 1) / 2 : Fin k → ℝ),
      (fun i => (c.2 i + c.1 i + 1) / 2 : Fin k → ℝ))).comp h1

/-- Passing from corners to coefficients is continuous on operations. -/
theorem continuous_ofLittleCubesFun (k n : ℕ) : Continuous (ofLittleCubesFun k n) := by
  refine Continuous.subtype_mk (continuous_pi fun r => ?_) _
  have h0 : Continuous fun c : LittleCube k => (c.lo, c.hi) := continuous_induced_dom
  have h1 : Continuous fun c : (littleCubes k).ops n => ((c.1 r).lo, (c.1 r).hi) :=
    h0.comp ((continuous_apply r).comp continuous_subtype_val)
  exact (by fun_prop : Continuous fun p : (Fin k → ℝ) × (Fin k → ℝ) =>
    ((fun i => p.2 i - p.1 i : Fin k → ℝ), (fun i => p.2 i + p.1 i - 1 : Fin k → ℝ))).comp h1

/-- The little cubes operad of rectilinear embeddings of `(-1, 1)^k` is isomorphic to the little
cubes operad of the unit cube `[0, 1]^k`, whose operations are families of boxes with disjoint
interiors: the change of coordinate `t = (x + 1) / 2` gives morphisms of operads in both
directions that are inverse to each other, and the box of the cube with coefficients `(a, b)`
has the corners `(b - a + 1) / 2` and `(b + a + 1) / 2`. -/
theorem exists_hom_littleCubes (k : ℕ) :
    ∃ (φ : (rectilinearLittleCubes k).Hom (littleCubes k))
      (ψ : (littleCubes k).Hom (rectilinearLittleCubes k)),
      (∀ n c, ψ.app n (φ.app n c) = c) ∧ (∀ n c, φ.app n (ψ.app n c) = c) ∧
        ∀ n (c : (rectilinearLittleCubes k).ops n) r,
          ((φ.app n c).1 r).lo = (fun i => ((c.1 r).2 i - (c.1 r).1 i + 1) / 2) ∧
            ((φ.app n c).1 r).hi = fun i => ((c.1 r).2 i + (c.1 r).1 i + 1) / 2 := by
  refine ⟨⟨fun n => ⟨toLittleCubesFun k n, continuous_toLittleCubesFun k n⟩, ?_, fun _ _ => rfl,
    fun js c d => ?_⟩, ⟨fun n => ⟨ofLittleCubesFun k n, continuous_ofLittleCubesFun k n⟩, ?_,
    fun _ _ => rfl, fun js c d => ?_⟩, fun n c => ?_, fun n c => ?_, fun n c r => ⟨rfl, rfl⟩⟩
  · refine Subtype.ext (funext fun r => LittleCube.ext (funext fun i => ?_) (funext fun i => ?_))
    · change ((0 : ℝ) - 1 + 1) / 2 = 0
      norm_num
    · change ((0 : ℝ) + 1 + 1) / 2 = 1
      norm_num
  · exact Subtype.ext (funext fun m => toLittleCube_rectilinearComp _ _ (c.2.1 _)
      ((mapsTo_openCube_iff _ (c.2.1 _)).1 (c.2.2.1 _)) ((d _).2.1 _)
      ((mapsTo_openCube_iff _ ((d _).2.1 _)).1 ((d _).2.2.1 _))
      (((rectilinearLittleCubes k).comp js c d).2.1 m)
      ((mapsTo_openCube_iff _ (((rectilinearLittleCubes k).comp js c d).2.1 m)).1
        (((rectilinearLittleCubes k).comp js c d).2.2.1 m)))
  · refine Subtype.ext (funext fun r => Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · change (1 : ℝ) - 0 = 1
      norm_num
    · change (1 : ℝ) + 0 - 1 = 0
      norm_num
  · exact Subtype.ext (funext fun m => ofLittleCube_comp _ _)
  · exact Subtype.ext (funext fun r => ofLittleCube_toLittleCube _ (c.2.1 r)
      ((mapsTo_openCube_iff _ (c.2.1 r)).1 (c.2.2.1 r)))
  · exact Subtype.ext (funext fun r => toLittleCube_ofLittleCube _)

end rectilinearLittleCubes

end Operad
