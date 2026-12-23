/-
Operations on stratifications of oriented manifolds.
-/
import Canon.Geometry.Manifold.Stratified.Oriented

/-!
# Operations on stratifications

* `OrientedStratified.Stratification.comap`: pull back along an open embedding.
* `OrientedStratified.Stratification.glue`: the stratification of a union of compatible open
  pieces.
* `OrientedStratified.Stratification.rev`: all orientations reversed.
* `OrientedStratified.Stratification.prodHalf`: the product with the half line, each stratum
  oriented by a frame of it followed by the positive direction.
* `OrientedStratified.Stratification.toHalf`: a manifold without boundary read as a manifold
  with (empty) boundary.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
  {S : Stratification C n X} {S' : Stratification C n Y} {S'' : Stratification C n Z}

theorem exists_mem_stratum (S : Stratification C n X) (x : X) : ∃ j, x ∈ S.stratum j := by
  classical
  have h : ∃ j, x ∈ S.skeleton j := ⟨n, S.skeleton_top ▸ trivial⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun i hi => Nat.find_min h hi⟩

theorem stratum_unique (S : Stratification C n X) {x : X} {i j : ℕ} (hi : x ∈ S.stratum i)
    (hj : x ∈ S.stratum j) : i = j :=
  le_antisymm (not_lt.1 fun h => hi.2 j h hj.1) (not_lt.1 fun h => hj.2 i h hi.1)

theorem stratum_eq_empty (S : Stratification C n X) {j : ℕ} (hj : n < j) : S.stratum j = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => hx.2 n hj (S.skeleton_top ▸ trivial)

theorem mem_stratum_iff {f : X → Y} {x : X}
    (h : ∀ j, f x ∈ S'.skeleton j ↔ x ∈ S.skeleton j) (j : ℕ) :
    f x ∈ S'.stratum j ↔ x ∈ S.stratum j := by
  simp only [stratum, stratumOf, mem_ofPred_eq, h]

theorem isIsoAt_id (S : Stratification C n X) (x : X) : S.IsIsoAt S id x :=
  ⟨Eventually.of_forall fun _ _ => Iff.rfl,
    fun j hx => ⟨id, Eventually.of_forall fun _ => rfl,
      MaximalAtlas.isIsoAt_id (S.strataAtlas j) ⟨x, hx⟩⟩⟩

theorem isOrientedIsoAt_id (S : Stratification C n X) (x : X) : S.IsOrientedIsoAt S id x :=
  ⟨MaximalAtlas.isIsoAt_id _ x, isIsoAt_id S x⟩

theorem IsIsoAt.congr {f g : X → Y} {x : X} (h : S.IsIsoAt S' f x) (hg : g =ᶠ[𝓝 x] f) :
    S.IsIsoAt S' g x := by
  refine ⟨(h.1.and hg).mono fun y hy j => hy.2 ▸ hy.1 j, fun j hx => ?_⟩
  obtain ⟨φ, hφ, hφi⟩ := h.2 j hx
  exact ⟨φ, (hφ.and (continuous_subtype_val.continuousAt.eventually hg)).mono
    fun y hy => hy.1.trans hy.2.symm, hφi⟩

theorem IsIsoAt.comp {f : X → Y} {g : Y → Z} {x : X} (hf : ContinuousAt f x)
    (h : S.IsIsoAt S' f x) (h' : S'.IsIsoAt S'' g (f x)) : S.IsIsoAt S'' (g ∘ f) x := by
  refine ⟨(h.1.and (hf.eventually h'.1)).mono fun y hy j => (hy.2 j).trans (hy.1 j),
    fun j hx => ?_⟩
  obtain ⟨φ, hφ, hφi⟩ := h.2 j hx
  have hy : f x ∈ S'.stratum j := (mem_stratum_iff (h.1.self_of_nhds) j).2 hx
  obtain ⟨φ', hφ', hφi'⟩ := h'.2 j hy
  have he : φ ⟨x, hx⟩ = ⟨f x, hy⟩ := Subtype.ext hφ.self_of_nhds
  rw [← he] at hφ' hφi'
  refine ⟨φ' ∘ φ, ?_, hφi.comp hφi'⟩
  filter_upwards [hφ, hφi.continuousAt.eventually hφ'] with y hy hy'
  rw [Function.comp_apply, hy', hy, Function.comp_apply]

/-- If `f` and `g ∘ f` are isomorphisms at `x` and `f` sends neighbourhoods of `x` onto
neighbourhoods of `f x`, then `g` is an isomorphism at `f x`. -/
theorem IsIsoAt.of_comp_right {f : X → Y} {g : Y → Z} {x : X} (hf : map f (𝓝 x) = 𝓝 (f x))
    (h : S.IsIsoAt S' f x) (h' : S.IsIsoAt S'' (g ∘ f) x) : S'.IsIsoAt S'' g (f x) := by
  refine ⟨?_, fun j hy => ?_⟩
  · rw [← hf]
    exact eventually_map.2 ((h.1.and h'.1).mono fun y hy j => (hy.2 j).trans (hy.1 j).symm)
  · have hx : x ∈ S.stratum j := (mem_stratum_iff h.1.self_of_nhds j).1 hy
    obtain ⟨φ, hφ, hφi⟩ := h.2 j hx
    obtain ⟨χ, hχ, hχi⟩ := h'.2 j hx
    obtain ⟨ψ, hψ, hψx, hright, -⟩ := hφi.exists_inverse
    have he : φ ⟨x, hx⟩ = ⟨f x, hy⟩ := Subtype.ext hφ.self_of_nhds
    rw [he] at hψ hψx hright
    rw [← hψx] at hχi
    refine ⟨χ ∘ ψ, ?_, hψ.comp hχi⟩
    have ht : Tendsto ψ (𝓝 ⟨f x, hy⟩) (𝓝 ⟨x, hx⟩) := by
      simpa only [ContinuousAt, hψx] using hψ.continuousAt
    filter_upwards [hright, ht.eventually (hφ.and hχ)] with z hz hz'
    rw [Function.comp_apply, hz'.2, Function.comp_apply, ← hz'.1, hz]

theorem IsOrientedIsoAt.congr {f g : X → Y} {x : X} (h : S.IsOrientedIsoAt S' f x)
    (hg : g =ᶠ[𝓝 x] f) : S.IsOrientedIsoAt S' g x :=
  ⟨h.1.congr hg, h.2.congr hg⟩

theorem IsOrientedIsoAt.comp {f : X → Y} {g : Y → Z} {x : X} (h : S.IsOrientedIsoAt S' f x)
    (h' : S'.IsOrientedIsoAt S'' g (f x)) : S.IsOrientedIsoAt S'' (g ∘ f) x :=
  ⟨h.1.comp h'.1, h.2.comp h.1.continuousAt h'.2⟩

theorem IsOrientedIsoAt.map_nhds {f : X → Y} {x : X} (h : S.IsOrientedIsoAt S' f x) :
    map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨φ, hφ, hφx, hright, -⟩ := h.1.exists_inverse
  refine le_antisymm h.1.continuousAt fun s hs => ?_
  have ht : Tendsto φ (𝓝 (f x)) (𝓝 x) := by simpa only [ContinuousAt, hφx] using hφ.continuousAt
  filter_upwards [hright, ht.eventually hs] with y hy hy'
  simpa [hy] using hy'

theorem IsOrientedIsoAt.of_comp_right {f : X → Y} {g : Y → Z} {x : X}
    (h : S.IsOrientedIsoAt S' f x) (h' : S.IsOrientedIsoAt S'' (g ∘ f) x) :
    S'.IsOrientedIsoAt S'' g (f x) :=
  ⟨h.1.of_comp_right h'.1, h.2.of_comp_right h.map_nhds h'.2⟩

theorem IsOrientedIsoAt.exists_inverse {f : X → Y} {x : X} (h : S.IsOrientedIsoAt S' f x) :
    ∃ φ : Y → X, S'.IsOrientedIsoAt S φ (f x) ∧ φ (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (φ y) = y) ∧ ∀ᶠ y in 𝓝 x, φ (f y) = y := by
  obtain ⟨φ, -, hφx, hright, hleft⟩ := h.1.exists_inverse
  exact ⟨φ, h.of_comp_right ((isOrientedIsoAt_id S x).congr hleft), hφx, hright, hleft⟩

section Comap

variable (S : Stratification C n Y) (f : X → Y) (hf : IsOpenEmbedding f)

/-- The stratification induced on `X` by an open embedding into a stratified space. -/
def comap : Stratification C n X where
  skeleton j := f ⁻¹' S.skeleton j
  monotone _ _ h := preimage_mono (S.monotone h)
  skeleton_top := by rw [S.skeleton_top, preimage_univ]
  orientation := S.orientation.comap f hf.isLocalHomeomorph
  strataAtlas j := (S.strataAtlas j).comap (fun x => (⟨f x, x.2⟩ : S.stratum j))
    (hf.restrictPreimage (S.stratum j)).isLocalHomeomorph
  t2Space := have := S.t2Space; hf.isEmbedding.t2Space
  secondCountableTopology :=
    have := S.secondCountableTopology; hf.isEmbedding.secondCountableTopology
  isModel := S.isModel

theorem isOrientedIsoAt_comap (x : X) : (S.comap f hf).IsOrientedIsoAt S f x :=
  ⟨MaximalAtlas.isIsoAt_comap _ _ hf.isLocalHomeomorph x, Eventually.of_forall fun _ _ => Iff.rfl,
    fun j hx => ⟨fun y : (S.comap f hf).stratum j => (⟨f y, y.2⟩ : S.stratum j),
      Eventually.of_forall fun _ => rfl,
      MaximalAtlas.isIsoAt_comap (S.strataAtlas j) (X := (S.comap f hf).stratum j)
        (fun y => (⟨f y, y.2⟩ : S.stratum j))
        (hf.restrictPreimage (S.stratum j)).isLocalHomeomorph ⟨x, hx⟩⟩⟩

end Comap

section Glue

variable {ι : Type*} {W : ι → Type u} [∀ i, TopologicalSpace (W i)]
  (T : ∀ i, Stratification C n (W i)) (f : ∀ i, W i → X) (hf : ∀ i, IsOpenEmbedding (f i))
  (hcover : ∀ x, ∃ i, x ∈ range (f i))
  (hcompat : ∀ i k y, f i y ∈ range (f k) →
    ∃ φ, (T i).IsOrientedIsoAt (T k) φ y ∧ f k ∘ φ =ᶠ[𝓝 y] f i)

include hf hcompat in
theorem glue_preimage (k : ι) (j : ℕ) :
    f k ⁻¹' (⋃ i, f i '' (T i).skeleton j) = (T k).skeleton j := by
  refine Subset.antisymm (fun y hy => ?_) fun y hy => mem_iUnion.2 ⟨k, y, hy, rfl⟩
  obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.1 hy
  obtain ⟨φ, hφ, hφ'⟩ := hcompat i k z ⟨y, hzy.symm⟩
  have : φ z = y := (hf k).injective (hφ'.self_of_nhds.trans hzy)
  exact this ▸ ((hφ.2.1.self_of_nhds j).2 hz)

include hf hcompat in
theorem glue_stratum_iff (k : ι) (j : ℕ) (y : W k) :
    f k y ∈ stratumOf (fun j => ⋃ i, f i '' (T i).skeleton j) j ↔ y ∈ (T k).stratum j := by
  have h := fun j => Set.ext_iff.1 (glue_preimage T f hf hcompat k j) y
  simp only [stratum, stratumOf, mem_ofPred_eq, ← h, mem_preimage]

include hf hcompat in
theorem isOpenEmbedding_glueStratum (k : ι) (j : ℕ) :
    IsOpenEmbedding fun y : (T k).stratum j =>
      (⟨f k y, (glue_stratum_iff T f hf hcompat k j y).2 y.2⟩ :
        stratumOf (fun j => ⋃ i, f i '' (T i).skeleton j) j) :=
  ((hf k).restrictPreimage (stratumOf (fun j => ⋃ i, f i '' (T i).skeleton j) j)).comp
    (Homeomorph.setCongr (Set.ext fun y => (glue_stratum_iff T f hf hcompat k j y).symm :
      (T k).stratum j = f k ⁻¹' stratumOf (fun j => ⋃ i, f i '' (T i).skeleton j) j)).isOpenEmbedding

/-- The map from a piece's stratum into the glued stratum. -/
def glueStratumMap (k : ι) (j : ℕ) (y : (T k).stratum j) :
    stratumOf (fun j => ⋃ i, f i '' (T i).skeleton j) j :=
  ⟨f k y, (glue_stratum_iff T f hf hcompat k j y).2 y.2⟩

include hcover in
theorem exists_mem_range_glueStratumMap (j : ℕ)
    (x : stratumOf (fun j => ⋃ i, f i '' (T i).skeleton j) j) :
    ∃ i, x ∈ range (glueStratumMap T f hf hcompat i j) := by
  obtain ⟨i, y, hy⟩ := hcover x
  exact ⟨i, ⟨y, (glue_stratum_iff T f hf hcompat i j y).1 (hy ▸ x.2)⟩, Subtype.ext hy⟩

theorem compatible_glueStratumMap (j : ℕ) (i k : ι) (y : (T i).stratum j)
    (hy : glueStratumMap T f hf hcompat i j y ∈ range (glueStratumMap T f hf hcompat k j)) :
    ∃ φ, ((T i).strataAtlas j).IsIsoAt ((T k).strataAtlas j) φ y ∧
      glueStratumMap T f hf hcompat k j ∘ φ =ᶠ[𝓝 y] glueStratumMap T f hf hcompat i j := by
  obtain ⟨z, hz⟩ := hy
  obtain ⟨φ, hφ, hφ'⟩ := hcompat i k y ⟨z, congrArg Subtype.val hz⟩
  obtain ⟨χ, hχ, hχi⟩ := hφ.2.2 j y.2
  refine ⟨χ, hχi, ?_⟩
  filter_upwards [hχ, continuous_subtype_val.continuousAt.eventually hφ'] with w hw hw'
  exact Subtype.ext ((congrArg (f k) hw).trans hw')

include hcompat in
omit [TopologicalSpace X] in
theorem compatible_orientation (i k : ι) (y : W i) (hy : f i y ∈ range (f k)) :
    ∃ φ, (T i).orientation.IsIsoAt (T k).orientation φ y ∧ f k ∘ φ =ᶠ[𝓝 y] f i :=
  let ⟨φ, hφ, hφ'⟩ := hcompat i k y hy
  ⟨φ, hφ.1, hφ'⟩

/-- The stratification of a space covered by openly embedded stratified pieces whose changes from
one to another are isomorphisms: each step is the union of the images of the steps of the pieces,
and the orientation and the oriented smooth structures of the strata are those of the pieces. -/
def glue [T2Space X] [SecondCountableTopology X]
    (hC : C = fullSpace ∨ C = halfSpace) : Stratification C n X where
  skeleton j := ⋃ i, f i '' (T i).skeleton j
  monotone _ _ h := iUnion_mono fun i => image_mono ((T i).monotone h)
  skeleton_top := eq_univ_of_forall fun x => by
    obtain ⟨i, y, rfl⟩ := hcover x
    exact mem_iUnion.2 ⟨i, y, (T i).skeleton_top ▸ trivial, rfl⟩
  orientation := MaximalAtlas.glue (fun i => (T i).orientation) f hf hcover
    (compatible_orientation T f hcompat)
  strataAtlas j := MaximalAtlas.glue (fun i => (T i).strataAtlas j)
    (fun i => glueStratumMap T f hf hcompat i j)
    (fun i => isOpenEmbedding_glueStratum T f hf hcompat i j)
    (exists_mem_range_glueStratumMap T f hf hcover hcompat j)
    (compatible_glueStratumMap T f hf hcompat j)
  isModel := hC

theorem isOrientedIsoAt_glue [T2Space X] [SecondCountableTopology X]
    (hC : C = fullSpace ∨ C = halfSpace) (i : ι) (y : W i) :
    (T i).IsOrientedIsoAt (glue T f hf hcover hcompat hC) (f i) y :=
  ⟨MaximalAtlas.isIsoAt_glue (fun i => (T i).orientation) f hf hcover
      (compatible_orientation T f hcompat) i y,
    Eventually.of_forall fun z j => Set.ext_iff.1 (glue_preimage T f hf hcompat i j) z,
    fun j hy => ⟨glueStratumMap T f hf hcompat i j, Eventually.of_forall fun _ => rfl,
      MaximalAtlas.isIsoAt_glue (fun i => (T i).strataAtlas j)
        (fun i => glueStratumMap T f hf hcompat i j)
        (fun i => isOpenEmbedding_glueStratum T f hf hcompat i j)
        (exists_mem_range_glueStratumMap T f hf hcover hcompat j)
        (compatible_glueStratumMap T f hf hcompat j) i ⟨y, hy⟩⟩⟩

end Glue

theorem rev_mem_degreeGroupoid {j : ℕ} {D : Set (Fin j → ℝ)} (τ : OpenPartialHomeomorph
    (SignedModel D) (SignedModel D)) (hτ : τ ∈ degreeGroupoid D) :
    (mulSign (-1)).toOpenPartialHomeomorph.symm.trans
      (τ.trans (mulSign (-1)).toOpenPartialHomeomorph) ∈ degreeGroupoid D :=
  conj_mem_degreeGroupoid (σ := -1) (fun p _ => isSmoothChangeAt_mulSign (-1) p)
    (fun p _ => isSmoothChangeAt_mulSign (-1) p) hτ

theorem rev_mem_smoothGroupoid {j : ℕ} {D : Set (Fin j → ℝ)} (τ : OpenPartialHomeomorph
    (SignedModel D) (SignedModel D)) (hτ : τ ∈ smoothGroupoid D) :
    (mulSign (-1)).toOpenPartialHomeomorph.symm.trans
      (τ.trans (mulSign (-1)).toOpenPartialHomeomorph) ∈ smoothGroupoid D :=
  conj_mem_smoothGroupoid (σ := -1) (fun p _ => isSmoothChangeAt_mulSign (-1) p)
    (fun p _ => isSmoothChangeAt_mulSign (-1) p) hτ

/-- All orientations reversed: that of the manifold and those of the strata, with the same
filtration.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8

Convention: the orientation of the manifold is reversed too, as for the reversed source of a bordism. -/
def rev (S : Stratification C n X) : Stratification C n X where
  skeleton := S.skeleton
  monotone := S.monotone
  skeleton_top := S.skeleton_top
  orientation := S.orientation.push (mulSign (-1)).toOpenPartialHomeomorph rfl
    rev_mem_degreeGroupoid
  strataAtlas j := (S.strataAtlas j).push (mulSign (-1)).toOpenPartialHomeomorph rfl
    rev_mem_smoothGroupoid
  t2Space := S.t2Space
  secondCountableTopology := S.secondCountableTopology
  isModel := S.isModel

theorem IsOrientedIsoAt.rev {f : X → Y} {x : X} (h : S.IsOrientedIsoAt S' f x) :
    S.rev.IsOrientedIsoAt S'.rev f x :=
  ⟨h.1.push _ rfl rev_mem_degreeGroupoid, h.2.1, fun j hx =>
    let ⟨φ, hφ, hφi⟩ := h.2.2 j hx
    ⟨φ, hφ, hφi.push _ rfl rev_mem_smoothGroupoid⟩⟩

section Full

variable {S : Stratification fullSpace n X} {S' : Stratification fullSpace n Y}

theorem toHalf_mem_degreeGroupoid (j : ℕ) (τ : OpenPartialHomeomorph
    (SignedModel (fullSpace j)) (SignedModel (fullSpace j))) (hτ : τ ∈ degreeGroupoid (fullSpace j)) :
    (interiorChange j).symm.trans (τ.trans (interiorChange j)) ∈ degreeGroupoid (halfSpace j) :=
  conj_mem_degreeGroupoid (σ := 1) (fun p _ => isSmoothChangeAt_interiorChange j p)
    (isSmoothChangeAt_interiorChange_symm j) hτ

theorem toHalf_mem_smoothGroupoid (j : ℕ) (τ : OpenPartialHomeomorph
    (SignedModel (fullSpace j)) (SignedModel (fullSpace j))) (hτ : τ ∈ smoothGroupoid (fullSpace j)) :
    (interiorChange j).symm.trans (τ.trans (interiorChange j)) ∈ smoothGroupoid (halfSpace j) :=
  conj_mem_smoothGroupoid (σ := 1) (fun p _ => isSmoothChangeAt_interiorChange j p)
    (isSmoothChangeAt_interiorChange_symm j) hτ

/-- A manifold without boundary read as a manifold with boundary, every point being interior. -/
def toHalf (S : Stratification fullSpace n X) : Stratification halfSpace n X where
  skeleton := S.skeleton
  monotone := S.monotone
  skeleton_top := S.skeleton_top
  orientation := S.orientation.push (interiorChange n) (interiorChange_source n)
    (toHalf_mem_degreeGroupoid n)
  strataAtlas j := (S.strataAtlas j).push (interiorChange j) (interiorChange_source j)
    (toHalf_mem_smoothGroupoid j)
  t2Space := S.t2Space
  secondCountableTopology := S.secondCountableTopology
  isModel := Or.inr rfl

theorem IsOrientedIsoAt.toHalf {f : X → Y} {x : X} (h : S.IsOrientedIsoAt S' f x) :
    S.toHalf.IsOrientedIsoAt S'.toHalf f x :=
  ⟨h.1.push _ (interiorChange_source n) (toHalf_mem_degreeGroupoid n), h.2.1, fun j hx =>
    let ⟨φ, hφ, hφi⟩ := h.2.2 j hx
    ⟨φ, hφ, hφi.push _ (interiorChange_source j) (toHalf_mem_smoothGroupoid j)⟩⟩

/-- The filtration of a product with a line: every step goes up by one dimension. -/
def prodSkeleton (F : ℕ → Set X) (K : Set ℝ) : ℕ → Set (X × K)
  | 0 => ∅
  | j + 1 => Prod.fst ⁻¹' F j

omit [TopologicalSpace X] in
theorem mem_stratumOf_prodSkeleton {F : ℕ → Set X} {K : Set ℝ} {j : ℕ} {p : X × K} :
    p ∈ stratumOf (prodSkeleton F K) (j + 1) ↔ p.1 ∈ stratumOf F j := by
  refine ⟨fun h => ⟨h.1, fun i hi => h.2 (i + 1) (by omega)⟩, fun h => ⟨h.1, fun i hi => ?_⟩⟩
  cases i with
  | zero => exact id
  | succ i => exact h.2 i (by omega)

/-- The part of step `j + 1` of a product that lies in no earlier step, as a product. -/
def prodStratumHomeomorph (F : ℕ → Set X) (K : Set ℝ) (j : ℕ) :
    stratumOf (prodSkeleton F K) (j + 1) ≃ₜ stratumOf F j × K where
  toFun p := (⟨p.1.1, mem_stratumOf_prodSkeleton.1 p.2⟩, p.1.2)
  invFun p := ⟨(p.1.1, p.2), mem_stratumOf_prodSkeleton.2 p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The product with the half line `[0, ∞)`, from which a collar of the source of a bordism is
parametrised. A `j`-stratum gives a `(j + 1)`-stratum, oriented by a frame of the stratum followed
by the positive direction; the orientation of the product is that of the manifold followed by this
direction. The product with a whole line, oriented in the same way and without boundary, is
`OrientedStratified.Stratification.prodLine`: this one, and not `prodHalf`, is the open product from
which the second page makes neighbourhoods.

As a boundary, the end `0` has the opposite of the orientation of the manifold, as the first page
wants it at the source of a bordism. A footnote on the second page gives it the orientation of the
manifold itself. No rule for boundaries does both; the orientation of the product is the same under
either.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.7
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.9
Convention: the half line stands for the collar's half-open interval by an increasing coordinate change, its interior for an open one; a point's sign gives its ray's direction; boundaries have the outward normal last: the end `0` is reversed (p.7, against footnote 3 of p.9), an end across the line is not. -/
def prodHalf (S : Stratification fullSpace n X) :
    Stratification halfSpace (n + 1) (X × (Ici 0 : Set ℝ)) where
  skeleton := prodSkeleton S.skeleton (Ici 0)
  monotone := monotone_nat_of_le_succ fun j => by
    cases j with
    | zero => exact empty_subset _
    | succ j => exact preimage_mono (S.monotone (Nat.le_succ j))
  skeleton_top := by simp [prodSkeleton, S.skeleton_top]
  orientation := S.orientation.prod (Ici 0) (G' := degreeGroupoid (lastIn n (Ici 0)))
    fun _ => liftPartial_mem_degreeGroupoid (Ici 0)
  strataAtlas
    | 0 => MaximalAtlas.generate ∅ (fun x => absurd x.2.1 id) (fun _ h => absurd h id)
    | j + 1 => ((S.strataAtlas j).prod (Ici 0) (G' := smoothGroupoid (lastIn j (Ici 0)))
        fun _ => liftPartial_mem_smoothGroupoid (Ici 0)).comap
        (prodStratumHomeomorph S.skeleton (Ici 0) j)
        (prodStratumHomeomorph S.skeleton (Ici 0) j).isLocalHomeomorph
  t2Space := have := S.t2Space; inferInstance
  secondCountableTopology := have := S.secondCountableTopology; inferInstance
  isModel := Or.inr rfl

theorem IsOrientedIsoAt.prodHalf {f : X → Y} {x : X} (h : S.IsOrientedIsoAt S' f x)
    (t : (Ici 0 : Set ℝ)) : S.prodHalf.IsOrientedIsoAt S'.prodHalf (Prod.map f id) (x, t) := by
  refine ⟨h.1.prod t (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)), ?_, fun j hx => ?_⟩
  · filter_upwards [continuous_fst.continuousAt.eventually h.2.1] with y hy j
    cases j with
    | zero => exact Iff.rfl
    | succ j => exact hy j
  · cases j with
    | zero => exact absurd hx.1 id
    | succ j =>
      obtain ⟨φ, hφ, hφi⟩ := h.2.2 j (mem_stratumOf_prodSkeleton.1 hx)
      let ψ := prodStratumHomeomorph S.skeleton (Ici 0) j
      let ψ' := prodStratumHomeomorph S'.skeleton (Ici 0) j
      refine ⟨ψ'.symm ∘ Prod.map φ id ∘ ψ, ?_, ?_⟩
      · filter_upwards [(continuous_fst.comp ψ.continuous).continuousAt.eventually hφ] with y hy
        exact Prod.ext hy rfl
      · have h1 := hφi.prod t (K := Ici 0) (G' := smoothGroupoid (lastIn j (Ici 0)))
          fun _ => liftPartial_mem_smoothGroupoid (Ici 0)
        let A := (S.strataAtlas j).prod (Ici 0) (G' := smoothGroupoid (lastIn j (Ici 0)))
          fun _ => liftPartial_mem_smoothGroupoid (Ici 0)
        let B := (S'.strataAtlas j).prod (Ici 0) (G' := smoothGroupoid (lastIn j (Ici 0)))
          fun _ => liftPartial_mem_smoothGroupoid (Ici 0)
        have h0 : (A.comap ψ ψ.isLocalHomeomorph).IsIsoAt A ψ ⟨(x, t), hx⟩ :=
          MaximalAtlas.isIsoAt_comap _ _ _ _
        have h2 : (B.comap ψ' ψ'.isLocalHomeomorph).IsIsoAt B ψ'
            (ψ'.symm (Prod.map φ id (ψ ⟨(x, t), hx⟩))) :=
          MaximalAtlas.isIsoAt_comap _ _ _ _
        exact h2.of_comp_left (f := ψ'.symm ∘ Prod.map φ id ∘ ψ)
          ((h0.comp h1).congr (Eventually.of_forall fun y => ψ'.apply_symm_apply _))
          (ψ'.symm.continuous.continuousAt.comp (h0.comp h1).continuousAt)

end Full

end OrientedStratified.Stratification
