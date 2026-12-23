import Canon.Geometry.Manifold.Topological.Tangential
import Canon.Geometry.Manifold.Topological.Tangential.Witnesses.ClassifyingSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for the tangent classifier of topological manifolds

* `BTop(n)` and the total spaces are Kan complexes, so the values are spaces over `BTop(n)`.
* The vertices of `τ M` are the embeddings of `ℝⁿ` in `M`; there are none for the empty manifold.
* The simplices over the constant chain are the simplices of the space of embeddings: the fibre
  of `τ M` over the base point of `BTop(n)` is `Emb(ℝⁿ, M)`.
* In dimension zero `τ M` is the discrete space `M` over the point.
* Every homeomorphism `g` gives a loop of `BTop(n)`, with a lift from `g ≫ e` to `e`; other
  self-embeddings give none; families of homeomorphisms may vary along a simplex.
* Two homeomorphisms give a triangle of `BTop(n)`, whose long edge is their composite.
* On the line the identity and the negation are not joined over the constant chain.
* An embedding of manifolds acts by composition, a simplex of embeddings pointwise over the same
  simplex of `BTop(n)`, and a path of translations moves the identity of the line.
-/

noncomputable section

namespace TopMfld.TangentialSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Topology

variable {n : ℕ}

/-- `BTop(n)` and the total space of `τ M` are Kan complexes: `τ M` is a space over `BTop(n)`. -/
theorem kanComplex (M : TopMfld n) :
    (eucNerve n).KanComplex ∧ ((tangentClassifier n).obj M).obj.left.KanComplex := by
  have hB := kanComplex_eucNerve n
  refine ⟨hB, SSet.KanComplex.iff.2 fun m i f hf ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling
    (hf.desc ≫ (embOrbits.proj M : embOrbits M ⟶ eucNerve n))
  have sq : CommSq (hf.desc : (Λ[m + 1, i] : SSet.{0}) ⟶ embOrbits M) (Λ[m + 1, i]).ι
      (embOrbits.proj M) σ := ⟨hσ⟩
  obtain ⟨⟨l⟩⟩ := (embOrbits.hasLiftingProperty_proj M i).sq_hasLift sq
  refine ⟨l.l, fun j hj ↦ ?_⟩
  rw [← SSet.horn.ι_ι i j hj]
  exact (Category.assoc _ _ _).trans
    ((congrArg (SSet.horn.ι i j hj ≫ ·) l.fac_left).trans (hf.ι_desc j hj))

/-- The constant chain. -/
def constChain (n : ℕ) (k : SimplexCategory) : EucChain n k :=
  ⟨fun _ _ ↦ ContinuousMap.const _ (𝟙 _), fun _ _ ↦ rfl, fun _ _ _ _ ↦ Category.comp_id _⟩

/-- The simplices over the constant chain are families of embeddings. -/
theorem nonempty_fibre_equiv (M : TopMfld n) (k : SimplexCategoryᵒᵖ) :
    Nonempty ({x : ((tangentClassifier n).obj M).obj.left.obj k //
        ((tangentClassifier n).obj M).obj.hom.app k x = constChain n k.unop} ≃
      C(SimplexCategory.toTop₀.obj k.unop, euclidean n ⟶ M)) := by
  refine ⟨{ toFun := fun x ↦ x.1.emb 0
            invFun := fun c ↦
              ⟨⟨(constChain n k.unop, fun _ ↦ c), fun _ _ _ ↦ Category.id_comp _⟩, rfl⟩
            left_inv := fun x ↦ Subtype.ext (EmbChain.ext' x.2.symm fun i t ↦ ?_)
            right_inv := fun _ ↦ rfl }⟩
  have h := x.1.trans_emb 0 i t
  have hb : x.1.base = constChain n k.unop := x.2
  rw [hb] at h
  exact h.symm.trans (Category.id_comp _)

/-- The vertices of `τ M` are the embeddings of `ℝⁿ` in `M`. -/
theorem nonempty_vertex_equiv (M : TopMfld n) :
    Nonempty (((tangentClassifier n).obj M).obj.left _⦋0⦌ ≃ (euclidean n ⟶ M)) := by
  have hb (x : ((tangentClassifier n).obj M).obj.left _⦋0⦌) :
      x.base = constChain n ⦋0⦌ := EucChain.ext' fun i j t ↦ by
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    exact x.base.trans_self i t
  exact ⟨{ toFun := fun x ↦ x.emb 0 default
           invFun := fun e ↦ ⟨(constChain n ⦋0⦌, fun _ ↦ ContinuousMap.const _ e),
             fun _ _ _ ↦ Category.id_comp _⟩
           left_inv := fun x ↦ EmbChain.ext' (hb x).symm fun i t ↦ by
             obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
             exact congrArg (x.emb 0) (Subsingleton.elim _ _)
           right_inv := fun _ ↦ rfl }⟩

/-- The tangent classifier of the empty manifold has empty total space. -/
theorem isEmpty_empty (n : ℕ) :
    IsEmpty (((tangentClassifier n).obj (TopMfld.empty n)).obj.left _⦋0⦌) := by
  obtain ⟨e⟩ := nonempty_vertex_equiv (TopMfld.empty n)
  exact ⟨fun x ↦ Empty.elim ((e x).1 0)⟩

/-- A manifold of dimension zero is discrete. -/
theorem discreteTopology_zero (M : TopMfld 0) : DiscreteTopology M := by
  obtain ⟨-, ι, _, U, hU, hP⟩ := M.isFinitaryManifold
  refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (show x ∈ iSup U by rw [hU]; trivial)
  have hinf : ({i} : Finset ι).inf U = U i := Finset.inf_singleton
  obtain ⟨e⟩ := hP {i} (Finset.singleton_nonempty i) (by rw [hinf]; exact ⟨x, hi⟩)
  rw [hinf] at e
  have h : ({x} : Set M) = U i := Set.Subset.antisymm (Set.singleton_subset_iff.2 hi)
    fun y hy ↦ congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨y, hy⟩) (e ⟨x, hi⟩)))
  rw [h]
  exact (U i).2

/-- The embedding of the point at a point of a manifold of dimension zero. -/
def pointEmb {M : TopMfld 0} (p : M) : euclidean 0 ⟶ M :=
  have := discreteTopology_zero M
  homMk (fun _ ↦ p) (.of_continuous_injective_isOpenMap continuous_const
    (Function.injective_of_subsingleton (α := EuclideanSpace ℝ (Fin 0)) _)
    fun _ _ ↦ isOpen_discrete _)

theorem eq_pointEmb {M : TopMfld 0} (e : euclidean 0 ⟶ M) : e = pointEmb (e.1 0) :=
  hom_ext fun p ↦ congrArg e.1 (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) p 0)

/-- In dimension zero `τ M` is the discrete space `M` over the point. -/
theorem nonempty_total_zero_equiv (M : TopMfld 0) (k : SimplexCategoryᵒᵖ) :
    Nonempty (((tangentClassifier 0).obj M).obj.left.obj k ≃ M) := by
  obtain ⟨t₀⟩ : Nonempty (SimplexCategory.toTop₀.obj k.unop) := inferInstance
  have hid (g : euclidean 0 ⟶ euclidean 0) : g = 𝟙 _ :=
    hom_ext fun _ ↦ Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  refine ⟨{ toFun := fun x ↦ (x.emb 0 t₀).1 0
            invFun := fun p ↦ ⟨(constChain 0 k.unop, fun _ ↦ ContinuousMap.const _ (pointEmb p)),
              fun _ _ _ ↦ Category.id_comp _⟩
            left_inv := fun x ↦ EmbChain.ext'
              (EucChain.ext' fun i j t ↦ (hid (x.base.trans i j t)).symm) fun i t ↦ ?_
            right_inv := fun _ ↦ rfl }⟩
  have h₁ := x.trans_emb 0 i t
  rw [hid (x.base.trans 0 i t), Category.id_comp] at h₁
  have := discreteTopology_zero M
  have hc : Continuous fun s ↦ (x.emb 0 s).1 0 :=
    (continuous_eval_const (0 : EuclideanSpace ℝ (Fin 0))).comp
      (continuous_subtype_val.comp (x.emb 0).continuous)
  have : PreconnectedSpace (SimplexCategory.toTop₀.obj k.unop) := inferInstance
  rw [h₁, eq_pointEmb (x.emb 0 t), PreconnectedSpace.constant this hc (x := t) (y := t₀)]
  rfl

/-- Between any two places of a simplex of `τ M` there is a homeomorphism of `ℝⁿ`. -/
theorem surjective_trans {M : TopMfld n} {k : SimplexCategoryᵒᵖ}
    (x : ((tangentClassifier n).obj M).obj.left.obj k) (i j t) :
    Function.Surjective (x.base.trans i j t).1 := fun p ↦
  ⟨(x.base.trans j i t).1 p, congrArg (fun f : euclidean n ⟶ euclidean n ↦ f.1 p)
    ((x.base.trans_trans j i j t).trans (x.base.trans_self j t))⟩

/-- Two homeomorphisms `g` and `h` of `ℝⁿ` give a triangle of `BTop(n)`: `g` goes from the place `0`
to the place `1`, `h` from `1` to `2`, and first `g`, then `h`, from `0` to `2`. -/
theorem exists_triangle (g h : euclidean n ≅ euclidean n) : ∃ x : EucChain n ⦋2⦌, ∀ t,
    x.trans 0 1 t = g.hom ∧ x.trans 1 2 t = h.hom ∧ x.trans 0 2 t = g.hom ≫ h.hom := by
  let e : Fin 3 → (euclidean n ≅ euclidean n) := ![g ≪≫ h, h, Iso.refl _]
  refine ⟨⟨fun i j ↦ ContinuousMap.const _ ((e i).hom ≫ (e j).inv), fun i _ ↦ (e i).hom_inv_id,
    fun i j l _ ↦ ?_⟩, fun t ↦ ⟨?_, ?_, ?_⟩⟩
  · change ((e i).hom ≫ (e j).inv) ≫ (e j).hom ≫ (e l).inv = (e i).hom ≫ (e l).inv
    simp
  · change (g.hom ≫ h.hom) ≫ h.inv = _
    simp
  · change h.hom ≫ 𝟙 _ = _
    simp
  · change (g.hom ≫ h.hom) ≫ 𝟙 _ = _
    simp

/-- The loop of a homeomorphism `g` of `ℝⁿ` lifts to an edge of `τ M` from `g ≫ e` to `e`. -/
theorem exists_edge {M : TopMfld n} (g : euclidean n ≅ euclidean n) (e : euclidean n ⟶ M) :
    ∃ x : ((tangentClassifier n).obj M).obj.left _⦋1⦌, ∀ t, x.base.trans 0 1 t = g.hom ∧
      x.emb 0 t = g.hom ≫ e ∧ x.emb 1 t = e := by
  let c (i j : Fin 2) : euclidean n ⟶ euclidean n :=
    if i = j then 𝟙 _ else if i = 0 then g.hom else g.inv
  have hc (i j l : Fin 2) : c i j ≫ c j l = c i l := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [c]
  have he (i j : Fin 2) : c i j ≫ (if j = 0 then g.hom ≫ e else e) =
      if i = 0 then g.hom ≫ e else e := by
    fin_cases i <;> fin_cases j <;> simp [c]
  exact ⟨⟨(⟨fun i j ↦ ContinuousMap.const _ (c i j), fun i _ ↦ if_pos rfl,
      fun i j l _ ↦ hc i j l⟩, fun i ↦ ContinuousMap.const _ (if i = 0 then g.hom ≫ e else e)),
    fun i j _ ↦ he i j⟩, fun t ↦ ⟨rfl, rfl, rfl⟩⟩

/-- The translation of the line by `r`. -/
def transl (r : ℝ) : euclidean 1 ⟶ euclidean 1 :=
  homMk (Homeomorph.addRight (EuclideanSpace.single (0 : Fin 1) r))
    (Homeomorph.addRight (EuclideanSpace.single (0 : Fin 1) r)).isOpenEmbedding

theorem continuous_transl : Continuous transl := by
  have h : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      p.2 + EuclideanSpace.single (0 : Fin 1) p.1 :=
    continuous_snd.add (((PiLp.continuous_toLp 2 fun _ : Fin 1 ↦ ℝ).comp
      (continuous_single (0 : Fin 1))).comp continuous_fst)
  exact (ContinuousMap.continuous_of_continuous_uncurry
    (fun r ↦ (transl r).1) h).subtype_mk fun r ↦ (transl r).2

theorem apply_transl (r : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    (show EuclideanSpace ℝ (Fin 1) from transl r p) = p + EuclideanSpace.single 0 r :=
  rfl

theorem transl_comp (r s : ℝ) : transl r ≫ transl s = transl (r + s) := by
  have h : (EuclideanSpace.single 0 r + EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin 1)) =
      EuclideanSpace.single 0 (r + s) := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp
  refine hom_ext fun p ↦ ?_
  change (show EuclideanSpace ℝ (Fin 1) from p) + EuclideanSpace.single 0 r +
    EuclideanSpace.single 0 s =
      (show EuclideanSpace ℝ (Fin 1) from p) + EuclideanSpace.single 0 (r + s)
  rw [← h, add_assoc]

theorem transl_zero : transl 0 = 𝟙 _ := by
  have h : (EuclideanSpace.single 0 0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp
  refine hom_ext fun p ↦ ?_
  change (show EuclideanSpace ℝ (Fin 1) from p) + EuclideanSpace.single 0 0 = p
  rw [h, add_zero]

/-- The homeomorphisms may vary along a simplex of `BTop(n)`. -/
theorem exists_varying_edge : ∃ (x : ((tangentClassifier 1).obj (euclidean 1)).obj.left _⦋1⦌)
    (s t : SimplexCategory.toTop₀.obj ⦋1⦌), x.base.trans 0 1 s ≠ x.base.trans 0 1 t := by
  -- the embedding at the place `i` is the translation by `r i`, which varies along the simplex
  let r (i : Fin 2) (t : SimplexCategory.toTop₀.obj ⦋1⦌) : ℝ :=
    if i = 0 then (show stdSimplex ℝ (Fin 2) from t).1 1 else 0
  have hr (i) : Continuous (r i) := by
    by_cases hi : i = 0
    · simp only [r, hi, if_true]
      exact (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
    · simp only [r, hi, if_false]
      exact continuous_const
  refine ⟨⟨(⟨fun i j ↦ ⟨fun t ↦ transl (r i t - r j t), continuous_transl.comp ((hr i).sub (hr j))⟩,
      fun i t ↦ ?_, fun i j l t ↦ ?_⟩,
      fun i ↦ ⟨fun t ↦ transl (r i t), continuous_transl.comp (hr i)⟩), fun i j t ↦ ?_⟩,
    stdSimplex.vertex (S := ℝ) (X := Fin 2) 0, stdSimplex.vertex (S := ℝ) (X := Fin 2) 1, ?_⟩
  · change transl (r i t - r i t) = _
    rw [sub_self, transl_zero]
  · change transl (r i t - r j t) ≫ transl (r j t - r l t) = transl (r i t - r l t)
    rw [transl_comp, sub_add_sub_cancel]
  · change transl (r i t - r j t) ≫ transl (r j t) = transl (r i t)
    rw [transl_comp, sub_add_cancel]
  · intro h
    change transl (((Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1) - 0) =
      transl (((Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1) - 0) at h
    have h' := congrArg (fun f : euclidean 1 ⟶ euclidean 1 ↦
      (show EuclideanSpace ℝ (Fin 1) from f 0) 0) h
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at h'
    change ((0 : EuclideanSpace ℝ (Fin 1)) + EuclideanSpace.single 0 (0 - 0) :
        EuclideanSpace ℝ (Fin 1)) (0 : Fin 1) =
      ((0 : EuclideanSpace ℝ (Fin 1)) + EuclideanSpace.single 0 (1 - 0) :
        EuclideanSpace ℝ (Fin 1)) (0 : Fin 1) at h'
    simp at h'

/-- The negation of the line. -/
def neg : euclidean 1 ⟶ euclidean 1 :=
  homMk (Homeomorph.neg _) (Homeomorph.neg (EuclideanSpace ℝ (Fin 1))).isOpenEmbedding

/-- Over the constant chain the identity of the line is not joined to the negation. -/
theorem not_joined (x : ((tangentClassifier 1).obj (euclidean 1)).obj.left _⦋1⦌)
    (hx : x.base = constChain 1 ⦋1⦌)
    (t₀ t₁ : SimplexCategory.toTop₀.obj ⦋1⦌) (h₀ : x.emb 0 t₀ = 𝟙 _) : x.emb 1 t₁ ≠ neg := by
  intro h₁
  have he (t) : x.emb 0 t = x.emb 1 t := by
    have h := x.trans_emb 0 1 t
    rw [hx] at h
    exact h.symm.trans (Category.id_comp _)
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let φ (t : SimplexCategory.toTop₀.obj ⦋1⦌) : ℝ :=
    ((x.emb 0 t).1 u : EuclideanSpace ℝ (Fin 1)) 0 -
      ((x.emb 0 t).1 0 : EuclideanSpace ℝ (Fin 1)) 0
  have hφ : Continuous φ := by
    have hev (p : EuclideanSpace ℝ (Fin 1)) : Continuous fun t ↦
        ((x.emb 0 t).1 p : EuclideanSpace ℝ (Fin 1)) 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        ((continuous_eval_const p).comp (continuous_subtype_val.comp (x.emb 0).continuous))
    exact (hev u).sub (hev 0)
  have hne (t) : φ t ≠ 0 := fun h ↦ by
    have h' : ((x.emb 0 t).1 u : EuclideanSpace ℝ (Fin 1)) = (x.emb 0 t).1 0 := by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact sub_eq_zero.1 h
    have hu : u = 0 := (x.emb 0 t).2.injective h'
    exact one_ne_zero ((PiLp.single_eq_zero_iff (p := 2) (β := fun _ : Fin 1 ↦ ℝ) 0).1 hu)
  have : PreconnectedSpace (SimplexCategory.toTop₀.obj ⦋1⦌) := inferInstance
  obtain ⟨t, ht⟩ := intermediate_value_univ t₁ t₀ hφ (show (0 : ℝ) ∈ Set.Icc (φ t₁) (φ t₀) by
    have a₀ : φ t₀ = 1 := by
      change ((x.emb 0 t₀).1 u : EuclideanSpace ℝ (Fin 1)) 0 - _ = _
      rw [h₀]
      change u 0 - (0 : EuclideanSpace ℝ (Fin 1)) 0 = 1
      simp [u]
    have a₁ : φ t₁ = -1 := by
      change ((x.emb 0 t₁).1 u : EuclideanSpace ℝ (Fin 1)) 0 - _ = _
      rw [he t₁, h₁]
      change (-u) 0 - (-(0 : EuclideanSpace ℝ (Fin 1))) 0 = -1
      simp [u]
    rw [a₀, a₁]
    norm_num)
  exact hne t ht

/-- The simplex of the mapping space over `BTop(n)` of a simplex of embeddings, at a simplex of
`τ M` and a map of simplices. -/
def mapAt {M N : TopMfld n} {k m : SimplexCategoryᵒᵖ}
    (φ : C(SimplexCategory.toTop₀.obj k.unop, M ⟶ N)) (θ : k ⟶ m)
    (x : ((tangentClassifier n).obj M).obj.left.obj m) :
    ((tangentClassifier n).obj N).obj.left.obj m :=
  (((tangentClassifier n).map M N).app k ((TopCat.toSSetObjEquiv _ k).symm φ)).1.app m θ x

/-- An embedding of manifolds, as a constant simplex, acts by composition. -/
theorem map_const_emb {M N : TopMfld n} (f : M ⟶ N) {k m : SimplexCategoryᵒᵖ} (θ : k ⟶ m)
    (x : ((tangentClassifier n).obj M).obj.left.obj m) (i t) :
    (mapAt (ContinuousMap.const _ f) θ x).emb i t = x.emb i t ≫ f :=
  rfl

/-- A simplex of embeddings keeps the simplex of `BTop(n)`. -/
theorem map_base {M N : TopMfld n} {k m : SimplexCategoryᵒᵖ}
    (φ : C(SimplexCategory.toTop₀.obj k.unop, M ⟶ N)) (θ : k ⟶ m)
    (x : ((tangentClassifier n).obj M).obj.left.obj m) : (mapAt φ θ x).base = x.base :=
  rfl

/-- A simplex of embeddings acts on the simplices over its faces by the embeddings there. -/
theorem map_emb {M N : TopMfld n} {k m : SimplexCategoryᵒᵖ}
    (φ : C(SimplexCategory.toTop₀.obj k.unop, M ⟶ N)) (θ : k ⟶ m)
    (x : ((tangentClassifier n).obj M).obj.left.obj m) (i t) :
    (mapAt φ θ x).emb i t = x.emb i t ≫ φ (SimplexCategory.toTop₀.map θ.unop t) :=
  rfl

/-- On the line, translation followed by negation takes `0` to `-1`. -/
theorem map_line (x : ((tangentClassifier 1).obj (euclidean 1)).obj.left _⦋0⦌)
    (hx : x.emb 0 default = transl 1) :
    (show EuclideanSpace ℝ (Fin 1) from
      (mapAt (ContinuousMap.const _ neg) (𝟙 (op ⦋0⦌)) x).emb 0 default 0) 0 = -1 := by
  change (show EuclideanSpace ℝ (Fin 1) from (x.emb 0 default ≫ neg) 0) 0 = -1
  rw [hx]
  change (-((0 : EuclideanSpace ℝ (Fin 1)) + EuclideanSpace.single 0 1) :
    EuclideanSpace ℝ (Fin 1)) (0 : Fin 1) = -1
  simp

/-- A path of translations carries the identity of the line to a moving embedding. -/
theorem exists_map_moving : ∃ (φ : C(SimplexCategory.toTop₀.obj ⦋1⦌, euclidean 1 ⟶ euclidean 1))
    (x : ((tangentClassifier 1).obj (euclidean 1)).obj.left _⦋1⦌) (s t : _),
    (mapAt φ (𝟙 (op ⦋1⦌)) x).emb 0 s ≠ (mapAt φ (𝟙 (op ⦋1⦌)) x).emb 0 t := by
  refine ⟨⟨fun t ↦ transl ((show stdSimplex ℝ (Fin 2) from t).1 1),
      continuous_transl.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)⟩,
    ⟨(constChain 1 ⦋1⦌, fun _ ↦ ContinuousMap.const _ (𝟙 _)),
      fun _ _ _ ↦ Category.id_comp _⟩,
    stdSimplex.vertex (S := ℝ) (X := Fin 2) 0, stdSimplex.vertex (S := ℝ) (X := Fin 2) 1, ?_⟩
  intro h
  have h' := congrArg (fun f : euclidean 1 ⟶ euclidean 1 ↦
    (show EuclideanSpace ℝ (Fin 1) from f 0) 0)
    ((map_emb _ _ _ _ _).symm.trans (h.trans (map_emb _ _ _ _ _)))
  erw [toTop₀_map_id_apply, toTop₀_map_id_apply] at h'
  change ((0 : EuclideanSpace ℝ (Fin 1)) +
      EuclideanSpace.single 0 ((Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1) :
        EuclideanSpace ℝ (Fin 1)) (0 : Fin 1) =
    ((0 : EuclideanSpace ℝ (Fin 1)) +
      EuclideanSpace.single 0 ((Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1) :
        EuclideanSpace ℝ (Fin 1)) (0 : Fin 1) at h'
  simp at h'

end TopMfld.TangentialSanity
