import Canon.AlgebraicTopology.SimplicialSet.Realization
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

universe u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace SSet.RealizationSanity

/-- Squares of the coordinates are unchanged by pushing forward along an injection. -/
theorem sum_sq_filter_of_injective {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (s : α → ℝ) :
    ∑ b, (∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), s a) ^ 2 = ∑ a, s a ^ 2 := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun a ↦ s a ^ 2)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases (Finset.univ.filter (fun a ↦ f a = b)).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp only [h, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · have hs : Finset.univ.filter (fun a' ↦ f a' = b) = {a} := by
      ext a'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ha ⊢
      exact ⟨fun h' ↦ hf (h'.trans ha.symm), fun h' ↦ h' ▸ ha⟩
    simp only [hs, Finset.sum_singleton]

/-- `u ↦ Σₖ uₖ²` on the topological simplex `Δ^n`. -/
noncomputable def sumSq (n : SimplexCategory) : SimplexCategory.toTop.{0}.obj n ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨fun u ↦ ∑ k, ((ULift.down u : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
      _ → ℝ) k ^ 2,
    continuous_finsetSum _ fun k _ ↦ by
      refine Continuous.pow ?_ 2
      exact (continuous_apply k).comp (continuous_subtype_val.comp continuous_uliftDown)⟩

/-- `u ↦ Σₖ uₖ²` is unchanged by a face map of the semi-simplex category: pushing forward along
an injection only relabels the coordinates. -/
theorem sumSq_map {i j : SemiSimplexCategory} (g : i ⟶ j)
    (u : SimplexCategory.toTop.{0}.obj (SemiSimplexCategory.toSimplexCategory.obj i)) :
    sumSq (SemiSimplexCategory.toSimplexCategory.obj j)
        (SimplexCategory.toTop.{0}.map (SemiSimplexCategory.toSimplexCategory.map g) u) =
      sumSq (SemiSimplexCategory.toSimplexCategory.obj i) u := by
  have hg : Function.Injective (SemiSimplexCategory.toSimplexCategory.map g).toOrderHom :=
    SimplexCategory.mono_iff_injective.1 inferInstance
  change ∑ k, (FunOnFinite.linearMap ℝ ℝ (SemiSimplexCategory.toSimplexCategory.map g).toOrderHom
    (ULift.down u).1 k) ^ 2 = _
  simp only [FunOnFinite.linearMap_apply_apply]
  exact sum_sq_filter_of_injective _ hg _

/-- The bifunctor whose coend is the thick realization of `Y`. -/
noncomputable abbrev thickBifunctor (Y : SSet.{0}) :=
  (realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj
    (SemiSimplexCategory.toSimplexCategory.op ⋙ Y ⋙ TopCat.discrete)

/-- The face-invariant function `‖Y‖ → ℝ`, `[x, u] ↦ Σₖ uₖ²`. -/
noncomputable def thickSumSq (Y : SSet.{0}) : SSet.thickRealization.obj Y ⟶ TopCat.of ℝ :=
  coend.desc (F := thickBifunctor Y)
    (fun j ↦ CartesianMonoidalCategory.snd _ _ ≫
      sumSq (SemiSimplexCategory.toSimplexCategory.obj j))
    (fun _ _ g ↦ by ext p; exact (sumSq_map g p.2).symm)

/-- Characterisation: `λ(x, u) = (y, f_* u)` for every Eilenberg–Zilber decomposition `x = f^* y`
(`f` epi, `y` nondegenerate), not only the chosen one.
Catalogue: ht-con-normalization-maps-and-on-x. -/
theorem normalizeDegeneracy_eq {K : SSet.{u}} {n m : ℕ} (x : K _⦋n⦌)
    (u : _root_.stdSimplex ℝ (Fin (n + 1))) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (y : K.nonDegenerate m)
    (hy : x = K.map f.op y) :
    SimplexPoint.normalizeDegeneracy ⟨n, x, u⟩ =
      ⟨m, y.1, _root_.stdSimplex.map f.toOrderHom u⟩ := by
  have key : ∀ (m' : ℕ) (f' : ⦋n⦌ ⟶ ⦋m'⦌) (_ : Epi f') (y' : K.nonDegenerate m'),
      x = K.map f'.op y' → (⟨m', y'.1, _root_.stdSimplex.map f'.toOrderHom u⟩ :
        K.SimplexPoint) = ⟨m, y.1, _root_.stdSimplex.map f.toOrderHom u⟩ := by
    intro m' f' hf' y' hy'
    have hm := (K.unique_nonDegenerate_dim x f' y' hy' f y hy).symm
    subst hm
    have hy'' := (K.unique_nonDegenerate_simplex x f' y' hy' f y hy).symm
    subst hy''
    have hf'' := (K.unique_nonDegenerate_map x f' y hy' f y hy).symm
    subst hf''
    rfl
  have h := K.exists_nonDegenerate x
  exact key _ _ h.choose_spec.choose_spec.choose _ h.choose_spec.choose_spec.choose_spec.choose_spec

/-- The support of a vertex is a single coordinate. -/
theorem filter_vertex_ne_zero {n : ℕ} (i : Fin (n + 1)) :
    (Finset.univ.filter fun j ↦ (_root_.stdSimplex.vertex (S := ℝ) i) j ≠ 0) = {i} := by
  ext j
  by_cases h : j = i
  · subst h
    simp only [_root_.stdSimplex.vertex_coe, ne_eq, Finset.mem_filter, Finset.mem_univ,
      Pi.single_eq_same, one_ne_zero, not_false_eq_true, and_self, Finset.mem_singleton]
  · simp only [_root_.stdSimplex.vertex_coe, Pi.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, Decidable.not_not, Finset.mem_filter, Finset.mem_univ, h, and_false,
      Finset.mem_singleton]

/-- `ρ` computed from any description `t` of the support of `u` with `|t| = k + 1`:
`ρ(x, u) = (ι^* x, u ∘ ι)` for the order embedding `ι : ⦋k⦌ ↪ ⦋n⦌` onto `t`. -/
theorem normalizeFace_eq_of_support {K : SSet.{u}} {n : ℕ} (x : K _⦋n⦌)
    (u : _root_.stdSimplex ℝ (Fin (n + 1))) (t : Finset (Fin (n + 1)))
    (ht : (Finset.univ.filter fun i ↦ u i ≠ 0) = t) (k : ℕ) (hk : t.card = k + 1) :
    SimplexPoint.normalizeFace (⟨n, x, u⟩ : K.SimplexPoint) =
      ⟨k, K.map (SimplexCategory.mkHom (t.orderEmbOfFin hk).toOrderHom).op x,
        ⟨fun j ↦ u (t.orderEmbOfFin hk j), fun _ ↦ _root_.stdSimplex.zero_le _ _, by
          subst ht
          change ∑ j, u (((Finset.univ.filter fun i ↦ u i ≠ 0).orderEmbOfFin hk).toEmbedding j) = 1
          rw [← Finset.sum_map Finset.univ _ (fun i ↦ u i), Finset.map_orderEmbOfFin_univ,
            Finset.sum_filter_ne_zero, _root_.stdSimplex.sum_eq_one]⟩⟩ := by
  subst ht
  obtain rfl : k = (Finset.univ.filter fun i ↦ u i ≠ 0).card - 1 := by omega
  rfl

/-- The face `δᵢ : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ` of the semi-simplex category. -/
noncomputable abbrev semiδ (i : Fin 2) : (⦋0⦌ₛ : SemiSimplexCategory) ⟶ ⦋1⦌ₛ :=
  @SemiSimplexCategory.homOfMono ⦋0⦌ₛ ⦋1⦌ₛ (SimplexCategory.δ i)
    (inferInstanceAs (Mono (SimplexCategory.δ (n := 0) i)))

/-- The face `semiδ i` of the semi-simplex category is the coface `δᵢ` of the simplex category. -/
theorem toSimplexCategory_map_semiδ (i : Fin 2) :
    SemiSimplexCategory.toSimplexCategory.map (semiδ i) = SimplexCategory.δ i :=
  @SemiSimplexCategory.toSimplexCategory_map_homOfMono ⦋0⦌ₛ ⦋1⦌ₛ _
    (inferInstanceAs (Mono (SimplexCategory.δ (n := 0) i)))

/-- Every point `(x, u)` with `x` a `0`-simplex is nondegenerate, since `Δ⁰` has no
boundary.
Catalogue: ht-def-nondegenerate-point-of-x. -/
theorem isNondegenerate_zero {K : SSet.{u}} (x : K _⦋0⦌) (u : _root_.stdSimplex ℝ (Fin 1)) :
    SimplexPoint.IsNondegenerate (⟨0, x, u⟩ : K.SimplexPoint) := by
  refine ⟨by rw [SSet.nondegenerate_zero]; exact Set.mem_univ _, fun i ↦ ?_⟩
  have h := _root_.stdSimplex.sum_eq_one u
  rw [Fin.sum_univ_one] at h
  exact lt_of_lt_of_eq one_pos (h.symm.trans (congrArg u (Fin.fin_one_eq_zero i).symm))

/-- Non-instance: a point on the boundary of `Δ¹` (a vertex) is never nondegenerate, whatever
the simplex.
Catalogue: ht-def-nondegenerate-point-of-x. -/
theorem not_isNondegenerate_vertex {K : SSet.{u}} (x : K _⦋1⦌) :
    ¬ SimplexPoint.IsNondegenerate (⟨1, x, _root_.stdSimplex.vertex 0⟩ : K.SimplexPoint) :=
  fun h ↦ by
    simpa only [Nat.reduceAdd, Fin.isValue, _root_.stdSimplex.vertex_coe, ne_eq,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
      lt_self_iff_false] using h.2 1

/-- Non-instance: over a degenerate simplex `s₀ y` no point is nondegenerate, even an interior one.
Catalogue: ht-def-nondegenerate-point-of-x. -/
theorem not_isNondegenerate_σ {K : SSet.{u}} (y : K _⦋0⦌) (u : _root_.stdSimplex ℝ (Fin 2)) :
    ¬ SimplexPoint.IsNondegenerate (⟨1, K.σ 0 y, u⟩ : K.SimplexPoint) :=
  fun h ↦ h.1 (K.σ_mem_degenerate 0 y)

/-- Characterisation: `λ` fixes every point over a nondegenerate simplex.
Catalogue: ht-con-normalization-maps-and-on-x. -/
theorem normalizeDegeneracy_of_mem_nonDegenerate {K : SSet.{u}} {n : ℕ} (x : K _⦋n⦌)
    (hx : x ∈ K.nonDegenerate n) (u : _root_.stdSimplex ℝ (Fin (n + 1))) :
    SimplexPoint.normalizeDegeneracy ⟨n, x, u⟩ = ⟨n, x, u⟩ := by
  rw [normalizeDegeneracy_eq x u (𝟙 _) ⟨x, hx⟩ (by simp)]
  simp only [id_toOrderHom, OrderHom.id_coe, _root_.stdSimplex.map_id_apply]

/-- Characterisation: `λ(s₀ y, u) = (y, ∗)` for a `0`-simplex `y`: the degeneracy is removed and
`u` is pushed to `Δ⁰`.
Catalogue: ht-con-normalization-maps-and-on-x. -/
theorem normalizeDegeneracy_σ {K : SSet.{u}} (y : K _⦋0⦌) (u : _root_.stdSimplex ℝ (Fin 2)) :
    SimplexPoint.normalizeDegeneracy (⟨1, K.σ 0 y, u⟩ : K.SimplexPoint) = ⟨0, y, default⟩ := by
  rw [normalizeDegeneracy_eq (K.σ 0 y) u (SimplexCategory.σ 0)
    ⟨y, by rw [SSet.nondegenerate_zero]; exact Set.mem_univ _⟩ rfl]
  exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _)))

/-- Characterisation: `ρ` sends a point at a vertex of `Δⁿ` to a `0`-dimensional point.
Catalogue: ht-con-normalization-maps-and-on-x. -/
theorem normalizeFace_vertex_fst {K : SSet.{u}} {n : ℕ} (x : K _⦋n⦌) (i : Fin (n + 1)) :
    (SimplexPoint.normalizeFace (⟨n, x, _root_.stdSimplex.vertex i⟩ : K.SimplexPoint)).1 = 0 := by
  simp only [SimplexPoint.normalizeFace, filter_vertex_ne_zero, Finset.card_singleton]

/-- Characterisation: `ρ` keeps the dimension of a point in the interior of `Δⁿ`.
Catalogue: ht-con-normalization-maps-and-on-x. -/
theorem normalizeFace_interior_fst {K : SSet.{u}} {n : ℕ} (x : K _⦋n⦌)
    (u : _root_.stdSimplex ℝ (Fin (n + 1))) (hu : ∀ i, 0 < u i) :
    (SimplexPoint.normalizeFace (⟨n, x, u⟩ : K.SimplexPoint)).1 = n := by
  have : (Finset.univ.filter fun i ↦ u i ≠ 0) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ (hu i).ne'
  simp only [SimplexPoint.normalizeFace, this, Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- Characterisation: the point `ρ(x, u)` always lies in the interior of its simplex.
Catalogue: ht-con-normalization-maps-and-on-x. -/
theorem normalizeFace_pos {K : SSet.{u}} {n : ℕ} (x : K _⦋n⦌)
    (u : _root_.stdSimplex ℝ (Fin (n + 1)))
    (j : Fin ((SimplexPoint.normalizeFace (⟨n, x, u⟩ : K.SimplexPoint)).1 + 1)) :
    0 < (SimplexPoint.normalizeFace (⟨n, x, u⟩ : K.SimplexPoint)).2.2 j := by
  have key : ∀ (k : ℕ) (h : (Finset.univ.filter fun i ↦ u i ≠ 0).card = k) (j : Fin k),
      0 < u ((Finset.univ.filter fun i ↦ u i ≠ 0).orderEmbOfFin h j) := fun k h j ↦
    lt_of_le_of_ne (_root_.stdSimplex.zero_le _ _)
      (Ne.symm (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ h j)).2)
  exact key _ _ j

/-- Characterisation: `ρ(x, vᵢ) = (x ∘ i, ∗)` for the vertex `vᵢ` of `Δⁿ`: the simplex is the
`i`-th vertex `K.map (const ⦋0⦌ ⦋n⦌ i).op x` of `x`, the point that of `Δ⁰`.
Catalogue: ht-con-normalization-maps-and-on-x. -/
theorem normalizeFace_vertex {K : SSet.{u}} {n : ℕ} (x : K _⦋n⦌) (i : Fin (n + 1)) :
    SimplexPoint.normalizeFace (⟨n, x, _root_.stdSimplex.vertex i⟩ : K.SimplexPoint) =
      ⟨0, K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x, default⟩ := by
  rw [normalizeFace_eq_of_support x _ {i} (filter_vertex_ne_zero i) 0 (Finset.card_singleton i)]
  have hι : SimplexCategory.mkHom (({i} : Finset (Fin (n + 1))).orderEmbOfFin
      (Finset.card_singleton i)).toOrderHom = SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by
    ext j
    simp only [SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
      SimplexCategory.const_apply]
    exact congrArg Fin.val (Finset.orderEmbOfFin_singleton i j)
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Subsingleton.elim _ _)))
  change K.map _ x = K.map _ x
  rw [hι]

/-- Characterisation: `ρ` fixes every point `(x, u)` with `u` in the interior of `Δⁿ`, simplex
and coordinates alike.
Catalogue: ht-con-normalization-maps-and-on-x. -/
theorem normalizeFace_of_pos {K : SSet.{u}} {n : ℕ} (x : K _⦋n⦌)
    (u : _root_.stdSimplex ℝ (Fin (n + 1))) (hu : ∀ i, 0 < u i) :
    SimplexPoint.normalizeFace (⟨n, x, u⟩ : K.SimplexPoint) = ⟨n, x, u⟩ := by
  have ht : (Finset.univ.filter fun i ↦ u i ≠ 0) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ (hu i).ne'
  have hk : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by
    rw [Finset.card_univ, Fintype.card_fin]
  have he : ∀ j, Finset.univ.orderEmbOfFin hk j = j := fun j ↦
    (congrFun (Finset.orderEmbOfFin_unique hk (fun _ ↦ Finset.mem_univ _) strictMono_id) j).symm
  rw [normalizeFace_eq_of_support x u _ ht n hk]
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Subtype.ext (funext fun j ↦ congrArg u (he j)))))
  have : SimplexCategory.mkHom (Finset.univ.orderEmbOfFin hk).toOrderHom = 𝟙 ⦋n⦌ := by
    ext j : 3
    exact he j
  change K.map _ x = x
  rw [this, op_id, Functor.map_id_apply]

/-- For `X` a point, `ΓX` is a point.
Catalogue: ht-con-geometric-realization. -/
theorem singularRealization_punit :
    Subsingleton (TopCat.singularRealization.obj (TopCat.of PUnit.{1})) ∧
      Nonempty (TopCat.singularRealization.obj (TopCat.of PUnit.{1})) := by
  have hT : IsTerminal (TopCat.toSSet.obj (TopCat.of PUnit.{1})) :=
    IsTerminal.ofUniqueHom (fun Y ↦ sSetTopAdj.homEquiv Y _ (TopCat.isTerminalPUnit.from _))
      (fun Y _ ↦ (sSetTopAdj.homEquiv Y _).symm.injective (TopCat.isTerminalPUnit.hom_ext _ _))
  let h := TopCat.homeoOfIso (SSet.toTop.mapIso (hT.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀))
  exact ⟨h.toEquiv.subsingleton, ⟨h.symm default⟩⟩

/-- Degenerate case: `Γ∅ = ∅` (the counit `ΓX ⟶ X` has empty target).
Catalogue: ht-con-geometric-realization. -/
theorem singularRealization_pempty :
    IsEmpty (TopCat.singularRealization.obj (TopCat.of PEmpty.{1})) :=
  ⟨fun x ↦ PEmpty.elim ((sSetTopAdj.counit.app (TopCat.of PEmpty.{1})) x)⟩

/-- Characterisation: `Y_Δ` has the face maps of `Y`: a `1`-simplex of `Y` with distinct faces
`d₀ x ≠ d₁ x` is a `1`-simplex of `Y_Δ` with distinct faces.
Catalogue: ht-con-the-complex-y-underlying-a-simplicial-set. -/
theorem deltaSet_faces_ne (Y : SSet.{u}) (x : Y _⦋1⦌) (h : Y.δ 0 x ≠ Y.δ 1 x) :
    ∃ z : Y.deltaSet.obj (op ⦋1⦌ₛ),
      Y.deltaSet.map (semiδ 0).op z ≠ Y.deltaSet.map (semiδ 1).op z := by
  refine ⟨x, fun h' ↦ h ?_⟩
  change Y.map (SemiSimplexCategory.toSimplexCategory.map (semiδ 0)).op x =
    Y.map (SemiSimplexCategory.toSimplexCategory.map (semiδ 1)).op x at h'
  rw [toSimplexCategory_map_semiδ, toSimplexCategory_map_semiδ] at h'
  exact h'

/-- Characterisation: `Y_Δ` keeps the degenerate simplices of `Y`: a simplicial set with a vertex
has simplices of `Y_Δ` in every degree.
Catalogue: ht-con-the-complex-y-underlying-a-simplicial-set. -/
theorem deltaSet_nonempty (Y : SSet.{u}) (y : Y _⦋0⦌) (n : ℕ) :
    Nonempty (Y.deltaSet.obj (op ⦋n⦌ₛ)) :=
  ⟨Y.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op y⟩

/-- Degenerate case: the thick realization of a simplicial set with no simplices is empty.
Catalogue: ht-def-thick-geometric-realization. -/
theorem thickRealization_isEmpty (Y : SSet.{0}) (hY : ∀ n : SimplexCategoryᵒᵖ, IsEmpty (Y.obj n)) :
    IsEmpty (SSet.thickRealization.obj Y) := by
  refine ⟨fun x ↦ ?_⟩
  have hE (j : SemiSimplexCategory) : IsEmpty ((thickBifunctor Y).obj (op j) |>.obj j) :=
    ⟨fun p ↦ @IsEmpty.false _ (hY (op (SemiSimplexCategory.toSimplexCategory.obj j))) p.1⟩
  let f := coend.desc (F := thickBifunctor Y) (X := TopCat.of PEmpty)
    (fun j ↦ TopCat.ofHom (X := ((thickBifunctor Y).obj (op j) |>.obj j))
      ⟨fun p ↦ (hE j).elim p, continuous_of_const fun p ↦ (hE j).elim p⟩)
    (fun _ _ _ ↦ by ext p; exact Subsingleton.elim _ _)
  exact PEmpty.elim (f x)

/-- Non-instance: the thick realization of a simplicial set with a vertex `y` is never a point
(in contrast with `|Δ[0]| = ∗`): the points `[s₀ y, (1, 0)]` and `[s₀ y, (½, ½)]` stay distinct,
since no degeneracy identification is made.
Catalogue: ht-def-thick-geometric-realization. -/
theorem thickRealization_not_subsingleton (Y : SSet.{0}) (y : Y _⦋0⦌) :
    ¬ Subsingleton (SSet.thickRealization.obj Y) := by
  intro h
  let F := thickBifunctor Y
  let j : SemiSimplexCategory := ⦋1⦌ₛ
  let v : _root_.stdSimplex ℝ (Fin 2) := _root_.stdSimplex.vertex 0
  let m : _root_.stdSimplex ℝ (Fin 2) := ⟨![1 / 2, 1 / 2], fun i ↦ by fin_cases i <;> norm_num,
    by
      simp only [one_div, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num⟩
  have key (u : _root_.stdSimplex ℝ (Fin 2)) :
      thickSumSq Y (coend.ι F j ((Y.σ 0 y, ULift.up u) : Y _⦋1⦌ × ULift _)) =
        ∑ k, (u : Fin 2 → ℝ) k ^ 2 :=
    ConcreteCategory.congr_hom (coend.ι_desc (F := F) _ _ j) _
  have := (key v).symm.trans ((congrArg (thickSumSq Y) (h.elim _ _)).trans (key m))
  simp only [Fin.isValue, _root_.stdSimplex.vertex_coe, Fin.sum_univ_two, Pi.single_eq_same,
    one_pow, ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Pi.single_eq_of_ne, OfNat.ofNat_ne_zero, zero_pow, add_zero, one_div, v, m] at this
  have h2 : (1 : ℝ) = 2⁻¹ ^ 2 + 2⁻¹ ^ 2 := this
  norm_num at h2

end SSet.RealizationSanity
