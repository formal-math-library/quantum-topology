import Canon.Geometry.Manifold.StructuredManifold.FamilySite
import Canon.Geometry.Manifold.StructuredManifold.Submersion.Sanity
import Canon.Lemmas.Manifold.StructuredFamilyManifolds

/-!
# Tests for the site of families of structured manifolds

Where the base change of the target exists, a square is a fiberwise open embedding exactly when the
induced map into it is an open embedding; over an identity of bases this says that the map of total
spaces is an open embedding over the base, while the base change of a product projection is one
though its map of total spaces is no open embedding. The plane over the point and over the line
are families, the exchange of the coordinates is a morphism, and the map of the plane to itself
with constant value is none. The line is covered by two proper rays. An empty total space is covered by the empty family, so that the
bases of a cover need not cover, and a family with a point is not.
-/

namespace Manifold

namespace StructuredSite

namespace FamilySiteTest

open CategoryTheory Limits TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

variable {S : StructuredSite}

/-- The source's wording: with a base change `P` of the target, the square is a fiberwise open
embedding exactly when the induced map `M ⟶ P` is an open embedding. -/
theorem isFiberwiseOpenEmbedding_iff {M U N V P : S.Obj} {p : M ⟶ U} {q : N ⟶ V} {f : M ⟶ N}
    {g : U ⟶ V} {g' : P ⟶ N} {q' : P ⟶ U} (h : IsPullback g' q' q g) (w : f ≫ q = p ≫ g) :
    S.IsFiberwiseOpenEmbedding p q f g ↔
      IsStructuredOpenEmbedding S.reduction (h.lift f p w) := by
  constructor
  · intro hf
    obtain ⟨Q, a, b, ha, hat, has, huniv⟩ := hf.2 q' g' h.w
    obtain ⟨u, hua, hub⟩ := huniv (h.lift f p w) (𝟙 M)
      (by rw [h.lift_snd, Category.id_comp]) (by rw [h.lift_fst, Category.id_comp])
    have hb : b ≫ h.lift f p w = a :=
      h.hom_ext (by rw [Category.assoc, h.lift_fst, has]) (by rw [Category.assoc, h.lift_snd, hat])
    have := openEmbedding_mono ha
    have : IsIso u := ⟨b, hub, by rw [← cancel_mono a, Category.assoc, hua, hb, Category.id_comp]⟩
    rw [← hua]
    exact openEmbedding_comp (openEmbedding_of_isPullback
      (IsPullback.of_horiz_isIso (fst := u) (snd := u) (f := 𝟙 Q) (g := 𝟙 Q) ⟨rfl⟩)
      (openEmbedding_id Q)) ha
  · intro ho
    refine ⟨w, fun T t s hts => ?_⟩
    obtain ⟨Q, a, b, ha, hpb, -⟩ := exists_isPullback_openEmbedding ho (h.lift s t hts)
    have ht := congrArg (fun k => CategoryStruct.comp k q') hpb.w
    have hs := congrArg (fun k => CategoryStruct.comp k g') hpb.w
    simp only [Category.assoc, h.lift_fst, h.lift_snd] at ht hs
    refine ⟨Q, a, b, ha, ht.symm, hs.symm, fun Z z x hzt hzs => ?_⟩
    have e : x ≫ h.lift f p w = z ≫ h.lift s t hts :=
      h.hom_ext (by rw [Category.assoc, Category.assoc, h.lift_fst, h.lift_fst, hzs])
        (by rw [Category.assoc, Category.assoc, h.lift_snd, h.lift_snd, hzt])
    exact ⟨hpb.lift x z e, hpb.lift_snd _ _ _, hpb.lift_fst _ _ _⟩

/-- Over an identity of bases: the map of total spaces is an open embedding over the base. -/
theorem isFiberwiseOpenEmbedding_id_iff {M N U : S.Obj} {p : M ⟶ U} {q : N ⟶ U} {f : M ⟶ N} :
    S.IsFiberwiseOpenEmbedding p q f (𝟙 U) ↔
      f ≫ q = p ∧ IsStructuredOpenEmbedding S.reduction f :=
  ⟨fun h => ⟨h.1.trans (Category.comp_id p), h.openEmbedding_of_id⟩,
    fun h => isFiberwiseOpenEmbedding_of_openEmbedding h.1 h.2⟩

/-- A commuting square in which the map of total spaces is not injective over the identity is no
fiberwise open embedding. -/
theorem not_isFiberwiseOpenEmbedding_const :
    ¬ manifolds.IsFiberwiseOpenEmbedding planeToPoint planeToPoint
      (ContMDiffMap.const (planePoint 0 0) : planeMan ⟶ planeMan) (𝟙 point) := fun h => by
  have := h.openEmbedding_of_id.2.1.injective
    (a₁ := planePoint 0 0) (a₂ := planePoint 1 0) rfl
  have e := congrArg (planeCoord 0) this
  rw [planeCoord_planePoint_zero, planeCoord_planePoint_zero] at e
  exact zero_ne_one e

/-- The exchange of the coordinates of the plane is a morphism of families over the point. -/
theorem isFiberwiseOpenEmbedding_planeSwap :
    manifolds.IsFiberwiseOpenEmbedding planePointFamily.proj planePointFamily.proj planeSwapHom
      (𝟙 point) :=
  isFiberwiseOpenEmbedding_of_openEmbedding (isTerminalPoint.hom_ext _ _)
    isOpenEmbedding_planeSwapHom

/-- A point of the line, as a square from the point over itself to the line over itself: the base
change of the line along the point is the point, so this is a fiberwise open embedding, although
the map of total spaces is no open embedding. -/
theorem isFiberwiseOpenEmbedding_point :
    manifolds.IsFiberwiseOpenEmbedding (𝟙 point) (𝟙 line) (pt (linePoint 0)) (pt (linePoint 0)) ∧
      ¬ IsStructuredOpenEmbedding manifolds.reduction
        (X := point) (Y := line) (pt (linePoint 0)) := by
  have hpb : @IsPullback manifolds.Obj _ point line point line (pt (linePoint 0)) (𝟙 point)
      (𝟙 line) (pt (linePoint 0)) :=
    @IsPullback.of_vert_isIso manifolds.Obj _ point line point line _ _ _ _ (IsIso.id _) (IsIso.id _)
      ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩
  refine ⟨(isFiberwiseOpenEmbedding_iff hpb hpb.w).2 ?_, fun h => ?_⟩
  · rw [show hpb.lift (pt (linePoint 0)) (𝟙 point) hpb.w = 𝟙 _ from
      hpb.hom_ext ((hpb.lift_fst _ _ _).trans (Category.id_comp _).symm)
        ((hpb.lift_snd _ _ _).trans (Category.id_comp _).symm)]
    exact openEmbedding_id (S := manifolds) point
  · have hopen : IsOpen (Set.range (fun _ : point => linePoint 0)) := h.2.1.isOpen_range
    rw [Set.range_const] at hopen
    have hpre := hopen.preimage (contMDiff_linePoint.continuous)
    rw [show linePoint ⁻¹' {linePoint 0} = ({0} : Set ℝ) from Set.ext fun t =>
      ⟨fun ht => (lineCoord_linePoint t).symm.trans ((congrArg lineCoord ht).trans
        (lineCoord_linePoint 0)), fun ht => congrArg linePoint ht⟩] at hpre
    exact not_isOpen_singleton (0 : ℝ) hpre

/-- The exchange of the coordinates is a morphism of the plane family other than the identity. -/
theorem exists_hom_ne_id :
    ∃ φ : FEmb.Hom planePointFamily planePointFamily, φ.total ≠ 𝟙 _ := by
  refine ⟨⟨planeSwapHom, 𝟙 point, isFiberwiseOpenEmbedding_planeSwap⟩, fun h => ?_⟩
  have e := congrArg (fun k : planeMan ⟶ planeMan => planeCoord 0 (k (planePoint 0 1))) h
  have h1 : planeCoord 0 (planeSwapHom (planePoint 0 1)) = planeCoord 1 (planePoint 0 1) := by
    simp [planeCoord_planeSwapHom]
  change planeCoord 0 (planeSwapHom (planePoint 0 1)) = planeCoord 0 (planePoint 0 1) at e
  rw [h1, planeCoord_planePoint_zero, planeCoord_planePoint_one] at e
  exact one_ne_zero e

/-- Morphisms over the identity of the base are injective on the total spaces: a commuting
square is not enough. -/
theorem injective_of_base_eq_id {d : ℕ} {X : S.FEmb d} (φ : X ⟶ X) (h : φ.base = 𝟙 _) :
    Function.Injective (S.reduction.map φ.total) := by
  have h' := φ.isFiberwiseOpenEmbedding
  rw [h] at h'
  exact h'.openEmbedding_of_id.2.1.injective

/-- Example: the plane over the point and over the line are families, of dimensions two and
one, and so is the product of a manifold with a cartesian space. -/
theorem exists_families :
    (∃ X : manifolds.FEmb 2, X.total = planeMan ∧ X.base = point) ∧
      (∃ X : manifolds.FEmb 1, X.total = planeMan ∧ X.base = line) ∧
      (FEmb.trivial manifolds (d := 1) line rfl lineCart).base = line :=
  ⟨⟨planePointFamily, rfl, rfl⟩, ⟨planeLineFamily, rfl, rfl⟩, rfl⟩

/-- Value: at a point of the total space, a family of `FEmb_d` raises the dimension by `d`. -/
theorem dim_total_eq {d : ℕ} (X : S.FEmb d) (x : S.reduction.obj X.total) :
    (S.reduction.obj X.total).dim = d + (S.reduction.obj X.base).dim :=
  StructuredSubmersionTest.dim_eq_add S X.isSubmersion x

/-- Non-example: the plane over the point belongs to `FEmb_d` only for `d = 2` and the plane over
the line only for `d = 1`. -/
theorem planeMan_dim_fibre :
    (∀ {d : ℕ} (X : manifolds.FEmb d), X.total = planeMan → X.base = point → d = 2) ∧
      (∀ {d : ℕ} (X : manifolds.FEmb d), X.total = planeMan → X.base = line → d = 1) := by
  refine ⟨fun {d} X ht hb => ?_, fun {d} X ht hb => ?_⟩
  all_goals
    have x : manifolds.reduction.obj X.total := by rw [ht]; exact planePoint 0 0
    have h := dim_total_eq X x
    rw [ht, hb] at h
  · have h' : (2 : ℕ) = d + 0 := h
    omega
  · have h' : (2 : ℕ) = d + 1 := h
    omega

/-- The base of a family is a cartesian space, so it has a point. -/
theorem nonempty_base {d : ℕ} (X : S.FEmb d) : Nonempty (S.reduction.obj X.base) := by
  obtain ⟨n, ⟨e⟩⟩ := (S.cartesian_iff X.base).1 X.cartesian_base
  exact ⟨e.symm 0⟩

/-- The identity of a family covers it. -/
theorem singleton_id_mem_precoverage {d : ℕ} (X : S.FEmb d) :
    Presieve.singleton (𝟙 X) ∈ (FEmb.precoverage S d).coverings X :=
  ⟨fun _ _ hR => by cases hR; exact ⟨openEmbedding_id _, openEmbedding_id _⟩,
    fun x => ⟨X, 𝟙 X, Presieve.singleton.mk, x, map_id_apply x⟩⟩

/-- The empty family covers exactly the families with empty total space, whatever their base. -/
theorem bot_mem_precoverage_iff {d : ℕ} (X : S.FEmb d) :
    (⊥ : Presieve X) ∈ (FEmb.precoverage S d).coverings X ↔ IsEmpty (S.reduction.obj X.total) :=
  ⟨fun h => ⟨fun x => (h.2 x).choose_spec.choose_spec.1.elim⟩,
    fun h => ⟨fun _ _ hR => hR.elim, fun x => isEmptyElim x⟩⟩

/-- The empty manifold over the line is a family covered by no morphism at all, so the bases of a
cover need not cover; the plane over the point is not covered by none. -/
theorem exists_cover_bases_not_cover :
    (∃ X : manifolds.FEmb 1, X.base = line ∧
        (⊥ : Presieve X) ∈ (FEmb.precoverage manifolds 1).coverings X) ∧
      (⊥ : Presieve planePointFamily) ∉
        (FEmb.precoverage manifolds 2).coverings planePointFamily := by
  constructor
  · have : IsEmpty (subObj line ⊥) := ⟨fun x => (subDiffeo line ⊥ x).2.elim⟩
    refine ⟨⟨subObj line ⊥, line, subIncl line ⊥, fun x => isEmptyElim (α := subObj line ⊥) x,
      lineCart.property⟩, rfl, ?_⟩
    exact (bot_mem_precoverage_iff _).2 this
  · rw [bot_mem_precoverage_iff]
    exact fun h => h.false (planePoint 0 0)

/-- The open ray of the line below `1`, and the one above `0`. -/
def ray (b : Bool) : Opens line :=
  if b then ⟨lineCoord ⁻¹' Set.Iio 1, isOpen_Iio.preimage contMDiff_lineCoord.continuous⟩
  else ⟨lineCoord ⁻¹' Set.Ioi 0, isOpen_Ioi.preimage contMDiff_lineCoord.continuous⟩

/-- The inclusion of the trivial family of a ray into that of the line. -/
def rayIncl (b : Bool) : FEmb.trivial manifolds (d := 1) (subObj line (ray b)) rfl pointCart ⟶
    FEmb.trivial manifolds (d := 1) line rfl pointCart :=
  FEmb.trivialHom (prod.map (manifolds.embedding.map (subIncl line (ray b))) (𝟙 _))
    ((prod.map_snd _ _).trans (Category.comp_id _))
    (openEmbedding_prod_map_id
      (openEmbedding_embedding_map (subIncl_isOpenEmbedding line (ray b))) _)

/-- Example: the line over the point is covered by its two rays `t < 1` and `t > 0`, neither of
which is all of it. -/
theorem rays_mem_precoverage :
    Presieve.ofArrows _ rayIncl ∈
        (FEmb.precoverage manifolds 1).coverings
          (FEmb.trivial manifolds (d := 1) line rfl pointCart) ∧
      ∀ b, ¬ Function.Surjective (manifolds.reduction.map (rayIncl b).total) := by
  let q : manifolds.reduction.obj (FEmb.trivial manifolds (d := 1) line rfl pointCart).total →
      line := fun x => manifolds.reduction.map
        (prod.fst : manifolds.embedding.obj line ⨯ pointCart.obj ⟶ manifolds.embedding.obj line) x
  have hA : ∀ b, IsStructuredOpenEmbedding manifolds.reduction
      (manifolds.embedding.map (subIncl line (ray b))) := fun b =>
    openEmbedding_embedding_map (subIncl_isOpenEmbedding line (ray b))
  have hrange : ∀ b x, x ∈ Set.range (manifolds.reduction.map (rayIncl b).total) ↔
      q x ∈ ray b := fun b x => by
    change x ∈ Set.range (manifolds.reduction.map
      (prod.map (manifolds.embedding.map (subIncl line (ray b))) (𝟙 pointCart.obj))) ↔ _
    rw [range_of_isPullback (isPullback_prod_map_id _ _) (hA b)]
    constructor
    · rintro ⟨y, hy⟩
      have e : subIncl line (ray b) y = q x := hy
      rw [← e]
      exact (subDiffeo line (ray b) y).2
    · exact fun h => mem_range_subIncl line (ray b) (x := q x) h
  refine ⟨⟨fun Y φ hφ => ?_, fun x => ?_⟩, fun b hb => ?_⟩
  · cases hφ with
    | mk b => exact ⟨(rayIncl b).isFiberwiseOpenEmbedding.openEmbedding_of_id,
        openEmbedding_id _⟩
  · refine ⟨_, _, .mk (decide (lineCoord (q x) < 1)), (hrange _ x).2 ?_⟩
    rcases lt_or_ge (lineCoord (q x)) 1 with h | h
    · rw [decide_eq_true h]; exact h
    · rw [decide_eq_false (not_lt.2 h)]
      exact (one_pos (α := ℝ)).trans_le h
  · let c : line := linePoint (if b then 2 else -1)
    let g : manifolds.embedding.obj line ⟶ pointCart.obj := isTerminalPoint.from _
    obtain ⟨y, hy⟩ := hb (manifolds.reduction.map (prod.lift (𝟙 _) g) c)
    have h1 := (hrange b _).1 ⟨y, hy⟩
    have e : q (manifolds.reduction.map (prod.lift (𝟙 _) g) c) = c :=
      congrArg (fun k : manifolds.embedding.obj line ⟶ manifolds.embedding.obj line =>
        manifolds.reduction.map k c) (prod.lift_fst (𝟙 _) g)
    rw [e] at h1
    cases b
    · have h2 : (0 : ℝ) < lineCoord (linePoint (-1)) := h1
      rw [lineCoord_linePoint] at h2
      linarith
    · have h2 : lineCoord (linePoint 2) < 1 := h1
      rw [lineCoord_linePoint] at h2
      linarith

/-- A member of a cover has an open embedding of bases: the base change of an empty family from
the line to a point is no cover, though its map of total spaces is one of empty manifolds. -/
theorem baseChange_not_mem_precoverage :
    Presieve.singleton (FEmb.trivialBaseChange (S := manifolds) (d := 1) (subObj line ⊥) rfl
        (U' := pointCart) (U := lineCart) (ObjectProperty.homMk (pt (linePoint 0)))) ∉
      (FEmb.precoverage manifolds 1).coverings
        (FEmb.trivial manifolds (d := 1) (subObj line ⊥) rfl lineCart) :=
  fun h => isFiberwiseOpenEmbedding_point.2 (h.1 _ Presieve.singleton.mk).2

end

end FamilySiteTest

end StructuredSite

end Manifold
