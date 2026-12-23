import Canon.Bordism.Higher.SpatialOperator
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.IntervalPair
import Canon.Lemmas.Bordism.Higher.SlidingInterval
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry

/-!
# Tests for the spatial operators on the spaces of embedded bordisms

* The fibre of `f^Δ M` over `s` is the fibre of `M` over `|f|(s)`, and the intervals of the
  image are the intervals reparametrised along `|f|`; the operator is the spatial structure map
  of the multi-simplicial space of embedded bordisms.
* The operators are functorial, they are the maps by which `Δ` acts on the levels of the
  multi-simplicial space of embedded bordisms, and they commute with the selection of
  intervals.
* The family of boxes of a family of intervals goes to the family of boxes of the
  reparametrised intervals, and the empty family to the empty family.
* The vertices of a `1`-simplex: over the sliding interval `[t, t + 1]`, the empty family has
  the intervals `[0, 1]` and `[1, 2]` at its two vertices, and the family of boxes has the
  fibres `(0, 1)` and `(1, 2)`.
* The operators keep every interval and the whole manifold: the image of the family of boxes of
  the constant pair `[0, 1] ≤ [2, 3]` still has the second interval `[2, 3]`, and its fibres are
  still the whole box `(0, 3)`.
-/

namespace HigherBord

namespace SpatialOperatorSanity

open CategoryTheory Opposite Simplicial

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-! ### The fibres and the intervals -/

/-- The family `f^Δ M` consists of the points `(v, t, s)` with `(v, t, |f|(s))` in `M`. -/
theorem mem_spatialOperator (f : Fin (m + 1) →o Fin (l + 1)) (σ : PBordSimplex r n d k l)
    (x : Total r d m) :
    x ∈ (σ.spatialOperator f).M ↔ (x.1, x.2.1, ExtSimplex.map f x.2.2) ∈ σ.M :=
  Iff.rfl

/-- The fibre of `f^Δ M` over a point `s` is the fibre of `M` over `|f|(s)`. -/
theorem fibre_spatialOperator (f : Fin (m + 1) →o Fin (l + 1)) (σ : PBordSimplex r n d k l)
    (s : ExtSimplex m) :
    {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s) ∈ (σ.spatialOperator f).M} =
      {y | (y.1, y.2, ExtSimplex.map f s) ∈ σ.M} :=
  rfl

/-- The intervals of the image are the intervals reparametrised along `|f|`. -/
theorem spatialOperator_I (f : Fin (m + 1) →o Fin (l + 1)) (σ : PBordSimplex r n d k l)
    (i : Fin d) (j : Fin (k i + 1)) (s : ExtSimplex m) :
    ((σ.spatialOperator f).I i).a j s = (σ.I i).a j (ExtSimplex.map f s) ∧
      ((σ.spatialOperator f).I i).b j s = (σ.I i).b j (ExtSimplex.map f s) :=
  ⟨rfl, rfl⟩

/-- The operator `f^Δ` is the spatial structure map of the multi-simplicial space of embedded
bordisms. -/
theorem spatialOperator_eq_spatial (f : Fin (m + 1) →o Fin (l + 1))
    (σ : PBordSimplex r n d k l) : σ.spatialOperator f = σ.spatial f :=
  rfl

/-! ### Functoriality -/

/-- The operator of the identity is the identity. -/
theorem spatialOperator_id (σ : PBordSimplex r n d k l) :
    σ.spatialOperator OrderHom.id = σ :=
  PBordSimplex.spatial_id σ

/-- The operator of a composite is the composite of the operators in the opposite order. -/
theorem spatialOperator_comp {l' : ℕ} (f : Fin (m + 1) →o Fin (l + 1))
    (g : Fin (l + 1) →o Fin (l' + 1)) (σ : PBordSimplex r n d k l') :
    σ.spatialOperator (g.comp f) = (σ.spatialOperator g).spatialOperator f :=
  PBordSimplex.spatial_comp f g σ

/-- The spatial operators are the maps by which `Δ` acts on the levels of the multi-simplicial
space of embedded bordisms. -/
theorem pBordV_map (K : Fin d → SimplexCategory) (f : ⦋m⦌ ⟶ ⦋l⦌)
    (σ : ((PBordV r n d).obj (op K)).obj (op ⦋l⦌)) :
    ((PBordV r n d).obj (op K)).map f.op σ = σ.spatialOperator f.toOrderHom :=
  rfl

/-- The spatial operators commute with the selection of intervals. -/
theorem spatialOperator_reindex {k' : Fin d → ℕ} (f : Fin (m + 1) →o Fin (l + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (σ : PBordSimplex r n d k l) :
    (σ.reindex g).spatialOperator f = (σ.spatialOperator f).reindex g :=
  PBordSimplex.spatial_reindex f g σ

/-! ### Boxes and empty families -/

/-- The family of boxes of a family of intervals goes to the family of boxes of the
reparametrised intervals. -/
theorem spatialOperator_box (f : Fin (m + 1) →o Fin (l + 1))
    (I : ∀ i : Fin d, IntSimplex (k i) l) :
    (PBordSimplex.box I).spatialOperator f = PBordSimplex.box fun i => (I i).spatial f :=
  PBordSimplex.ext rfl rfl

/-- The empty family goes to the empty family over the reparametrised intervals. -/
theorem spatialOperator_empty (f : Fin (m + 1) →o Fin (l + 1))
    (I : ∀ i : Fin d, IntSimplex (k i) l) :
    (PBordSimplex.empty r n I).spatialOperator f =
      PBordSimplex.empty r n fun i => (I i).spatial f :=
  PBordSimplex.ext rfl rfl

/-! ### The vertices of a path -/

/-- The vertices of the empty family over the sliding interval `[t, t + 1]`: its intervals
start at `0` at the vertex `0` and at `1` at the vertex `1`. -/
theorem spatialOperator_empty_sliding (s : ExtSimplex 0) :
    (((PBordSimplex.empty 0 1 fun _ : Fin 1 => IntSimplex.sliding).spatialOperator
        (OrderHom.const (Fin 1) (0 : Fin 2))).I 0).a 0 s = 0 ∧
      (((PBordSimplex.empty 0 1 fun _ : Fin 1 => IntSimplex.sliding).spatialOperator
        (OrderHom.const (Fin 1) (1 : Fin 2))).I 0).a 0 s = 1 := by
  rw [ExtSimplex.eq_vertex_zero s]
  constructor
  · show IntSimplex.sliding.a 0 (ExtSimplex.map (fun _ => 0) (ExtSimplex.vertex 0)) = 0
    rw [ExtSimplex.map_vertex]
    exact IntSimplex.sliding_a_vertex_zero
  · show IntSimplex.sliding.a 0 (ExtSimplex.map (fun _ => 1) (ExtSimplex.vertex 0)) = 1
    rw [ExtSimplex.map_vertex]
    exact IntSimplex.sliding_a_vertex_one

/-- The vertices of the family of boxes over the sliding interval `[t, t + 1]`: the point
`3 / 2` lies in the fibre `(1, 2)` at the vertex `1` and not in the fibre `(0, 1)` at the
vertex `0`. -/
theorem spatialOperator_box_sliding (s : ExtSimplex 0) :
    ((![] : Fin 0 → ℝ), (![3 / 2] : Fin 1 → ℝ), s) ∈
        ((PBordSimplex.box fun _ : Fin 1 => IntSimplex.sliding).spatialOperator
          (OrderHom.const (Fin 1) (1 : Fin 2))).M ∧
      ((![] : Fin 0 → ℝ), (![3 / 2] : Fin 1 → ℝ), s) ∉
        ((PBordSimplex.box fun _ : Fin 1 => IntSimplex.sliding).spatialOperator
          (OrderHom.const (Fin 1) (0 : Fin 2))).M := by
  rw [ExtSimplex.eq_vertex_zero s]
  have h1 : ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) (ExtSimplex.vertex 0) =
      ExtSimplex.vertex 1 := ExtSimplex.map_vertex _ 0
  have h0 : ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) (ExtSimplex.vertex 0) =
      ExtSimplex.vertex 0 := ExtSimplex.map_vertex _ 0
  constructor
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show IntSimplex.sliding.a 0 (ExtSimplex.map (fun _ => 1) (ExtSimplex.vertex 0)) < 3 / 2 ∧
      (3 / 2 : ℝ) < IntSimplex.sliding.a 0 (ExtSimplex.map (fun _ => 1) (ExtSimplex.vertex 0)) + 1
    rw [h1, IntSimplex.sliding_a_vertex_one]
    constructor <;> norm_num
  · intro h
    have h' := (h 0).2
    change (3 / 2 : ℝ) <
      IntSimplex.sliding.a 0 (ExtSimplex.map (fun _ => 0) (ExtSimplex.vertex 0)) + 1 at h'
    rw [h0, IntSimplex.sliding_a_vertex_zero] at h'
    norm_num at h'

/-! ### All the intervals and the whole manifold are kept -/

/-- The image of the family of boxes of the constant pair `[0, 1] ≤ [2, 3]` under any spatial
operator: its second interval is still `[2, 3]`, and the point `5 / 2`, which lies in the second
interval, is still in every fibre, while the point `7 / 2` outside the box `(0, 3)` is in
none. -/
theorem spatialOperator_box_pair (f : Fin (m + 1) →o Fin (l + 1)) (s : ExtSimplex m) :
    ((((PBordSimplex.box fun _ : Fin 1 => IntSimplex.separatedPair l).spatialOperator f).I 0).a
          1 s = 2 ∧
        (((PBordSimplex.box fun _ : Fin 1 => IntSimplex.separatedPair l).spatialOperator f).I
          0).b 1 s = 3) ∧
      ((![] : Fin 0 → ℝ), (![5 / 2] : Fin 1 → ℝ), s) ∈
        ((PBordSimplex.box fun _ : Fin 1 => IntSimplex.separatedPair l).spatialOperator f).M ∧
      ((![] : Fin 0 → ℝ), (![7 / 2] : Fin 1 → ℝ), s) ∉
        ((PBordSimplex.box fun _ : Fin 1 => IntSimplex.separatedPair l).spatialOperator f).M := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨show (0 : ℝ) < 5 / 2 by norm_num, show (5 / 2 : ℝ) < 3 by norm_num⟩
  · intro h
    have h' := (h 0).2
    change (7 / 2 : ℝ) < 3 at h'
    norm_num at h'

end SpatialOperatorSanity

end HigherBord
