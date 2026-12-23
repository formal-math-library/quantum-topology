import Canon.Bordism.Higher.BordFrGamma.Sanity
import Canon.Bordism.Higher.BoundaryTheory.Sanity
import Canon.Bordism.Higher.DBrane.Sanity
import Canon.Bordism.Higher.FramedPoint.Sanity
import Canon.Bordism.Higher.Stabilisation
import Canon.HigherCat.Truncation.Sanity
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.StabilisationMap
import Canon.Lemmas.CobordismSingularities.SignedCountTheory
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Published3.Bordism.IntervalProduct.Sanity

/-!
# Tests for the stabilisation of framed bordisms and the restriction of field theories

Stabilisation: it exists and is unique. It sends the framed point to the framed point and a
tuple with manifolds `M` to a tuple with manifolds `M × (0, 1)`, the framing being the old one
and the identity in the new direction; it is injective; applied twice it adds two interval
factors. The point framed with the last coordinate reversed is not in its image, and the map
to the empty bordisms is no stabilisation.

The map of the source: on bordisms without a framing the stabilisation is the map from the
`n`-dimensional bordisms to the truncation of the `(n + 1)`-dimensional ones that sends `M` to
`M × (0, 1)`. Its image consists of the framings that are stabilisations. From dimension `n` to
dimension `n + r` the stabilisations send `M` to `M × (0, 1)^r`, with the identity of `ℝ^r` added
to the framing.

Restriction: every theory of dimension `n + 1` has a restriction, the composite with the
stabilisation. For the functor of a natural transformation it is the composite through the
truncations, as in the source, and the identity theory restricts to the stabilisation. Where
the target has only constant paths a restriction has at the point the value of the theory at
the point. With values in a simplicial set a constant functor restricts to the constant
functor at any vertex joined to its vertex by an edge, so the relation is an equivalence, not
an equation; with values in a set it restricts to the constant functor at the same element
only. The one-dimensional theory that counts framed points with signs restricts only to theories
with value `1` at the point.
-/

namespace HigherBord

namespace StabilisationSanity

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherCat.NUpleSimplicialSpace

/-! ### The product of a simplex with the interval -/

/-- Example. The product of the framed point of dimension `n` with the open unit interval is
the framed point of dimension `n + 1`: the unit cube of `ℝ^(n+1)` with the framing by the
coordinates. -/
theorem isProduct_point (n : ℕ) :
    PBordFrGamma.IsStabilisation.IsProduct (m := 1) (L := fun _ => ⦋0⦌) (l := 0)
      (PBordFrGamma.point n) (PBordFrGamma.point (n + 1)) := by
  refine ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun β => ?_⟩
  obtain rfl : β = 0 := Subsingleton.elim _ _
  refine Set.ext fun z => ?_
  rw [PBordFrGamma.mem_point_graph]
  constructor
  · rintro ⟨e1, e2, e3, e4⟩
    refine ⟨(((z.1.1.1, Fin.init z.1.1.2.1, z.1.1.2.2), (z.1.2.1, Fin.init z.1.2.2)),
      ⟨PUnit.unit, WithLp.toLp 2 (Fin.init z.1.2.2)⟩), ?_, z.1.1.2.1 (Fin.last n),
      e2 (Fin.last n), z.1.2.2 (Fin.last n), ?_⟩
    · rw [PBordFrGamma.mem_point_graph]
      exact ⟨e1, fun i => e2 i.castSucc, e3, rfl⟩
    · obtain ⟨⟨⟨v, t, s⟩, ⟨u, w⟩⟩, e⟩ := z
      dsimp only at e1 e2 e3 e4 ⊢
      subst e4
      simp [PBordFrGamma.IsStabilisation.graphPoint, Fin.snoc_init_self]
  · rintro ⟨z₀, hz₀, t, ht, τ, rfl⟩
    rw [PBordFrGamma.mem_point_graph] at hz₀
    obtain ⟨e1, e2, e3, e4⟩ := hz₀
    refine ⟨e1, fun i => ?_, e3, ?_⟩
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [PBordFrGamma.IsStabilisation.graphPoint] using ht
      · simpa [PBordFrGamma.IsStabilisation.graphPoint] using e2 i'
    · simp only [PBordFrGamma.IsStabilisation.graphPoint]
      rw [e4]

/-- A simplex has at most one product with the interval: its intervals and the graphs of its
entries are prescribed. -/
theorem isProduct_unique {n m : ℕ} {L : Fin (n + 1) → SimplexCategory} {l : ℕ}
    {p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj m).obj (op L))
      _⦋l⦌}
    {q q' : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj (op L)) _⦋l⦌}
    (h : PBordFrGamma.IsStabilisation.IsProduct p q)
    (h' : PBordFrGamma.IsStabilisation.IsProduct p q') : q = q' := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · exact IntSimplex.ext (funext fun j => funext fun s => (a2 j s).1.trans (b2 j s).1.symm)
        (funext fun j => funext fun s => (a2 j s).2.trans (b2 j s).2.symm)
    · exact (a1 i').trans (b1 i').symm
  · exact (a3 β).trans (b3 β).symm

/-- The interval from `0` to `2`, over a point. -/
noncomputable def twoInterval : IntSimplex 0 0 where
  a _ _ := 0
  b _ _ := 2
  smooth_a _ := ExtSimplex.isSmooth_const 0
  smooth_b _ := ExtSimplex.isSmooth_const 2
  lt _ _ := by norm_num
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- Non-example. The framed cube of dimension `n + 1` over the intervals from `0` to `2` is
not the product of the framed point of dimension `n` with the open unit interval. -/
theorem not_isProduct_point_cube_two (n : ℕ) :
    ¬ PBordFrGamma.IsStabilisation.IsProduct (m := 1) (L := fun _ => ⦋0⦌) (l := 0)
      (PBordFrGamma.point n) (FramedPointSanity.cube (n + 1) fun _ => twoInterval) := by
  rintro ⟨-, h2, -⟩
  have h := (h2 0 (ExtSimplex.vertex 0)).2
  have h' : (2 : ℝ) = 1 := h
  norm_num at h'

/-! ### The stabilisation -/

/-- The stabilisation sends the framed point of dimension `n` to the framed point of
dimension `n + 1`. -/
theorem app_point {n : ℕ}
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h : PBordFrGamma.IsStabilisation ι) :
    ((ι.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) (PBordFrGamma.point n) =
      PBordFrGamma.point (n + 1) :=
  isProduct_unique (h 1 (fun _ => ⦋0⦌) 0 (PBordFrGamma.point n)) (isProduct_point n)

/-- At most one map of `Γ`-objects is the stabilisation. -/
theorem unique {n : ℕ}
    {ι₁ ι₂ : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h₁ : PBordFrGamma.IsStabilisation ι₁)
    (h₂ : PBordFrGamma.IsStabilisation ι₂) : ι₁ = ι₂ := by
  ext m L l p
  exact isProduct_unique (h₁ m L.unop l.unop.len p) (h₂ m L.unop l.unop.len p)

/-- The stabilisation exists, and there is only one. -/
theorem existsUnique_isStabilisation (n : ℕ) :
    ∃! ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1), PBordFrGamma.IsStabilisation ι :=
  ⟨_, PBordFrGamma.isStabilisation_stabilisationMap n,
    fun _ h => unique h (PBordFrGamma.isStabilisation_stabilisationMap n)⟩

/-- The manifold of an entry of the image is the manifold of the entry times the open unit
interval in the new last box coordinate. -/
theorem mem_support_app {n : ℕ}
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h : PBordFrGamma.IsStabilisation ι)
    {m : ℕ} {L : Fin (n + 1) → SimplexCategory} {l : ℕ}
    (p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj m).obj (op L))
      _⦋l⦌) (β : Fin m) (y : TotalInf (n + 1) l) :
    y ∈ GraphInf.support _ _ ((((ι.app m).app (op L)).app (op ⦋l⦌) p).1.2 β) ↔
      (y.1, fun i => y.2.1 i.castSucc, y.2.2) ∈ GraphInf.support _ _ (p.1.2 β) ∧
        y.2.1 (Fin.last n) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [(h m L l p).2.2 β]
  constructor
  · rintro ⟨_, ⟨z₀, hz₀, t, ht, τ, rfl⟩, rfl⟩
    refine ⟨⟨z₀, hz₀, ?_⟩, ?_⟩
    · simp [PBordFrGamma.IsStabilisation.graphPoint]
    · simpa [PBordFrGamma.IsStabilisation.graphPoint] using ht
  · rintro ⟨⟨z₀, hz₀, hy⟩, ht⟩
    refine ⟨_, ⟨z₀, hz₀, y.2.1 (Fin.last n), ht, 0, rfl⟩, ?_⟩
    have h1 : z₀.1.1.1 = y.1 := congrArg (fun w => w.1) hy
    have h2 : z₀.1.1.2.1 = fun i => y.2.1 i.castSucc := congrArg (fun w => w.2.1) hy
    have h3 : z₀.1.1.2.2 = y.2.2 := congrArg (fun w => w.2.2) hy
    refine Prod.ext h1 (Prod.ext ?_ h3)
    change Fin.snoc (α := fun _ => ℝ) z₀.1.1.2.1 (y.2.1 (Fin.last n)) = y.2.1
    rw [h2]
    exact Fin.snoc_init_self (α := fun _ => ℝ) y.2.1

/-- The stabilisation loses nothing: two simplices with the same image are equal. -/
theorem app_injective {n : ℕ}
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h : PBordFrGamma.IsStabilisation ι)
    (m : ℕ) (L : Fin (n + 1) → SimplexCategory) (l : ℕ) :
    Function.Injective (((ι.app m).app (op L)).app (op ⦋l⦌)) := by
  intro p p' e
  obtain ⟨a1, -, a3⟩ := h m L l p
  obtain ⟨b1, -, b3⟩ := h m L l p'
  rw [← e] at b1 b3
  refine Subtype.ext (Prod.ext (funext fun i => (a1 i).symm.trans (b1 i)) (funext fun β => ?_))
  have e3 : GraphInf.prodInterval (p.1.2 β) = GraphInf.prodInterval (p'.1.2 β) :=
    (a3 β).symm.trans (b3 β)
  ext z
  have hz := Set.ext_iff.1 e3 (PBordFrGamma.IsStabilisation.graphPoint z (1 / 2) 0)
  rw [GraphInf.mem_prodInterval_iff, GraphInf.mem_prodInterval_iff,
    GraphInf.dropLast_graphPoint] at hz
  simpa [PBordFrGamma.IsStabilisation.graphPoint,
    (by norm_num : (2 : ℝ)⁻¹ < 1)] using hz

/-- Stabilising twice, from dimension `n` to dimension `n + 2`, multiplies the manifold by the
open square `(0, 1)²` in the two new last box coordinates. -/
theorem mem_support_app_app {n : ℕ}
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h : PBordFrGamma.IsStabilisation ι)
    {ι' : PBordFrGamma (n + 1) (n + 1) ⋙ NUpleSimplicialSpace.extensionFunctor (n + 1) ⟶
      PBordFrGamma (n + 2) (n + 2)} (h' : PBordFrGamma.IsStabilisation ι')
    {m : ℕ} {L : Fin (n + 2) → SimplexCategory} {l : ℕ}
    (p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj m).obj
      (op fun i => L i.castSucc)) _⦋l⦌) (β : Fin m) (y : TotalInf (n + 2) l) :
    y ∈ GraphInf.support _ _ ((((ι'.app m).app (op L)).app (op ⦋l⦌)
        (((ι.app m).app (op fun i => L i.castSucc)).app (op ⦋l⦌) p)).1.2 β) ↔
      (y.1, fun i => y.2.1 i.castSucc.castSucc, y.2.2) ∈ GraphInf.support _ _ (p.1.2 β) ∧
        y.2.1 (Fin.last n).castSucc ∈ Set.Ioo (0 : ℝ) 1 ∧
          y.2.1 (Fin.last (n + 1)) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine (mem_support_app (n := n + 1) h' (L := L) _ β y).trans ?_
  exact (and_congr_left fun _ => mem_support_app h p β
    ((y.1, fun i => y.2.1 i.castSucc, y.2.2) : TotalInf (n + 1) l)).trans and_assoc

/-- A map out of a `Γ`-object extended by a constant last direction is the same as a map into
the truncation. -/
theorem existsUnique_truncation.{u} {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (φ : A ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶ A') :
    ∃! j : A ⟶ A' ⋙ truncation n 1,
      ∀ m, (extensionFunctor n).map (j.app m) ≫ (truncation.ι n).app (A'.obj m) = φ.app m := by
  choose g hg hu using fun m => existsUnique_map_comp_ι (A'.obj m) (A.obj m) (φ.app m)
  refine ⟨{ app := g, naturality := fun m m' f => ?_ }, hg, fun j hj => ?_⟩
  · refine (existsUnique_map_comp_ι (A'.obj m') (A.obj m)
      ((extensionFunctor n).map (A.map f) ≫ φ.app m')).unique ?_ ?_
    · rw [Functor.map_comp, Category.assoc, hg]
    · have hc := (truncation.ι n).naturality (A'.map f)
      simp only [Functor.comp_map, Functor.id_map] at hc
      rw [Functor.comp_map, Functor.map_comp, Category.assoc, hc, ← Category.assoc, hg]
      exact (φ.naturality f).symm
  · ext m : 2
    exact hu m _ (hj m)

/-- **The map of the source on bordisms without a framing.**  Under the framed bordisms the
stabilisation is the map `j` from the `n`-dimensional bordisms to the truncation of the
`(n + 1)`-dimensional ones that sends `M` with the intervals `I` to `M × (0, 1)` with the intervals
`I` and the interval from `0` to `1`. -/
theorem exists_map_truncation {n : ℕ}
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h : PBordFrGamma.IsStabilisation ι) :
    ∃ j : PBordGamma n n ⟶ PBordGamma (n + 1) (n + 1) ⋙ truncation n 1,
      (∀ (m : ℕ) (L : Fin (n + 1) → SimplexCategory) (l : ℕ)
        (M : StablePBordTuple n n m (fun i => (L i.castSucc).len) l),
        Published3.IsIntervalProduct (k := fun i => (L i).len) M
          ((((extensionFunctor n).map (j.app m) ≫ (truncation.ι n).app _).app (op L)).app
            (op ⦋l⦌) M)) ∧
      ∀ m, ι.app m ≫ (PBordFrGamma.forget (n + 1) (n + 1)).app m =
        (extensionFunctor n).map ((PBordFrGamma.forget n n).app m ≫ j.app m) ≫
          (truncation.ι n).app _ := by
  obtain ⟨j, hj, -⟩ := existsUnique_truncation (Checks.BordismProduct.map n n)
  refine ⟨j, fun m L l M => ?_, fun m => ?_⟩
  · rw [hj m]
    exact Published3.isIntervalProduct_tuple (k := fun i => (L i).len) M
  · rw [Functor.map_comp, Category.assoc, hj m]
    exact congrArg (fun f => f.app m) (Checks.BordismProduct.comp_forget h)

/-- The simplices of the framed bordisms of dimension `n`. -/
abbrev FrSimplex (n m : ℕ) (L : Fin n → SimplexCategory) (l : ℕ) : Type :=
  (((PBordFrGamma n n).obj m).obj (op L)) _⦋l⦌

/-- **The image, Remark 10.6 of the source.**  Take framed bordisms of dimension `n + 1` which are,
without their framings, the products `M × (0, 1)` of bordisms `M` of dimension `n`.  They lie in the
image of the stabilisation exactly when their framings are stabilisations: `(w, τ) ↦ (φ w, τ)` for a
function `φ` on the tangent vectors `w` of `M`. -/
theorem mem_range_iff {n m l : ℕ} {L : Fin (n + 1) → SimplexCategory}
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h : PBordFrGamma.IsStabilisation ι)
    {M : StablePBordTuple n n m (fun i => (L i.castSucc).len) l} {q : FrSimplex (n + 1) m L l}
    (hq : Published3.IsIntervalProduct (k := fun i => (L i).len) M
      ((((PBordFrGamma.forget (n + 1) (n + 1)).app m).app (op L)).app (op ⦋l⦌) q)) :
    q ∈ Set.range (((ι.app m).app (op L)).app (op ⦋l⦌)) ↔
      ∀ β, ∃ φ : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) → EuclideanSpace ℝ (Fin n),
        ∀ z ∈ q.1.2 β, z.2.2 = WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
          (WithLp.ofLp (φ ((z.1.1.1, fun i => z.1.1.2.1 i.castSucc, z.1.1.2.2),
            (z.1.2.1, fun i => z.1.2.2 i.castSucc)))) (z.1.2.2 (Fin.last n))) :=
  Checks.BordismProduct.exists_app_eq_iff h (p₀ := M)
    ((Published3.existsUnique_isIntervalProduct (k := fun i => (L i).len) M).unique hq
      (Published3.isIntervalProduct_tuple (k := fun i => (L i).len) M))

/-- The stabilisation from dimension `n` to dimension `n + r`: the stabilisations of the dimensions
`n`, …, `n + r - 1` one after the other. -/
noncomputable def stabilise {n m l : ℕ} (r : ℕ) : ∀ L : Fin (n + r) → SimplexCategory,
    FrSimplex n m (fun i => L (Fin.castAdd r i)) l → FrSimplex (n + r) m L l :=
  Nat.rec (fun _ p => p) (fun r f L p =>
    (((PBordFrGamma.stabilisationMap (n + r)).app m).app (op L)).app (op ⦋l⦌)
      (f (fun i => L i.castSucc) p)) r

/-- **The map of the source for all dimensions.**  From dimension `n` to dimension `n + r` a family
of framed bordisms `M` with the intervals `I` goes to `M × (0, 1)^r` with the intervals `I` and `r`
times the interval from `0` to `1`, and the framing becomes its sum with the identity of `ℝ^r`. -/
theorem stabilise_eq {n m l : ℕ} (r : ℕ) (L : Fin (n + r) → SimplexCategory)
    (p : FrSimplex n m (fun i => L (Fin.castAdd r i)) l) :
    (∀ i, (stabilise r L p).1.1 (Fin.castAdd r i) = p.1.1 i) ∧
    (∀ (i : Fin r) j s, ((stabilise r L p).1.1 (Fin.natAdd n i)).a j s = 0 ∧
      ((stabilise r L p).1.1 (Fin.natAdd n i)).b j s = 1) ∧
    ∀ β z, z ∈ (stabilise r L p).1.2 β ↔
      (((z.1.1.1, fun i => z.1.1.2.1 (Fin.castAdd r i), z.1.1.2.2),
          (z.1.2.1, fun i => z.1.2.2 (Fin.castAdd r i))),
        ⟨PUnit.unit, WithLp.toLp 2 fun i => z.2.2 (Fin.castAdd r i)⟩) ∈ p.1.2 β ∧
      ∀ i : Fin r, z.1.1.2.1 (Fin.natAdd n i) ∈ Set.Ioo (0 : ℝ) 1 ∧
        z.2.2 (Fin.natAdd n i) = z.1.2.2 (Fin.natAdd n i) := by
  induction r with
  | zero =>
    exact ⟨fun _ => rfl, fun i => i.elim0, fun β z =>
      ⟨fun h => ⟨h, fun i => i.elim0⟩, fun h => h.1⟩⟩
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := PBordFrGamma.isStabilisation_stabilisationMap (n + r) m L l
      (stabilise r (fun i => L i.castSucc) p)
    obtain ⟨i1, i2, i3⟩ := ih (fun i => L i.castSucc) p
    refine ⟨fun i => (h1 (Fin.castAdd r i)).trans (i1 i), fun i => ?_, fun β z => ?_⟩
    · induction i using Fin.lastCases with
      | last => exact h2
      | cast i =>
        intro j s
        have e := h1 (Fin.natAdd n i)
        exact ⟨(congrArg (fun J => J.a j s) e).trans (i2 i j s).1,
          (congrArg (fun J => J.b j s) e).trans (i2 i j s).2⟩
    · refine (Set.ext_iff.1 (h3 β) z).trans ((GraphInf.mem_prodInterval_iff _ z).trans ?_)
      rw [i3, and_assoc, Fin.forall_fin_succ']
      exact and_congr_right fun _ => and_congr_right fun _ =>
        ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- The linear isomorphism of `ℝ^(n+1)` with the Euclidean space that reverses the last
coordinate. -/
noncomputable def reverseLast (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (LinearEquiv.piCongrRight fun i : Fin (n + 1) =>
      if i = Fin.last n then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).trans
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm

/-- The point of dimension `n + 1` framed by the coordinates with the last one reversed. -/
noncomputable def reversedPoint (n : ℕ) :
    NUpleSimplicialSpace.Obj ((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)) :=
  ⟨(fun _ => IntSimplex.unitFamily 0 0, fun _ =>
      (StrSimplex.box (fun _ : Fin (n + 1) => IntSimplex.unitFamily 0 0) PUnit.unit
        (reverseLast n)).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- Non-example. The framings in the image are stabilisations: the point framed with the last
coordinate reversed is the image of no simplex, though its manifold and its intervals are
those of the stabilised point. -/
theorem reversedPoint_ne_app {n : ℕ}
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h : PBordFrGamma.IsStabilisation ι)
    (p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)).obj
      (op fun _ => ⦋0⦌)) _⦋0⦌) :
    ((ι.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) p ≠ reversedPoint n := by
  intro e
  have h3 := (h 1 (fun _ => ⦋0⦌) 0 p).2.2 0
  erw [e] at h3
  let w : Fin (n + 1) → ℝ := fun _ => 1
  let z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 :=
    (((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, w)), ⟨PUnit.unit, reverseLast n w⟩)
  have hz : z ∈ (reversedPoint n).1.2 0 :=
    (StrSimplex.mem_graphInf_box _ _ _ z).2
      ⟨rfl, fun i => ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩, rfl,
        rfl⟩
  have hz' : z ∈ GraphInf.prodInterval (p.1.2 0) := (Set.ext_iff.1 h3 z).1 hz
  have hl := ((GraphInf.mem_prodInterval_iff _ _).1 hz').2.2.2
  have hl' : reverseLast n w (Fin.last n) = (1 : ℝ) := hl
  norm_num [reverseLast, w] at hl'

/-- The map of `Γ`-objects that sends every tuple to empty bordisms, with the intervals of the
tuple and unit intervals in the last direction. -/
noncomputable def emptyMap (n : ℕ) :
    PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1) where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p : StableStrTuple (EuclideanSpace ℝ (Fin n))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n m
              (fun i => (K.unop i.castSucc).len) L.unop.len =>
            (StableStrTuple.empty _ _ (n + 1) m
              (prodIntervals (k := fun i => (K.unop i).len) p.1.1))
          naturality := fun L L' f => by
            ext p : 3
            exact Subtype.ext (Prod.ext
              (prodIntervals_spatial (k := fun i => (K.unop i).len) f.unop.toOrderHom p.1.1)
              (funext fun _ => Set.preimage_empty.symm)) }
      naturality := fun K K' g => by
        ext L p : 4
        exact Subtype.ext (Prod.ext
          (prodIntervals_reindex (fun i => (g.unop i).toOrderHom) p.1.1)
          (funext fun _ => (Set.empty_inter _).symm)) }
  naturality m m' f := by
    ext K L p : 6
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    exact (Set.iUnion_eq_empty.2 fun _ => Set.iUnion_eq_empty.2 fun _ => rfl).symm

/-- Non-example. The map to the empty bordisms is not the stabilisation. -/
theorem not_isStabilisation_emptyMap (n : ℕ) :
    ¬ PBordFrGamma.IsStabilisation (emptyMap n) := by
  intro h
  let z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 :=
    (((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, 0⟩)
  have hz : z ∈ (PBordFrGamma.point (n + 1)).1.2 0 :=
    (PBordFrGamma.mem_point_graph _ _).2 ⟨rfl, fun _ => by norm_num [z], rfl, rfl⟩
  rw [← app_point h] at hz
  exact hz

/-! ### Restriction of field theories -/

section Restriction

universe u

variable {n : ℕ}

/-- The `Γ`-object of framed bordisms of dimension `n`, lifted to the universe `u`. -/
noncomputable abbrev liftBord (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}

/-- A stabilisation, lifted to the universe `u`. -/
noncomputable abbrev liftMap
    (ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)) :
    liftBord.{u} n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶ liftBord.{u} (n + 1) :=
  Functor.whiskerRight ι ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0})

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- The restrictions of `Z'` are the theories equivalent to its composite with any one
stabilisation map, so the choice of the map does not matter. -/
theorem isRestriction_iff_of_isStabilisation
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (hι : PBordFrGamma.IsStabilisation ι)
    (Z' : (symmMonoidalFun (liftBord.{u} (n + 1)) B).Obj)
    (Z : (symmMonoidalFun (liftBord.{u} n ⋙ NUpleSimplicialSpace.extensionFunctor n) B).Obj) :
    PBordFrGamma.IsRestriction Z' Z ↔
      IsEquivalentObj _ (objMap (symmMonoidalFun.precomp (liftMap ι) B) Z') Z := by
  refine ⟨?_, fun h => ⟨ι, hι, h⟩⟩
  rintro ⟨ι', hι', h⟩
  obtain rfl := unique hι' hι
  exact h

/-- A field theory of dimension `n + 1` yields one of dimension `n`: every theory has a
restriction. -/
theorem exists_isRestriction (Z' : (symmMonoidalFun (liftBord.{u} (n + 1)) B).Obj) :
    ∃ Z, PBordFrGamma.IsRestriction Z' Z :=
  ⟨_, _, PBordFrGamma.isStabilisation_stabilisationMap n, IsEquivalentObj.refl _ _⟩

/-- The restriction of the functor of a natural transformation `G` is the functor of the
composite of the stabilisation and `G`. -/
theorem isRestriction_ofNatTrans
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (hι : PBordFrGamma.IsStabilisation ι)
    (G : liftBord.{u} (n + 1) ⟶ B) :
    PBordFrGamma.IsRestriction (symmMonoidalFun.ofNatTrans G)
      (symmMonoidalFun.ofNatTrans (liftMap ι ≫ G)) := by
  rw [isRestriction_iff_of_isStabilisation hι, BoundaryTheorySanity.objMap_precomp_ofNatTrans]
  exact IsEquivalentObj.refl _ _

/-- The identity theory of the bordisms of dimension `n + 1` restricts to the stabilisation. -/
theorem isRestriction_id
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (hι : PBordFrGamma.IsStabilisation ι) :
    PBordFrGamma.IsRestriction (symmMonoidalFun.ofNatTrans (𝟙 (liftBord.{u} (n + 1))))
      (symmMonoidalFun.ofNatTrans (liftMap ι)) := by
  have h := isRestriction_ofNatTrans hι (𝟙 (liftBord.{u} (n + 1)))
  rwa [Category.comp_id] at h

/-- The restriction is the composite through the truncations: with `j` the map from the
bordisms of dimension `n` to the truncation of those of dimension `n + 1` that corresponds to
the stabilisation, the theory of `G` restricts to the theory that corresponds to the composite
of `j` and the truncation of `G`, with values in the truncation of `B`. -/
theorem isRestriction_truncation
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (hι : PBordFrGamma.IsStabilisation ι)
    (G : liftBord.{u} (n + 1) ⟶ B)
    {j : liftBord.{u} n ⟶ liftBord.{u} (n + 1) ⋙ truncation n 1}
    (hj : ∀ m, (extensionFunctor n).map (j.app m) ≫
      (truncation.ι n).app ((liftBord.{u} (n + 1)).obj m) = (liftMap ι).app m)
    (g : liftBord.{u} n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶ B)
    (hg : ∀ m, g.app m = (extensionFunctor n).map (j.app m ≫ (truncation n 1).map (G.app m)) ≫
      (truncation.ι n).app (B.obj m)) :
    PBordFrGamma.IsRestriction (symmMonoidalFun.ofNatTrans G)
      (symmMonoidalFun.ofNatTrans g) := by
  have e : g = liftMap ι ≫ G := by
    ext m : 2
    have hc := (truncation.ι n).naturality (G.app m)
    simp only [Functor.comp_map, Functor.id_map] at hc
    rw [hg, NatTrans.comp_app, ← hj m, Functor.map_comp, Category.assoc, hc, Category.assoc]
  rw [e]
  exact isRestriction_ofNatTrans hι G

/-- With values in a target whose cells have only constant paths, a restriction has at the
framed point the value of the theory at the framed point of the higher dimension. -/
theorem isEquivalentObj_evalObj_point
    (hB : ∀ k, HasConstantPaths ((B.obj (1 : ℕ)).obj k))
    {Z' : (symmMonoidalFun (liftBord.{u} (n + 1)) B).Obj}
    {Z : (symmMonoidalFun (liftBord.{u} n ⋙ NUpleSimplicialSpace.extensionFunctor n) B).Obj}
    (h : PBordFrGamma.IsRestriction Z' Z) :
    IsEquivalentObj (B.obj (1 : ℕ))
      ((symmMonoidalFun.evalObj B (ULift.up (PBordFrGamma.point (n + 1)))).app (op ⦋0⦌) Z')
      ((symmMonoidalFun.evalObj B (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌) Z) := by
  obtain ⟨ι, hι, h⟩ := h
  have h1 := DBraneSanity.isEquivalentObj_evalObj_of_hasConstantPaths hB h
    (ULift.up (PBordFrGamma.point n))
  erw [BoundaryTheorySanity.evalObj_objMap_precomp] at h1
  have e : objMap ((liftMap.{u} ι).app (1 : ℕ)) (ULift.up (PBordFrGamma.point n)) =
      ULift.up (PBordFrGamma.point (n + 1)) := congrArg ULift.up (app_point hι)
  erw [e] at h1
  exact h1

/-- The relation is an equivalence, not an equation: with values in a simplicial set `K`,
the restriction of the functor constant at a vertex `v` is the functor constant at any vertex
`v'` joined to `v` by an edge of `K`. -/
theorem isRestriction_constObj_of_edge {K : SSet.{u}} {v v' : K _⦋0⦌} (e : SSet.Edge v v') :
    PBordFrGamma.IsRestriction
      (symmMonoidalFun.constObj (PBordFrGamma (n + 1) (n + 1) ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}) v)
      (symmMonoidalFun.constObj ((PBordFrGamma n n ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor n) v') := by
  rw [isRestriction_iff_of_isStabilisation (PBordFrGamma.isStabilisation_stabilisationMap n),
    BoundaryTheorySanity.objMap_precomp_constObj]
  exact isEquivalentObj_of_edge _ (symmMonoidalFun.constEdge _ e)

end Restriction

/-- With values in a set `S`, the functor constant at `s` restricts to the functor constant at
`t` only when `s = t`: the values at the point tell the two apart. -/
theorem eq_of_isRestriction_constObj {n : ℕ} {S : Type} {s t : S}
    (h : PBordFrGamma.IsRestriction
      (symmMonoidalFun.constObj (liftBord.{0} (n + 1)) (K := discrete.obj S) s)
      (symmMonoidalFun.constObj
        (liftBord.{0} n ⋙ NUpleSimplicialSpace.extensionFunctor n) t)) :
    s = t := by
  have h2 := isEquivalentObj_evalObj_point (fun _ => hasConstantPaths_discrete S) h
  erw [BoundaryTheorySanity.evalObj_constObj, BoundaryTheorySanity.evalObj_constObj] at h2
  exact eq_of_isEquivalentObj_const_discrete h2

/-- Non-example. With values in the truth values, the four-dimensional theory constant at
`true` does not extend the three-dimensional theory constant at `false`. -/
theorem not_isRestriction_constObj_bool :
    ¬ PBordFrGamma.IsRestriction
      (symmMonoidalFun.constObj (PBordFrGamma 4 4 ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0}) (K := discrete.obj Bool) true)
      (symmMonoidalFun.constObj ((PBordFrGamma 3 3 ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor 3) false) :=
  fun h => Bool.noConfusion (eq_of_isRestriction_constObj h)

/-- The framed field theory of dimension one that counts framed points with signs, with values in
the integers with only identities. -/
noncomputable def signedCountTheory :
    (symmMonoidalFun (liftBord.{0} 1) ((gammaConst 1).obj (AddCommMonCat.of ℤ))).Obj :=
  symmMonoidalFun.ofNatTrans (Functor.whiskerLeft (PBordFrGamma 1 1)
    ((Functor.whiskeringRight _ _ _).map ({ app := fun _ => { app := fun _ => ↾ULift.down } } :
      SSet.uliftFunctor.{0, 0} ⟶ 𝟭 SSet.{0})) ≫
        CobordismSingularities.SignedCount.signedCountGamma)

/-- The point times the open interval, with its standard framing, counts `1`.  So every theory of
dimension zero which the signed count extends has the value `1` at the framed point. -/
theorem evalObj_point_of_isRestriction_signedCountTheory
    {Z : (symmMonoidalFun (liftBord.{0} 0 ⋙ extensionFunctor 0)
      ((gammaConst 1).obj (AddCommMonCat.of ℤ))).Obj}
    (h : PBordFrGamma.IsRestriction signedCountTheory Z) :
    (symmMonoidalFun.evalObj _ (ULift.up (PBordFrGamma.point 0))).app (op ⦋0⦌) Z =
      fun _ => (1 : ℤ) := by
  have h0 := isEquivalentObj_evalObj_point (fun _ => hasConstantPaths_discrete _) h
  have key : ∀ x y : (((gammaConst 1).obj (AddCommMonCat.of ℤ)).obj (1 : ℕ)).Obj,
      IsEquivalentObj (((gammaConst 1).obj (AddCommMonCat.of ℤ)).obj (1 : ℕ)) x y → x = y :=
    fun x y h => eq_of_isEquivalentObj_const_discrete (n := 1) (S := Fin 1 → ℤ) h
  refine (key _ _ h0).symm.trans ((MonoidalFunSanity.evalObj_ofNatTrans (n := 1) _ _).trans
    ((CobordismSingularities.SignedCount.signedCountGamma_app_vertex (PBordFrGamma.point 1)).trans
      (funext fun _ => ?_)))
  rw [← SignedPointSanity.signedPoint_one, BordFrGammaSanity.signedCount_signedPoint, Units.val_one]

end StabilisationSanity

end HigherBord
