import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.Structured.Sanity
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Tests for the spaces of framed embedded bordisms

Example: the open unit cube of `ℝ^n` with the framing given by a linear automorphism of `ℝ^n`,
an object of the space of framed bordisms; its graph and its underlying bordism are computed,
different framings give different objects, and the framed point is the `1`-tuple of the cube
framed by the coordinates.  Properties: over each point of a framed bordism every vector of
`ℝ^n` is the image of exactly one tangent vector, so that the interval with the zero map in place
of a framing is no framed bordism; the value of the `Γ`-object at `⟨1⟩` is the space of framed
bordisms; the empty bordism is a unit for the disjoint union with the point; the point taken
twice is no pair.

A simplex of the space of framed bordisms is the same as a family of embedded bordisms with a
framing, a continuous family of linear isomorphisms from its vertical tangent spaces onto `ℝ^n`:
every such pair gives a simplex, every simplex arises so, and the simplex remembers the framing.
In dimension zero every family, and every tuple of families, has exactly one framing; over a cube
of positive dimension there are infinitely many.  Example with fewer dimensions than box
directions: a point in the gap between two intervals is a framed `0`-dimensional bordism in one
box direction; two such points at different heights form a pair, and the fold map sends it to
the bordism with two points.  Over a single interval in a direction from which on the box
directions outnumber the dimension, only the empty bordism is left; in particular the objects
are empty when there are more box directions than dimensions.  The Segal morphisms pick the
entries of a tuple, which determine it, the swap exchanges them, and the bordisms under different
entries are disjoint.  Non-example: one cube with two framings is no pair.
-/

namespace HigherBord.FramedSanity

open CategoryTheory Opposite Bundle Simplicial HigherCat

variable {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-! ### The space of framed bordisms -/

/-- The open unit cube of `ℝ^n` with the framing that sends a tangent vector `w` to `g w`: an
object of the space of framed bordisms. -/
noncomputable def framedCube (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ((PBordFr n n).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌) :=
  StructuredSanity.cube (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) PUnit.unit g

/-- The graph of the framed cube: over each point `t` of the open unit cube, placed at the
origin of `ℝ^∞`, every vector `w` of `ℝ^n` is a tangent vector, and the framing sends it to
`g w`. -/
theorem mem_framedCube_graph (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0) :
    z ∈ (framedCube g).1.2 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, g z.1.2.2⟩ :=
  FramedPointSanity.mem_graphInf_box (F := EuclideanSpace ℝ (Fin n))
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) _ PUnit.unit g z

/-- The bordism under the framed cube is the open unit cube at the origin of `ℝ^∞`, over the
interval `[0, 1]` in every direction. -/
theorem forget_framedCube (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    PBord.total (((PBordFr.forget n n).app _).app _ (framedCube g)) =
      {y | y.1 = 0 ∧ ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_framedCube_graph] at hz
    exact ⟨hz.1, hz.2.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨((y, (0, 0)), ⟨PUnit.unit, g 0⟩),
      (mem_framedCube_graph g _).2 ⟨h1, h2, rfl, rfl⟩, rfl⟩

/-- The bordism under a framed bordism is the set of points under its graph, with the same
intervals. -/
theorem forget_app (p : ((PBordFr n d).obj K).obj L) :
    PBord.intervals (((PBordFr.forget n d).app K).app L p) = p.1.1 ∧
      PBord.total (((PBordFr.forget n d).app K).app L p) =
        (fun z : GraphInf (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) d L.unop.len => z.1.1) '' p.1.2 :=
  ⟨rfl, rfl⟩

/-- Different framings of the cube give different objects. -/
theorem framedCube_injective :
    Function.Injective (framedCube : ((Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) → _) :=
  fun _ _ h => StructuredSanity.cube_injective (F := EuclideanSpace ℝ (Fin n))
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) PUnit.unit h

/-- The cube with the opposite framing is another object, in positive dimension. -/
theorem framedCube_neg_ne (hn : 1 ≤ n) (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    framedCube ((LinearEquiv.neg ℝ).trans g) ≠ framedCube g := by
  intro h
  have h1 := LinearEquiv.congr_fun (framedCube_injective h)
    (g.symm (EuclideanSpace.single ⟨0, hn⟩ 1))
  have h2 : g (-(g.symm (EuclideanSpace.single ⟨0, hn⟩ 1))) =
      g (g.symm (EuclideanSpace.single ⟨0, hn⟩ 1)) := h1
  rw [map_neg, LinearEquiv.apply_symm_apply] at h2
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h2
  simp at h3
  norm_num at h3

/-- The bordism under a framed cube does not depend on the framing. -/
theorem forget_framedCube_eq (g h : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ((PBordFr.forget n n).app _).app _ (framedCube g) =
      ((PBordFr.forget n n).app _).app _ (framedCube h) :=
  Subtype.ext (Prod.ext rfl ((forget_framedCube g).trans (forget_framedCube h).symm))

/-- The linear isomorphisms between two spaces of the same positive dimension are infinitely
many. -/
theorem infinite_linearEquiv (hn : 1 ≤ n) :
    Infinite ((Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  refine Infinite.of_injective (fun c : ℕ =>
    (LinearEquiv.smulOfNeZero ℝ (Fin n → ℝ) (c + 1 : ℝ) (by positivity)).trans
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm) fun a b h => ?_
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩)
    (LinearEquiv.congr_fun h fun _ => 1)
  simpa using h1

/-- Over a cube of positive dimension there are infinitely many framed bordisms. -/
theorem infinite_setOf_forget_eq (n : ℕ) (hn : 1 ≤ n) :
    ∃ b : ((PBord n n).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      {p | ((PBordFr.forget n n).app _).app _ p = b}.Infinite := by
  have := infinite_linearEquiv hn
  refine ⟨((PBordFr.forget n n).app _).app _
    (framedCube (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm), ?_⟩
  exact Set.infinite_of_injective_forall_mem framedCube_injective
    fun g => forget_framedCube_eq g _

/-- In every dimension there is a framed bordism that is not empty: the bordism under the cube
framed by the coordinates has a point. -/
theorem exists_nonempty (n : ℕ) :
    ∃ p : ((PBordFr n n).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      (PBord.total (((PBordFr.forget n n).app _).app _ p)).Nonempty :=
  ⟨framedCube (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm, by
    rw [forget_framedCube]
    exact ⟨(0, fun _ => 1 / 2, ExtSimplex.vertex 0), rfl, fun _ => by norm_num⟩⟩

/-- A framing is an isomorphism onto `ℝ^n` at every point: over each point of a framed bordism,
every vector of `ℝ^n` is the image of exactly one tangent vector. -/
theorem existsUnique_tangent (p : ((PBordFr n d).obj K).obj L)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      d L.unop.len) (hz : z ∈ p.1.2) (e : EuclideanSpace ℝ (Fin n)) :
    ∃! u : (ℕ → ℝ) × (Fin d → ℝ), ((z.1.1, u), ⟨PUnit.unit, e⟩) ∈ p.1.2 := by
  obtain ⟨r, σ, hI, hG⟩ := p.2
  rw [← hG] at hz ⊢
  obtain ⟨q, rfl⟩ := hz
  let u₀ := (σ.triv ⟨q.1.1, q.2.1⟩).symm e
  refine ⟨(extendZero r u₀.1.1, u₀.1.2), ⟨⟨(q.1.1, u₀.1), q.2.1, u₀.2⟩, ?_⟩, ?_⟩
  · refine Prod.ext rfl ?_
    exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) PUnit.unit)
      ((σ.triv ⟨q.1.1, q.2.1⟩).apply_symm_apply e)
  · rintro u ⟨q', hq'⟩
    have h1 : q'.1.1 = q.1.1 := Total.toInf_injective (congrArg (fun y => y.1.1) hq')
    have h2 : (extendZero r q'.1.2.1, q'.1.2.2) = u := congrArg (fun y => y.1.2) hq'
    have h3 : σ.total q' = ⟨PUnit.unit, e⟩ := congrArg Prod.snd hq'
    have hv : q'.1.2 ∈ verticalSpace σ.M q.1.1 := h1 ▸ q'.2.2
    have h4 : σ.total ⟨(q.1.1, q'.1.2), q.2.1, hv⟩ = ⟨PUnit.unit, e⟩ :=
      (σ.total_congr (q := ⟨(q.1.1, q'.1.2), q.2.1, hv⟩) (q' := q')
        (Prod.ext h1.symm rfl)).trans h3
    have h5 : σ.triv ⟨q.1.1, q.2.1⟩ ⟨q'.1.2, hv⟩ = e := TotalSpace.mk_inj.1 h4
    have h6 : (⟨q'.1.2, hv⟩ : verticalSpace σ.M q.1.1) = u₀ :=
      (LinearEquiv.eq_symm_apply _).2 h5
    rw [← h2]
    have h7 : q'.1.2 = u₀.1 := congrArg Subtype.val h6
    rw [h7]

/-- The open unit interval with the zero map in place of a framing is not a framed bordism. -/
theorem zero_map_not_framing :
    ¬ ∃ p : ((PBordFr 1 1).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      p.1.2 = {z | z.1.1.1 = 0 ∧ (0 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, 0⟩} := by
  rintro ⟨p, hp⟩
  have hz : ∀ w : Fin 1 → ℝ, ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, w)),
      ⟨PUnit.unit, 0⟩) : GraphInf (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0) ∈ p.1.2 := fun w => by
    rw [hp]
    exact ⟨rfl, by norm_num, rfl, rfl⟩
  obtain ⟨u, -, hu⟩ := existsUnique_tangent p _ (hz 0) 0
  have h0 := hu _ (hz 0)
  have h1 := hu _ (hz fun _ => 1)
  have h2 : (fun _ : Fin 1 => (1 : ℝ)) 0 = (0 : Fin 1 → ℝ) 0 :=
    congrFun (congrArg Prod.snd (h1.trans h0.symm)) 0
  norm_num at h2

/-! ### A framing is a continuous family of linear isomorphisms onto `ℝ^n` -/

section Framing

variable {r l : ℕ} {k : Fin d → ℕ}

/-- A family `σ` of bordisms embedded in `ℝ^r × ℝ^d` with a framing `φ`, a linear isomorphism
from each vertical tangent space of the family onto `ℝ^n`, continuous on the vertical tangent
bundle, as a structured simplex for the bundle with fibre `ℝ^n` over a point. -/
noncomputable def framed (σ : PBordSimplex r n d k l)
    (φ : ∀ x : σ.M, verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hφ : Continuous fun p : verticalBundle σ.M => φ ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩) :
    StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      r n d k l :=
  StrSimplex.ofContinuous σ (fun _ => PUnit.unit) continuous_const φ (by
    rw [(Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous_iff]
    exact continuous_const.prodMk hφ)

/-- The simplex of the space of framed bordisms given by a family `σ` of bordisms embedded in
`ℝ^r × ℝ^d` and a framing `φ`. -/
noncomputable def ofFraming (σ : PBordSimplex r n d k l)
    (φ : ∀ x : σ.M, verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hφ : Continuous fun p : verticalBundle σ.M => φ ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩) :
    ((PBordFr n d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌) :=
  StructuredSanity.ofStr (framed σ φ hφ)

/-- The graph of the simplex of a framing: the triples of a point `x` of the manifold, a
vertical tangent vector `v` at `x` and the value of the framing at `v`. -/
theorem mem_ofFraming_graph (σ : PBordSimplex r n d k l)
    (φ : ∀ x : σ.M, verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hφ : Continuous fun p : verticalBundle σ.M => φ ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      d l) :
    z ∈ (ofFraming σ φ hφ).1.2 ↔
      ∃ (x : Total r d l) (hx : x ∈ σ.M) (v : (Fin r → ℝ) × (Fin d → ℝ))
        (hv : v ∈ verticalSpace σ.M x),
        z = ((x.toInf, (extendZero r v.1, v.2)), ⟨PUnit.unit, φ ⟨x, hx⟩ ⟨v, hv⟩⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1, q.2.1, q.1.2, q.2.2, rfl⟩
  · rintro ⟨x, hx, v, hv, rfl⟩
    exact ⟨⟨(x, v), hx, hv⟩, rfl⟩

/-- Every simplex of the space of framed bordisms is a family of bordisms embedded in some
`ℝ^r × ℝ^d` with a framing. -/
theorem exists_eq_ofFraming (p : ((PBordFr n d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)) :
    ∃ (r : ℕ) (σ : PBordSimplex r n d k l)
      (φ : ∀ x : σ.M, verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (hφ : Continuous fun p : verticalBundle σ.M => φ ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩),
      p = ofFraming σ φ hφ := by
  obtain ⟨r, τ, rfl⟩ := StructuredSanity.exists_eq_ofStr
    (F := EuclideanSpace ℝ (Fin n)) (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) p
  have h := τ.continuous_triv
  rw [(Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous_iff] at h
  exact ⟨r, τ.toPBordSimplex, τ.triv, continuous_snd.comp h, rfl⟩

/-- The simplex of a framing remembers the framing. -/
theorem ofFraming_injective (σ : PBordSimplex r n d k l)
    (φ ψ : ∀ x : σ.M, verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hφ : Continuous fun p : verticalBundle σ.M => φ ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩)
    (hψ : Continuous fun p : verticalBundle σ.M => ψ ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩)
    (h : ofFraming σ φ hφ = ofFraming σ ψ hψ) : φ = ψ := by
  have h' := StructuredSanity.ofStr_injective _ _ h
  injection h'

/-- Forgetting the framing gives the family of bordisms, with its intervals. -/
theorem forget_ofFraming (σ : PBordSimplex r n d k l)
    (φ : ∀ x : σ.M, verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hφ : Continuous fun p : verticalBundle σ.M => φ ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩) :
    PBord.intervals (((PBordFr.forget n d).app _).app _ (ofFraming σ φ hφ)) = σ.I ∧
      PBord.total (((PBordFr.forget n d).app _).app _ (ofFraming σ φ hφ)) =
        Total.toInf '' σ.M :=
  StructuredSanity.forget_ofStr _

/-- The framing of a family of `0`-dimensional bordisms: its vertical tangent spaces and `ℝ^0`
are zero. -/
noncomputable def zeroFraming (σ : PBordSimplex r 0 d k l) (x : σ.M) :
    verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 0) :=
  haveI : Subsingleton (verticalSpace σ.M (x : Total r d l)) :=
    Module.finrank_zero_iff.1 (σ.finrank_verticalSpace x.2)
  LinearEquiv.ofSubsingleton _ _

/-- Every family of `0`-dimensional bordisms has a framing. -/
theorem exists_forget_eq_of_zero (σ : PBordSimplex r 0 d k l) :
    ∃ p : ((PBordFr 0 d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌),
      PBord.intervals (((PBordFr.forget 0 d).app _).app _ p) = σ.I ∧
        PBord.total (((PBordFr.forget 0 d).app _).app _ p) = Total.toInf '' σ.M :=
  ⟨ofFraming σ (zeroFraming σ) (continuous_of_const fun _ _ => Subsingleton.elim _ _),
    forget_ofFraming _ _ _⟩

/-- The graph of a framed `0`-dimensional bordism consists of its points, each with the zero
vector. -/
theorem mem_graph_iff_of_zero (p : ((PBordFr 0 d).obj K).obj L)
    (z : GraphInf (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
      d L.unop.len) :
    z ∈ p.1.2 ↔ z.1.1 ∈ GraphInf.support _ _ p.1.2 ∧ z.1.2 = 0 := by
  obtain ⟨r, σ, -, hG⟩ := p.2
  have h0 : ∀ w ∈ p.1.2, w.1.2 = 0 := fun w hw => by
    rw [← hG] at hw
    obtain ⟨q, rfl⟩ := hw
    have : Subsingleton (verticalSpace σ.M q.1.1) :=
      Module.finrank_zero_iff.1 (σ.finrank_verticalSpace q.2.1)
    have hq : q.1.2 = 0 :=
      congrArg Subtype.val (Subsingleton.elim (⟨q.1.2, q.2.2⟩ : verticalSpace σ.M q.1.1) 0)
    change (extendZero r q.1.2.1, q.1.2.2) = 0
    rw [hq]
    exact Prod.ext (funext fun i => by simp [extendZero]) rfl
  refine ⟨fun hz => ⟨⟨z, hz, rfl⟩, h0 z hz⟩, ?_⟩
  rintro ⟨⟨w, hw, hwz⟩, hz⟩
  have h2 : w = z := Prod.ext (Prod.ext hwz ((h0 w hw).trans hz.symm))
    (TotalSpace.ext rfl
      (heq_of_eq (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) w.2.snd z.2.snd)))
  exact h2 ▸ hw

/-- In dimension zero a framing is no further datum: every family of `0`-dimensional bordisms has
exactly one framing. -/
theorem bijective_forget_of_zero (d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) : Function.Bijective (((PBordFr.forget 0 d).app K).app L) := by
  refine ⟨fun p q h => ?_, fun b => ?_⟩
  · refine Subtype.ext (Prod.ext (congrArg (fun b => b.1.1) h) (Set.ext fun z => ?_))
    have h1 : GraphInf.support _ _ p.1.2 = GraphInf.support _ _ q.1.2 :=
      congrArg (fun b => b.1.2) h
    rw [mem_graph_iff_of_zero p z, mem_graph_iff_of_zero q z, h1]
  · obtain ⟨r, σ, hI, hM⟩ := b.2
    let τ := framed σ (zeroFraming σ) (continuous_of_const fun _ _ => Subsingleton.elim _ _)
    exact ⟨⟨(b.1.1, τ.graphInf), r, τ, hI, rfl⟩,
      Subtype.ext (Prod.ext rfl (τ.image_graphInf.trans hM))⟩

/-- With one interval in a box direction `i` such that the directions from `i` on outnumber the
dimension `n`, the only framed bordisms are the empty ones: the manifold lies over the interior
of that interval, where its projection to these directions is a submersion. -/
theorem total_eq_empty_of_lt_of_eq_zero (i : Fin d) (h : n + i < d) (hk : k i = 0)
    (p : ((PBordFr n d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)) :
    PBord.total (((PBordFr.forget n d).app _).app _ p) = ∅ := by
  rw [(forget_app p).2, StructuredSanity.graph_eq_empty_of_lt_of_eq_zero i h hk p,
    Set.image_empty]

/-- The objects of the space of framed `n`-dimensional bordisms in `d > n` box directions are
empty. -/
theorem total_eq_empty_of_lt (h : n < d)
    (p : ((PBordFr n d).obj (op fun _ => ⦋0⦌)).obj (op ⦋l⦌)) :
    PBord.total (((PBordFr.forget n d).app _).app _ p) = ∅ := by
  rw [(forget_app p).2, StructuredSanity.graph_eq_empty_of_lt h p, Set.image_empty]

end Framing

/-- The heights of the points of `ℝ^∞ × ℝ × |Δ^0|_e` that come from the level set of the height
`c` in `ℝ^0 × ℝ × |Δ^0|_e`. -/
theorem image_height_toInf (c : ℝ) :
    (fun y : TotalInf 1 0 => y.2.1 0) '' (Total.toInf '' {x : Total 0 1 0 | x.2.1 0 = c}) =
      {c} := by
  ext c'
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hx
  · rintro rfl
    exact ⟨_, ⟨(0, fun _ => c', ExtSimplex.vertex 0), rfl, rfl⟩, rfl⟩

/-- Example with fewer dimensions than box directions: a point at the height `1/2`, in the gap
between the intervals `[0, 1/4]` and `[3/4, 1]`, is a framed `0`-dimensional bordism in one box
direction. -/
theorem exists_framed_gapPoint :
    ∃ p : ((PBordFr 0 1).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      (fun y => y.2.1 0) '' PBord.total (((PBordFr.forget 0 1).app _).app _ p) =
        {(1 / 2 : ℝ)} := by
  obtain ⟨σ, -, hM⟩ := PBordSimplex.exists_gapPoint (1 / 2) (by norm_num) (by norm_num)
  refine ⟨ofFraming σ (zeroFraming σ) (continuous_of_const fun _ _ => Subsingleton.elim _ _), ?_⟩
  rw [(forget_ofFraming σ _ _).2, hM]
  exact image_height_toInf _

/-! ### The `Γ`-object of framed bordisms -/

/-- The framed point is the `1`-tuple of the unit cube framed by the coordinates. -/
theorem point_eq_single (n : ℕ) :
    PBordFrGamma.point n =
      StructuredSanity.single (StrSimplex.box (F := EuclideanSpace ℝ (Fin n))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (fun _ : Fin n => IntSimplex.unitFamily 0 0) PUnit.unit
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm) :=
  rfl

/-- The tuple of bordisms under a tuple of framed bordisms consists of the sets of points under
the graphs of its entries, with the same intervals. -/
theorem forget_app_gamma (p : (((PBordFrGamma n d).obj m).obj K).obj L) (β : Fin m) :
    PBordGamma.intervals ((((PBordFrGamma.forget n d).app m).app K).app L p) = p.1.1 ∧
      PBordGamma.total ((((PBordFrGamma.forget n d).app m).app K).app L p) β =
        GraphInf.support (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 β) :=
  ⟨rfl, rfl⟩

/-- In every dimension there is a `1`-tuple of framed bordisms whose entry is not empty: the
bordism under the framed point has a point. -/
theorem exists_nonempty_entry (n : ℕ) :
    ∃ p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      (PBordGamma.total ((((PBordFrGamma.forget n n).app (1 : ℕ)).app _).app _ p) 0).Nonempty :=
  ⟨PBordFrGamma.point n, by
    rw [(forget_app_gamma (PBordFrGamma.point n) 0).2, FramedPointSanity.point_support]
    exact ⟨(0, fun _ => 1 / 2, ExtSimplex.vertex 0), rfl, fun _ => by norm_num⟩⟩

/-- The value at `⟨1⟩` of the `Γ`-object of framed bordisms is the space of framed bordisms: a
`1`-tuple is its only entry. -/
theorem exists_iso_one (n d : ℕ) :
    ∃ φ : (PBordFrGamma n d).obj (1 : ℕ) ≅ PBordFr n d,
      ∀ (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordFrGamma n d).obj (1 : ℕ)).obj K).obj L),
        ((φ.hom.app K).app L p).1.1 = p.1.1 ∧ ((φ.hom.app K).app L p).1.2 = p.1.2 0 :=
  StructuredSanity.exists_iso_one _ _ n d

/-- Every entry of a tuple of framed bordisms is a simplex of the space of framed bordisms with
the intervals of the tuple. -/
theorem exists_entry (p : (((PBordFrGamma n d).obj m).obj K).obj L) (β : Fin m) :
    ∃ q : ((PBordFr n d).obj K).obj L, q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 β :=
  StructuredSanity.exists_entry p β

/-- The empty bordism is a unit for the disjoint union: the fold map sends the pair of the
framed point and the empty bordism to the framed point. -/
theorem map_fold_point_empty (n : ℕ) :
    ∃ p : (((PBordFrGamma n n).obj (2 : ℕ)).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      p.1.2 0 = (PBordFrGamma.point n).1.2 0 ∧ p.1.2 1 = ∅ ∧
        (((PBordFrGamma n n).map StructuredSanity.fold).app _).app _ p = PBordFrGamma.point n :=
  ⟨StructuredSanity.pairWithEmpty _, rfl, rfl, StructuredSanity.map_fold_pairWithEmpty _⟩

/-- The framed point taken twice is not a pair of disjoint framed bordisms. -/
theorem not_exists_point_twice (n : ℕ) :
    ¬ ∃ p : (((PBordFrGamma n n).obj (2 : ℕ)).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      p.1.2 0 = (PBordFrGamma.point n).1.2 0 ∧ p.1.2 1 = (PBordFrGamma.point n).1.2 0 := by
  rintro ⟨p, h0, h1⟩
  have h := StructuredSanity.eq_empty_of_eq p (β := 0) (β' := 1) (by decide) (h0.trans h1.symm)
  rw [h0] at h
  exact (FramedPointSanity.point_nonempty n).ne_empty h

/-- The value at `⟨0⟩` has exactly one simplex for each choice of intervals. -/
theorem existsUnique_zero (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len) :
    ∃! p : (((PBordFrGamma n d).obj (0 : ℕ)).obj K).obj L, p.1.1 = I :=
  StructuredSanity.existsUnique_zero I

/-- The fold map `⟨2⟩ ⟶ ⟨1⟩` takes the union of the two entries of a pair, each with its
framing, and keeps the intervals: the disjoint union of framed bordisms. -/
theorem map_fold (p : (((PBordFrGamma n d).obj (2 : ℕ)).obj K).obj L) :
    ((((PBordFrGamma n d).map StructuredSanity.fold).app K).app L p).1.1 = p.1.1 ∧
      ((((PBordFrGamma n d).map StructuredSanity.fold).app K).app L p).1.2 0 =
        p.1.2 0 ∪ p.1.2 1 :=
  StructuredSanity.map_fold p

/-- The Segal morphism `γ_β` picks the entry `β` of a tuple of framed bordisms and keeps the
intervals. -/
theorem map_segalMorphism (p : (((PBordFrGamma n d).obj m).obj K).obj L) (β : Fin m) :
    ((((PBordFrGamma n d).map (SegalGamma.segalMorphism m β)).app K).app L p).1.1 = p.1.1 ∧
      ((((PBordFrGamma n d).map (SegalGamma.segalMorphism m β)).app K).app L p).1.2 0 =
        p.1.2 β :=
  ⟨rfl, StructuredSanity.map_segalMorphism p β⟩

/-- A tuple of framed bordisms with at least one entry is determined by its images under the
Segal morphisms: the Segal map to the power of the value at `⟨1⟩` is injective on every level. -/
theorem segalMorphism_injective (hm : 0 < m) (p q : (((PBordFrGamma n d).obj m).obj K).obj L)
    (h : ∀ β : Fin m,
      (((PBordFrGamma n d).map (SegalGamma.segalMorphism m β)).app K).app L p =
        (((PBordFrGamma n d).map (SegalGamma.segalMorphism m β)).app K).app L q) :
    p = q :=
  StructuredSanity.segalMorphism_injective hm p q h

/-- The swap `⟨2⟩ ⟶ ⟨2⟩` exchanges the two entries of a pair of framed bordisms. -/
theorem map_swap (p : (((PBordFrGamma n d).obj (2 : ℕ)).obj K).obj L) :
    ((((PBordFrGamma n d).map StructuredSanity.swap).app K).app L p).1.2 0 = p.1.2 1 ∧
      ((((PBordFrGamma n d).map StructuredSanity.swap).app K).app L p).1.2 1 = p.1.2 0 :=
  StructuredSanity.map_swap p

/-- The bordisms under two different entries of a tuple of framed bordisms are disjoint. -/
theorem disjoint_total (p : (((PBordFrGamma n d).obj m).obj K).obj L) {β β' : Fin m}
    (h : β ≠ β') :
    Disjoint (PBordGamma.total ((((PBordFrGamma.forget n d).app m).app K).app L p) β)
      (PBordGamma.total ((((PBordFrGamma.forget n d).app m).app K).app L p) β') := by
  rw [(forget_app_gamma p β).2, (forget_app_gamma p β').2]
  exact StructuredSanity.disjoint_support p h

/-- Example: the framed points at the heights `3/8` and `5/8`, both in the gap between the
intervals `[0, 1/4]` and `[3/4, 1]`, form a pair of disjoint framed bordisms. -/
theorem exists_two_framed_points :
    ∃ p : (((PBordFrGamma 0 1).obj (2 : ℕ)).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      (fun y => y.2.1 0) ''
          PBordGamma.total ((((PBordFrGamma.forget 0 1).app (2 : ℕ)).app _).app _ p) 0 =
        {(3 / 8 : ℝ)} ∧
      (fun y => y.2.1 0) ''
          PBordGamma.total ((((PBordFrGamma.forget 0 1).app (2 : ℕ)).app _).app _ p) 1 =
        {(5 / 8 : ℝ)} := by
  have hE : ∀ x : PUnit, Subsingleton (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)) x) :=
    fun _ => inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨p, h, -, -⟩ := StructuredSanity.exists_two_points
    (F := EuclideanSpace ℝ (Fin 0)) (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
    PUnit.unit PUnit.unit
  exact ⟨p, h⟩

/-- The union of the framed points at the heights `3/8` and `5/8` is a framed bordism with two
points: the fold map sends a pair of them to it. -/
theorem exists_fold_two_framed_points :
    ∃ p : (((PBordFrGamma 0 1).obj (2 : ℕ)).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      (fun y => y.2.1 0) '' PBordGamma.total ((((PBordFrGamma.forget 0 1).app (1 : ℕ)).app _).app _
        ((((PBordFrGamma 0 1).map StructuredSanity.fold).app _).app _ p)) 0 =
          {(3 / 8 : ℝ), 5 / 8} := by
  have hE : ∀ x : PUnit, Subsingleton (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)) x) :=
    fun _ => inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  exact StructuredSanity.exists_fold_two_points
    (F := EuclideanSpace ℝ (Fin 0)) (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
    PUnit.unit PUnit.unit

/-- Non-example: a cube with one framing and the same cube with another framing do not form a
pair, since the manifolds of a pair are disjoint. -/
theorem not_exists_pair_framedCube (g h : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ¬ ∃ p : (((PBordFrGamma n n).obj (2 : ℕ)).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      p.1.2 0 = (framedCube g).1.2 ∧ p.1.2 1 = (framedCube h).1.2 := by
  rintro ⟨p, h0, h1⟩
  have hd := StructuredSanity.disjoint_support p (show (0 : Fin 2) ≠ 1 by decide)
  rw [h0, h1] at hd
  have hy : ∀ g' : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ((0, fun _ => 1 / 2, ExtSimplex.vertex 0) : TotalInf n 0) ∈
        GraphInf.support _ _ (framedCube g').1.2 := fun g' =>
    ⟨((_, (0, 0)), ⟨PUnit.unit, g' 0⟩),
      (mem_framedCube_graph g' _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩, rfl⟩
  exact Set.disjoint_left.1 hd (hy g) (hy h)

/-- In dimension zero a tuple of disjoint bordisms has exactly one framing. -/
theorem bijective_forget_gamma_of_zero (d m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) :
    Function.Bijective ((((PBordFrGamma.forget 0 d).app m).app K).app L) := by
  refine ⟨fun p q h => ?_, fun b => ?_⟩
  · refine Subtype.ext (Prod.ext (congrArg (fun b => b.1.1) h)
      (funext fun β => Set.ext fun z => ?_))
    obtain ⟨p', -, hp⟩ := exists_entry p β
    obtain ⟨q', -, hq⟩ := exists_entry q β
    have h1 : GraphInf.support _ _ (p.1.2 β) = GraphInf.support _ _ (q.1.2 β) :=
      congrFun (congrArg (fun b => b.1.2) h) β
    rw [← hp, ← hq] at h1 ⊢
    rw [mem_graph_iff_of_zero p' z, mem_graph_iff_of_zero q' z, h1]
  · obtain ⟨⟨r, hr⟩, hd⟩ := b.2
    choose σ hI hM using hr
    let τ β := framed (σ β) (zeroFraming (σ β))
      (continuous_of_const fun _ _ => Subsingleton.elim _ _)
    have h1 : ∀ β, GraphInf.support _ _ (τ β).graphInf = b.1.2 β := fun β =>
      (τ β).image_graphInf.trans (hM β)
    refine ⟨⟨(b.1.1, fun β => (τ β).graphInf), ⟨r, fun β => ⟨τ β, hI β, rfl⟩⟩, fun β β' h => ?_⟩,
      Subtype.ext (Prod.ext rfl (funext h1))⟩
    change Disjoint (GraphInf.support _ _ _) (GraphInf.support _ _ _)
    rw [h1, h1]
    exact hd h

/-- There are infinitely many framed `1`-tuples over the `1`-tuple of a cube of positive
dimension. -/
theorem infinite_setOf_forget_gamma_eq (n : ℕ) (hn : 1 ≤ n) :
    ∃ b : (((PBordGamma n n).obj (1 : ℕ)).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      {p | (((PBordFrGamma.forget n n).app (1 : ℕ)).app _).app _ p = b}.Infinite := by
  have := infinite_linearEquiv hn
  let c (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
      (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌) :=
    StructuredSanity.single (StrSimplex.box (F := EuclideanSpace ℝ (Fin n))
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      (fun _ => IntSimplex.unitFamily 0 0) PUnit.unit g)
  refine ⟨(((PBordFrGamma.forget n n).app (1 : ℕ)).app _).app _
    (c (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm), ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := c) (fun g h e => ?_) fun g => ?_
  · have e2 : (framedCube g).1.2 = (framedCube h).1.2 :=
      congrFun (congrArg (fun p => p.1.2) e) 0
    exact framedCube_injective (Subtype.ext (Prod.ext rfl e2))
  · have e2 := congrArg (fun b => b.1.2)
      (forget_framedCube_eq g (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)
    exact Subtype.ext (Prod.ext rfl (funext fun _ => e2))

end HigherBord.FramedSanity
