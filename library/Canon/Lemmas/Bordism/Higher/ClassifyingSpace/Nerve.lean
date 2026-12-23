/-
The nerve of the groupoid of families of bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Reembedding

/-!
# The nerve of the groupoid of families of bordisms

The families of embedded bordisms over a simplex form a groupoid: its morphisms are the isomorphisms
of families.  A chain of isomorphisms is given by one family with several reembeddings, and recorded
by its graph in `ℝ^∞`.  The bordisms may carry a structure, a function of the tuples of tangent
vectors at a point, which the isomorphisms keep.

## Main definitions

* `HigherBord.FamilyKind n d k ν Y`: kinds of families of bordisms with a function of the tuples of
  vertical vectors with index set `ν`.
* `HigherBord.FamilyKind.Chain L N l`: the chains of `N` isomorphisms of families of the kind `L`
  over a simplex of dimension `l`.
* `HigherBord.FamilyKind.nerve L`: the nerve, a bisimplicial set.
-/

open CategoryTheory Opposite Simplicial Set

namespace HigherBord

variable {r n d l m N N' : ℕ} {k : Fin d → ℕ} {ν Y : Type}

/-- The tuples of vertical tangent vectors at the points of a family. -/
def verticalTuples (ν : Type) (M : Set (Total r d l)) :
    Set (Total r d l × (ν → (Fin r → ℝ) × (Fin d → ℝ))) :=
  {p | p.1 ∈ M ∧ ∀ a, p.2 a ∈ verticalSpace M p.1}

/-- The tuple of vertical vectors of a family under one of the family pulled back to another
simplex. -/
def PBordSimplex.tupleMap (σ : PBordSimplex r n d k l) (e : Fin (m + 1) → Fin (l + 1))
    (q : verticalTuples ν (σ.spatial e).M) : verticalTuples ν σ.M :=
  ⟨(Total.map e q.1.1, q.1.2), q.2.1, fun a => σ.verticalSpace_spatial e q.1.1 q.2.1 ▸ q.2.2 a⟩

variable (n d k ν Y) in
/-- A kind of families of `n`-dimensional bordisms with a function of the tuples of vertical
vectors, such as a tangential structure or an orientation.  The families can be pulled back to other
simplices. -/
structure FamilyKind where
  /-- The family `σ` with the function `f` is of this kind. -/
  Mem {r l : ℕ} (σ : PBordSimplex r n d k l) (f : verticalTuples ν σ.M → Y) : Prop
  spatial {r l m : ℕ} {σ : PBordSimplex r n d k l} {f : verticalTuples ν σ.M → Y} (hf : Mem σ f)
    (e : Fin (m + 1) → Fin (l + 1)) : Mem (σ.spatial e) fun q => f (σ.tupleMap e q)

/-- A reembedding of a family, for the family pulled back to another simplex. -/
theorem IsReembedding.spatial {σ : PBordSimplex r n d k l} {φ : Total r d l → PointInf d}
    {φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d} (h : IsReembedding σ φ φ')
    (e : Fin (m + 1) → Fin (l + 1)) : IsReembedding (σ.spatial e) (fun x => φ (Total.map e x))
      fun x => φ' (Total.map e x) where
  smooth_fst i := (h.smooth_fst i).spatial e
  smooth_snd a := (h.smooth_snd a).spatial e
  finite := by
    obtain ⟨N, hN⟩ := h.finite
    exact ⟨N, fun i hi x hx => ⟨(hN i hi _ hx).1, fun v hv => (hN i hi _ hx).2 v
      (σ.verticalSpace_spatial e x hx ▸ hv)⟩⟩
  bounded := by
    obtain ⟨C, hC⟩ := h.bounded
    exact ⟨C, fun x hx => hC _ hx⟩
  injective x hx y hy hs hxy := by
    have := h.injective _ hx _ hy (congrArg (ExtSimplex.map e) hs) hxy
    exact Prod.ext (congrArg Prod.fst this :) (Prod.ext (congrArg (fun z => z.2.1) this :) hs)
  immersive x hx v hv := h.immersive _ hx v (σ.verticalSpace_spatial e x hx ▸ hv)
  cut a j x hx h₁ h₂ b hb := ⟨(h.cut a j _ hx h₁ h₂ b hb).1, fun v hv =>
    (h.cut a j _ hx h₁ h₂ b hb).2 v (σ.verticalSpace_spatial e x hx ▸ hv)⟩
  below a j x hx := h.below a j _ hx
  above a j x hx := h.above a j _ hx

/-- The space containing the graphs of chains of isomorphisms: points of several copies of
`ℝ^∞ × ℝ^d` over one point of the simplex, each with a tuple of vectors, and a value in `Y`. -/
abbrev ChainPoint (ν Y : Type) (d N l : ℕ) : Type :=
  ((Fin (N + 1) → PointInf d × (ν → PointInf d)) × ExtSimplex l) × Y

/-- The graph of a chain of isomorphisms, given by several reembeddings of a family. -/
def chainGraph {M : Set (Total r d l)} (φ : Fin (N + 1) → Total r d l → PointInf d)
    (φ' : Fin (N + 1) → Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d)
    (f : verticalTuples ν M → Y) : Set (ChainPoint ν Y d N l) :=
  range fun q => ((fun i => (φ i q.1.1, fun a => φ' i q.1.1 (q.1.2 a)), q.1.1.2.2), f q)

namespace FamilyKind

/-- The chains of `N` isomorphisms of families of the kind `L` over a simplex. -/
def Chain (L : FamilyKind n d k ν Y) (N l : ℕ) : Type :=
  {p : (∀ i : Fin d, IntSimplex (k i) l) × Set (ChainPoint ν Y d N l) //
    ∃ (r : ℕ) (σ : PBordSimplex r n d k l) (f : verticalTuples ν σ.M → Y)
      (φ : Fin (N + 1) → Total r d l → PointInf d)
      (φ' : Fin (N + 1) → Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d), L.Mem σ f ∧
        (∀ i, IsReembedding σ (φ i) (φ' i)) ∧ σ.I = p.1 ∧ chainGraph φ φ' f = p.2}

variable (n k) in
/-- An operation on chains of isomorphisms over a simplex: a map between the products of copies of
`ℝ^∞ × ℝ^d`, with its derivative, that takes reembeddings of a family to reembeddings. -/
structure Operation (N N' l : ℕ) where
  /-- The map, depending on the point of the simplex. -/
  toFun : ExtSimplex l → (Fin (N + 1) → PointInf d) → Fin (N' + 1) → PointInf d
  /-- Its derivative. -/
  deriv : ExtSimplex l → (Fin (N + 1) → PointInf d) → (Fin (N + 1) → PointInf d) →
    Fin (N' + 1) → PointInf d
  isReembedding {r : ℕ} {σ : PBordSimplex r n d k l} {φ : Fin (N + 1) → Total r d l → PointInf d}
    {φ' : Fin (N + 1) → Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d} :
    (∀ i, IsReembedding σ (φ i) (φ' i)) → ∀ j,
      IsReembedding σ (fun x => toFun x.2.2 (fun i => φ i x) j)
        fun x v => deriv x.2.2 (fun i => φ i x) (fun i => φ' i x v) j

/-- The map of graphs of an operation. -/
def Operation.map (o : Operation n k N N' l) (z : ChainPoint ν Y d N l) : ChainPoint ν Y d N' l :=
  ((fun j => (o.toFun z.1.2 (fun i => (z.1.1 i).1) j,
    fun a => o.deriv z.1.2 (fun i => (z.1.1 i).1) (fun i => (z.1.1 i).2 a) j), z.1.2), z.2)

variable {L : FamilyKind n d k ν Y}

namespace Chain

/-- An operation on chains. -/
def map (o : Operation n k N N' l) (p : L.Chain N l) : L.Chain N' l :=
  ⟨(p.1.1, o.map '' p.1.2), by
    obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := p.2
    exact ⟨r, σ, f, _, _, hf, o.isReembedding hφ, hI,
      (range_comp o.map _).trans (congrArg (o.map '' ·) hG)⟩⟩

/-- The chain pulled back to another simplex. -/
def spatial (e : Fin (m + 1) → Fin (l + 1)) (p : L.Chain N l) : L.Chain N m :=
  ⟨(fun i => (p.1.1 i).spatial e, {z | ((z.1.1, ExtSimplex.map e z.1.2), z.2) ∈ p.1.2}), by
    obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := p.2
    refine ⟨r, σ.spatial e, _, _, _, L.spatial hf e, fun i => (hφ i).spatial e,
      funext fun i => congrArg (fun I => (I i).spatial e) hI, Set.ext fun z => ?_⟩
    rw [← hG]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨σ.tupleMap e q, rfl⟩
    · rintro ⟨q, hq⟩
      have hs : q.1.1.2.2 = ExtSimplex.map e z.1.2 := congrArg (fun w => w.1.2) hq
      have hx : Total.map e (q.1.1.1, q.1.1.2.1, z.1.2) = q.1.1 :=
        Prod.ext rfl (Prod.ext rfl hs.symm)
      have hM : Total.map e (q.1.1.1, q.1.1.2.1, z.1.2) ∈ σ.M := hx ▸ q.2.1
      let q' : verticalTuples ν (σ.spatial e).M := ⟨((q.1.1.1, q.1.1.2.1, z.1.2), q.1.2), hM,
        fun a => (σ.verticalSpace_spatial e _ hM).symm ▸ hx.symm ▸ q.2.2 a⟩
      have hq' : σ.tupleMap e q' = q := Subtype.ext (Prod.ext hx rfl)
      refine ⟨q', Prod.ext (Prod.ext ?_ rfl) ?_⟩
      · refine Eq.trans ?_ (congrArg (fun w => w.1.1) hq)
        exact funext fun i => Prod.ext (congrArg (φ i) hx)
          (funext fun a => congrArg (fun x => φ' i x (q.1.2 a)) hx)
      · exact (congrArg f hq').trans (congrArg Prod.snd hq)⟩

theorem spatial_id (p : L.Chain N l) : p.spatial id = p := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_id (p.1.1 i))
    (Set.ext fun z => ?_))
  change ((z.1.1, ExtSimplex.map id z.1.2), z.2) ∈ p.1.2 ↔ _
  rw [ExtSimplex.map_id]

theorem spatial_comp {m' : ℕ} (e : Fin (m' + 1) → Fin (m + 1)) (e' : Fin (m + 1) → Fin (l + 1))
    (p : L.Chain N l) : p.spatial (e' ∘ e) = (p.spatial e').spatial e := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_comp e e' (p.1.1 i))
    (Set.ext fun z => ?_))
  change ((z.1.1, ExtSimplex.map (e' ∘ e) z.1.2), z.2) ∈ p.1.2 ↔ _
  rw [ExtSimplex.map_comp]
  rfl

/-- Operations are natural in the simplex. -/
theorem spatial_map {o : Operation n k N N' l} {o' : Operation n k N N' m}
    {e : Fin (m + 1) → Fin (l + 1)} (h : ∀ s, o'.toFun s = o.toFun (ExtSimplex.map e s))
    (h' : ∀ s, o'.deriv s = o.deriv (ExtSimplex.map e s)) (p : L.Chain N l) :
    (p.map o).spatial e = (p.spatial e).map o' := by
  refine Subtype.ext (Prod.ext rfl (Set.ext fun z => ⟨?_, ?_⟩))
  · rintro ⟨w, hw, hwz⟩
    have hs : w.1.2 = ExtSimplex.map e z.1.2 := congrArg (fun a => a.1.2) hwz
    refine ⟨((w.1.1, z.1.2), w.2), ?_, Prod.ext (Prod.ext ?_ rfl) (congrArg Prod.snd hwz :)⟩
    · exact (Prod.ext (Prod.ext rfl hs) rfl : w = ((w.1.1, ExtSimplex.map e z.1.2), w.2)) ▸ hw
    · refine Eq.trans ?_ (congrArg (fun a => a.1.1) hwz)
      simp only [Operation.map, h, h', hs]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨_, hw, ?_⟩
    simp only [Operation.map, h, h']

/-- An operation that agrees with the identity on all points of the copies of `ℝ^∞ × ℝ^d`. -/
theorem map_eq_self {o : Operation n k N N l} (h : ∀ s p, o.toFun s p = p)
    (h' : ∀ s p v, o.deriv s p v = v) (p : L.Chain N l) : p.map o = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have : (o.map : ChainPoint ν Y d N l → ChainPoint ν Y d N l) = id := funext fun z => by
    simp only [Operation.map, h, h', id]
  change o.map '' p.1.2 = p.1.2
  rw [this, image_id]

/-- Operations with the same maps agree. -/
theorem map_congr {o o' : Operation n k N N' l} (h : ∀ s p, o.toFun s p = o'.toFun s p)
    (h' : ∀ s p v, o.deriv s p v = o'.deriv s p v) (p : L.Chain N l) : p.map o = p.map o' := by
  refine Subtype.ext (Prod.ext rfl (congrArg (fun g => g '' p.1.2) (funext fun z => ?_)))
  simp only [Operation.map, h, h']

/-- Two operations in a row. -/
theorem map_map {N'' : ℕ} {o : Operation n k N N' l} {o' : Operation n k N' N'' l}
    {o'' : Operation n k N N'' l} (h : ∀ s p, o''.toFun s p = o'.toFun s (o.toFun s p))
    (h' : ∀ s p v, o''.deriv s p v = o'.deriv s (o.toFun s p) (o.deriv s p v)) (p : L.Chain N l) :
    (p.map o).map o' = p.map o'' := by
  refine Subtype.ext (Prod.ext rfl ((image_image _ _ _).trans
    (congrArg (fun g => g '' p.1.2) (funext fun z => ?_))))
  simp only [Operation.map, h, h']

end Chain

/-- The choice of some of the copies. -/
def Operation.reindex (n : ℕ) (k : Fin d → ℕ) (l : ℕ) (α : Fin (N' + 1) → Fin (N + 1)) :
    Operation n k N N' l where
  toFun _ p j := p (α j)
  deriv _ _ v j := v (α j)
  isReembedding h j := h (α j)

variable (L)

/-- The chains of `N` isomorphisms, as a simplicial set. -/
def chains (N : ℕ) : SSet.{0} where
  obj l := L.Chain N l.unop.len
  map e := TypeCat.ofHom (Chain.spatial e.unop.toOrderHom)
  map_id l := by
    ext p : 3
    exact Chain.spatial_id p
  map_comp e e' := by
    ext p : 3
    exact Chain.spatial_comp e'.unop.toOrderHom e.unop.toOrderHom p

/-- **The nerve** of the groupoid of the families of the kind `L` and their isomorphisms. -/
def nerve : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N := L.chains N.unop.len
  map α :=
    { app l := TypeCat.ofHom (Chain.map (.reindex n k l.unop.len α.unop.toOrderHom))
      naturality l l' e := by
        ext p : 3
        exact (Chain.spatial_map (fun _ => rfl) (fun _ => rfl) p).symm }
  map_id N := by
    ext l p : 4
    exact Chain.map_eq_self (fun _ _ => rfl) (fun _ _ _ => rfl) p
  map_comp α β := by
    ext l p : 4
    exact (Chain.map_map (fun _ _ => rfl) (fun _ _ _ => rfl) p).symm

end FamilyKind

end HigherBord
