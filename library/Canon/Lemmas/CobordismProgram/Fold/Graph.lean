import Canon.Lemmas.CobordismProgram.Fold.Framed
import Mathlib.Logic.Function.Basic

/-!
# Folds of graphs in `ℝ^∞`

A fold `φ` of the first coordinate, depending on the parameter only, with multiplier `c`, acts on
sets of triples of framed families: over a point `p` it puts the combinations of the lifts of the
frames over the image of `p`.  It commutes with the structure maps of the bordisms, and on the
graph of a framed family it gives the graph of the pulled back family.

## Main definitions

* `CobordismProgram.Fold.foldGraph φ c G`: the folded graph.

## Main results

* `CobordismProgram.Fold.mem_foldGraph_graphInf_iff`: the fold of the graph of a framed family.
* `CobordismProgram.Fold.foldGraph_preimage_map`, `CobordismProgram.Fold.foldGraph_inter_box`,
  `CobordismProgram.Fold.foldGraph_iUnion`: it commutes with the structure maps.
-/

open Bundle HigherBord

namespace CobordismProgram.Fold

noncomputable section

variable {n d l l' r : ℕ}

/-- The graph space of framed bordisms of dimension `n + 1`. -/
abbrev FrGraph (n d l : ℕ) : Type :=
  GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l

/-- The coordinates in `ℝ^(n+1)` of the image of the vector of a triple. -/
def frameCoord (z : FrGraph n d l) : EuclideanSpace ℝ (Fin (n + 1)) := z.2.2

/-- The triple of a point, a vector and the `i`-th standard basis vector. -/
def frameTriple (p : TotalInf d l) (u : (ℕ → ℝ) × (Fin d → ℝ)) (i : Fin (n + 1)) : FrGraph n d l :=
  ((p, u), TotalSpace.mk' _ PUnit.unit (EuclideanSpace.single i 1))

/-- The point with the first coordinate folded. -/
def pushPt (φ : ExtSimplex l → ℝ → ℝ) (p : TotalInf d l) : TotalInf d l :=
  (Function.update p.1 0 (φ p.2.2 (p.1 0)), p.2)

/-- The first coordinate of a vector of `ℝ^∞ × ℝ^d`. -/
def coordInf (d : ℕ) : ((ℕ → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.proj 0 ∘ₗ LinearMap.fst ℝ _ _

/-- The unit vector of the first coordinate of `ℝ^∞ × ℝ^d`. -/
def unitInf (d : ℕ) : (ℕ → ℝ) × (Fin d → ℝ) := (Pi.single 0 1, 0)

/-- The folded graph: over a point the combinations of the lifts of a frame over its image. -/
def foldGraph (φ c : ExtSimplex l → ℝ → ℝ) (G : Set (FrGraph n d l)) : Set (FrGraph n d l) :=
  {z | ∃ e : Fin (n + 1) → (ℕ → ℝ) × (Fin d → ℝ),
    (∀ i, frameTriple (pushPt φ z.1.1) (e i) i ∈ G) ∧
      z.1.2 = ∑ i, frameCoord z i •
        liftVec (coordInf d) (unitInf d) (c z.1.1.2.2 (z.1.1.1 0)) e i}

variable {φ c : ExtSimplex l → ℝ → ℝ}

/-- The fold commutes with the spatial structure maps. -/
theorem foldGraph_preimage_map (f : Fin (l' + 1) → Fin (l + 1)) (G : Set (FrGraph n d l)) :
    foldGraph (fun s => φ (ExtSimplex.map f s)) (fun s => c (ExtSimplex.map f s))
        (GraphInf.map f ⁻¹' G) = GraphInf.map f ⁻¹' foldGraph φ c G :=
  rfl

/-- The fold commutes with cutting down to a set of times and parameters. -/
theorem foldGraph_inter_box (B : Set ((Fin d → ℝ) × ExtSimplex l)) (G : Set (FrGraph n d l)) :
    foldGraph φ c (G ∩ {z | z.1.1.2 ∈ B}) = foldGraph φ c G ∩ {z | z.1.1.2 ∈ B} := by
  ext z
  constructor
  · rintro ⟨e, he, hz⟩
    exact ⟨⟨e, fun i => (he i).1, hz⟩, (he 0).2⟩
  · rintro ⟨⟨e, he, hz⟩, hB⟩
    exact ⟨e, fun i => ⟨he i, hB⟩, hz⟩

/-- A point of the folded graph lies over one of the graph. -/
theorem pushPt_mem_support {G : Set (FrGraph n d l)} {z : FrGraph n d l}
    (hz : z ∈ foldGraph φ c G) :
    pushPt φ z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) G :=
  let ⟨e, he, _⟩ := hz
  ⟨frameTriple (pushPt φ z.1.1) (e 0) 0, he 0, rfl⟩

/-- Folding keeps graphs with disjoint supports disjoint. -/
theorem disjoint_support_foldGraph {G G' : Set (FrGraph n d l)}
    (h : Disjoint
      (GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) G)
      (GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) G')) :
    Disjoint
      (GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (foldGraph φ c G))
      (GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (foldGraph φ c G')) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
  have h' := pushPt_mem_support hz'
  rw [show z'.1.1 = z.1.1 from heq] at h'
  exact Set.disjoint_left.1 h (pushPt_mem_support hz) h'

/-- The fold commutes with unions of graphs with disjoint supports. -/
theorem foldGraph_iUnion {ι : Type*} {G : ι → Set (FrGraph n d l)}
    (h : Pairwise (Function.onFun Disjoint fun β =>
      GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (G β))) (S : Set ι) :
    foldGraph φ c (⋃ β ∈ S, G β) = ⋃ β ∈ S, foldGraph φ c (G β) := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨e, he, hz⟩
    obtain ⟨β, hβS, hβ⟩ := Set.mem_iUnion₂.1 (he 0)
    refine ⟨β, hβS, e, fun i => ?_, hz⟩
    obtain ⟨β', -, hβ'⟩ := Set.mem_iUnion₂.1 (he i)
    have hsame : β' = β := by
      by_contra hne
      exact Set.disjoint_left.1 (h hne) ⟨_, hβ', rfl⟩ ⟨_, hβ, rfl⟩
    exact hsame ▸ hβ'
  · rintro ⟨β, hβS, e, he, hz⟩
    exact ⟨e, fun i => Set.mem_iUnion₂.2 ⟨β, hβS, he i⟩, hz⟩

/-- The fold of a finite-dimensional space changes the first coordinate to the value of `X`. -/
theorem foldPoint_eq (X : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (x : Total (r + 1) d l) :
    foldPoint X x = (Function.update x.1 0 (X (x.1 0, x.2.1, x.2.2.1)), x.2) := by
  refine Prod.ext (funext fun i => ?_) rfl
  rcases eq_or_ne i 0 with rfl | h
  · simp [foldFst, baseProj, Total.fibreMap, Total.toAmbient]
  · simp [foldFst, baseProj, Total.fibreMap, Total.toAmbient, h]

/-- The positions of `ℝ^(r+1)` in `ℝ^∞`, with the first coordinate changed. -/
theorem extendZero_update (v : Fin (r + 1) → ℝ) (a : ℝ) :
    extendZero (r + 1) (Function.update v 0 a) =
      Function.update (extendZero (r + 1) v) 0 a := by
  funext i
  by_cases h0 : i = 0
  · subst h0
    simp [extendZero]
  · by_cases hi : i < r + 1
    · simp [extendZero, hi, h0, Fin.ext_iff]
    · simp [extendZero, hi, h0]

/-- The lift commutes with the inclusion of `ℝ^(r+1)` in `ℝ^∞`. -/
theorem extendZeroProd_sum_liftVec (a : Fin (n + 1) → ℝ) (b : ℝ)
    (e : Fin (n + 1) → (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    extendZeroProd (r + 1) d (∑ i, a i • liftVec (vecCoord r d) (vecUnit r d) b e i) =
      ∑ i, a i •
        liftVec (coordInf d) (unitInf d) b (fun j => extendZeroProd (r + 1) d (e j)) i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_liftVec (h := vecCoord r d) (v₀ := vecUnit r d) (g := coordInf d)
    (w₀ := unitInf d) (extendZeroProd (r + 1) d)
    (fun u => by simp [coordInf, vecCoord, extendZeroProd, extendZero]) ?_]
  refine Prod.ext ?_ rfl
  show extendZero (r + 1) (Pi.single 0 1) = Pi.single 0 1
  rw [Pi.single, extendZero_update,
    show extendZero (r + 1) (0 : Fin (r + 1) → ℝ) = 0 from funext fun i => by simp [extendZero]]
  rfl

/-- The folded graph of a framed family consists of the combinations of the lifts of its frames
over the folded points. -/
theorem mem_foldGraph_graphInf_iff {k : Fin d → ℕ}
    (σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)
    (z : FrGraph n d l) :
    z ∈ foldGraph φ c σ.graphInf ↔ ∃ (x : Total (r + 1) d l)
      (hx : (Function.update x.1 0 (φ x.2.2 (x.1 0)), x.2) ∈ σ.M),
      z.1.1 = x.toInf ∧ z.1.2 = extendZeroProd (r + 1) d (∑ i, frameCoord z i •
        liftVec (vecCoord r d) (vecUnit r d) (c x.2.2 (x.1 0)) (frame σ ⟨_, hx⟩) i) := by
  have hframe : ∀ (p : TotalInf d l) (u : (ℕ → ℝ) × (Fin d → ℝ)) (i : Fin (n + 1)),
      frameTriple p u i ∈ σ.graphInf ↔
        ∃ x : σ.M, p = x.1.toInf ∧ u = extendZeroProd (r + 1) d (frame σ x i) := fun p u i => by
    rw [mem_graphInf_iff]
    simp [frameTriple]
  constructor
  · rintro ⟨e, he, hz⟩
    simp only [hframe] at he
    choose y hy hye using he
    have hpt : ∀ i, (y i).1 = (y 0).1 := fun i => by
      have h := (hy i).symm.trans (hy 0)
      exact Prod.ext (extendZero_injective _ (congrArg Prod.fst h)) (congrArg (fun p => p.2) h :)
    have hys : ∀ i, y i = y 0 := fun i => Subtype.ext (hpt i)
    let x : Total (r + 1) d l := (Function.update (y 0).1.1 0 (z.1.1.1 0), (y 0).1.2)
    have h2 : z.1.1.2 = (y 0).1.2 := congrArg (fun p : TotalInf d l => p.2) (hy 0)
    have h1 : Function.update z.1.1.1 0 (φ z.1.1.2.2 (z.1.1.1 0)) = extendZero _ (y 0).1.1 :=
      congrArg Prod.fst (hy 0)
    have hxz : z.1.1 = x.toInf := by
      refine Prod.ext ?_ h2
      show z.1.1.1 = extendZero (r + 1) (Function.update _ 0 _)
      rw [extendZero_update, ← h1, Function.update_idem, Function.update_eq_self]
    have hx0 : x.1 0 = z.1.1.1 0 := by simp [x]
    have hxy : (Function.update x.1 0 (φ x.2.2 (x.1 0)), x.2) = (y 0).1 := by
      refine Prod.ext ?_ rfl
      refine extendZero_injective _ ?_
      rw [hx0]
      show extendZero (r + 1) (Function.update (Function.update (y 0).1.1 0 (z.1.1.1 0)) 0
        (φ (y 0).1.2.2 (z.1.1.1 0))) = _
      rw [Function.update_idem, extendZero_update, ← h1, Function.update_idem, ← h2]
    refine ⟨x, hxy ▸ (y 0).2, hxz, ?_⟩
    have hfr : (⟨_, hxy ▸ (y 0).2⟩ : σ.M) = y 0 := Subtype.ext hxy
    rw [hz, hfr, hx0, show x.2.2 = z.1.1.2.2 from (congrArg Prod.snd h2).symm,
      extendZeroProd_sum_liftVec]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrArg (fun e => liftVec _ _ _ e i)
      (funext fun j => (hye j).trans (by rw [hys j])))
  · rintro ⟨x, hx, hxz, hz⟩
    refine ⟨fun i => extendZeroProd (r + 1) d (frame σ ⟨_, hx⟩ i), fun i => (hframe _ _ _).2
      ⟨⟨_, hx⟩, ?_, rfl⟩, ?_⟩
    · rw [hxz]
      refine Prod.ext ?_ rfl
      show Function.update (extendZero (r + 1) x.1) 0 _ = extendZero (r + 1) _
      rw [extendZero_update]
      simp [Total.toInf, extendZero]
    · rw [hz, extendZeroProd_sum_liftVec, hxz]
      simp [Total.toInf, extendZero]

end

end CobordismProgram.Fold
