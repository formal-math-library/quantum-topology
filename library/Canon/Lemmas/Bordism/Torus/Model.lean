import Canon.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.Box

/-!
# Structured bordisms given by a manifold and a map of the ambient space

A model consists of a submanifold `M` of a vector space `V`, a smooth one-parameter family of
maps of `V` to `ℝ^r × ℝ^d`, injective and immersive on `M` for the parameters in `[0, 1]`, and a
family of tangential structures on `M`.  The last component of the map plays the part of the box
coordinates: the images of the parts of `M` over a box are the bordisms that the model describes,
and the parameter gives the paths between them.

## Main definitions

* `HigherBord.Model F E n r d V`: the models.
* `HigherBord.Model.Fits`: over the family of boxes spanned by given intervals the model has compact
  parts and is cut transversally over the intervals.
* `HigherBord.Model.pBordSimplex`: the family of embedded bordisms of a model.
-/

open Bundle Set Function Filter
open scoped ContDiff Topology

namespace HigherBord

/-- A model of structured bordisms of dimension `n` in `ℝ^r × ℝ^d`: a submanifold of a vector
space `V`, a smooth family of maps of `V` that are injective and immersive along it for the
parameters in `[0, 1]`, and a family of tangential structures on it. -/
structure Model {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] (n r d : ℕ) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  /-- The manifold. -/
  M : Set V
  isSubmanifold : IsSubmanifold n M
  /-- The family of maps to `ℝ^r × ℝ^d`. -/
  map : V × ℝ → (Fin r → ℝ) × (Fin d → ℝ)
  contDiff : ContDiff ℝ ∞ map
  immersive : ∀ v ∈ M, ∀ p ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (fun w => map (w, p)) v)
  injOn : ∀ p ∈ Icc (0 : ℝ) 1, InjOn (fun w => map (w, p)) M
  /-- The maps to `X` of the structures. -/
  base : M × Icc (0 : ℝ) 1 → X
  continuous_base : Continuous base
  /-- The isomorphisms from the tangent spaces of the structures. -/
  triv : ∀ z : M × Icc (0 : ℝ) 1, tangentSpace M (z.1 : V) ≃ₗ[ℝ] E (base z)
  continuous_triv : Continuous fun q : {w : V × V // w.1 ∈ M ∧ w.2 ∈ tangentSpace M w.1} ×
      Icc (0 : ℝ) 1 =>
    TotalSpace.mk' F (base (⟨q.1.1.1, q.1.2.1⟩, q.2))
      (triv (⟨q.1.1.1, q.1.2.1⟩, q.2) ⟨q.1.1.2, q.1.2.2⟩)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n r d l : ℕ} {k : Fin d → ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Model

/-- The model fits the intervals `I` along the parameter `μ`: the points over the family of boxes
lie in a compact part of the manifold, and over an interval of the direction `i` the box
coordinates with index at least `i` are submersive. -/
def Fits (m : Model F E n r d V) (I : ∀ i : Fin d, IntSimplex (k i) l)
    (μ : (Fin (l + 1) → ℝ) → ℝ) : Prop :=
  (∃ C ⊆ m.M, IsCompact C ∧ ∀ v ∈ m.M, ∀ s : ExtSimplex l,
    ((m.map (v, μ s.1)).2, s) ∈ boxFamily I → v ∈ C) ∧
  ∀ i j, ∀ v ∈ m.M, ∀ s : ExtSimplex l, ((m.map (v, μ s.1)).2, s) ∈ boxFamily I →
    (I i).a j s ≤ (m.map (v, μ s.1)).2 i → (m.map (v, μ s.1)).2 i ≤ (I i).b j s →
    ∀ w : Fin d → ℝ, ∃ u ∈ tangentSpace m.M v, ∀ i', i ≤ i' →
      (fderiv ℝ (fun x => m.map (x, μ s.1)) v u).2 i' = w i'

/-- The map of a model over the extended simplex, along the parameter `μ`. -/
def totalMap (m : Model F E n r d V) (μ : (Fin (l + 1) → ℝ) → ℝ)
    (z : V × (Fin (l + 1) → ℝ)) : Ambient r d l :=
  ((m.map (z.1, μ z.2)).1, (m.map (z.1, μ z.2)).2, z.2)

/-- The manifold of a model over the family of boxes spanned by `I`, along the parameter `μ`. -/
def totalSpace (m : Model F E n r d V) (I : ∀ i : Fin d, IntSimplex (k i) l)
    (μ : (Fin (l + 1) → ℝ) → ℝ) : Set (Total r d l) :=
  {x | x.2 ∈ boxFamily I ∧ ∃ v ∈ m.M, m.map (v, μ x.2.2.1) = (x.1, x.2.1)}

variable (m : Model F E n r d V) {I : ∀ i : Fin d, IntSimplex (k i) l}
  {μ : (Fin (l + 1) → ℝ) → ℝ}

theorem toAmbient_eq_totalMap {x : Total r d l} {v : V}
    (h : m.map (v, μ x.2.2.1) = (x.1, x.2.1)) : x.toAmbient = m.totalMap μ (v, x.2.2.1) := by
  simp [totalMap, Total.toAmbient, h]

theorem mem_totalSpace_mk {v : V} (hv : v ∈ m.M) {s : ExtSimplex l}
    (hs : ((m.map (v, μ s.1)).2, s) ∈ boxFamily I) :
    ((m.map (v, μ s.1)).1, (m.map (v, μ s.1)).2, s) ∈ m.totalSpace I μ :=
  ⟨hs, v, hv, rfl⟩

theorem contDiff_totalMap (hμ : ContDiff ℝ ∞ μ) : ContDiff ℝ ∞ (m.totalMap μ) := by
  have h : ContDiff ℝ ∞ fun z : V × (Fin (l + 1) → ℝ) => m.map (z.1, μ z.2) :=
    m.contDiff.comp (contDiff_fst.prodMk (hμ.comp contDiff_snd))
  exact h.fst.prodMk (h.snd.prodMk contDiff_snd)

theorem contDiff_map_left (p : ℝ) : ContDiff ℝ ∞ fun w => m.map (w, p) :=
  m.contDiff.comp (contDiff_id.prodMk contDiff_const)

theorem fderiv_totalMap_inl (hμ : ContDiff ℝ ∞ μ) (v u : V) (t : Fin (l + 1) → ℝ) :
    fderiv ℝ (m.totalMap μ) (v, t) (u, 0) =
      ((fderiv ℝ (fun w => m.map (w, μ t)) v u).1, (fderiv ℝ (fun w => m.map (w, μ t)) v u).2,
        0) := by
  have h1 : HasFDerivAt (fun w : V => ((w, t) : V × (Fin (l + 1) → ℝ)))
      (ContinuousLinearMap.inl ℝ V (Fin (l + 1) → ℝ)) v :=
    hasFDerivAt_prodMk_left v t
  have h2 := ((m.contDiff_totalMap hμ).differentiable (by simp) (v, t)).hasFDerivAt.comp v h1
  have hm := ((m.contDiff_map_left (μ t)).differentiable (by simp) v).hasFDerivAt
  have h3 : HasFDerivAt (fun w => m.totalMap μ (w, t))
      ((((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ (fun w => m.map (w, μ t)) v))).prod
        (((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ (fun w => m.map (w, μ t)) v)).prod 0))
      v :=
    hm.fst.prodMk (hm.snd.prodMk (hasFDerivAt_const t v))
  have := DFunLike.congr_fun (h2.unique h3) u
  simpa using this

theorem snd_snd_fderiv_totalMap (hμ : ContDiff ℝ ∞ μ) (z e : V × (Fin (l + 1) → ℝ)) :
    (fderiv ℝ (m.totalMap μ) z e).2.2 = e.2 := by
  have h1 := ((m.contDiff_totalMap hμ).differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt (fun z => (m.totalMap μ z).2.2)
      ((ContinuousLinearMap.snd ℝ V (Fin (l + 1) → ℝ))) z := hasFDerivAt_snd
  have h3 := h1.snd.snd
  exact DFunLike.congr_fun (h3.unique h2) e

theorem injective_fderiv_totalMap (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) {v : V}
    (hv : v ∈ m.M) (t : Fin (l + 1) → ℝ) : Injective (fderiv ℝ (m.totalMap μ) (v, t)) := by
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  have h0 : e.2 = 0 := by
    rw [← m.snd_snd_fderiv_totalMap hμ (v, t) e, he]
    rfl
  obtain ⟨u, δ⟩ := e
  obtain rfl : δ = 0 := h0
  rw [m.fderiv_totalMap_inl hμ] at he
  have h1 : fderiv ℝ (fun w => m.map (w, μ t)) v u = 0 :=
    Prod.ext (congrArg (fun a : Ambient r d l => a.1) he :)
      (congrArg (fun a : Ambient r d l => a.2.1) he :)
  rw [m.immersive v hv _ (hμI t) (h1.trans (map_zero _).symm)]
  rfl

end Model

end HigherBord
