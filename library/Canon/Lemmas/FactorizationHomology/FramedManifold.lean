import Canon.FactorizationHomology.FramedManifold
import Canon.Lemmas.Bordism.Higher.Submanifold
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Basic facts on framed manifolds

## Main definitions and results

* `FactorizationHomology.isEmbedding_toInf`: `ℝ^r × ℝ^n` is a subspace of `ℝ^∞ × ℝ^n`.
* `FramedManifold.exists_mem`, `eq_of_mem`, `coord_eq_of_mem`: at every point of a framed
  manifold every vector of `ℝ^n` is the vector of coordinates of exactly one tangent vector, and
  every tangent vector has one vector of coordinates.
* `FramedManifold.restrict`: the part of a framed manifold over an open set, and
  `FramedManifold.empty`: the empty framed manifold.
* The manifold of a framed manifold is locally compact.
-/

open Topology Set
open HigherBord

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- Extension by zero is continuous. -/
theorem continuous_toInf (r n : ℕ) : Continuous (toInf r n) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd
  by_cases h : i < r
  · simp only [extendZero, dif_pos h]
    exact (continuous_apply (⟨i, h⟩ : Fin r)).comp continuous_fst
  · simp only [extendZero, dif_neg h]
    exact continuous_const

/-- Extension by zero makes `ℝ^r × ℝ^n` a subspace of `ℝ^∞ × ℝ^n`: the coordinates with index
below `r` are a continuous left inverse. -/
theorem isEmbedding_toInf (r n : ℕ) : IsEmbedding (toInf r n) := by
  refine Topology.IsEmbedding.of_comp (continuous_toInf r n)
    (g := fun y : Inf n => ((fun i : Fin r => y.1 i), y.2)) ?_ ?_
  · fun_prop
  · have : (fun y : Inf n => ((fun i : Fin r => y.1 i), y.2)) ∘ toInf r n = id := by
      funext p
      refine Prod.ext (funext fun i => ?_) rfl
      simp [toInf, extendZero]
    rw [this]
    exact IsEmbedding.id

/-- Extension by zero is injective. -/
theorem toInf_injective (r n : ℕ) : Function.Injective (toInf r n) :=
  (isEmbedding_toInf r n).injective

/-- Extension by zero of zero is zero. -/
theorem toInf_map_zero (r n : ℕ) : toInf r n 0 = 0 :=
  Prod.ext (funext fun i => by simp [toInf, extendZero]) rfl

/-- The part over an open set of the graph of a framed submanifold is the graph of a framed
submanifold: the open part of the submanifold with the restricted trivialisation. -/
theorem IsFramingGraph.inter_open {G : FrGraph n} (h : IsFramingGraph G) {U : Set (Inf n)}
    (hU : IsOpen U) : IsFramingGraph {g | g ∈ G ∧ g.1 ∈ U} := by
  obtain ⟨r, M, φ, hM, hφ, rfl⟩ := h
  let E := (Fin r → ℝ) × (Fin n → ℝ)
  let W : Set E := toInf r n ⁻¹' U
  have hW : IsOpen W := hU.preimage (continuous_toInf r n)
  have hT : ∀ y : E, y ∈ W → tangentSpace (M ∩ W) y = tangentSpace M y := fun y hy =>
    tangentSpace_inter_of_isOpen hW hy
  obtain ⟨φ', hφ'⟩ : ∃ φ' : ∀ y : (M ∩ W : Set E), tangentSpace (M ∩ W) (y : E) ≃ₗ[ℝ] (Fin n → ℝ),
      ∀ y u hu, φ' y ⟨u, hu⟩ = φ ⟨y, y.2.1⟩ ⟨u, (hT y y.2.2).le hu⟩ :=
    ⟨fun y => (LinearEquiv.ofEq _ _ (hT y y.2.2)).trans (φ ⟨y, y.2.1⟩), fun _ _ _ => rfl⟩
  refine ⟨r, M ∩ W, φ', fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨c, F, hc, hF⟩ := hM y hy.1
    exact ⟨c, F, hc, hF.inter_open hW hy.2⟩
  · let e := hφ.homeomorph
    have he : ∀ z : M × (Fin n → ℝ), (e.symm z).1.1 = z.1 := fun z =>
      congrArg Prod.fst (e.apply_symm_apply z)
    let T := {p : (M ∩ W : Set E) × E // p.2 ∈ tangentSpace (M ∩ W) (p.1 : E)}
    let f : T → (M ∩ W : Set E) × (Fin n → ℝ) := fun p => (p.1.1, φ' p.1.1 ⟨p.1.2, p.2⟩)
    let g : T → {p : M × E // p.2 ∈ tangentSpace M (p.1 : E)} := fun p =>
      ⟨(⟨p.1.1, p.1.1.2.1⟩, p.1.2), (hT p.1.1 p.1.1.2.2).le p.2⟩
    let k : (M ∩ W : Set E) × (Fin n → ℝ) → M × (Fin n → ℝ) := fun z => (⟨z.1, z.1.2.1⟩, z.2)
    have hg : Continuous g :=
      Continuous.subtype_mk ((Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) _).prodMk
          (continuous_snd.comp continuous_subtype_val)) _
    have hk : Continuous k :=
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd
    have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp (hφ.continuous.comp hg)).congr fun p => (hφ' p.1.1 p.1.2 p.2).symm)
    have hkf : ∀ p, k (f p) = e (g p) := fun p => Prod.ext rfl (hφ' p.1.1 p.1.2 p.2)
    let inv : (M ∩ W : Set E) × (Fin n → ℝ) → T := fun z =>
      ⟨(z.1, (e.symm (k z)).1.2), by
        have h1 := (e.symm (k z)).2
        rw [he] at h1
        rw [hT _ z.1.2.2]
        exact h1⟩
    have hinv : Continuous inv :=
      Continuous.subtype_mk (continuous_fst.prodMk
        ((continuous_snd.comp continuous_subtype_val).comp (e.symm.continuous.comp hk))) _
    have hgi : ∀ z, g (inv z) = e.symm (k z) := fun z =>
      Subtype.ext (Prod.ext (he (k z)).symm rfl)
    refine (Homeomorph.mk ⟨f, inv, fun p => ?_, fun z => ?_⟩ hf hinv).isHomeomorph
    · have h1 : e.symm (k (f p)) = g p := by rw [hkf, e.symm_apply_apply]
      exact Subtype.ext (Prod.ext rfl (congrArg (fun q => q.1.2) h1))
    · have h1 : k (f (inv z)) = k z := by rw [hkf, hgi, e.apply_symm_apply]
      have h2 : (k (f (inv z))).2 = (k z).2 := congrArg Prod.snd h1
      exact Prod.ext rfl h2
  · ext g
    constructor
    · rintro ⟨⟨y, u, rfl⟩, hyU⟩
      exact ⟨⟨y, y.2, hyU⟩, ⟨u, (hT _ hyU).ge u.2⟩,
        congrArg (fun v => (toInf r n y, toInf r n u, v)) (hφ' ⟨y, y.2, hyU⟩ u _).symm⟩
    · rintro ⟨y, u, rfl⟩
      exact ⟨⟨⟨y, y.2.1⟩, ⟨u, (hT _ y.2.2).le u.2⟩,
        congrArg (fun v => (toInf r n y, toInf r n u, v)) (hφ' y u u.2)⟩, y.2.2⟩

/-- The empty set is the graph of the empty framed manifold. -/
theorem isFramingGraph_empty : IsFramingGraph (∅ : FrGraph n) := by
  refine ⟨0, ∅, fun y => y.2.elim, fun y hy => hy.elim, ?_, ?_⟩
  · exact isHomeomorph_iff_exists_inverse.2 ⟨continuous_of_const fun p => p.1.1.2.elim,
      fun z => z.1.2.elim, fun p => p.1.1.2.elim, fun z => z.1.2.elim,
      continuous_of_const fun z => z.1.2.elim⟩
  · ext g
    exact ⟨fun h => h.elim, fun ⟨y, _⟩ => y.2.elim⟩

namespace FramedManifold

/-- The empty framed manifold. -/
def empty (n : ℕ) : FramedManifold n := ⟨∅, isFramingGraph_empty⟩

theorem isEmpty_support_empty (y : Inf n) : y ∉ (empty n).support :=
  fun ⟨_, _, h⟩ => h.elim

/-- The part of a framed manifold over an open set of `ℝ^∞ × ℝ^n`, a framed manifold. -/
def restrict (M : FramedManifold n) (U : Set (Inf n)) (hU : IsOpen U) : FramedManifold n :=
  ⟨{g | g ∈ M.graph ∧ g.1 ∈ U}, M.isFramingGraph.inter_open hU⟩

theorem mem_support_restrict_iff (M : FramedManifold n) {U : Set (Inf n)} (hU : IsOpen U)
    (y : Inf n) : y ∈ (M.restrict U hU).support ↔ y ∈ M.support ∧ y ∈ U :=
  ⟨fun ⟨u, v, h, hy⟩ => ⟨⟨u, v, h⟩, hy⟩, fun ⟨⟨u, v, h⟩, hy⟩ => ⟨u, v, h, hy⟩⟩

/-- The points of a framed manifold form an `n`-dimensional submanifold of some `ℝ^r × ℝ^n`,
extended by zero. -/
theorem exists_support_eq_image (M : FramedManifold n) :
    ∃ (r : ℕ) (S : Set ((Fin r → ℝ) × (Fin n → ℝ))),
      IsSubmanifold n S ∧ M.support = toInf r n '' S := by
  obtain ⟨r, S, φ, hS, -, hG⟩ := M.isFramingGraph
  refine ⟨r, S, hS, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨u, v, h⟩
    rw [hG] at h
    obtain ⟨x, w, hx⟩ := h
    exact ⟨x, x.2, (congrArg Prod.fst hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨toInf r n 0, φ ⟨x, hx⟩ 0, ?_⟩
    rw [hG]
    exact ⟨⟨x, hx⟩, 0, rfl⟩

/-- At every point of a framed manifold every vector of `ℝ^n` is the vector of coordinates of a
tangent vector. -/
theorem exists_mem (M : FramedManifold n) {y : Inf n} (hy : y ∈ M.support) (v : Fin n → ℝ) :
    ∃ u, (y, u, v) ∈ M.graph := by
  obtain ⟨r, S, φ, -, -, hG⟩ := M.isFramingGraph
  obtain ⟨u, w, h⟩ := hy
  rw [hG] at h
  obtain ⟨x, a, hx⟩ := h
  refine ⟨toInf r n ((φ x).symm v), ?_⟩
  rw [hG]
  have h1 : y = toInf r n x := congrArg (fun g => g.1) hx
  refine ⟨x, (φ x).symm v, Prod.ext h1 (Prod.ext rfl ?_)⟩
  exact ((φ x).apply_symm_apply v).symm

/-- The tangent vector with given coordinates at a point of a framed manifold is unique. -/
theorem eq_of_mem (M : FramedManifold n) {y u u' : Inf n} {v : Fin n → ℝ}
    (h : (y, u, v) ∈ M.graph) (h' : (y, u', v) ∈ M.graph) : u = u' := by
  obtain ⟨r, S, φ, -, -, hG⟩ := M.isFramingGraph
  rw [hG] at h h'
  obtain ⟨x, a, hx⟩ := h
  obtain ⟨x', a', hx'⟩ := h'
  simp only [Prod.mk.injEq] at hx hx'
  obtain rfl : x = x' := Subtype.ext (toInf_injective r n (hx.1.symm.trans hx'.1))
  obtain rfl : a = a' := (φ x).injective (hx.2.2.symm.trans hx'.2.2)
  rw [hx.2.1, hx'.2.1]

/-- The coordinates of a tangent vector at a point of a framed manifold are unique. -/
theorem coord_eq_of_mem (M : FramedManifold n) {y u : Inf n} {v v' : Fin n → ℝ}
    (h : (y, u, v) ∈ M.graph) (h' : (y, u, v') ∈ M.graph) : v = v' := by
  obtain ⟨r, S, φ, -, -, hG⟩ := M.isFramingGraph
  rw [hG] at h h'
  obtain ⟨x, a, hx⟩ := h
  obtain ⟨x', a', hx'⟩ := h'
  simp only [Prod.mk.injEq] at hx hx'
  obtain rfl : x = x' := Subtype.ext (toInf_injective r n (hx.1.symm.trans hx'.1))
  obtain rfl : a = a' := Subtype.ext (toInf_injective r n (hx.2.1.symm.trans hx'.2.1))
  rw [hx.2.2, hx'.2.2]

/-- A submanifold of a vector space is locally closed, so the manifold of a framed manifold is
locally compact. -/
instance instLocallyCompactSpaceSupport (M : FramedManifold n) :
    LocallyCompactSpace M.support := by
  obtain ⟨r, S, hS, hsupp⟩ := M.exists_support_eq_image
  choose c F hc hF using hS
  choose U hU hxU hSU using fun x hx => (hF x hx).2.2
  have hopen : IsOpen (⋃ (x) (hx : x ∈ S), U x hx) :=
    isOpen_iUnion fun x => isOpen_iUnion fun hx => hU x hx
  have hloc : IsLocallyClosed S := by
    refine ⟨⋃ (x) (hx : x ∈ S), U x hx, closure S, hopen, isClosed_closure, Set.ext fun y =>
      ⟨fun hy => ⟨Set.mem_iUnion₂.2 ⟨y, hy, hxU y hy⟩, subset_closure hy⟩, ?_⟩⟩
    rintro ⟨hyV, hyS⟩
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 hyV
    have h1 : y ∈ closure (S ∩ U x hx) := (hU x hx).closure_inter ⟨hyS, hy⟩
    have h2 : IsClosed (F x hx ⁻¹' {0}) :=
      isClosed_singleton.preimage (hF x hx).1.continuous
    have h3 : S ∩ U x hx ⊆ F x hx ⁻¹' {0} := fun z hz => by
      rw [hSU x hx] at hz
      exact hz.1
    have h4 : y ∈ S ∩ U x hx := by
      rw [hSU x hx]
      exact ⟨closure_minimal h3 h2 h1, hy⟩
    exact h4.1
  have := hloc.locallyCompactSpace
  exact ((isEmbedding_toInf r n).homeomorphImage S |>.trans
    (Homeomorph.setCongr hsupp.symm)).locallyCompactSpace_iff.1 this

end FramedManifold

end FactorizationHomology
