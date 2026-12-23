/-
Bordisms with coloured boundary that are products near the boundary.
-/
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.CollaredStructure
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Bordisms with coloured boundary that are products near the boundary

A bordism with coloured boundary is the part in a half-space of a structured bordism that crosses
the bounding hyperplane transversally. If it is a product near the hyperplane, then it is the same
as a manifold with boundary and a specified collar, with a structure on this manifold alone.

## Main definitions and result

* `HigherBord.PBordSimplex.half`, `HigherBord.StrSimplex.half`: the part in the half-space, as a
  manifold with boundary and a specified collar.
* `HigherBord.exists_stableBdryTuple_iff`: the characterisation.
-/

open Bundle Set Function
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- Off the hyperplane the part of a set in the half-space has the equations of the set. -/
theorem HasEquationAt.inter_half {J : Set (Fin d)} {M : Set (Total (r + 1) d l)}
    {x : Total (r + 1) d l} (h : HasEquationAt n J M x) (h0 : 0 < x.1 0) :
    HasEquationAt n J (M ∩ {x | 0 ≤ x.1 0}) x :=
  (HasEquationAt.translate (M := M) (a := 0) (by simpa using h) isOpen_Ioi h0 fun y hy => by
    simpa using fun _ => le_of_lt hy).1

variable {I : ∀ i, IntSimplex (k i) l}

/-- The part in the half-space of a family of bordisms that is a product near the hyperplane. -/
def PBordSimplex.half (τ : PBordSimplex (r + 1) n d k l) (hI : τ.I = I) (h : ∃ ε > 0, ∀ x ∈ τ.M,
    0 ≤ x.1 0 → x.1 0 < ε → ∀ a, 0 ≤ a → a < ε → (update x.1 0 a, x.2) ∈ τ.M) :
    CollaredFamily r n (boxDomain I) where
  M := τ.M ∩ {x | 0 ≤ x.1 0}
  subset_base x hx := hI ▸ τ.subset_box x hx.1
  nonneg x hx := hx.2
  exists_collar := by
    obtain ⟨ε, hε, h⟩ := h
    exact ⟨ε, hε, fun x hx hxε a ha haε => ⟨h x hx.1 hx.2 hxε a ha haε, by simpa using ha⟩⟩
  isClosed x hx hxI := ⟨τ.isClosed x (closure_mono inter_subset_left hx) (hI.symm ▸ hxI),
    (isClosed_le continuous_const (by fun_prop)).closure_subset
      (closure_mono inter_subset_right hx)⟩
  hasEquationAt _ hx h0 := hI ▸ (τ.hasEquationAt hx.1).inter_half h0

/-- The vertical tangent spaces of the part in the half-space, with the cylinder attached, are those
of the family. -/
theorem PBordSimplex.verticalSpace_half (τ : PBordSimplex (r + 1) n d k l) (hI : τ.I = I)
    (h : ∃ ε > 0, ∀ x ∈ τ.M, 0 ≤ x.1 0 → x.1 0 < ε → ∀ a, 0 ≤ a → a < ε →
      (update x.1 0 a, x.2) ∈ τ.M) {x : Total (r + 1) d l} (hx : x ∈ (τ.half hI h).M) :
    verticalSpace (τ.half hI h).cylinder x = verticalSpace τ.M x := by
  have h2 (z : Total (r + 1) d l) (hz : 0 < z.1 0) : z ∈ (τ.half hI h).cylinder ↔ z ∈ τ.M := by
    rw [(τ.half hI h).mem_cylinder_iff hz.le]
    exact and_iff_left hz.le
  have h1 {y : Total (r + 1) d l} (hy : y ∈ τ.M) (hy0 : 0 < y.1 0) :
      verticalSpace (τ.half hI h).cylinder y = verticalSpace τ.M y := by
    simpa using (HasEquationAt.translate (M := τ.M) (a := 0) (by simpa using τ.hasEquationAt hy)
      isOpen_Ioi hy0 fun z hz => by simpa using h2 z hz).2 ((h2 y hy0).2 hy)
  have hx0 : 0 ≤ x.1 0 := hx.2
  rcases hx0.eq_or_lt' with h0 | h0
  · -- on the hyperplane pass to the limit
    obtain ⟨ε, hε, hσ⟩ := (τ.half hI h).exists_hasCollar
    have hxc := ((τ.half hI h).mem_cylinder_iff hx0).2 hx
    have h3 (a : ℝ) (ha : 0 < a) (haε : a < ε) : (update x.1 0 a, x.2) ∈ τ.M ∧
        verticalSpace (τ.half hI h).cylinder x = verticalSpace τ.M (update x.1 0 a, x.2) := by
      have h4 := (h2 (update x.1 0 a, x.2) (by simpa using ha)).1
        (hσ x hxc (h0.trans_lt hε) a haε)
      exact ⟨h4, ((τ.half hI h).verticalSpace_update hσ hxc (h0.trans_lt hε) haε).symm.trans
        (h1 h4 (by simpa using ha))⟩
    have h5 := h3 (ε / 2) (half_pos hε) (half_lt_self hε)
    refine Submodule.eq_of_le_of_finrank_eq (fun v hv => ?_)
      (by rw [h5.2, τ.finrank_verticalSpace h5.1, τ.finrank_verticalSpace hx.1])
    have h6 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < ε := Ioo_mem_nhdsGT hε
    refine τ.mem_verticalSpace_of_tendsto hx.1 (f := 𝓝[>] (0 : ℝ)) (y := fun a =>
      (update x.1 0 a, x.2)) (v := fun _ => v) ?_ (h6.mono fun a ha => (h3 a ha.1 ha.2).1)
        (h6.mono fun a ha => (h3 a ha.1 ha.2).2 ▸ hv) tendsto_const_nhds
    have h7 : Continuous fun a : ℝ => update x.1 0 a := continuous_const.update 0 continuous_id
    have h8 := ((h7.prodMk (continuous_const (y := x.2))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [show (update x.1 0 0, x.2) = x from
      Prod.ext ((congrArg (update x.1 0) h0.symm).trans (update_eq_self ..)) rfl] at h8
  · exact h1 hx.1 h0

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The structure on the part in the half-space. -/
def StrSimplex.half (τ : StrSimplex F E (r + 1) n d k l) (hI : τ.I = I) (h : ∃ ε > 0, ∀ x ∈ τ.M,
    0 ≤ x.1 0 → x.1 0 < ε → ∀ a, 0 ≤ a → a < ε → (update x.1 0 a, x.2) ∈ τ.M) :
    (τ.toPBordSimplex.half hI h).Str F E where
  base x := τ.base ⟨x.1, x.2.1⟩
  continuous_base := τ.continuous_base.comp (continuous_subtype_val.subtype_mk _)
  triv x := (LinearEquiv.ofEq _ _ (τ.verticalSpace_half hI h x.2)).trans (τ.triv ⟨x.1, x.2.1⟩)
  continuous_triv := by
    have h1 : Continuous fun q : (τ.toPBordSimplex.half hI h).bundle =>
        (⟨q.1, q.2.1.1, (τ.verticalSpace_half hI h q.2.1).le q.2.2⟩ : verticalBundle τ.M) :=
      continuous_subtype_val.subtype_mk _
    exact τ.continuous_triv.comp h1

/-- The graph of the structure on the part in the half-space. -/
theorem StrSimplex.graph_half (τ : StrSimplex F E (r + 1) n d k l) (hI : τ.I = I)
    (h : ∃ ε > 0, ∀ x ∈ τ.M, 0 ≤ x.1 0 → x.1 0 < ε → ∀ a, 0 ≤ a → a < ε →
      (update x.1 0 a, x.2) ∈ τ.M) :
    (τ.half hI h).graph = τ.graphInf ∩ GraphInf.halfSpace F E d l := by
  have h4 (v : Fin (r + 1) → ℝ) : extendZero (r + 1) v 0 = v 0 := by simp [extendZero]
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨⟨q.1, q.2.1.1, (τ.verticalSpace_half hI h q.2.1).le q.2.2⟩, rfl⟩,
      q.2.1.2.trans_eq (h4 q.1.1.1).symm⟩
  · rintro ⟨⟨q, rfl⟩, hq⟩
    have hq0 : 0 ≤ q.1.1.1 0 := h4 q.1.1.1 ▸ hq
    exact ⟨⟨q.1, ⟨q.2.1, hq0⟩, (τ.verticalSpace_half hI h (x := q.1.1) ⟨q.2.1, hq0⟩).ge q.2.2⟩, rfl⟩

/-- The empty manifold has a specified collar. -/
def CollaredFamily.empty (r n : ℕ) (D : CutDomain d l) : CollaredFamily r n D where
  M := ∅
  subset_base _ hx := hx.elim
  nonneg _ hx := hx.elim
  exists_collar := ⟨1, one_pos, fun _ hx => hx.elim⟩
  isClosed _ hx := by simp at hx
  hasEquationAt _ hx := hx.elim

/-- The structure on the empty manifold. -/
def CollaredFamily.Str.empty (D : CutDomain d l) : (CollaredFamily.empty r n D).Str F E where
  base x := x.2.elim
  continuous_base := continuous_iff_continuousAt.2 fun x => x.2.elim
  triv x := x.2.elim
  continuous_triv := continuous_iff_continuousAt.2 fun q => q.2.1.elim

/-- **The bordisms with coloured boundary that are products near the hyperplane** are the structured
manifolds with boundary and a specified collar, if `d` is positive: a tuple `G` of subsets of the
graph space that are products there is a simplex exactly if it consists of the graphs of
`(X, E)`-structures on disjoint manifolds with boundary and a specified collar. The structures are
given on these manifolds alone. -/
theorem exists_stableBdryTuple_iff (hd : 0 < d) {I : ∀ i, IntSimplex (k i) l}
    {G : Fin m → Set (GraphInf F E d l)} (hG : ∀ β, ∃ ε > 0, ∀ y ∈ GraphInf.support F E (G β),
      y.1 0 < ε → ∀ a, 0 ≤ a → a < ε → (update y.1 0 a, y.2) ∈ GraphInf.support F E (G β)) :
    (∃ p : StableBdryTuple F E n d m k l, p.1 = (I, G)) ↔
      ∃ (r : ℕ) (σ : Fin m → CollaredFamily r n (boxDomain I)) (s : ∀ β, (σ β).Str F E),
        (∀ β, Bornology.IsBounded (Prod.fst '' (σ β).M)) ∧
          Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧ ∀ β, (s β).graph = G β := by
  refine ⟨?_, fun ⟨r, σ, s, hb, hσ, hs⟩ => ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, hqI, htr, hqG⟩ := p.2
    rw [hp] at hqI htr hqG
    obtain ⟨⟨r, hτ⟩, hdisj⟩ := q.2
    choose τ hτI hτG using hτ
    have hGτ (β) : G β = (τ β).graphInf ∩ GraphInf.halfSpace F E d l := by
      rw [hτG]
      exact hqG β
    obtain _ | r := r
    · -- in `ℝ^0` only the empty set is transverse to the hyperplane
      have h0 (v : Fin 0 → ℝ) : extendZero 0 v 0 = 0 := by simp [extendZero]
      have h1 (β) : G β = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        rw [hGτ] at hz
        obtain ⟨⟨q, rfl⟩, -⟩ := hz
        obtain ⟨z, hz, -, h2⟩ := (htr β).1 _ ((hτG β).le ⟨q, rfl⟩) (h0 q.1.1.1)
        obtain ⟨q', rfl⟩ := (hτG β).ge hz
        exact h2 (h0 q'.1.2.1)
      exact ⟨0, fun _ => .empty 0 n _, fun _ => .empty _, fun _ => by
          simp [CollaredFamily.empty], fun _ _ _ => disjoint_empty _,
        fun β => by
          rw [h1]
          exact eq_empty_of_forall_notMem fun _ ⟨q, _⟩ => q.2.1.elim⟩
    have h0 (v : Fin (r + 1) → ℝ) : extendZero (r + 1) v 0 = v 0 := by simp [extendZero]
    have hM (β : Fin m) (x : Total (r + 1) d l) :
        x.toInf ∈ GraphInf.support F E (G β) ↔ x ∈ (τ β).M ∧ 0 ≤ x.1 0 := by
      rw [hGτ]
      refine ⟨?_, fun hx => ⟨_, ⟨⟨⟨(x, 0), hx.1, Submodule.zero_mem _⟩, rfl⟩,
        hx.2.trans_eq (h0 x.1).symm⟩, rfl⟩⟩
      rintro ⟨_, ⟨⟨q, rfl⟩, hq⟩, hqx⟩
      obtain rfl := Total.toInf_injective hqx
      exact ⟨q.2.1, h0 q.1.1.1 ▸ hq⟩
    have h (β) : ∃ ε > 0, ∀ x ∈ (τ β).M, 0 ≤ x.1 0 → x.1 0 < ε → ∀ a, 0 ≤ a → a < ε →
        (update x.1 0 a, x.2) ∈ (τ β).M := by
      obtain ⟨ε, hε, h2⟩ := hG β
      refine ⟨ε, hε, fun x hx hx0 hxε a ha haε => ((hM β _).1 ?_).1⟩
      convert h2 _ ((hM β x).2 ⟨hx, hx0⟩) ((h0 x.1).trans_lt hxε) a ha haε using 1
      refine Prod.ext (funext fun i => ?_) rfl
      rcases eq_or_ne i 0 with rfl | hi
      · simp [Total.toInf, h0]
      · by_cases hir : i < r + 1
        · simp [Total.toInf, extendZero, hi, hir, Fin.ext_iff, update]
        · simp [Total.toInf, extendZero, hi, hir]
    have hI (β) : (τ β).I = I := (hτI β).trans hqI
    refine ⟨r, fun β => (τ β).toPBordSimplex.half (hI β) (h β), fun β => (τ β).half (hI β) (h β),
      fun β => (τ β).isBounded.subset (image_mono inter_subset_left),
      fun β β' hβ => Set.disjoint_left.2 fun x hx hx' => ?_,
      fun β => ((τ β).graph_half (hI β) (h β)).trans (hGτ β).symm⟩
    have h3 (β) (hx : x ∈ (τ β).M) : x.toInf ∈ GraphInf.support F E (q.1.2 β) :=
      hτG β ▸ (τ β).image_graphInf.ge ⟨x, hx, rfl⟩
    exact Set.disjoint_left.1 (hdisj hβ) (h3 β hx.1) (h3 β' hx'.1)
  · obtain ⟨p, hp⟩ := CollaredFamily.exists_stableBdryTuple hd hb hσ s
    exact ⟨p, hp.trans (Prod.ext rfl (funext hs))⟩

end HigherBord
