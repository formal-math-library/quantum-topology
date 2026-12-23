import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Move
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.StandardSequences
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Link

/-!
# The vectors moved by a move

At one parameter a move is given by smooth maps of one `ℝ^M` that holds all the doubles, and its
graph sends a point and vector of a stratum of the fibre to their images under the map and its
derivative.  Within the width of the bands this commutes with the moves of radial coordinates
and with the projections to the deeper strata, on vectors as on points.

## Main results

* `CobordismSingularities.StrataSmoothing.mem_linkVectors_iff`: the vectors of a stratum of a
  fibre are the tangent vectors of its double at points with nonnegative radial coordinates.
* `mem_moveGraph_iff`: the graph of a move in one `ℝ^M`.
* `IsMove.exists_width`: the compatibility with the bands on vectors.
* `IsMove.comp`: moves pull back along continuous maps of parameters.
* `IsMove.isSmoothingMap`: a move over all parameters moves the vectors as a smoothing does.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

section TangentMaps

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {A : Set E} {a v : E} {f g : E → F} {f' g' : E →L[ℝ] F}

/-- Two maps that agree on a set near a point have derivatives that agree on its tangent
vectors. -/
theorem apply_eq_of_eventuallyEq_on (hf : HasFDerivAt f f' a) (hg : HasFDerivAt g g' a)
    (h : ∀ᶠ x in 𝓝 a, x ∈ A → f x = g x)
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ A a)) : f' v = g' v := by
  have key : tangentConeAt ℝ A a ⊆ LinearMap.ker (f' - g').toLinearMap := by
    intro y hy
    obtain ⟨O, hO, hOh⟩ := h.exists_mem
    rw [← tangentConeAt_congr (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hO))] at hy
    have hy' := ((hf.sub hg).hasFDerivWithinAt (s := A ∩ O)).mapsTo_tangent_cone hy
    refine tangentConeAt_subset_zero (𝕜 := ℝ) (fun hacc ↦ ?_) hy'
    have hsub : (fun x ↦ f x - g x) '' (A ∩ O) ⊆ {0} := by
      rintro _ ⟨x, ⟨hxA, hxO⟩, rfl⟩
      exact sub_eq_zero.2 (hOh x hxO hxA)
    have hacc' := hacc.mono (principal_mono.2 hsub)
    rw [accPt_principal_iff_nhdsWithin] at hacc'
    have hc := mem_closure_iff_nhdsWithin_neBot.2 hacc'
    have h0 := closure_minimal sdiff_subset isClosed_singleton hc
    rw [mem_singleton_iff] at h0
    rw [h0, Set.sdiff_self, closure_empty] at hc
    exact hc
  exact sub_eq_zero.1 (Submodule.span_le.2 key hv :)

/-- A linear map that vanishes on a set vanishes on its tangent vectors. -/
theorem apply_eq_zero_of_eqOn (L : E →L[ℝ] F) (hA : ∀ x ∈ A, L x = 0)
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ A a)) : L v = 0 :=
  apply_eq_of_eventuallyEq_on L.hasFDerivAt (hasFDerivAt_const (0 : F) a)
    (Eventually.of_forall hA) hv

/-- The derivative of a map that carries a set near a point into another carries tangent vectors
to tangent vectors. -/
theorem apply_mem_tangent_of_mapsTo {B : Set F} (hf : HasFDerivAt f f' a)
    (h : ∀ᶠ x in 𝓝 a, x ∈ A → f x ∈ B)
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ A a)) :
    f' v ∈ Submodule.span ℝ (tangentConeAt ℝ B (f a)) := by
  have key : tangentConeAt ℝ A a ⊆
      (Submodule.span ℝ (tangentConeAt ℝ B (f a))).comap f'.toLinearMap := by
    intro y hy
    obtain ⟨O, hO, hOh⟩ := h.exists_mem
    rw [← tangentConeAt_congr (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hO))] at hy
    have hy' := (hf.hasFDerivWithinAt (s := A ∩ O)).mapsTo_tangent_cone hy
    refine Submodule.subset_span (tangentConeAt_mono ?_ hy')
    rintro _ ⟨x, ⟨hxA, hxO⟩, rfl⟩
    exact hOh x hxO hxA
  exact Submodule.span_le.2 key hv

end TangentMaps

/-- A sequence with no entries from `N` on is that of its first `N` entries. -/
theorem eq_extendZero_restrict {N : ℕ} {f : ℕ → ℝ} (hf : ∀ i, N ≤ i → f i = 0) :
    f = extendZero N fun i ↦ f i :=
  funext fun i ↦ by
    unfold extendZero
    split_ifs with h
    · rfl
    · exact hf i (not_lt.1 h)

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The tangent space in `ℝ^M` of the double of a stratum of the fibre over a label. -/
noncomputable abbrev doubleTangent (j : Fin (k + 1)) (x : X.topBundle.Base) {M : ℕ}
    (e : Fin M → ℝ) : Submodule ℝ (Fin M → ℝ) :=
  Submodule.span ℝ (tangentConeAt ℝ {e' | extendZero M e' ∈ doublePoints X j x} e)

/-- The strata of the fibres of the greatest codimension are regular. -/
theorem isRegularLink_last (j : Fin (k + 1)) :
    Extend.IsRegularLink X.toStructuredShape (Fin.last k) j :=
  Extend.isRegularLink_of_isLinkFibre (X := X.toStructuredShape) (i := Fin.last k)
    (Nat.lt_of_succ_le X.length_le) (X.isLink _) j

variable {X} {j : Fin (k + 1)} {x : X.topBundle.Base} {q : PointVector} {M : ℕ}

/-- The radial coordinates of a point of a stratum of a fibre are nonnegative. -/
theorem nonneg_of_mem_linkVectors
    (hq : (x, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j) {p : ℕ}
    (hp : p < k - (j : ℕ)) : 0 ≤ q.1 p := by
  obtain ⟨r, σ, -, -, hfwd, -⟩ := exists_fibreCylinder X.toStructuredShape (Fin.last k) j
    (X.isLink _) (x := x)
  obtain ⟨e, u, v, rfl, -, hpos, -⟩ := hfwd q hq _
    (by simpa using isSlabTime_slabTime_add (n := n) (Fin.last k) (δ := 0) (by norm_num)
          fun _ _ ↦ rfl) (ExtSimplex.vertex 0)
  show 0 ≤ extendZero r e p
  unfold extendZero
  split_ifs with h
  · exact hpos ⟨p, h⟩ hp
  · exact le_rfl

/-- A point of a stratum of a fibre is a point of its double. -/
theorem fst_mem_doublePoints (hq : (x, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j) :
    q.1 ∈ doublePoints X j x := by
  show (x, (foldSeq (k - (j : ℕ)) q.1, (0 : ℕ → ℝ))) ∈
    X.toStructuredShape.linkVectors (Fin.last k) j
  rw [foldSeq_of_nonneg fun p hp ↦ nonneg_of_mem_linkVectors hq hp]
  exact (isRegularLink_last X j).zero_mem (u := q.2) hq

/-- Outside the coordinates of the doubles the vectors of a stratum of a fibre vanish. -/
theorem eq_zero_of_mem_linkVectors
    (hM : ∀ e ∈ doublePoints X j x, ∃ f : Fin M → ℝ, e = extendZero M f)
    (hq : (x, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j) {p : ℕ} (hp : M ≤ p) :
    q.1 p = 0 ∧ q.2 p = 0 := by
  have h0 : ∀ e ∈ doublePoints X j x, e p = 0 := fun e he ↦ by
    obtain ⟨f, rfl⟩ := hM e he
    exact dif_neg hp.not_gt
  refine ⟨h0 _ (fst_mem_doublePoints hq), ?_⟩
  obtain ⟨R, hR⟩ := (isRegularLink_last X j).bound x
  rcases le_or_gt R p with hRp | hRp
  · exact (hR q hq p hRp).2
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨e, rfl⟩ : ∃ e : Fin R → ℝ, q₁ = extendZero R e :=
    ⟨fun i ↦ q₁ i, eq_extendZero_restrict fun i hi ↦ (hR _ hq i hi).1⟩
  obtain ⟨u, rfl⟩ : ∃ u : Fin R → ℝ, q₂ = extendZero R u :=
    ⟨fun i ↦ q₂ i, eq_extendZero_restrict fun i hi ↦ (hR _ hq i hi).2⟩
  have hu : u ∈ doubleTangent X j x e :=
    ((isFibrewiseSubmanifold_fibreDouble X.toStructuredShape (Fin.last k) j (X.isLink _)
      (Nat.lt_of_succ_le X.length_le) (x := x) hR).2.2 e (fst_mem_doublePoints hq)
      (fun i hi ↦ by
        simpa [extendZero] using nonneg_of_mem_linkVectors hq (p := (i : ℕ)) hi) u).2 hq
  show extendZero R u p = 0
  rw [extendZero, dif_pos hRp]
  refine apply_eq_zero_of_eqOn
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R ↦ ℝ) ⟨p, hRp⟩) (fun e' he' ↦ ?_) hu
  have h := h0 _ he'
  rwa [extendZero, dif_pos hRp] at h

/-- **The vectors of a stratum of a fibre** are the tangent vectors of its double at the points
with nonnegative radial coordinates. -/
theorem mem_linkVectors_iff
    (hM : ∀ e ∈ doublePoints X j x, ∃ f : Fin M → ℝ, e = extendZero M f) :
    (x, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j ↔
      ∃ e v : Fin M → ℝ, q = (extendZero M e, extendZero M v) ∧
        extendZero M e ∈ doublePoints X j x ∧
        (∀ p < k - (j : ℕ), 0 ≤ extendZero M e p) ∧ v ∈ doubleTangent X j x e := by
  have hz : ∀ q, (x, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j → ∀ p, M ≤ p →
      q.1 p = 0 ∧ q.2 p = 0 := fun q hq p hp ↦ eq_zero_of_mem_linkVectors hM hq hp
  have hiff := (isFibrewiseSubmanifold_fibreDouble X.toStructuredShape (Fin.last k) j
    (X.isLink _) (Nat.lt_of_succ_le X.length_le) (x := x) hz).2.2
  constructor
  · intro hq
    have hd := fst_mem_doublePoints hq
    have hn := fun p (hp : p < k - (j : ℕ)) ↦ nonneg_of_mem_linkVectors hq hp
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨e, rfl⟩ : ∃ e : Fin M → ℝ, q₁ = extendZero M e :=
      ⟨fun i ↦ q₁ i, eq_extendZero_restrict fun i hi ↦ (hz _ hq i hi).1⟩
    obtain ⟨u, rfl⟩ : ∃ u : Fin M → ℝ, q₂ = extendZero M u :=
      ⟨fun i ↦ q₂ i, eq_extendZero_restrict fun i hi ↦ (hz _ hq i hi).2⟩
    refine ⟨e, u, rfl, hd, hn, (hiff e hd (fun i hi ↦ ?_) u).2 hq⟩
    simpa [extendZero] using hn i hi
  · rintro ⟨e, v, rfl, hd, hn, hv⟩
    exact (hiff e hd (fun i hi ↦ by simpa [extendZero] using hn i hi) v).1 hv

/-- The double of a stratum of a fibre has the dimension of the stratum. -/
theorem finrank_doubleTangent
    (hM : ∀ e ∈ doublePoints X j x, ∃ f : Fin M → ℝ, e = extendZero M f) {e : Fin M → ℝ}
    (he : extendZero M e ∈ doublePoints X j x) :
    Module.finrank ℝ (doubleTangent X j x e) = k - (j : ℕ) :=
  ((isFibrewiseSubmanifold_fibreDouble X.toStructuredShape (Fin.last k) j (X.isLink _)
      (Nat.lt_of_succ_le X.length_le) (x := x) fun _ hq _ hp ↦
      eq_zero_of_mem_linkVectors hM hq hp).2.1).finrank_span_tangentConeAt
    (p := (e, ExtSimplex.vertex 0)) he

section Graph

variable {u : ExtSimplex l → X.topBundle.Base} {N : ℕ}
  {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ} {s : ExtSimplex l}

/-- Moved points and vectors in coordinates holding the double: the graph sends them to their
images under the map and its derivative. -/
theorem mem_moveGraph_iff {Ψ : (Fin M → ℝ) → (Fin N → ℝ)} (hΨ : ContDiff ℝ ∞ Ψ)
    (hM : ∀ e ∈ doublePoints X j (u s), ∃ f : Fin M → ℝ, e = extendZero M f)
    (heq : ∀ e, extendZero M e ∈ doublePoints X j (u s) →
      σ j s (extendZero M e) = extendZero N (Ψ e)) {y : PointVector} :
    ((s, q), y) ∈ moveGraph X u N σ j ↔
      ∃ e v : Fin M → ℝ, q = (extendZero M e, extendZero M v) ∧
        (u s, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j ∧
        y = (extendZero N (Ψ e), extendZero N (fderiv ℝ Ψ e v)) := by
  constructor
  · rintro ⟨hq, M', Ψ', e', v', hΨ', hM', heq', rfl, rfl⟩
    obtain ⟨e, v, hev, hd, -, hv⟩ := (mem_linkVectors_iff hM).1 hq
    obtain ⟨he, hv'⟩ := Prod.mk.inj hev
    refine ⟨e, v, hev, hq, ?_⟩
    have hpad : ∀ f : Fin M → ℝ, extendZero M f ∈ doublePoints X j (u s) →
        extendZero M' (padTo M M' f) = extendZero M f := fun f hf ↦ by
      obtain ⟨g, hg⟩ := hM' _ hf
      exact extendZero_padTo fun p hp ↦ by rw [hg]; exact dif_neg hp.not_gt
    have he' : padTo M M' e = e' := extendZero_injective M' ((hpad e hd).trans he.symm)
    have hpv : padTo M M' v = v' := extendZero_injective M' <| by
      refine (extendZero_padTo fun p hp ↦ ?_).trans hv'.symm
      rw [← hv']
      exact dif_neg hp.not_gt
    have hagree : ∀ f : Fin M → ℝ, extendZero M f ∈ doublePoints X j (u s) →
        Ψ' (padTo M M' f) = Ψ f := fun f hf ↦ extendZero_injective N <| by
      rw [← heq' _ ((hpad f hf).symm ▸ hf), hpad f hf, heq f hf]
    have hd₁ : HasFDerivAt (fun f ↦ Ψ' (padTo M M' f))
        ((fderiv ℝ Ψ' e').comp (padTo M M')) e := by
      rw [← he']
      exact ((hΨ'.differentiable (by simp)) _).hasFDerivAt.comp e (padTo M M').hasFDerivAt
    have hval := apply_eq_of_eventuallyEq_on hd₁ ((hΨ.differentiable (by simp)) e).hasFDerivAt
      (Eventually.of_forall hagree) hv
    rw [ContinuousLinearMap.comp_apply, hpv] at hval
    rw [← hagree e hd, he', hval]
  · rintro ⟨e, v, hq, hmem, rfl⟩
    exact ⟨hmem, M, Ψ, e, v, hΨ, hM, heq, hq, rfl⟩

variable (X u N σ) in
/-- At a parameter the move is given by smooth maps of `ℝ^M`, which holds all the doubles, with
injective derivatives on their tangent spaces. -/
structure IsMoveAt (s : ExtSimplex l) (M : ℕ)
    (Ψ : Fin (k + 1) → (Fin M → ℝ) → (Fin N → ℝ)) : Prop where
  le : k ≤ M
  smooth : ∀ j, ContDiff ℝ ∞ (Ψ j)
  exists_eq : ∀ j, ∀ e ∈ doublePoints X j (u s), ∃ f : Fin M → ℝ, e = extendZero M f
  eq : ∀ j, ∀ e, extendZero M e ∈ doublePoints X j (u s) →
    σ j s (extendZero M e) = extendZero N (Ψ j e)
  injective : ∀ j, ∀ e, extendZero M e ∈ doublePoints X j (u s) →
    ∀ v ∈ doubleTangent X j (u s) e, fderiv ℝ (Ψ j) e v = 0 → v = 0

/-- The graph of a move at a parameter where it is given in one `ℝ^M`. -/
theorem IsMoveAt.mem_moveGraph_iff {Ψ : Fin (k + 1) → (Fin M → ℝ) → (Fin N → ℝ)}
    (h : IsMoveAt X u N σ s M Ψ) {y : PointVector} :
    ((s, q), y) ∈ moveGraph X u N σ j ↔
      ∃ e v : Fin M → ℝ, q = (extendZero M e, extendZero M v) ∧
        extendZero M e ∈ doublePoints X j (u s) ∧
        (∀ p < k - (j : ℕ), 0 ≤ extendZero M e p) ∧ v ∈ doubleTangent X j (u s) e ∧
        y = (extendZero N (Ψ j e), extendZero N (fderiv ℝ (Ψ j) e v)) := by
  rw [StrataSmoothing.mem_moveGraph_iff (h.smooth j) (h.exists_eq j) (h.eq j)]
  refine exists₂_congr fun e v ↦ and_congr_right fun hq ↦ ?_
  rw [StrataSmoothing.mem_linkVectors_iff (h.exists_eq j)]
  constructor
  · rintro ⟨⟨e', v', he, hd, hn, hv⟩, hy⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hq.symm.trans he)
    obtain rfl := extendZero_injective M h1
    obtain rfl := extendZero_injective M h2
    exact ⟨hd, hn, hv, hy⟩
  · rintro ⟨hd, hn, hv, hy⟩
    exact ⟨⟨e, v, hq, hd, hn, hv⟩, hy⟩

variable {C : Set (ExtSimplex l)}

/-- At every parameter a move is given by smooth maps of one `ℝ^M`. -/
theorem IsMove.exists_moveAt (h : IsMove X u C N σ) (hs : s ∈ C) :
    ∃ M Ψ, IsMoveAt X u N σ s M Ψ := by
  choose U _ hsU M Ψ hk hΨ hspec using fun j ↦ h.smooth j s hs
  set L := Finset.univ.sup M
  have hML : ∀ j, M j ≤ L := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  have hspec' := fun j ↦ hspec j s ⟨hsU j, hs⟩
  have hzero : ∀ j, ∀ e : Fin L → ℝ, extendZero L e ∈ doublePoints X j (u s) →
      extendZero (M j) (padTo L (M j) e) = extendZero L e := fun j e he ↦ by
    obtain ⟨f, hf⟩ := (hspec' j).1 _ he
    exact extendZero_padTo fun p hp ↦ by rw [hf]; exact dif_neg hp.not_gt
  refine ⟨L, fun j e ↦ Ψ j s (padTo L (M j) e), (hk 0).trans (hML 0),
    fun j ↦ ((hΨ j).1 s ⟨hsU j, hs⟩).comp (padTo L (M j)).contDiff, fun j e he ↦ ?_,
    fun j e he ↦ ?_, fun j e he v hv h0 ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := (hspec' j).1 e he
    exact ⟨padTo (M j) L f, (extendZero_padTo_of_le (hML j) f).symm⟩
  · have he' : extendZero (M j) (padTo L (M j) e) ∈ doublePoints X j (u s) :=
      (hzero j e he).symm ▸ he
    rw [← hzero j e he, ((hspec' j).2 _ he').1]
  · have he' : extendZero (M j) (padTo L (M j) e) ∈ doublePoints X j (u s) :=
      (hzero j e he).symm ▸ he
    have hd : HasFDerivAt (fun f ↦ Ψ j s (padTo L (M j) f))
        ((fderiv ℝ (Ψ j s) (padTo L (M j) e)).comp (padTo L (M j))) e :=
      (((hΨ j).1 s ⟨hsU j, hs⟩).differentiable (by simp) _).hasFDerivAt.comp e
        (padTo L (M j)).hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply] at h0
    have hv' := ((hspec' j).2 _ he').2 _ (apply_mem_tangent_of_mapsTo
      (B := {e' | extendZero (M j) e' ∈ doublePoints X j (u s)})
      (padTo L (M j)).hasFDerivAt (Eventually.of_forall fun f hf ↦ by
        show extendZero (M j) (padTo L (M j) f) ∈ doublePoints X j (u s)
        rwa [hzero j f hf]) hv) h0
    funext p
    rcases lt_or_ge (p : ℕ) (M j) with hp | hp
    · have := congrFun hv' ⟨p, hp⟩
      rw [padTo_apply] at this
      simpa [extendZero] using this
    · refine apply_eq_zero_of_eqOn (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℝ) p)
        (fun f hf ↦ ?_) hv
      have h1 := congrFun (hzero j f hf) p
      rw [extendZero, dif_neg hp.not_gt, extendZero, dif_pos p.isLt] at h1
      exact h1.symm

variable {y : PointVector}

/-- Moved points and vectors lie in the coordinates of the stratum off the slots, below `N`. -/
theorem IsMove.apply_eq_zero (h : IsMove X u C N σ) (hs : s ∈ C)
    (hy : ((s, q), y) ∈ moveGraph X u N σ j) {p : ℕ}
    (hp : p ∉ stratumCoords k (j : ℕ) \ freeSlots k ∨ N ≤ p) : y.1 p = 0 ∧ y.2 p = 0 := by
  obtain ⟨M, Ψ, hw⟩ := h.exists_moveAt hs
  obtain ⟨e, v, rfl, hd, -, hv, rfl⟩ := hw.mem_moveGraph_iff.1 hy
  rcases lt_or_ge p N with hpN | hpN
  · have hz : ∀ f, extendZero M f ∈ doublePoints X j (u s) → Ψ j f ⟨p, hpN⟩ = 0 := fun f hf ↦ by
      have := h.support j s hs _ hf p hp
      rw [hw.eq j f hf, extendZero, dif_pos hpN] at this
      exact this
    refine ⟨(dif_pos hpN).trans (hz e hd), (dif_pos hpN).trans ?_⟩
    exact apply_eq_of_eventuallyEq_on
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨p, hpN⟩).hasFDerivAt.comp e
        ((hw.smooth j).differentiable (by simp) e).hasFDerivAt)
      (hasFDerivAt_const (0 : ℝ) e) (Eventually.of_forall hz) hv
  · exact ⟨dif_neg hpN.not_gt, dif_neg hpN.not_gt⟩

/-- A point and vector are moved to one image, and from one source. -/
theorem IsMove.existsUnique_image (h : IsMove X u C N σ) (hs : s ∈ C)
    (hq : (u s, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j) :
    ∃! y, ((s, q), y) ∈ moveGraph X u N σ j := by
  obtain ⟨M, Ψ, hw⟩ := h.exists_moveAt hs
  obtain ⟨e, v, rfl, hd, hn, hv⟩ := (mem_linkVectors_iff (hw.exists_eq j)).1 hq
  refine ⟨_, hw.mem_moveGraph_iff.2 ⟨e, v, rfl, hd, hn, hv, rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨e', v', he, -, -, -, rfl⟩ := hw.mem_moveGraph_iff.1 hy
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  rw [extendZero_injective M h1, extendZero_injective M h2]

/-- A move separates points and vectors. -/
theorem IsMove.eq_of_image_eq (h : IsMove X u C N σ) (hs : s ∈ C) {q' : PointVector}
    (hy : ((s, q), y) ∈ moveGraph X u N σ j) (hy' : ((s, q'), y) ∈ moveGraph X u N σ j) :
    q = q' := by
  obtain ⟨M, Ψ, hw⟩ := h.exists_moveAt hs
  obtain ⟨e, v, rfl, hd, -, hv, rfl⟩ := hw.mem_moveGraph_iff.1 hy
  obtain ⟨e', v', rfl, hd', -, hv', hy⟩ := hw.mem_moveGraph_iff.1 hy'
  obtain ⟨h1, h2⟩ := Prod.mk.inj hy
  obtain rfl : e = e' := extendZero_injective M (h.injOn j s hs hd hd'
    (by rw [hw.eq j e hd, hw.eq j e' hd', h1]))
  obtain rfl : v = v' := sub_eq_zero.1 (hw.injective j e hd _ (Submodule.sub_mem _ hv hv')
    (by rw [map_sub, extendZero_injective N h2, sub_self]))
  rfl

/-- Where all radial coordinates of an image are nonnegative, so are those of its source. -/
theorem IsMove.nonneg_of_image_nonneg (h : IsMove X u C N σ) (hs : s ∈ C) {e : ℕ → ℝ}
    (he : e ∈ doublePoints X j (u s)) (hn : ∀ p < k - (j : ℕ), 0 ≤ σ j s e p) {p : ℕ}
    (hp : p < k - (j : ℕ)) : 0 ≤ e p := by
  by_contra hneg
  have hmem := update_neg_mem_doublePoints X hp he
  have h1 := h.sign j s hs _ hmem p hp (by rw [Function.update_self]; linarith)
  rw [h.flip j s hs e he p hp, Function.update_self] at h1
  have h0 : σ j s e p = 0 := le_antisymm (by linarith) (hn p hp)
  have hinj : Function.update e p (-(e p)) = e := h.injOn j s hs hmem he (by
    rw [h.flip j s hs e he p hp, h0, neg_zero, ← h0, Function.update_eq_self])
  have := congrFun hinj p
  rw [Function.update_self] at this
  linarith

/-- The source of a moved vector with nonnegative radial coordinates. -/
theorem IsMove.exists_source (h : IsMove X u C N σ) (hs : s ∈ C) {Ψ : Fin (k + 1) → (Fin M → ℝ) →
    (Fin N → ℝ)} (hw : IsMoveAt X u N σ s M Ψ) {e v : Fin M → ℝ}
    (he : extendZero M e ∈ doublePoints X j (u s)) (hv : v ∈ doubleTangent X j (u s) e)
    (hn : ∀ p : Fin N, (p : ℕ) < k - (j : ℕ) → 0 ≤ Ψ j e p) :
    ((s, (extendZero M e, extendZero M v)),
      (extendZero N (Ψ j e), extendZero N (fderiv ℝ (Ψ j) e v))) ∈ moveGraph X u N σ j := by
  refine hw.mem_moveGraph_iff.2 ⟨e, v, rfl, he, fun p hp ↦ ?_, hv, rfl⟩
  refine h.nonneg_of_image_nonneg hs he (fun p hp ↦ ?_) hp
  rw [hw.eq j e he]
  unfold extendZero
  split_ifs with hpN
  · exact hn ⟨p, hpN⟩ hp
  · exact le_rfl

end Graph

/-- Replacing an entry of a vector in `ℝ^M` and extending it by zero. -/
theorem extendZero_update {M r : ℕ} (hr : r < M) (f : Fin M → ℝ) (a : ℝ) :
    extendZero M (Function.update f ⟨r, hr⟩ a) = Function.update (extendZero M f) r a := by
  funext p
  by_cases hp : p = r
  · subst hp
    simp [extendZero, hr]
  · rw [Function.update_of_ne hp]
    unfold extendZero
    split_ifs with h
    · rw [Function.update_of_ne fun he ↦ hp (congrArg Fin.val he)]
    · rfl

/-- Killing one entry, as a linear map. -/
noncomputable def killEntry (M : ℕ) (r : Fin M) : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) :=
  ContinuousLinearMap.id ℝ _ -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) r).smulRight (Pi.single r 1)

/-- Killing an entry and adding a multiple of its unit vector replaces it. -/
theorem killEntry_add_single {M : ℕ} (r : Fin M) (f : Fin M → ℝ) (a : ℝ) :
    killEntry M r f + a • Pi.single r 1 = Function.update f r a := by
  funext p
  by_cases hp : p = r
  · subst hp
    simp [killEntry]
  · simp [killEntry, hp]

open scoped Classical in
/-- Keeping the entries of a set, as a linear map. -/
noncomputable def keepEntries (M : ℕ) (A : Set ℕ) : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    if (p : ℕ) ∈ A then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) p else 0

/-- Kept entries, extended by zero. -/
theorem extendZero_keepEntries (M : ℕ) (A : Set ℕ) (f : Fin M → ℝ) :
    extendZero M (keepEntries M A f) = A.indicator (extendZero M f) := by
  funext p
  by_cases hp : p ∈ A <;> by_cases hM : p < M <;> simp [extendZero, keepEntries, hp, hM]

section Bands

variable {u : ExtSimplex l → X.topBundle.Base} {N : ℕ}
  {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ} {C : Set (ExtSimplex l)}

/-- **The bands on vectors.** Within a positive continuous width a moved vector keeps its radial
entries, its projection to the deeper stratum is the moved projection, and its moves along the
radial lines are the moved moves; outside, so is its image. -/
theorem IsMove.exists_width (h : IsMove X u C N σ) :
    ∃ ε : ExtSimplex l → ℝ, ContinuousOn ε C ∧ (∀ s ∈ C, 0 < ε s) ∧
      ∀ s ∈ C, ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q y : PointVector,
        ((s, q), y) ∈ moveGraph X u N σ j →
          (q.1 (radialCoord k i) < ε s →
            y.1 (radialCoord k i) = q.1 (radialCoord k i) ∧
            y.2 (radialCoord k i) = q.2 (radialCoord k i) ∧
            ((s, ((stratumCoords k ((i : ℕ) + 1)).indicator q.1,
                (stratumCoords k ((i : ℕ) + 1)).indicator q.2)),
              ((stratumCoords k ((i : ℕ) + 1)).indicator y.1,
                (stratumCoords k ((i : ℕ) + 1)).indicator y.2)) ∈ moveGraph X u N σ i.succ ∧
            ∀ a b, 0 ≤ a → a < ε s →
              ((s, (Function.update q.1 (radialCoord k i) a,
                  Function.update q.2 (radialCoord k i) b)),
                (Function.update y.1 (radialCoord k i) a,
                  Function.update y.2 (radialCoord k i) b)) ∈ moveGraph X u N σ j) ∧
          (ε s ≤ q.1 (radialCoord k i) → ε s ≤ y.1 (radialCoord k i)) := by
  obtain ⟨ε, hεc, hεp, hb⟩ := h.bands
  refine ⟨ε, hεc, hεp, fun s hs i j hji q y hy ↦ ?_⟩
  obtain ⟨M, Ψ, hw⟩ := h.exists_moveAt hs
  obtain ⟨e, v, rfl, hd, hn, hv, rfl⟩ := hw.mem_moveGraph_iff.1 hy
  set r := radialCoord k i with hrdef
  have hrj : r < k - (j : ℕ) := radialCoord_lt hji
  have hrM : r < M := hrj.trans_le ((Nat.sub_le _ _).trans hw.le)
  have hrN : r < N := hrj.trans_le ((Nat.sub_le _ _).trans h.le)
  have habs : |extendZero M e r| = extendZero M e r := abs_of_nonneg (hn r hrj)
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  swap
  · have h2 := (hb s hs i j hji _ hd).2 (habs.symm ▸ hle)
    rw [hw.eq j e hd] at h2
    have hpos : 0 ≤ extendZero N (Ψ j e) r := by
      have := h.sign j s hs _ hd r hrj (hn r hrj)
      rwa [hw.eq j e hd] at this
    exact h2.trans_eq (abs_of_nonneg hpos)
  -- near the point the band holds
  have hnear : ∀ᶠ f : Fin M → ℝ in 𝓝 e, |extendZero M f r| < ε s := by
    have hc : Continuous fun f : Fin M → ℝ ↦ |extendZero M f r| := by
      simp only [extendZero, dif_pos hrM]
      fun_prop
    exact (hc.tendsto e).eventually (gt_mem_nhds (by rwa [habs]))
  -- the slide of a point near the point
  have hslide : ∀ a, |a| < ε s → ∀ f, extendZero M f ∈ doublePoints X j (u s) →
      |extendZero M f r| < ε s →
        extendZero M (Function.update f ⟨r, hrM⟩ a) ∈ doublePoints X j (u s) ∧
        Ψ j (Function.update f ⟨r, hrM⟩ a) = Function.update (Ψ j f) ⟨r, hrN⟩ a := by
    intro a ha f hf hfr
    obtain ⟨h1, h2⟩ := ((hb s hs i j hji _ hf).1 hfr).2 a ha
    rw [← extendZero_update hrM] at h1 h2
    refine ⟨h1, extendZero_injective N ?_⟩
    rw [← hw.eq j _ h1, h2, hw.eq j f hf, extendZero_update hrN]
  have hkeep : ∀ f, extendZero M f ∈ doublePoints X j (u s) → |extendZero M f r| < ε s →
      Ψ j f ⟨r, hrN⟩ = f ⟨r, hrM⟩ := fun f hf hfr ↦ by
    have h2 := (hslide _ hfr f hf hfr).2
    simp only [extendZero, dif_pos hrM, Function.update_eq_self] at h2
    conv_lhs => rw [h2, Function.update_self]
  have hΨd : HasFDerivAt (Ψ j) (fderiv ℝ (Ψ j) e) e :=
    ((hw.smooth j).differentiable (by simp) e).hasFDerivAt
  have hq1 : ∀ {L : ℕ} (f : Fin L → ℝ) (hL : r < L), extendZero L f r = f ⟨r, hL⟩ :=
    fun f hL ↦ dif_pos hL
  refine ⟨?_, ?_, ?_, fun a b ha hae ↦ ?_⟩
  · show extendZero N (Ψ j e) r = extendZero M e r
    rw [hq1 _ hrN, hq1 _ hrM, hkeep e hd (by rwa [habs])]
  · show extendZero N (fderiv ℝ (Ψ j) e v) r = extendZero M v r
    rw [hq1 _ hrN, hq1 _ hrM]
    exact apply_eq_of_eventuallyEq_on
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨r, hrN⟩).hasFDerivAt.comp e
        hΨd)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) ⟨r, hrM⟩).hasFDerivAt
      (hnear.mono fun f hfr hf ↦ hkeep f hf hfr) hv
  · set A := stratumCoords k ((i : ℕ) + 1) with hA
    have hproj : ∀ f, extendZero M f ∈ doublePoints X j (u s) → |extendZero M f r| < ε s →
        extendZero M (keepEntries M A f) ∈ doublePoints X i.succ (u s) ∧
          Ψ i.succ (keepEntries M A f) = keepEntries N A (Ψ j f) := fun f hf hfr ↦ by
      obtain ⟨h1, h2⟩ := ((hb s hs i j hji _ hf).1 hfr).1
      rw [← extendZero_keepEntries] at h1 h2
      refine ⟨h1, extendZero_injective N ?_⟩
      rw [← hw.eq _ _ h1, h2, hw.eq j f hf, extendZero_keepEntries]
    obtain ⟨hKd, hKe⟩ := hproj e hd (by rwa [habs])
    have hmem : keepEntries M A v ∈ doubleTangent X i.succ (u s) (keepEntries M A e) :=
      apply_mem_tangent_of_mapsTo (keepEntries M A).hasFDerivAt
        (hnear.mono fun f hfr hf ↦ (hproj f hf hfr).1) hv
    have hder := apply_eq_of_eventuallyEq_on
      (((hw.smooth i.succ).differentiable (by simp) _).hasFDerivAt.comp e
        (keepEntries M A).hasFDerivAt)
      ((keepEntries N A).hasFDerivAt.comp e hΨd)
      (hnear.mono fun f hfr hf ↦ (hproj f hf hfr).2) hv
    simp only [ContinuousLinearMap.comp_apply] at hder
    refine hw.mem_moveGraph_iff.2 ⟨keepEntries M A e, keepEntries M A v, ?_, hKd,
      fun p hp ↦ ?_, hmem, ?_⟩
    · simp only [extendZero_keepEntries]
    · have hjp : p < k - (j : ℕ) := by
        rw [Fin.le_def, Fin.val_castSucc] at hji
        rw [Fin.val_succ] at hp
        omega
      rw [extendZero_keepEntries]
      exact indicator_apply_nonneg fun _ ↦ hn p hjp
    · rw [hKe, hder, extendZero_keepEntries, extendZero_keepEntries]
  · have ha' : |a| < ε s := by rwa [abs_of_nonneg ha]
    obtain ⟨hSd, hSe⟩ := hslide a ha' e hd (by rwa [habs])
    set e₁ := Function.update e ⟨r, hrM⟩ a with he₁
    have hupd : ∀ {L : ℕ} (r' : Fin L) (f : Fin L → ℝ), HasFDerivAt
        (fun f ↦ Function.update f r' a) (killEntry L r') f := fun r' f ↦ by
      rw [show (fun f : Fin _ → ℝ ↦ Function.update f r' a) =
        fun f ↦ killEntry _ r' f + a • Pi.single r' 1 from
        funext fun f ↦ (killEntry_add_single r' f a).symm]
      exact (killEntry _ r').hasFDerivAt.add_const _
    have hkill : killEntry M ⟨r, hrM⟩ v ∈ doubleTangent X j (u s) e₁ := by
      have h1 := apply_mem_tangent_of_mapsTo
        (B := {e' : Fin M → ℝ | extendZero M e' ∈ doublePoints X j (u s)})
        (hupd (⟨r, hrM⟩ : Fin M) e)
        (hnear.mono fun f hfr hf ↦ (hslide a ha' f hf hfr).1) hv
      exact h1
    have hline : HasFDerivAt (fun c : ℝ ↦ Function.update e ⟨r, hrM⟩ c)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (Pi.single (⟨r, hrM⟩ : Fin M) (1 : ℝ) : Fin M → ℝ)) a := by
      rw [show (fun c : ℝ ↦ Function.update e ⟨r, hrM⟩ c) = fun c ↦
        killEntry M ⟨r, hrM⟩ e + c • (Pi.single ⟨r, hrM⟩ 1 : Fin M → ℝ) from
        funext fun c ↦ (killEntry_add_single _ e c).symm]
      exact (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (Pi.single (⟨r, hrM⟩ : Fin M) (1 : ℝ) : Fin M → ℝ)).hasFDerivAt).const_add _
    have hband : ∀ᶠ c : ℝ in 𝓝 a, |c| < ε s :=
      (continuous_abs.tendsto a).eventually (gt_mem_nhds ha')
    have hone : (1 : ℝ) ∈ Submodule.span ℝ (tangentConeAt ℝ (univ : Set ℝ) a) :=
      Submodule.subset_span (by rw [tangentConeAt_univ]; trivial)
    have hsingle : (Pi.single ⟨r, hrM⟩ 1 : Fin M → ℝ) ∈ doubleTangent X j (u s) e₁ := by
      simpa using apply_mem_tangent_of_mapsTo (A := (univ : Set ℝ)) hline
        (hband.mono fun c hc _ ↦ (hslide c hc e hd (by rwa [habs])).1) hone
    have hΨ₁ : HasFDerivAt (Ψ j) (fderiv ℝ (Ψ j) e₁) e₁ :=
      ((hw.smooth j).differentiable (by simp) e₁).hasFDerivAt
    have hd₁ := apply_eq_of_eventuallyEq_on (hΨ₁.comp e (hupd _ e))
      ((hupd (⟨r, hrN⟩ : Fin N) (Ψ j e)).comp e hΨd)
      (hnear.mono fun f hfr hf ↦ (hslide a ha' f hf hfr).2) hv
    simp only [ContinuousLinearMap.comp_apply] at hd₁
    have hlineN : HasFDerivAt (fun c : ℝ ↦ Function.update (Ψ j e) ⟨r, hrN⟩ c)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (Pi.single (⟨r, hrN⟩ : Fin N) (1 : ℝ) : Fin N → ℝ)) a := by
      rw [show (fun c : ℝ ↦ Function.update (Ψ j e) ⟨r, hrN⟩ c) = fun c ↦
        killEntry N ⟨r, hrN⟩ (Ψ j e) + c • (Pi.single ⟨r, hrN⟩ 1 : Fin N → ℝ) from
        funext fun c ↦ (killEntry_add_single _ _ c).symm]
      exact (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (Pi.single (⟨r, hrN⟩ : Fin N) (1 : ℝ) : Fin N → ℝ)).hasFDerivAt).const_add _
    have hd₂ : fderiv ℝ (Ψ j) e₁ (Pi.single ⟨r, hrM⟩ 1) = Pi.single ⟨r, hrN⟩ 1 := by
      simpa using apply_eq_of_eventuallyEq_on (A := (univ : Set ℝ)) (hΨ₁.comp a hline) hlineN
        (hband.mono fun c hc _ ↦ (hslide c hc e hd (by rwa [habs])).2) hone
    refine hw.mem_moveGraph_iff.2 ⟨e₁, Function.update v ⟨r, hrM⟩ b, ?_, hSd, fun p hp ↦ ?_,
      ?_, ?_⟩
    · rw [extendZero_update, extendZero_update]
    · rw [extendZero_update]
      by_cases hpr : p = r
      · subst hpr
        rwa [Function.update_self]
      · rw [Function.update_of_ne hpr]
        exact hn p hp
    · rw [← killEntry_add_single]
      exact Submodule.add_mem _ hkill (Submodule.smul_mem _ _ hsingle)
    · rw [hSe, ← killEntry_add_single _ v, map_add, map_smul, hd₁, hd₂,
        killEntry_add_single, extendZero_update, extendZero_update]

variable {l' : ℕ}

/-- Moves pull back along continuous maps of parameters. -/
theorem IsMove.comp (h : IsMove X u C N σ) (g : C(ExtSimplex l', ExtSimplex l)) :
    IsMove X (u ∘ g) (g ⁻¹' C) N fun j s ↦ σ j (g s) where
  le := h.le
  smooth j s₀ hs₀ := by
    obtain ⟨U, hU, hsU, M, Ψ, hkM, hΨ, hspec⟩ := h.smooth j (g s₀) hs₀
    exact ⟨g ⁻¹' U, hU.preimage g.continuous, hsU, M, fun s ↦ Ψ (g s), hkM,
      ⟨fun s hs ↦ hΨ.1 (g s) hs, fun q ↦ (hΨ.2 q).comp
        (f := fun p : ExtSimplex l' × (Fin M → ℝ) ↦ (g p.1, p.2))
        ((g.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨hp.1, mem_univ _⟩⟩,
      fun s hs ↦ hspec (g s) hs⟩
  injOn j s hs := h.injOn j (g s) hs
  support j s hs := h.support j (g s) hs
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    exact ⟨R, fun j s hs ↦ hR j (g s) hs⟩
  flip j s hs := h.flip j (g s) hs
  sign j s hs := h.sign j (g s) hs
  bands := by
    obtain ⟨ε, hc, hp, hb⟩ := h.bands
    exact ⟨ε ∘ g, hc.comp g.continuous.continuousOn fun s hs ↦ hs, fun s hs ↦ hp (g s) hs,
      fun s hs ↦ hb (g s) hs⟩

/-- The graphs of a move pulled back along a map of extended simplices. -/
theorem moveGraph_spatial (f : Fin (l' + 1) → Fin (l + 1)) :
    moveGraph X (u ∘ ExtSimplex.map f) N (fun j s ↦ σ j (ExtSimplex.map f s)) =
      (moveGraph X u N σ).spatial f :=
  rfl

end Bands

/-- A family of smooth maps over an open set of parameters is smooth along fibres. -/
theorem isSmoothAlongFibres_of_isSmoothFamily {A : Type} [TopologicalSpace A] {r r' : ℕ}
    {U : Set A} {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)} (h : IsSmoothFamily U Ψ) :
    IsSmoothAlongFibres (fun q : (Fin r → ℝ) × A ↦ Ψ q.2 q.1) (univ ×ˢ U) :=
  ⟨fun q hq ↦ (h.1 q.2 hq.2).contDiffAt, fun i ↦
    (h.2 i).comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, mem_univ _⟩⟩

open scoped Classical in
/-- **A move over all parameters moves the vectors of the fibres as a smoothing does.** -/
theorem IsMove.isSmoothingMap {β : ExtSimplex l → X.TopFrame} {N : ℕ}
    {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}
    (h : IsMove X (fun s ↦ (β s).proj) univ N σ) (j : Fin (k + 1)) :
    IsSmoothingMap k (X.smoothingDomain β j) (moveGraph X (fun s ↦ (β s).proj) N σ j) := by
  set u := fun s ↦ (β s).proj
  let τ : ExtSimplex l × PointVector → PointVector := fun p ↦
    if hp : ∃ y, (p, y) ∈ moveGraph X u N σ j then hp.choose else 0
  have hτ : ∀ p ∈ X.smoothingDomain β j, (p, τ p) ∈ moveGraph X u N σ j ∧
      ∀ y, (p, y) ∈ moveGraph X u N σ j → y = τ p := by
    rintro ⟨s, q⟩ hp
    obtain ⟨y, hy, huniq⟩ := h.existsUnique_image (mem_univ s) hp
    have hex : ∃ y, ((s, q), y) ∈ moveGraph X u N σ j := ⟨y, hy⟩
    have heq : τ (s, q) = hex.choose := dif_pos hex
    exact ⟨heq ▸ hex.choose_spec, fun y' hy' ↦ (huniq y' hy').trans
      ((huniq _ hex.choose_spec).symm.trans heq.symm)⟩
  -- locally the map and its derivative
  have hloc : ∀ s₀, ∃ U : Set (ExtSimplex l), IsOpen U ∧ s₀ ∈ U ∧
      ∃ (r : ℕ) (Ψ : ExtSimplex l → (Fin r → ℝ) → (Fin N → ℝ)), IsSmoothFamily U Ψ ∧
        ∀ p ∈ X.smoothingDomain β j, p.1 ∈ U → ∃ e v : Fin r → ℝ,
          p.2 = (extendZero r e, extendZero r v) ∧
          τ p = (extendZero N (Ψ p.1 e), extendZero N (fderiv ℝ (Ψ p.1) e v)) := by
    intro s₀
    obtain ⟨U, hU, hsU, M, Ψ, -, hΨ, hspec⟩ := h.smooth j s₀ (mem_univ _)
    simp only [inter_univ] at hΨ hspec
    refine ⟨U, hU, hsU, M, Ψ, hΨ, ?_⟩
    rintro ⟨s, q⟩ hp hs
    obtain ⟨e, v, he, -, hy⟩ := (mem_moveGraph_iff (hΨ.1 s hs) (hspec s hs).1
      fun e he ↦ ((hspec s hs).2 e he).1).1 (hτ _ hp).1
    exact ⟨e, v, he, hy⟩
  refine ⟨τ, Set.ext ?_, fun p hp ↦ ?_, fun p hp p' hp' he ↦ ?_, fun p hp q ↦ ?_, fun s₀ ↦ ?_⟩
  · rintro ⟨p, y⟩
    exact ⟨fun hy ↦ ⟨p, hy.1, Prod.ext rfl ((hτ p hy.1).2 y hy).symm⟩,
      fun ⟨p', hp', he⟩ ↦ he ▸ (hτ p' hp').1⟩
  · obtain ⟨U, hU, hsU, r, Ψ, hΨ, hspec⟩ := hloc p.1
    have hO : IsOpen {p' : ExtSimplex l × PointVector | p'.1 ∈ U} := hU.preimage continuous_fst
    refine (continuousWithinAt_inter (hO.mem_nhds hsU)).1 ?_
    have hsm := isSmoothAlongFibres_of_isSmoothFamily hΨ
    have hopen : IsOpen ((univ : Set (Fin r → ℝ)) ×ˢ U) := isOpen_univ.prod hU
    let res : (ℕ → ℝ) → (Fin r → ℝ) := fun w i ↦ w i
    have hres : Continuous res := continuous_pi fun i ↦ continuous_apply _
    have hext : Continuous (extendZero N) := continuous_pi fun i ↦ by
      unfold extendZero
      split_ifs <;> fun_prop
    have hin : Continuous fun p' : ExtSimplex l × PointVector ↦ (res p'.2.1, p'.1) :=
      (hres.comp continuous_snd.fst).prodMk continuous_fst
    have hmaps : MapsTo (fun p' : ExtSimplex l × PointVector ↦ (res p'.2.1, p'.1))
        (X.smoothingDomain β j ∩ {p' | p'.1 ∈ U}) (univ ×ˢ U) :=
      fun p' hp' ↦ ⟨mem_univ _, hp'.2⟩
    have hval : ∀ p' ∈ X.smoothingDomain β j ∩ {p' | p'.1 ∈ U}, τ p' =
        (extendZero N (Ψ p'.1 (res p'.2.1)),
          extendZero N (fderiv ℝ (Ψ p'.1) (res p'.2.1) (res p'.2.2))) := by
      rintro p' ⟨hp', hU'⟩
      obtain ⟨e, v, he, hy⟩ := hspec p' hp' hU'
      have hr : ∀ f : Fin r → ℝ, res (extendZero r f) = f := fun f ↦ funext fun i ↦ dif_pos i.2
      rw [hy, he, hr, hr]
    refine ((ContinuousOn.prodMk
      (hext.comp_continuousOn (hsm.continuousOn.comp hin.continuousOn hmaps))
      (hext.comp_continuousOn (((hsm.fibreDeriv hopen).continuousOn.comp hin.continuousOn
        hmaps).clm_apply (hres.comp continuous_snd.snd).continuousOn))).congr fun p' hp' ↦
      hval p' hp') p ⟨hp, hsU⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨s, q⟩ := p
    obtain ⟨s', q'⟩ := p'
    obtain rfl : s = s' := h1
    have hy' := (hτ _ hp').1
    rw [← h2] at hy'
    exact Prod.ext rfl (h.eq_of_image_eq (mem_univ _) (hτ _ hp).1 hy')
  · exact h.apply_eq_zero (mem_univ _) (hτ p hp).1 (Or.inl fun hq ↦ hq.2 (mem_range_self q))
  · obtain ⟨U, hU, hsU, r, Ψ, hΨ, hspec⟩ := hloc s₀
    exact ⟨U, hU, hsU, r, N, Ψ, hΨ, hspec⟩

end CobordismSingularities.StrataSmoothing
