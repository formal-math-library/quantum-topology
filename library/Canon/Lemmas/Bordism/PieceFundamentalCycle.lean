/-
Fundamental cycles of manifolds glued along a piece of the boundary.
-/
import Canon.Bordism.SignatureGluing.Piece
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# Fundamental cycles and gluing along a piece of the boundary

Two fundamental cycles add up to one of the manifold glued from the two, if the boundary of their
sum is carried by its boundary.

## Main results

* `BordismB.IsPieceGluing.isFundamentalCycle`
-/

open AlgebraicTopology Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Orientation I A} {oB : Orientation I B} {oZ : Orientation I Z} {j₁ : A → Z} {j₂ : B → Z}

omit [FiniteDimensional ℝ E] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space Z] in
/-- At the image of a point under an embedding that preserves the orientation, the image of a
fundamental cycle represents the orientation, also together with a chain that misses the point. -/
theorem isLocalCycleAt_push_add_push {f : C(A, Z)} (hf : Injective f) (g : C(B, Z)) {k : ℕ}
    {a : singularChain A k} (b : singularChain B k) (ha : IsFundamentalCycle oA a) {p : A}
    (hd : IsLocalDiffeomorphAt I I ∞ f p) (ho : oA.PreservesAt oZ f p)
    (hp : I.IsInteriorPoint (f p)) (hg : ∀ q, g q ≠ f p) :
    IsLocalCycleAt oZ (singularChainPush k f a + singularChainPush k g b) (f p) := by
  have hpi : I.IsInteriorPoint p := (hd.isInteriorPoint_iff (by simp)).2 hp
  exact (IsLocalCycleAt.push ha.1 f hpi hp (hd.mdifferentiableAt (by simp)) ho (fun _ hy => hf hy)
    (ha.2.2 p hpi)).of_homologousRel ⟨0, singularChainPush k g b,
      singularChainPush_mem_singularChainsIn_of_forall k g hg b, by simp⟩

/-- **Fundamental cycles of a gluing along a piece of the boundary**: the sum of the images of two
fundamental cycles, if its boundary is carried by the boundary of the gluing. -/
theorem IsPieceGluing.isFundamentalCycle (h : IsPieceGluing I J c₁ c₂ oA oB oZ j₁ j₂)
    (hc : Continuous c₁) (hci : Injective c₁) {k : ℕ} {a : singularChain A (k + 1)}
    {b : singularChain B (k + 1)} (ha : IsFundamentalCycle oA a) (hb : IsFundamentalCycle oB b)
    (hbd : singularChainBoundary Z (k + 1) (singularChainPush (k + 1) ⟨j₁, h.1.1⟩ a +
      singularChainPush (k + 1) ⟨j₂, h.1.2⟩ b) ∈ singularChainsIn Z (I.boundary Z) k) :
    IsFundamentalCycle oZ (singularChainPush (k + 1) ⟨j₁, h.1.1⟩ a +
      singularChainPush (k + 1) ⟨j₂, h.1.2⟩ b) := by
  obtain ⟨⟨hj₁, hj₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, heq⟩, hd₁, hd₂, -⟩ := id h
  set z := singularChainPush (k + 1) ⟨j₁, hj₁⟩ a + singularChainPush (k + 1) ⟨j₂, hj₂⟩ b with hz
  -- the points off the seam
  have hleft (p : A) (hp : ∀ y, p ≠ c₁ (halfLineMk 0, y)) (hx : I.IsInteriorPoint (j₁ p)) :
      IsLocalCycleAt oZ z (j₁ p) := by
    obtain ⟨hd, ho⟩ := hd₁ p (by
      rintro ⟨⟨t, y⟩, ht, rfl⟩
      exact hp y (congrArg (fun t => c₁ (t, y)) ((halfLine_coord_eq_zero_iff t).1 ht)))
    exact isLocalCycleAt_push_add_push (f := ⟨j₁, hj₁⟩) hi₁ ⟨j₂, hj₂⟩ b ha hd ho hx fun q hq => by
      obtain ⟨y, hy, -⟩ := (heq p q).1 hq.symm
      exact hp y hy
  have hright (q : B) (hq : ∀ y, q ≠ c₂ (halfLineMk 0, y)) (hx : I.IsInteriorPoint (j₂ q)) :
      IsLocalCycleAt oZ z (j₂ q) := by
    obtain ⟨hd, ho⟩ := hd₂ q (by
      rintro ⟨⟨t, y⟩, ht, rfl⟩
      exact hq y (congrArg (fun t => c₂ (t, y)) ((halfLine_coord_eq_zero_iff t).1 ht)))
    rw [hz, add_comm (singularChainPush (k + 1) ⟨j₁, hj₁⟩ a)]
    exact isLocalCycleAt_push_add_push (f := ⟨j₂, hj₂⟩) hi₂ ⟨j₁, hj₁⟩ a hb hd ho hx fun p hp => by
      obtain ⟨y, -, hy⟩ := (heq p q).1 hp
      exact hq y hy
  refine isFundamentalCycle_iff.2 ⟨ha.1, hbd, fun x hx => ?_⟩
  obtain ⟨N, hN, -, hNi, -, h⟩ := exists_nhds_isLocalCycleAt oZ ha.1 hx Filter.univ_mem
  have hNz := h z (singularChainsIn_mono (fun y hy hyN =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint y).1 (hNi y hyN) hy) _ hbd)
  -- a point of the seam is a limit of points off the seam
  have hseam (y : F) (hx : x = j₁ (c₁ (halfLineMk 0, y))) : IsLocalCycleAt oZ z x := by
    subst hx
    have hlim : ∀ᶠ t in 𝓝[>] (0 : ℝ), j₁ (c₁ (halfLineMk t, y)) ∈ N :=
      ((hj₁.comp (hc.comp (continuous_halfLineMk.prodMk continuous_const))).continuousAt.eventually
        hN).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := (hlim.and self_mem_nhdsWithin).exists
    refine hNz _ ht _ (mem_of_mem_nhds hN) (hleft _ (fun y' h' => ?_) (hNi _ ht))
    have h0 := congrArg (fun p => halfLineCoord p.1) (hci h')
    simp only [halfLineCoord_mk_of_nonneg (mem_Ioi.1 ht0).le, halfLineCoord_mk_of_nonneg le_rfl]
      at h0
    exact (mem_Ioi.1 ht0).ne' h0
  rcases (hcov ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · by_cases hp : ∃ y, p = c₁ (halfLineMk 0, y)
    · obtain ⟨y, rfl⟩ := hp
      exact hseam y rfl
    · exact hleft p (not_exists.1 hp) hx
  · by_cases hq : ∃ y, q = c₂ (halfLineMk 0, y)
    · obtain ⟨y, rfl⟩ := hq
      exact hseam y ((heq _ _).2 ⟨y, rfl, rfl⟩).symm
    · exact hright q (not_exists.1 hq) hx

end BordismB
