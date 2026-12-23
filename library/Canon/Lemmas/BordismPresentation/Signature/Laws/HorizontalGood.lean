/-
Weights add along the sides of good representatives.
-/
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.BordismPresentation.Signature.Laws.OuterPieces
import Canon.Lemmas.BordismPresentation.Signature.Model.Good
import Canon.Lemmas.BordismPresentation.Signature.Wall.AdditiveSplit

/-!
# Weights add along the sides of good representatives

The cylinder `[0, 1] × F` over a bounding surface pushes onto `{0} × F` in itself.  A
representative good at its source extends this to a map of the outside of the cylinder in its
closed-up 3-manifold, through its bounding 3-manifold of the source; so when two representatives
are good at their sources, or both at their targets, the weights of their horizontal gluings are
the sums of theirs.

## Main results

* `BordismPresentation.Signature.isSignature_add_of_isSourceGood_horizontal`,
  `BordismPresentation.Signature.isSignature_add_of_isTargetGood_horizontal`.
-/

open scoped Manifold ContDiff
open Set Function Manifold TopologicalSpace AlgebraicTopology BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable {A B C : Obj} {f f' : Hom A B} {g g' : Hom B C}

/-- A push of the cylinder over a bounding surface onto the end over `c`. -/
theorem exists_push_cylinder {B : Obj} (c : Icc (0 : ℝ) 1) :
    ∃ G : C(unitInterval × (Icc (0 : ℝ) 1 × B.bounding.carrier),
        Icc (0 : ℝ) 1 × B.bounding.carrier),
      (∀ q, G (0, q) = q) ∧ ∀ u p, G (1, (u, p)) = (c, p) := by
  have hmem : ∀ (t : unitInterval) (u : Icc (0 : ℝ) 1),
      (1 - (t : ℝ)) * u + t * c ∈ Icc (0 : ℝ) 1 := fun t u =>
    convex_Icc 0 1 u.2 c.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
  refine ⟨⟨fun q => (⟨_, hmem q.1 q.2.1⟩, q.2.2), ?_⟩, fun q => ?_, fun u p => ?_⟩
  · exact ((by fun_prop : Continuous fun q : unitInterval × (Icc (0 : ℝ) 1 × B.bounding.carrier) =>
      (1 - (q.1 : ℝ)) * q.2.1 + q.1 * c).subtype_mk _).prodMk (by fun_prop)
  · exact Prod.ext (Subtype.ext (by simp)) rfl
  · exact Prod.ext (Subtype.ext (by simp)) rfl

/-- The weights of a horizontal gluing are sums when each of the two representatives has a map of
its closed-up 3-manifold into the outside of the middle cylinder which, on that cylinder, is the
projection onto the end over `c`, an end or the beginning of the segment. -/
theorem isSignature_add_of_maps_horizontal {h h' : Hom A C} {x : TwoHom f f'}
    {y : TwoHom g g'} {z : TwoHom h h'} {i : x.bounding.carrier → z.bounding.carrier}
    {i' : y.bounding.carrier → z.bounding.carrier} {c : Icc (0 : ℝ) 1} (hc : c = 0 ∨ c = 1)
    {R : x.closed.carrier → x.closed.carrier} (hR : Continuous R)
    (hRm : ∀ v, R v ∈ closure (range x.inclOut)ᶜ)
    (hRe : ∀ u p, R (x.inclOut (u, p)) = x.inclOut (c, p))
    {R' : y.closed.carrier → y.closed.carrier} (hR' : Continuous R')
    (hR'm : ∀ v, R' v ∈ closure (range y.inclIn)ᶜ)
    (hR'e : ∀ u p, R' (y.inclIn (u, p)) = y.inclIn (c, p))
    (hg : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarOut y.collarIn x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i i')
    (V : Opens z.bounding.carrier) (hV : IsClosed (V : Set z.bounding.carrier)) {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (x.bounding.orientation.restrictOpens ⟨i ⁻¹' V, V.2.preimage hg.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (y.bounding.orientation.restrictOpens ⟨i' ⁻¹' V, V.2.preimage hg.1.2⟩) t) :
    Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens V) (s + t) := by
  obtain ⟨G, hG₀, hG₁⟩ := exists_push_cylinder (B := B) c
  refine IsPieceGluing.isSignature_add_of_homotopy
    (F := (TwoBordism.cylinder B.bounding).carrier) (e := x.inclOut) (e' := y.inclIn)
    finrank_closedModel hg x.isRetractiblePiece_inclOut y.isRetractiblePiece_inclIn
    G hG₀ (fun q => ?_)
    ⟨fun v => ⟨R v.1, hRm v.1⟩, (hR.comp continuous_subtype_val).subtype_mk _⟩
    (fun w q _ hw => ?_)
    ⟨fun v => ⟨R' v.1, hR'm v.1⟩, (hR'.comp continuous_subtype_val).subtype_mk _⟩
    (fun w q _ hw => ?_) V hV hs ht
  · exact (hG₁ q.1 q.2).symm ▸ InRim.mem_boundary (B := B)
      (hc.elim (fun h => Or.inl h) fun h => Or.inr (Or.inl h))
  · exact (congrArg R hw).trans ((hRe q.1 q.2).trans (congrArg x.inclOut (hG₁ q.1 q.2).symm))
  · exact (congrArg R' hw).trans ((hR'e q.1 q.2).trans (congrArg y.inclIn (hG₁ q.1 q.2).symm))

/-- **Weights add along the side of two representatives good at their sources.** -/
theorem isSignature_add_of_isSourceGood_horizontal {h h' : Hom A C} {x : TwoHom f f'}
    {y : TwoHom g g'} {z : TwoHom h h'} {i : x.bounding.carrier → z.bounding.carrier}
    {i' : y.bounding.carrier → z.bounding.carrier} (hx : IsSourceGood x) (hy : IsSourceGood y)
    (hg : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarOut y.collarIn x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i i')
    (V : Opens z.bounding.carrier) (hV : IsClosed (V : Set z.bounding.carrier)) {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (x.bounding.orientation.restrictOpens ⟨i ⁻¹' V, V.2.preimage hg.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (y.bounding.orientation.restrictOpens ⟨i' ⁻¹' V, V.2.preimage hg.1.2⟩) t) :
    Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens V) (s + t) := by
  obtain ⟨r, hr, -, -, hrO⟩ := hx
  obtain ⟨r', hr', -, hr'I, -⟩ := hy
  refine isSignature_add_of_maps_horizontal (c := 0) (Or.inl rfl)
    (x.continuous_incl_and_cover.1.1.comp hr) (fun v => ?_) (fun u p => ?_)
    (y.continuous_incl_and_cover.1.1.comp hr') (fun v => ?_) (fun u p => ?_) hg V hV hs ht
  · rw [x.closure_compl_range_inclOut]
    exact Or.inl (Or.inl (Or.inl (mem_range_self _)))
  · exact (congrArg x.inclSource (hrO u p)).trans (x.isClosedUp.faces.1.2.2 p)
  · rw [y.closure_compl_range_inclIn]
    exact Or.inl (Or.inl (Or.inl (mem_range_self _)))
  · exact (congrArg y.inclSource (hr'I u p)).trans (y.isClosedUp.faces.1.1 p)

/-- **Weights add along the side of two representatives good at their targets.** -/
theorem isSignature_add_of_isTargetGood_horizontal {h h' : Hom A C} {x : TwoHom f f'}
    {y : TwoHom g g'} {z : TwoHom h h'} {i : x.bounding.carrier → z.bounding.carrier}
    {i' : y.bounding.carrier → z.bounding.carrier} (hx : IsTargetGood x) (hy : IsTargetGood y)
    (hg : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarOut y.collarIn x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i i')
    (V : Opens z.bounding.carrier) (hV : IsClosed (V : Set z.bounding.carrier)) {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (x.bounding.orientation.restrictOpens ⟨i ⁻¹' V, V.2.preimage hg.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (y.bounding.orientation.restrictOpens ⟨i' ⁻¹' V, V.2.preimage hg.1.2⟩) t) :
    Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens V) (s + t) := by
  obtain ⟨r, hr, -, -, hrO⟩ := hx
  obtain ⟨r', hr', -, hr'I, -⟩ := hy
  refine isSignature_add_of_maps_horizontal (c := 1) (Or.inr rfl)
    (x.continuous_incl_and_cover.1.2.2.2.2.comp hr) (fun v => ?_) (fun u p => ?_)
    (y.continuous_incl_and_cover.1.2.2.2.2.comp hr') (fun v => ?_) (fun u p => ?_) hg V hV hs ht
  · rw [x.closure_compl_range_inclOut]
    exact Or.inr (mem_range_self _)
  · exact (congrArg x.inclTarget (hrO u p)).trans (x.isClosedUp.faces.2.1.2.2 p)
  · rw [y.closure_compl_range_inclIn]
    exact Or.inr (mem_range_self _)
  · exact (congrArg y.inclTarget (hr'I u p)).trans (y.isClosedUp.faces.2.1.1 p)

end BordismPresentation.Signature
