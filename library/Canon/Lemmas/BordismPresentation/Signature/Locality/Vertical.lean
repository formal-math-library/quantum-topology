/-
Locality of the signature in vertical gluings.
-/
import Canon.Lemmas.BordismPresentation.Signature.Locality.Push
import Canon.Lemmas.BordismPresentation.Signature.Locality.Theorem
import Canon.Lemmas.BordismPresentation.Signature.Parts
import Canon.Lemmas.BordismPresentation.Signature.StackedEq
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningPieces

/-!
# Locality of the signature in vertical gluings

In a vertical gluing of representatives the middle bounding 3-manifold is one half of a seam in
each closed-up 3-manifold, so it can be pushed out of the way and has an outward retraction.
Hence the signature of a part of a gluing depends only on the boundary data and on the
signatures of its traces in the two pieces.

## Main results

* `BordismPresentation.Signature.exists_push_off_inclTarget`.
* `BordismPresentation.Signature.signature_sub_eq_of_gluings`.
* `BordismPresentation.Signature.stackedLocality`.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

open SignatureLayer

variable {A B : Obj}

/-- The bounding 3-manifold of the target can be pushed out of the way in the closed-up
3-manifold. -/
theorem exists_push_off_inclTarget {f g : Hom A B} (x : TwoHom f g) :
    ∃ Φ : C(unitInterval × x.closed.carrier, x.closed.carrier), (∀ q, Φ (0, q) = q) ∧
      (∀ τ, ∀ q ∈ closure (range x.inclTarget)ᶜ,
        Φ (τ, q) ∈ closure (range x.inclTarget)ᶜ) ∧
      ∀ q ∈ closure (range x.inclTarget)ᶜ, Φ (1, q) ∉ range x.inclTarget := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, -, -, -, -, hn, -⟩ :=
    x.isClosedUp
  exact exists_push_off_seam hn R.isLocalDiffeomorph_targetCollar R.injective_targetCollar
    g.bounding.isLocalDiffeomorph_targetCollar g.bounding.injective_targetCollar

/-- Open and closed parts of two representatives which match on the bordisms match on the whole
closed-up 3-manifolds. -/
theorem mem_iff_of_forall_inclBordism {f g : Hom A B} {x x' : TwoHom f g}
    {φ : x.closed.carrier → x'.closed.carrier} (hφ : Continuous φ) {U : Opens x.bounding.carrier}
    (hU : IsClosed (U : Set x.bounding.carrier)) {U' : Opens x'.bounding.carrier}
    (hU' : IsClosed (U' : Set x'.bounding.carrier))
    (h : ∀ p, x.boundaryIncl (x.inclBordism p) ∈ U ↔
      x'.boundaryIncl (φ (x.inclBordism p)) ∈ U') (q : x.closed.carrier) :
    x.boundaryIncl q ∈ U ↔ x'.boundaryIncl (φ q) ∈ U' := by
  obtain ⟨p, hp⟩ := x.exists_inclBordism_mem q
  have hc : Continuous fun r => x.boundaryIncl r :=
    x.bounding.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk continuous_id)
  have hc' : Continuous fun r => x'.boundaryIncl (φ r) :=
    (x'.bounding.isOpenEmbedding_collar.continuous.comp
      (continuous_const.prodMk continuous_id)).comp hφ
  have key : ∀ {S : Set x.closed.carrier}, IsClopen S → (q ∈ S ↔ x.inclBordism p ∈ S) :=
    fun {S} hS => ⟨fun hq => hS.connectedComponent_subset hq hp, fun hp' =>
      hS.connectedComponent_subset hp'
        (connectedComponent_eq hp ▸ mem_connectedComponent : q ∈ connectedComponent _)⟩
  exact (key (IsClopen.preimage ⟨hU, U.2⟩ hc)).trans
    ((h p).trans (key (IsClopen.preimage ⟨hU', U'.2⟩ hc')).symm)

/-- **Locality of the signature in vertical gluings, for given maps of the boundaries.**  If the
two gluings are compared by a diffeomorphism `φ` of their closed-up 3-manifolds which restricts
to the maps `φ₁` and `φ₂` of those of the pieces, outside the middle bounding 3-manifold, then
the difference of the signatures of corresponding parts is the sum of those of their traces. -/
theorem signature_sub_eq_of_gluings {f g h : Hom A B} {x x' : TwoHom f g} {y y' : TwoHom g h}
    {z z' : TwoHom f h} {κ₁ κ₂ κ₁' κ₂' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    {j₁' : x'.bordism.carrier → z'.bordism.carrier}
    {j₂' : y'.bordism.carrier → z'.bordism.carrier}
    {i₁' : x'.bounding.carrier → z'.bounding.carrier}
    {i₂' : y'.bounding.carrier → z'.bounding.carrier}
    (hz : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
        x.collarTarget y.collarSource x.bounding.orientation y.bounding.orientation
        z.bounding.orientation i₁ i₂ ∧
      (∀ p, z.boundaryIncl (z.inclSource p) = i₁ (x.boundaryIncl (x.inclSource p))) ∧
      (∀ p, z.boundaryIncl (z.inclTarget p) = i₂ (y.boundaryIncl (y.inclTarget p))) ∧
      (∀ p, z.boundaryIncl (z.inclBordism (j₁ p)) = i₁ (x.boundaryIncl (x.inclBordism p))) ∧
      (∀ p, z.boundaryIncl (z.inclBordism (j₂ p)) = i₂ (y.boundaryIncl (y.inclBordism p))) ∧
      (∀ (u : Icc (0 : ℝ) 1) (p : A.bounding.carrier),
        z.boundaryIncl (z.inclIn (κ₁ u, p)) = i₁ (x.boundaryIncl (x.inclIn (u, p))) ∧
          z.boundaryIncl (z.inclIn (κ₂ u, p)) = i₂ (y.boundaryIncl (y.inclIn (u, p)))) ∧
      ∀ (u : Icc (0 : ℝ) 1) (p : B.bounding.carrier),
        z.boundaryIncl (z.inclOut (κ₁ u, p)) = i₁ (x.boundaryIncl (x.inclOut (u, p))) ∧
          z.boundaryIncl (z.inclOut (κ₂ u, p)) = i₂ (y.boundaryIncl (y.inclOut (u, p))))
    (hz' : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
        x'.collarTarget y'.collarSource x'.bounding.orientation y'.bounding.orientation
        z'.bounding.orientation i₁' i₂' ∧
      (∀ p, z'.boundaryIncl (z'.inclSource p) = i₁' (x'.boundaryIncl (x'.inclSource p))) ∧
      (∀ p, z'.boundaryIncl (z'.inclTarget p) = i₂' (y'.boundaryIncl (y'.inclTarget p))) ∧
      (∀ p, z'.boundaryIncl (z'.inclBordism (j₁' p)) = i₁' (x'.boundaryIncl (x'.inclBordism p))) ∧
      (∀ p, z'.boundaryIncl (z'.inclBordism (j₂' p)) = i₂' (y'.boundaryIncl (y'.inclBordism p))) ∧
      (∀ (u : Icc (0 : ℝ) 1) (p : A.bounding.carrier),
        z'.boundaryIncl (z'.inclIn (κ₁' u, p)) = i₁' (x'.boundaryIncl (x'.inclIn (u, p))) ∧
          z'.boundaryIncl (z'.inclIn (κ₂' u, p)) = i₂' (y'.boundaryIncl (y'.inclIn (u, p)))) ∧
      ∀ (u : Icc (0 : ℝ) 1) (p : B.bounding.carrier),
        z'.boundaryIncl (z'.inclOut (κ₁' u, p)) = i₁' (x'.boundaryIncl (x'.inclOut (u, p))) ∧
          z'.boundaryIncl (z'.inclOut (κ₂' u, p)) = i₂' (y'.boundaryIncl (y'.inclOut (u, p))))
    {ψ₁ : x.bordism.carrier → x'.bordism.carrier} {ψ₂ : y.bordism.carrier → y'.bordism.carrier}
    {φ₁ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x'.closed.carrier}
    {φ₂ : y.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y'.closed.carrier}
    {φ : z.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      z'.closed.carrier}
    (hx : ExtendsMap x x' ψ₁ φ₁) (hy : ExtendsMap y y' ψ₂ φ₂)
    (hφ : z.closed.orientation.Preserves z'.closed.orientation φ)
    (zS : ∀ p, φ (z.inclSource p) = z'.inclSource p)
    (zT : ∀ p, φ (z.inclTarget p) = z'.inclTarget p)
    (zB₁ : ∀ p, φ (z.inclBordism (j₁ p)) = z'.inclBordism (j₁' (ψ₁ p)))
    (zB₂ : ∀ p, φ (z.inclBordism (j₂ p)) = z'.inclBordism (j₂' (ψ₂ p)))
    (zI : ∀ (u : Icc (0 : ℝ) 1) (p : A.bounding.carrier),
      φ (z.inclIn (κ₁ u, p)) = z'.inclIn (κ₁' u, p) ∧
        φ (z.inclIn (κ₂ u, p)) = z'.inclIn (κ₂' u, p))
    (zO : ∀ (u : Icc (0 : ℝ) 1) (p : B.bounding.carrier),
      φ (z.inclOut (κ₁ u, p)) = z'.inclOut (κ₁' u, p) ∧
        φ (z.inclOut (κ₂ u, p)) = z'.inclOut (κ₂' u, p))
    {U : Opens z.bounding.carrier} {U' : Opens z'.bounding.carrier}
    (hU : IsClosed (U : Set z.bounding.carrier)) (hU' : IsClosed (U' : Set z'.bounding.carrier))
    (hUU' : ∀ p, z.boundaryIncl p ∈ U ↔ z'.boundaryIncl (φ p) ∈ U')
    {U₁ : Opens x.bounding.carrier} {U₁' : Opens x'.bounding.carrier}
    {U₂ : Opens y.bounding.carrier} {U₂' : Opens y'.bounding.carrier}
    (hU₁ : ∀ w, w ∈ U₁ ↔ i₁ w ∈ U) (hU₁' : ∀ w, w ∈ U₁' ↔ i₁' w ∈ U')
    (hU₂ : ∀ w, w ∈ U₂ ↔ i₂ w ∈ U) (hU₂' : ∀ w, w ∈ U₂' ↔ i₂' w ∈ U')
    {n n' n₁ n₁' n₂ n₂' : ℤ}
    (hn : Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens U) n)
    (hn' : Manifold.IsSignature 1 (z'.bounding.orientation.restrictOpens U') n')
    (hn₁ : Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U₁) n₁)
    (hn₁' : Manifold.IsSignature 1 (x'.bounding.orientation.restrictOpens U₁') n₁')
    (hn₂ : Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U₂) n₂)
    (hn₂' : Manifold.IsSignature 1 (y'.bounding.orientation.restrictOpens U₂') n₂') :
    n - n' = (n₁ - n₁') + (n₂ - n₂') := by
  obtain ⟨hG, hS, hT, hB₁, hB₂, hIn, hOut⟩ := hz
  obtain ⟨hG', hS', hT', hB₁', hB₂', hIn', hOut'⟩ := hz'
  obtain ⟨hφ₁, xB, xS, xI, xO, xT⟩ := hx
  obtain ⟨hφ₂, yB, yS, yI, yO, yT⟩ := hy
  have hG'' : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (x'.bounding.collar ∘ Prod.map id (φ₁ ∘ x.inclTarget))
      (y'.bounding.collar ∘ Prod.map id (φ₂ ∘ y.inclSource)) x'.bounding.orientation
      y'.bounding.orientation z'.bounding.orientation i₁' i₂' := by
    rw [show φ₁ ∘ x.inclTarget = x'.inclTarget from funext xT,
      show φ₂ ∘ y.inclSource = y'.inclSource from funext yS]
    exact hG'
  obtain ⟨-, hcov₁⟩ := x.continuous_incl_and_cover
  obtain ⟨-, hcov₂⟩ := y.continuous_incl_and_cover
  have hinj : ∀ {t t' : z.closed.carrier}, z.boundaryIncl t = z.boundaryIncl t' → t = t' :=
    fun h => (Prod.ext_iff.1 (z.bounding.injective_collar h)).2
  have hP : ∀ q, q ∉ range x.inclTarget → ∀ t,
      i₁ (x.boundaryIncl q) = z.boundaryIncl t →
      i₁' (x'.boundaryIncl (φ₁ q)) = z'.boundaryIncl (φ t) := by
    intro q hq t ht
    rcases hcov₁ q with ⟨w, rfl⟩ | ⟨⟨u, w⟩, rfl⟩ | ⟨w, rfl⟩ | ⟨⟨u, w⟩, rfl⟩ | hw
    · obtain rfl := hinj ((hS w).trans ht)
      rw [zS, xS, hS']
    · obtain rfl := hinj ((hIn u w).1.trans ht)
      exact ((congrArg (fun r => i₁' (x'.boundaryIncl r)) (xI (u, w))).trans
        (hIn' u w).1.symm).trans (congrArg z'.boundaryIncl (zI u w).1.symm)
    · obtain rfl := hinj ((hB₁ w).trans ht)
      rw [zB₁, xB, hB₁']
    · obtain rfl := hinj ((hOut u w).1.trans ht)
      exact ((congrArg (fun r => i₁' (x'.boundaryIncl r)) (xO (u, w))).trans
        (hOut' u w).1.symm).trans (congrArg z'.boundaryIncl (zO u w).1.symm)
    · exact absurd hw hq
  have hQ : ∀ q, q ∉ range y.inclSource → ∀ t,
      i₂ (y.boundaryIncl q) = z.boundaryIncl t →
      i₂' (y'.boundaryIncl (φ₂ q)) = z'.boundaryIncl (φ t) := by
    intro q hq t ht
    rcases hcov₂ q with hw | ⟨⟨u, w⟩, rfl⟩ | ⟨w, rfl⟩ | ⟨⟨u, w⟩, rfl⟩ | ⟨w, rfl⟩
    · exact absurd hw hq
    · obtain rfl := hinj ((hIn u w).2.trans ht)
      exact ((congrArg (fun r => i₂' (y'.boundaryIncl r)) (yI (u, w))).trans
        (hIn' u w).2.symm).trans (congrArg z'.boundaryIncl (zI u w).2.symm)
    · obtain rfl := hinj ((hB₂ w).trans ht)
      rw [zB₂, yB, hB₂']
    · obtain rfl := hinj ((hOut u w).2.trans ht)
      exact ((congrArg (fun r => i₂' (y'.boundaryIncl r)) (yO (u, w))).trans
        (hOut' u w).2.symm).trans (congrArg z'.boundaryIncl (zO u w).2.symm)
    · obtain rfl := hinj ((hT w).trans ht)
      rw [zT, yT, hT']
  -- the parts match on the piece
  have hcl₁ : IsClosed (U₁ : Set x.bounding.carrier) := by
    rw [show (U₁ : Set x.bounding.carrier) = i₁ ⁻¹' U from ext hU₁]
    exact hU.preimage hG.1.1
  have hcl₁' : IsClosed (U₁' : Set x'.bounding.carrier) := by
    rw [show (U₁' : Set x'.bounding.carrier) = i₁' ⁻¹' U' from ext hU₁']
    exact hU'.preimage hG'.1.1
  have hcl₂ : IsClosed (U₂ : Set y.bounding.carrier) := by
    rw [show (U₂ : Set y.bounding.carrier) = i₂ ⁻¹' U from ext hU₂]
    exact hU.preimage hG.1.2
  have hmatch := mem_iff_of_forall_inclBordism (φ := φ₁) φ₁.continuous hcl₁ hcl₁' fun p => by
    rw [hU₁, hU₁', ← hB₁ p, xB, ← hB₁' (ψ₁ p), ← zB₁]
    exact hUU' _
  have hpT := x.isRetractiblePiece_inclTarget
  have hpS := y.isRetractiblePiece_inclSource
  obtain ⟨Φ, hΦ0, hΦ, hΦ1⟩ := exists_push_off_inclTarget x
  exact signature_sub_eq_of_isPieceGluing (J := (𝓡∂ 1).prod (𝓡∂ (1 + 1)))
    (W := x.bounding) (W' := x'.bounding) (Y := y.bounding) (Y' := y'.bounding)
    (Z := z.bounding) (Z' := z'.bounding) (φ := φ₁) (ψ := φ₂) (χ := φ) (ι₁ := x.inclTarget)
    (ι₂ := y.inclSource) finrank_closedModel hpT.1.isClosed_range hpS.1.isClosed_range
    (hpT.frontier_range x.bounding).ge (hpS.frontier_range y.bounding).ge hφ₁ hφ₂ hφ hG hG''
    hP hQ Φ hΦ0 hΦ hΦ1 hpS.2.2 hU hU' hUU'
    (fun w => (hU₁ _).symm.trans ((hmatch (x.inclTarget w)).trans (hU₁' _)))
    hU₁ hU₁' hU₂ hU₂' hn hn' hn₁ hn₁' hn₂ hn₂'

/-- **Locality of the signature in stacked gluings.** -/
theorem stackedLocality (A B : Obj) : StackedLocality A B := by
  intro f g h x x' y y' z z' j₁ j₂ i₁ i₂ j₁' j₂' i₁' i₂' ψ₁ ψ₂ ψ φ₁ φ₂ φ hz hz' hx hy hzφ hj₁ hj₂
    U U' hU hU' hUU' U₁ U₁' U₂ U₂' hU₁ hU₁' hU₂ hU₂' hs₁ hs₂ s
  obtain ⟨-, -, hG⟩ := hz
  obtain ⟨-, -, hG'⟩ := hz'
  obtain ⟨hφ, zB, zS, zI, zO, zT⟩ := hzφ
  have hcl₁ : IsClosed (U₁ : Set x.bounding.carrier) := by
    rw [show (U₁ : Set x.bounding.carrier) = i₁ ⁻¹' U from ext hU₁]
    exact hU.preimage hG.1.1.1
  have hcl₂ : IsClosed (U₂ : Set y.bounding.carrier) := by
    rw [show (U₂ : Set y.bounding.carrier) = i₂ ⁻¹' U from ext hU₂]
    exact hU.preimage hG.1.1.2
  obtain ⟨sZ, hsZ⟩ := z.bounding.exists_isSignature_restrictOpens finrank_closedModel U hU
  obtain ⟨sZ', hsZ'⟩ := z'.bounding.exists_isSignature_restrictOpens finrank_closedModel U' hU'
  obtain ⟨s₁, hsx⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel U₁ hcl₁
  obtain ⟨s₂, hsy⟩ := y.bounding.exists_isSignature_restrictOpens finrank_closedModel U₂ hcl₂
  have key := signature_sub_eq_of_gluings hG hG' hx hy hφ zS zT
    (fun p => (zB _).trans (congrArg z'.inclBordism (hj₁ p)))
    (fun p => (zB _).trans (congrArg z'.inclBordism (hj₂ p)))
    (fun u p => ⟨zI _, zI _⟩) (fun u p => ⟨zO _, zO _⟩) hU hU' hUU' hU₁ hU₁' hU₂ hU₂'
    hsZ hsZ' hsx ((hs₁ s₁).1 hsx) hsy ((hs₂ s₂).1 hsy)
  obtain rfl : sZ = sZ' := by linarith
  constructor
  · intro hs
    rwa [z.bounding.isSignature_restrictOpens_unique U hU hs hsZ]
  · intro hs
    rwa [z'.bounding.isSignature_restrictOpens_unique U' hU' hs hsZ']

end BordismPresentation.Signature
