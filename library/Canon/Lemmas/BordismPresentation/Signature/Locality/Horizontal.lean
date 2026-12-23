/-
Locality of the signature in horizontal gluings.
-/
import Canon.Lemmas.BordismPresentation.Signature.Laws.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.Locality.PushPieces
import Canon.Lemmas.BordismPresentation.Signature.Locality.Vertical
import Canon.Lemmas.BordismPresentation.Signature.ShiftedHGluing

/-!
# Locality of the signature in horizontal gluings

In a horizontal gluing of representatives the bounding 4-manifolds are glued along the cylinder
over the bounding surface of the middle object.  It can be pushed out of the way in the first
closed-up 3-manifold and has an outward retraction in the second, so the signature of a part of
a horizontal gluing depends only on the boundary data and on the signatures of its traces in the
two pieces.

## Main results

* `BordismPresentation.Signature.IsHGluedBy.signature_sub_eq`: differences of signatures add in
  gluings with the same boundary data.
* `BordismPresentation.Signature.horizontalGluingLocality`,
  `BordismPresentation.Signature.horizontalLocality`.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

open SignatureLayer

variable {A B C : Obj} {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier}
  {l₂ : g'.bounding.carrier → h'.bounding.carrier}
  {x x₁ : TwoHom f f'} {y y₁ : TwoHom g g'} {z z₁ : TwoHom h h'}
  {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
  {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier}
  {s : x₁.bordism.carrier → z₁.bordism.carrier} {s' : y₁.bordism.carrier → z₁.bordism.carrier}
  {t : x₁.bounding.carrier → z₁.bounding.carrier}
  {t' : y₁.bounding.carrier → z₁.bounding.carrier}

/-- **Differences of signatures add in horizontal gluings with the same boundary data.** -/
theorem IsHGluedBy.signature_sub_eq
    {ψx : x.bordism.carrier → x₁.bordism.carrier} {ψy : y.bordism.carrier → y₁.bordism.carrier}
    {ψ : z.bordism.carrier → z₁.bordism.carrier}
    {φx : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x₁.closed.carrier}
    {φy : y.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y₁.closed.carrier}
    {φ : z.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      z₁.closed.carrier}
    (hz : IsHGluedBy a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i')
    (hz₁ : IsHGluedBy a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x₁ y₁ z₁ s s' t t')
    (hx : ExtendsMap x x₁ ψx φx) (hy : ExtendsMap y y₁ ψy φy) (hzφ : ExtendsMap z z₁ ψ φ)
    (hj : ∀ p, ψ (j p) = s (ψx p)) (hj' : ∀ p, ψ (j' p) = s' (ψy p))
    {D : Opens z.bounding.carrier} {D' : Opens z₁.bounding.carrier}
    (hD : IsClosed (D : Set z.bounding.carrier)) (hD' : IsClosed (D' : Set z₁.bounding.carrier))
    (hDD' : ∀ p, z.boundaryIncl p ∈ D ↔ z₁.boundaryIncl (φ p) ∈ D')
    {Dx : Opens x.bounding.carrier} {Dx' : Opens x₁.bounding.carrier}
    {Dy : Opens y.bounding.carrier} {Dy' : Opens y₁.bounding.carrier}
    (hDx : ∀ w, w ∈ Dx ↔ i w ∈ D) (hDx' : ∀ w, w ∈ Dx' ↔ t w ∈ D')
    (hDy : ∀ w, w ∈ Dy ↔ i' w ∈ D) (hDy' : ∀ w, w ∈ Dy' ↔ t' w ∈ D') {n n' n₁ n₁' n₂ n₂' : ℤ}
    (hn : Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens D) n)
    (hn' : Manifold.IsSignature 1 (z₁.bounding.orientation.restrictOpens D') n')
    (hn₁ : Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens Dx) n₁)
    (hn₁' : Manifold.IsSignature 1 (x₁.bounding.orientation.restrictOpens Dx') n₁')
    (hn₂ : Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens Dy) n₂)
    (hn₂' : Manifold.IsSignature 1 (y₁.bounding.orientation.restrictOpens Dy') n₂') :
    n - n' = (n₁ - n₁') + (n₂ - n₂') := by
  obtain ⟨hφx, xB, xS, xI, xO, xT⟩ := hx
  obtain ⟨hφy, yB, yS, yI, yO, yT⟩ := hy
  obtain ⟨hφ, zB, zS, zI, zO, zT⟩ := hzφ
  obtain ⟨-, hG, hS₁, hS₂, hT₁, hT₂, hB₁, hB₂, hIn, hOut⟩ := hz
  obtain ⟨-, hG₁, hS₁', hS₂', hT₁', hT₂', hB₁', hB₂', hIn', hOut'⟩ := hz₁
  let ι₁ : (TwoBordism.cylinder B.bounding).carrier → x.closed.carrier := x.inclOut
  let ι₂ : (TwoBordism.cylinder B.bounding).carrier → y.closed.carrier := y.inclIn
  have hG' : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (x₁.bounding.collar ∘ Prod.map id (φx ∘ ι₁))
      (y₁.bounding.collar ∘ Prod.map id (φy ∘ ι₂)) x₁.bounding.orientation
      y₁.bounding.orientation z₁.bounding.orientation t t' := by
    rw [show φx ∘ ι₁ = x₁.inclOut from funext xO, show φy ∘ ι₂ = y₁.inclIn from funext yI]
    exact hG₁
  have hinj : ∀ {p q : z.closed.carrier}, z.boundaryIncl p = z.boundaryIncl q → p = q :=
    fun h => (Prod.ext_iff.1 (z.bounding.injective_collar h)).2
  obtain ⟨-, hcx⟩ := x.continuous_incl_and_cover
  obtain ⟨-, hcy⟩ := y.continuous_incl_and_cover
  have hP : ∀ q, q ∉ range ι₁ → ∀ p, i (x.boundaryIncl q) = z.boundaryIncl p →
      t (x₁.boundaryIncl (φx q)) = z₁.boundaryIncl (φ p) := by
    intro q hq p hp
    rcases hcx q with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | hw | ⟨w, rfl⟩
    · obtain rfl := hinj ((hS₁ w).trans hp)
      rw [zS, xS, hS₁']
    · obtain rfl := hinj ((hIn w).trans hp)
      rw [zI, xI, hIn']
    · obtain rfl := hinj ((hB₁ w).trans hp)
      rw [zB, xB, hj, hB₁']
    · exact absurd hw hq
    · obtain rfl := hinj ((hT₁ w).trans hp)
      rw [zT, xT, hT₁']
  have hQ : ∀ q, q ∉ range ι₂ → ∀ p, i' (y.boundaryIncl q) = z.boundaryIncl p →
      t' (y₁.boundaryIncl (φy q)) = z₁.boundaryIncl (φ p) := by
    intro q hq p hp
    rcases hcy q with ⟨w, rfl⟩ | hw | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain rfl := hinj ((hS₂ w).trans hp)
      rw [zS, yS, hS₂']
    · exact absurd hw hq
    · obtain rfl := hinj ((hB₂ w).trans hp)
      rw [zB, yB, hj', hB₂']
    · obtain rfl := hinj ((hOut w).trans hp)
      rw [zO, yO, hOut']
    · obtain rfl := hinj ((hT₂ w).trans hp)
      rw [zT, yT, hT₂']
  -- the parts match on the piece
  have hclx : IsClosed (Dx : Set x.bounding.carrier) := by
    rw [show (Dx : Set x.bounding.carrier) = i ⁻¹' D from ext hDx]
    exact hD.preimage hG.1.1
  have hclx' : IsClosed (Dx' : Set x₁.bounding.carrier) := by
    rw [show (Dx' : Set x₁.bounding.carrier) = t ⁻¹' D' from ext hDx']
    exact hD'.preimage hG₁.1.1
  have hmatch := mem_iff_of_forall_inclBordism (φ := φx) φx.continuous hclx hclx' fun p => by
    rw [hDx, hDx', ← hB₁ p, xB, ← hB₁' (ψx p), ← hj, ← zB]
    exact hDD' _
  have hpO : IsRetractiblePiece ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ι₁ :=
    x.isRetractiblePiece_inclOut
  have hpI : IsRetractiblePiece ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ι₂ :=
    y.isRetractiblePiece_inclIn
  obtain ⟨Φ, hΦ0, hΦ, hΦ1⟩ := x.exists_push_off_inclOut
  exact signature_sub_eq_of_isPieceGluing (J := (𝓡∂ 1).prod (𝓡∂ (1 + 1)))
    (W := x.bounding) (W' := x₁.bounding) (Y := y.bounding) (Y' := y₁.bounding)
    (Z := z.bounding) (Z' := z₁.bounding) (φ := φx) (ψ := φy) (χ := φ) (ι₁ := ι₁) (ι₂ := ι₂)
    finrank_closedModel hpO.1.isClosed_range hpI.1.isClosed_range
    (hpO.frontier_range x.bounding).ge (hpI.frontier_range y.bounding).ge hφx hφy hφ hG hG'
    hP hQ Φ hΦ0 hΦ hΦ1 hpI.2.2 hD hD' hDD'
    (fun w => (hDx _).symm.trans ((hmatch (ι₁ w)).trans (hDx' _)))
    hDx hDx' hDy hDy' hn hn' hn₁ hn₁' hn₂ hn₂'

variable (A B C)

/-- **Differences of signatures are local in horizontal gluings.** -/
theorem horizontalGluingLocality : HorizontalGluingLocality A B C := by
  intro f f' g g' h h' a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x x₁ y y₁ z z₁ j j' i i' s s' t t' ψx ψy hz hz₁
    hψx hψy D D' hD hD' Dx Dx' Dy Dy' hDx hDx' hDy hDy' hTx hTy n n' n₁ n₁' n₂ n₂' hn hn' hn₁
    hn₁' hn₂ hn₂'
  obtain ⟨hψx, εx, hεx, xs, xt, xin, xout⟩ := hψx
  obtain ⟨hψy, εy, hεy, ys, yt, yin, yout⟩ := hψy
  obtain ⟨φx, hφx⟩ := x.isClosedUp.exists_diffeomorph x₁.isClosedUp ψx hψx hεx xs xt xin xout
  obtain ⟨φy, hφy⟩ := y.isClosedUp.exists_diffeomorph y₁.isClosedUp ψy hψy hεy ys yt yin yout
  have he : ∀ {r : ℝ}, r < min εx εy → r < εx ∧ r < εy := fun hr => lt_min_iff.1 hr
  obtain ⟨ψ, hψ, hj, hj', δ, hδ, zs, zt, zin, zout⟩ := exists_diffeomorph_of_isHorizontalGluing
    hz.1 hz₁.1 ψx ψy hψx hψy (lt_min hεx hεy)
    (fun p hp => xs p (he hp).1) (fun p hp => xt p (he hp).1) (fun p hp => ys p (he hp).2)
    (fun p hp => yt p (he hp).2) (fun p hp => xin p (he hp).1) (fun p hp => xout p (he hp).1)
    (fun p hp => yin p (he hp).2) (fun p hp => yout p (he hp).2)
  obtain ⟨φ, hφ⟩ := z.isClosedUp.exists_diffeomorph z₁.isClosedUp ψ hψ hδ zs zt zin zout
  obtain ⟨⟨-, -, hX, -⟩, -, -, -, -, -, hB₁, hB₂, -⟩ := id hz
  obtain ⟨-, -, -, -, -, -, hB₁', hB₂', -⟩ := id hz₁
  have hmatch := mem_iff_of_forall_inclBordism (φ := φ) φ.continuous hD hD' fun p => by
    rcases hX.2.2.1.1.ge (mem_univ p) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hφ.2.1, hj, hB₁, hB₁', ← hDx, ← hDx']
      exact hTx w
    · rw [hφ.2.1, hj', hB₂, hB₂', ← hDy, ← hDy']
      exact hTy w
  linarith [IsHGluedBy.signature_sub_eq hz hz₁ (ψx := ψx) (ψy := ψy) (ψ := ψ) (φx := φx)
    (φy := φy) (φ := φ) hφx hφy hφ hj hj' hD hD' hmatch hDx hDx' hDy hDy' hn hn' hn₁ hn₁' hn₂
    hn₂']

/-- **Locality of the signature in collared horizontal gluings.** -/
theorem horizontalLocality : HorizontalLocality A B C := by
  intro f f' g g' h h' a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x x₁ y y₁ z z₁ j j' i i' s s' t t' ψx ψy ψ φx φy
    φ hz hz₁ hx hy hzφ hj hj' D D' hD hD' hDD' Dx Dx' Dy Dy' hDx hDx' hDy hDy' hsx hsy n
  obtain ⟨sZ, hsZ⟩ := z.bounding.exists_isSignature_restrictOpens finrank_closedModel D hD
  obtain ⟨sZ', hsZ'⟩ := z₁.bounding.exists_isSignature_restrictOpens finrank_closedModel D' hD'
  obtain ⟨sx, hx'⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel Dx <| by
    rw [show (Dx : Set x.bounding.carrier) = i ⁻¹' D from ext hDx]
    exact hD.preimage hz.bounding.1.1
  obtain ⟨sy, hy'⟩ := y.bounding.exists_isSignature_restrictOpens finrank_closedModel Dy <| by
    rw [show (Dy : Set y.bounding.carrier) = i' ⁻¹' D from ext hDy]
    exact hD.preimage hz.bounding.1.2
  have key := IsHGluedBy.signature_sub_eq
    ⟨hz.bordism, hz.bounding, hz.source_left, hz.source_right, hz.target_left, hz.target_right,
      hz.bordism_left, hz.bordism_right, hz.side_in, hz.side_out⟩
    ⟨hz₁.bordism, hz₁.bounding, hz₁.source_left, hz₁.source_right, hz₁.target_left,
      hz₁.target_right, hz₁.bordism_left, hz₁.bordism_right, hz₁.side_in, hz₁.side_out⟩
    hx hy hzφ hj hj' hD hD' hDD' hDx hDx' hDy hDy' hsZ hsZ' hx' ((hsx sx).1 hx') hy'
    ((hsy sy).1 hy')
  obtain rfl : sZ = sZ' := by linarith
  constructor
  · intro hn
    rwa [z.bounding.isSignature_restrictOpens_unique D hD hn hsZ]
  · intro hn
    rwa [z₁.bounding.isSignature_restrictOpens_unique D' hD' hn hsZ']

end BordismPresentation.Signature

end
