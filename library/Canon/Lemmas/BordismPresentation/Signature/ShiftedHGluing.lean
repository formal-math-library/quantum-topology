/-
Shifts through horizontal gluings.
-/
import Canon.Lemmas.BordismPresentation.Signature.Laws.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.Shifted

/-!
# Shifts through horizontal gluings

Two horizontal gluings of diffeomorphic pieces over the same gluings of their ends are
diffeomorphic by a map which matches the pieces.  Where the differences of signatures are local,
a gluing of shifted representatives is shifted by the images of the two functions; in particular
the class of a horizontal gluing depends only on the classes of the pieces.  The gluings of the
ends need not be collared.

## Main definitions

* `BordismPresentation.Signature.IsHGluedBy`: a horizontal gluing with its maps.
* `BordismPresentation.Signature.HorizontalGluingLocality A B C`: differences of signatures add.

## Main results

* `BordismPresentation.Signature.IsHGluedBy.exists_shiftsBy`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B C : Obj} {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}

/-- The representative `z` is a horizontal gluing of `x` and `y` by the given maps of bordisms
and of bounding 4-manifolds, over gluings of the ends by the given maps. -/
def IsHGluedBy (a₁ : f.bordism.carrier → h.bordism.carrier)
    (a₂ : g.bordism.carrier → h.bordism.carrier) (b₁ : f'.bordism.carrier → h'.bordism.carrier)
    (b₂ : g'.bordism.carrier → h'.bordism.carrier) (k₁ : f.bounding.carrier → h.bounding.carrier)
    (k₂ : g.bounding.carrier → h.bounding.carrier) (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier) (x : TwoHom f f') (y : TwoHom g g')
    (z : TwoHom h h') (j : x.bordism.carrier → z.bordism.carrier)
    (j' : y.bordism.carrier → z.bordism.carrier) (i : x.bounding.carrier → z.bounding.carrier)
    (i' : y.bounding.carrier → z.bounding.carrier) : Prop :=
  TwoBordism.IsHorizontalGluing x.bordism y.bordism z.bordism a₁ a₂ b₁ b₂ j j' ∧
  IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
    x.collarOut y.collarIn x.bounding.orientation y.bounding.orientation
    z.bounding.orientation i i' ∧
  (∀ p, z.boundaryIncl (z.inclSource (k₁ p)) = i (x.boundaryIncl (x.inclSource p))) ∧
  (∀ p, z.boundaryIncl (z.inclSource (k₂ p)) = i' (y.boundaryIncl (y.inclSource p))) ∧
  (∀ p, z.boundaryIncl (z.inclTarget (l₁ p)) = i (x.boundaryIncl (x.inclTarget p))) ∧
  (∀ p, z.boundaryIncl (z.inclTarget (l₂ p)) = i' (y.boundaryIncl (y.inclTarget p))) ∧
  (∀ p, z.boundaryIncl (z.inclBordism (j p)) = i (x.boundaryIncl (x.inclBordism p))) ∧
  (∀ p, z.boundaryIncl (z.inclBordism (j' p)) = i' (y.boundaryIncl (y.inclBordism p))) ∧
  (∀ p, z.boundaryIncl (z.inclIn p) = i (x.boundaryIncl (x.inclIn p))) ∧
  ∀ p, z.boundaryIncl (z.inclOut p) = i' (y.boundaryIncl (y.inclOut p))

/-- Differences of signatures are local in horizontal gluings: if two gluings over the same
gluings of the ends have pieces over diffeomorphic bordisms, the difference of the signatures of
corresponding parts is the sum of the differences over their traces in the two pieces. -/
def HorizontalGluingLocality (A B C : Obj) : Prop :=
  ∀ {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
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
    {ψx : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x₁.bordism.carrier}
    {ψy : y.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y₁.bordism.carrier},
    IsHGluedBy a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i' →
    IsHGluedBy a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x₁ y₁ z₁ s s' t t' →
    RespectsCollars x.bordism x₁.bordism ψx → RespectsCollars y.bordism y₁.bordism ψy →
    ∀ (U : Opens z.bounding.carrier) (U' : Opens z₁.bounding.carrier),
      IsClosed (U : Set z.bounding.carrier) → IsClosed (U' : Set z₁.bounding.carrier) →
      ∀ (U₁ : Opens x.bounding.carrier) (U₁' : Opens x₁.bounding.carrier)
        (U₂ : Opens y.bounding.carrier) (U₂' : Opens y₁.bounding.carrier),
        (∀ w, w ∈ U₁ ↔ i w ∈ U) → (∀ w, w ∈ U₁' ↔ t w ∈ U') →
        (∀ w, w ∈ U₂ ↔ i' w ∈ U) → (∀ w, w ∈ U₂' ↔ t' w ∈ U') →
        (∀ p, p ∈ boundingTrace x U₁ ↔ ψx p ∈ boundingTrace x₁ U₁') →
        (∀ p, p ∈ boundingTrace y U₂ ↔ ψy p ∈ boundingTrace y₁ U₂') →
        ∀ n n' n₁ n₁' n₂ n₂' : ℤ,
          Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens U) n →
          Manifold.IsSignature 1 (z₁.bounding.orientation.restrictOpens U') n' →
          Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U₁) n₁ →
          Manifold.IsSignature 1 (x₁.bounding.orientation.restrictOpens U₁') n₁' →
          Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U₂) n₂ →
          Manifold.IsSignature 1 (y₁.bounding.orientation.restrictOpens U₂') n₂' →
          n' - n = (n₁' - n₁) + (n₂' - n₂)

variable {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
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

/-- A horizontal gluing comes with its maps. -/
theorem exists_isHGluedBy (hz : x.IsHorizontalGluing y z a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂) :
    ∃ j j' i i', IsHGluedBy a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i' := hz

/-- The maps of bordisms of a gluing are continuous. -/
theorem IsHGluedBy.continuous_maps
    (hz : IsHGluedBy a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i') :
    Continuous j ∧ Continuous j' := by
  obtain ⟨⟨-, -, hX, -⟩, -⟩ := hz
  exact hX.1

/-- **A horizontal gluing of shifted representatives is shifted by the images of the two
functions**, by a map which matches the pieces. -/
theorem IsHGluedBy.exists_shiftsBy (hloc : HorizontalGluingLocality A B C)
    (hz : IsHGluedBy a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i')
    (hz₁ : IsHGluedBy a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x₁ y₁ z₁ s s' t t')
    {ψx : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x₁.bordism.carrier}
    {ψy : y.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y₁.bordism.carrier}
    {u : ConnectedComponents x.bordism.carrier →₀ ℤ}
    {v : ConnectedComponents y.bordism.carrier →₀ ℤ}
    (hu : ShiftsBy ψx u) (hv : ShiftsBy ψy v) :
    ∃ ψ, ShiftsBy (x := z) (y := z₁) ψ
        (pushComponents hz.continuous_maps.1 u + pushComponents hz.continuous_maps.2 v) ∧
      (∀ p, ψ (j p) = s (ψx p)) ∧ ∀ p, ψ (j' p) = s' (ψy p) := by
  obtain ⟨hX, hP, -, -, -, -, e₁, e₂, -⟩ := id hz
  obtain ⟨hX', hP', -, -, -, -, e₁', e₂', -⟩ := id hz₁
  obtain ⟨hψx, εx, hεx, xs, xt, xin, xout⟩ := hu.1
  obtain ⟨hψy, εy, hεy, ys, yt, yin, yout⟩ := hv.1
  have he : ∀ {r : ℝ}, r < min εx εy → r < εx ∧ r < εy := fun hr => lt_min_iff.1 hr
  obtain ⟨ψ, hψ, hj, hj', δ, hδ, zs, zt, zin, zout⟩ := exists_diffeomorph_of_isHorizontalGluing
    hX hX' ψx ψy hψx hψy (lt_min hεx hεy)
    (fun p hp => xs p (he hp).1) (fun p hp => xt p (he hp).1) (fun p hp => ys p (he hp).2)
    (fun p hp => yt p (he hp).2) (fun p hp => xin p (he hp).1) (fun p hp => xout p (he hp).1)
    (fun p hp => yin p (he hp).2) (fun p hp => yout p (he hp).2)
  refine ⟨ψ, ⟨⟨hψ, δ, hδ, zs, zt, zin, zout⟩, fun U U' hU hU' hUU' n => ?_⟩, hj, hj'⟩
  let U₁ : Opens x.bounding.carrier := ⟨i ⁻¹' U, U.2.preimage hP.1.1⟩
  let U₁' : Opens x₁.bounding.carrier := ⟨t ⁻¹' U', U'.2.preimage hP'.1.1⟩
  let U₂ : Opens y.bounding.carrier := ⟨i' ⁻¹' U, U.2.preimage hP.1.2⟩
  let U₂' : Opens y₁.bounding.carrier := ⟨t' ⁻¹' U', U'.2.preimage hP'.1.2⟩
  have hcl₁ : IsClosed (U₁ : Set x.bounding.carrier) := hU.preimage hP.1.1
  have hcl₁' : IsClosed (U₁' : Set x₁.bounding.carrier) := hU'.preimage hP'.1.1
  have hcl₂ : IsClosed (U₂ : Set y.bounding.carrier) := hU.preimage hP.1.2
  have hcl₂' : IsClosed (U₂' : Set y₁.bounding.carrier) := hU'.preimage hP'.1.2
  have hT₁ : ∀ p, p ∈ boundingTrace x U₁ ↔ j p ∈ boundingTrace z U := fun p =>
    iff_of_eq (congrArg (· ∈ U) (e₁ p).symm)
  have hT₂ : ∀ p, p ∈ boundingTrace y U₂ ↔ j' p ∈ boundingTrace z U := fun p =>
    iff_of_eq (congrArg (· ∈ U) (e₂ p).symm)
  have hTT₁ : ∀ p, p ∈ boundingTrace x U₁ ↔ ψx p ∈ boundingTrace x₁ U₁' := fun p => by
    refine (hT₁ p).trans ((hUU' _).trans ?_)
    rw [hj p]
    exact iff_of_eq (congrArg (· ∈ U') (e₁' (ψx p)))
  have hTT₂ : ∀ p, p ∈ boundingTrace y U₂ ↔ ψy p ∈ boundingTrace y₁ U₂' := fun p => by
    refine (hT₂ p).trans ((hUU' _).trans ?_)
    rw [hj' p]
    exact iff_of_eq (congrArg (· ∈ U') (e₂' (ψy p)))
  have hsum : componentSum
      (pushComponents hz.continuous_maps.1 u + pushComponents hz.continuous_maps.2 v)
      (boundingTrace z U) = componentSum u (boundingTrace x U₁) + componentSum v
          (boundingTrace y U₂) := by
    rw [componentSum_add, componentSum_pushComponents _ (isClopen_trace z hU),
      componentSum_pushComponents _ (isClopen_trace z hU),
      show j ⁻¹' boundingTrace z U = boundingTrace x U₁ from Set.ext fun p => (hT₁ p).symm,
      show j' ⁻¹' boundingTrace z U = boundingTrace y U₂ from Set.ext fun p => (hT₂ p).symm]
  obtain ⟨m, hm⟩ := (z.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U
    hU).exists
  obtain ⟨m', hm'⟩ := (z₁.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U'
    hU').exists
  obtain ⟨n₁, hn₁⟩ := (x.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U₁
    hcl₁).exists
  obtain ⟨n₂, hn₂⟩ := (y.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U₂
    hcl₂).exists
  have key := hloc hz hz₁ hu.1 hv.1 U U' hU hU' U₁ U₁' U₂ U₂' (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) hTT₁ hTT₂ m m' n₁ _ n₂ _ hm hm' hn₁
    ((hu.2 U₁ U₁' hcl₁ hcl₁' hTT₁ n₁).1 hn₁) hn₂ ((hv.2 U₂ U₂' hcl₂ hcl₂' hTT₂ n₂).1 hn₂)
  rw [hsum]
  constructor
  · intro hn
    obtain rfl : n = m := z.bounding.isSignature_restrictOpens_unique U hU hn hm
    rwa [show n + (componentSum u (boundingTrace x U₁) + componentSum v (boundingTrace y U₂)) = m'
        by omega]
  · intro hn
    have := z₁.bounding.isSignature_restrictOpens_unique U' hU' hn hm'
    rwa [show n = m by omega]

end BordismPresentation.Signature
