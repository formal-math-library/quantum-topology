/-
Shifts through vertical gluings.
-/
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique
import Canon.Lemmas.BordismPresentation.Signature.Shifted
import Canon.Lemmas.BordismPresentation.Signature.Transport

/-!
# Shifts through vertical gluings

Two vertical gluings of diffeomorphic pieces are diffeomorphic by a map which respects the
collars and matches the pieces up to components, whatever the maps of the segment which place
the sides.  Where the differences of signatures are local, a gluing of shifted representatives is
shifted by the images of the two functions; in particular the class of a gluing depends only on
the classes of the pieces.

## Main definitions

* `BordismPresentation.Signature.IsGluedBy x y z j₁ j₂ i₁ i₂`: a vertical gluing with its maps.
* `BordismPresentation.Signature.GluingLocality A B`: differences of signatures add.

## Main results

* `BordismPresentation.Signature.exists_respectsCollars_of_gluings`.
* `BordismPresentation.Signature.IsGluedBy.exists_shiftsBy`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

/-- Two vertical gluings of diffeomorphic pieces, for any two placings of the sides, are
diffeomorphic by a map which respects the collars and matches the pieces up to components. -/
theorem exists_respectsCollars_of_gluings {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ W₁' : TwoBordism S T} {W₂ W₂' : TwoBordism T U}
    {X X' : TwoBordism S U} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂)
    (h' : TwoBordism.IsVerticalGluing W₁' W₂' X' j₁' j₂')
    {ψ₁ : W₁.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W₁'.carrier}
    {ψ₂ : W₂.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W₂'.carrier}
    (hψ₁ : RespectsCollars W₁ W₁' ψ₁) (hψ₂ : RespectsCollars W₂ W₂' ψ₂) :
    ∃ ψ, RespectsCollars X X' ψ ∧ (∀ p, ψ (j₁ p) ∈ connectedComponent (j₁' (ψ₁ p))) ∧
      ∀ p, ψ (j₂ p) ∈ connectedComponent (j₂' (ψ₂ p)) := by
  obtain ⟨hψ₁, ε₁, hε₁, hs₁, ht₁, hi₁, ho₁⟩ := hψ₁
  obtain ⟨hψ₂, ε₂, hε₂, hs₂, ht₂, hi₂, ho₂⟩ := hψ₂
  -- the second gluing, read on the first pieces
  have hX' : TwoBordism.IsVerticalGluing W₁ W₂ X' (j₁' ∘ ψ₁) (j₂' ∘ ψ₂) := by
    obtain ⟨hs, ⟨δ₁, hδ₁, ksrc⟩, ⟨δ₂, hδ₂, ktgt⟩, κ₁, κ₂, δ, hδ, kM, kN⟩ := h'
    refine ⟨IsSeamGluing.comp_of_collar_eq hs ψ₁ ψ₂ hψ₁ hψ₂ (lt_min hε₁ hε₂)
        (fun p hp => ht₁ p (hp.trans_le (min_le_left _ _)))
        (fun p hp => hs₂ p (hp.trans_le (min_le_right _ _))),
      ⟨min ε₁ δ₁, lt_min hε₁ hδ₁, fun p hp => ?_⟩, ⟨min ε₂ δ₂, lt_min hε₂ hδ₂, fun p hp => ?_⟩,
      κ₁, κ₂, min (min ε₁ ε₂) δ, lt_min (lt_min hε₁ hε₂) hδ, fun t u q ht => ⟨?_, ?_⟩,
      fun t u q ht => ⟨?_, ?_⟩⟩
    · rw [comp_apply, hs₁ p (hp.trans_le (min_le_left _ _)),
        ksrc p (hp.trans_le (min_le_right _ _))]
    · rw [comp_apply, ht₂ p (hp.trans_le (min_le_left _ _)),
        ktgt p (hp.trans_le (min_le_right _ _))]
    · rw [comp_apply, hi₁ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
      exact (kM t u q (ht.trans_le (min_le_right _ _))).1
    · rw [comp_apply, hi₂ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
      exact (kM t u q (ht.trans_le (min_le_right _ _))).2
    · rw [comp_apply, ho₁ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
      exact (kN t u q (ht.trans_le (min_le_right _ _))).1
    · rw [comp_apply, ho₂ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
      exact (kN t u q (ht.trans_le (min_le_right _ _))).2
  obtain ⟨k₁, k₂, hk⟩ := h.exists_isVGluing_forget
  obtain ⟨k₁', k₂', hk'⟩ := hX'.exists_isVGluing_forget
  obtain ⟨ψ, a, b, r, ε, ⟨hj₁, hj₂⟩, ⟨haoff, hboff⟩, hε, hs, ht, hin, hout⟩ :=
    hk.exists_diffeomorph_of_segments hk'
  have hψ : X.orientation.Preserves X'.orientation ψ :=
    Manifold.Orientation.preserves_of_seam (J := 𝓡∂ (m + 1)) (A := W₁.carrier)
      (B := W₂.carrier) (X := X.carrier) (X' := X'.carrier) (F := T.carrier)
      (c₁ := W₁.targetCollar) (c₂ := W₂.sourceCollar) (oA := W₁.orientation)
      (oB := W₂.orientation) (j₁ := j₁) (j₂ := j₂) (j₁' := j₁' ∘ ψ₁) (j₂' := j₂' ∘ ψ₂) (Φ := ψ)
      ψ.isLocalDiffeomorph hj₁ hj₂
      h.1.2.2.1.1 (fun y => (h.1.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩) W₁.injective_targetCollar
      h.1.2.2.2.1 h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (fun p hp => (hX'.1.2.2.2.1 p hp).2)
      (fun p hp => (hX'.1.2.2.2.2.1 p hp).2)
  have ha : X'.orientation.Preserves X'.orientation a :=
    X'.orientation.preserves_of_eq_id_off_collar (n := ∞) (by simp) a.isLocalDiffeomorph
      X'.forget.continuous_inCollar X'.injective_inCollar haoff
  have hb : X'.orientation.Preserves X'.orientation b :=
    X'.orientation.preserves_of_eq_id_off_collar (n := ∞) (by simp) b.isLocalDiffeomorph
      X'.forget.continuous_outCollar X'.injective_outCollar hboff
  have hab : ∀ q, b (a q) ∈ connectedComponent q := fun q =>
    mem_connectedComponent_trans
      (mem_connectedComponent_of_eq_id_off_collar X'.forget.continuous_outCollar
        X'.injective_outCollar b.continuous hboff (a q))
      (mem_connectedComponent_of_eq_id_off_collar X'.forget.continuous_inCollar
        X'.injective_inCollar a.continuous haoff q)
  refine ⟨(ψ.trans a).trans b,
    ⟨(hψ.diffeomorph_trans ha).diffeomorph_trans hb, ε, hε, hs, ht, hin, hout⟩,
    fun p => ?_, fun p => ?_⟩
  · show b (a (ψ (j₁ p))) ∈ _
    rw [hj₁ p]
    exact hab _
  · show b (a (ψ (j₂ p))) ∈ _
    rw [hj₂ p]
    exact hab _

variable {A B : Obj} {f g h : Hom A B}

/-- The representative `z` is a vertical gluing of `x` and `y` by the given maps of bordisms and
of bounding 4-manifolds, the sides placed by any two maps of the segment. -/
def IsGluedBy (x : TwoHom f g) (y : TwoHom g h) (z : TwoHom f h)
    (j₁ : x.bordism.carrier → z.bordism.carrier) (j₂ : y.bordism.carrier → z.bordism.carrier)
    (i₁ : x.bounding.carrier → z.bounding.carrier)
    (i₂ : y.bounding.carrier → z.bounding.carrier) : Prop :=
  ∃ κ₁ κ₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
    TwoBordism.IsVerticalGluing x.bordism y.bordism z.bordism j₁ j₂ ∧
    IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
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
        z.boundaryIncl (z.inclOut (κ₂ u, p)) = i₂ (y.boundaryIncl (y.inclOut (u, p)))

/-- A vertical gluing comes with its maps. -/
theorem exists_isGluedBy {x : TwoHom f g} {y : TwoHom g h} {z : TwoHom f h}
    (hz : x.IsVerticalGluing y z) : ∃ j₁ j₂ i₁ i₂, IsGluedBy x y z j₁ j₂ i₁ i₂ := by
  obtain ⟨j₁, j₂, i₁, i₂, κ₁, κ₂, h⟩ := hz
  exact ⟨j₁, j₂, i₁, i₂, κ₁, κ₂, h⟩

/-- Differences of signatures are local: if two gluings have pieces over diffeomorphic bordisms,
the difference of the signatures of corresponding parts is the sum of the differences over their
traces in the two pieces. -/
def GluingLocality (A B : Obj) : Prop :=
  ∀ {f g h : Hom A B} {x x' : TwoHom f g} {y y' : TwoHom g h} {z z' : TwoHom f h}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    {j₁' : x'.bordism.carrier → z'.bordism.carrier}
    {j₂' : y'.bordism.carrier → z'.bordism.carrier}
    {i₁' : x'.bounding.carrier → z'.bounding.carrier}
    {i₂' : y'.bounding.carrier → z'.bounding.carrier}
    {ψ₁ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x'.bordism.carrier}
    {ψ₂ : y.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y'.bordism.carrier},
    IsGluedBy x y z j₁ j₂ i₁ i₂ → IsGluedBy x' y' z' j₁' j₂' i₁' i₂' →
    RespectsCollars x.bordism x'.bordism ψ₁ → RespectsCollars y.bordism y'.bordism ψ₂ →
    ∀ (U : Opens z.bounding.carrier) (U' : Opens z'.bounding.carrier),
      IsClosed (U : Set z.bounding.carrier) → IsClosed (U' : Set z'.bounding.carrier) →
      ∀ (U₁ : Opens x.bounding.carrier) (U₁' : Opens x'.bounding.carrier)
        (U₂ : Opens y.bounding.carrier) (U₂' : Opens y'.bounding.carrier),
        (∀ w, w ∈ U₁ ↔ i₁ w ∈ U) → (∀ w, w ∈ U₁' ↔ i₁' w ∈ U') →
        (∀ w, w ∈ U₂ ↔ i₂ w ∈ U) → (∀ w, w ∈ U₂' ↔ i₂' w ∈ U') →
        (∀ p, p ∈ boundingTrace x U₁ ↔ ψ₁ p ∈ boundingTrace x' U₁') →
        (∀ p, p ∈ boundingTrace y U₂ ↔ ψ₂ p ∈ boundingTrace y' U₂') →
        ∀ n n' n₁ n₁' n₂ n₂' : ℤ,
          Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens U) n →
          Manifold.IsSignature 1 (z'.bounding.orientation.restrictOpens U') n' →
          Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U₁) n₁ →
          Manifold.IsSignature 1 (x'.bounding.orientation.restrictOpens U₁') n₁' →
          Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U₂) n₂ →
          Manifold.IsSignature 1 (y'.bounding.orientation.restrictOpens U₂') n₂' →
          n' - n = (n₁' - n₁) + (n₂' - n₂)

variable {x x' : TwoHom f g} {y y' : TwoHom g h} {z z' : TwoHom f h}
  {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
  {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
  {j₁' : x'.bordism.carrier → z'.bordism.carrier}
  {j₂' : y'.bordism.carrier → z'.bordism.carrier}
  {i₁' : x'.bounding.carrier → z'.bounding.carrier}
  {i₂' : y'.bounding.carrier → z'.bounding.carrier}

/-- The maps of bordisms of a gluing are continuous. -/
theorem IsGluedBy.continuous_maps (hz : IsGluedBy x y z j₁ j₂ i₁ i₂) :
    Continuous j₁ ∧ Continuous j₂ := by
  obtain ⟨-, -, hX, -⟩ := hz
  exact hX.1.1

/-- **A gluing of shifted representatives is shifted by the images of the two functions.** -/
theorem IsGluedBy.exists_shiftsBy (hloc : GluingLocality A B)
    (hz : IsGluedBy x y z j₁ j₂ i₁ i₂) (hz' : IsGluedBy x' y' z' j₁' j₂' i₁' i₂')
    {ψ₁ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x'.bordism.carrier}
    {ψ₂ : y.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y'.bordism.carrier}
    {s : ConnectedComponents x.bordism.carrier →₀ ℤ}
    {t : ConnectedComponents y.bordism.carrier →₀ ℤ}
    (hs : ShiftsBy ψ₁ s) (ht : ShiftsBy ψ₂ t) :
    ∃ ψ, ShiftsBy (x := z) (y := z') ψ
      (pushComponents hz.continuous_maps.1 s + pushComponents hz.continuous_maps.2 t) := by
  obtain ⟨-, -, hX, hP, -, -, e₁, e₂, -⟩ := id hz
  obtain ⟨-, -, hX', hP', -, -, e₁', e₂', -⟩ := id hz'
  obtain ⟨ψ, hψ, hψj₁, hψj₂⟩ := exists_respectsCollars_of_gluings hX hX' hs.1 ht.1
  refine ⟨ψ, hψ, fun U U' hU hU' hUU' n => ?_⟩
  let U₁ : Opens x.bounding.carrier := ⟨i₁ ⁻¹' U, U.2.preimage hP.1.1⟩
  let U₁' : Opens x'.bounding.carrier := ⟨i₁' ⁻¹' U', U'.2.preimage hP'.1.1⟩
  let U₂ : Opens y.bounding.carrier := ⟨i₂ ⁻¹' U, U.2.preimage hP.1.2⟩
  let U₂' : Opens y'.bounding.carrier := ⟨i₂' ⁻¹' U', U'.2.preimage hP'.1.2⟩
  have hcl₁ : IsClosed (U₁ : Set x.bounding.carrier) := hU.preimage hP.1.1
  have hcl₁' : IsClosed (U₁' : Set x'.bounding.carrier) := hU'.preimage hP'.1.1
  have hcl₂ : IsClosed (U₂ : Set y.bounding.carrier) := hU.preimage hP.1.2
  have hcl₂' : IsClosed (U₂' : Set y'.bounding.carrier) := hU'.preimage hP'.1.2
  have hT₁ : ∀ p, p ∈ boundingTrace x U₁ ↔ j₁ p ∈ boundingTrace z U := fun p =>
    iff_of_eq (congrArg (· ∈ U) (e₁ p).symm)
  have hT₂ : ∀ p, p ∈ boundingTrace y U₂ ↔ j₂ p ∈ boundingTrace z U := fun p =>
    iff_of_eq (congrArg (· ∈ U) (e₂ p).symm)
  have hc' := isClopen_trace z' hU'
  have hcc : ∀ {a b : z'.bordism.carrier}, a ∈ connectedComponent b →
      (a ∈ boundingTrace z' U' ↔ b ∈ boundingTrace z' U') := fun {a b} hab =>
    mem_iff_of_mem_connectedComponent (U := ⟨boundingTrace z' U', hc'.2⟩) hc'.1 hab
  have hTT₁ : ∀ p, p ∈ boundingTrace x U₁ ↔ ψ₁ p ∈ boundingTrace x' U₁' := fun p => by
    refine (hT₁ p).trans ((hUU' _).trans ((hcc (hψj₁ p)).trans ?_))
    exact iff_of_eq (congrArg (· ∈ U') (e₁' (ψ₁ p)))
  have hTT₂ : ∀ p, p ∈ boundingTrace y U₂ ↔ ψ₂ p ∈ boundingTrace y' U₂' := fun p => by
    refine (hT₂ p).trans ((hUU' _).trans ((hcc (hψj₂ p)).trans ?_))
    exact iff_of_eq (congrArg (· ∈ U') (e₂' (ψ₂ p)))
  have hsum : componentSum
      (pushComponents hz.continuous_maps.1 s + pushComponents hz.continuous_maps.2 t)
      (boundingTrace z U) = componentSum s (boundingTrace x U₁) + componentSum t
          (boundingTrace y U₂) := by
    rw [componentSum_add, componentSum_pushComponents _ (isClopen_trace z hU),
      componentSum_pushComponents _ (isClopen_trace z hU),
      show j₁ ⁻¹' boundingTrace z U = boundingTrace x U₁ from Set.ext fun p => (hT₁ p).symm,
      show j₂ ⁻¹' boundingTrace z U = boundingTrace y U₂ from Set.ext fun p => (hT₂ p).symm]
  obtain ⟨m, hm⟩ := (z.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U
    hU).exists
  obtain ⟨m', hm'⟩ := (z'.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U'
    hU').exists
  obtain ⟨n₁, hn₁⟩ := (x.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U₁
    hcl₁).exists
  obtain ⟨n₂, hn₂⟩ := (y.bounding.existsUnique_isSignature_restrictOpens finrank_closedModel U₂
    hcl₂).exists
  have key := hloc hz hz' hs.1 ht.1 U U' hU hU' U₁ U₁' U₂ U₂' (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) hTT₁ hTT₂ m m' n₁ _ n₂ _ hm hm' hn₁
    ((hs.2 U₁ U₁' hcl₁ hcl₁' hTT₁ n₁).1 hn₁) hn₂ ((ht.2 U₂ U₂' hcl₂ hcl₂' hTT₂ n₂).1 hn₂)
  rw [hsum]
  constructor
  · intro hn
    obtain rfl : n = m := z.bounding.isSignature_restrictOpens_unique U hU hn hm
    rwa [show n + (componentSum s (boundingTrace x U₁) + componentSum t (boundingTrace y U₂)) = m'
        by omega]
  · intro hn
    have := z'.bounding.isSignature_restrictOpens_unique U' hU' hn hm'
    rwa [show n = m by omega]

end BordismPresentation.Signature
