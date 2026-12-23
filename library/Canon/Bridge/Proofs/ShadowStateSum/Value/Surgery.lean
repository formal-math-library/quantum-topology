import Canon.Bridge.Proofs.ShadowStateSum.RowSum
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Layout
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Value
import Canon.Bridge.Proofs.ShadowStateSum.Traced.SurgeryDiagram
import Canon.Bridge.Proofs.ShadowStateSum.Value.Connected
import Canon.Bridge.Proofs.TensorCat.Ribbon

/-!
# The invariant of a manifold in the pictures of a row

A connected manifold with pictures in the used parts of the blocks of a row is surgery on the
link of the data up to flat unknots, so its Reshetikhin–Turaev invariant is the Gauss sum to the
signature of that link, times a power of the root of the dimension, times the weighted sum over
the colours of the regions: for `t` triangles, `e` pairs and `v` blocks the power is
`-s + e - t - v`, where `s` is the signature.

## Main results

* `Canon.ShadowRow.RowData.exists_turn_isInvariant`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Topology
open scoped Real Manifold ContDiff

namespace Canon.ShadowRow.RowData

open SlicedTangle StateSum Link CraneYetter
open ChainMail (closeRow)

attribute [local instance high] instBEqOfDecidableEq

universe w v u

variable {ν σ₃ σ₂ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ₃] [DecidableEq σ₃]
  [Fintype σ₂] [DecidableEq σ₂] [Fintype τ] (R : RowData ν (σ₃ ⊕ σ₂) τ)
  (hslots : ∀ c, R.slots (.inr c) = {1, 2})
  (hdir : ∀ c, R.dir (.inr c) 2 = !R.dir (.inr c) 1)
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ a : SimpleClass C, HasScalarEnd_o k a.rep] [Fintype (SimpleClass C)]
  {Q : Type} [Fintype Q] [DecidableEq Q] (region : τ → Q)
  (hpair : ∀ c, region (R.doublePair c).1 = region (R.doublePair c).2)

open Classical in
/-- **The invariant of a manifold in the pictures of a row.** The data fix turns of the labels,
and if a connected manifold has pictures in the used parts of the blocks with these turns, then
every manifold homeomorphic to it preserving orientation has as invariant the Gauss sum to the
signature `s` of the link of the data, times a power of `D`, times the weighted sum of the used
word. -/
theorem exists_turn_isInvariant {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.otherTwist C = θ)
    (hsimple : ∀ X : C, Simple X → IsSimpleObject k X)
    {D : k} (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (hne : ∀ c, (R.slots c).Nonempty)
    (hmove : ∀ ξ, HasOneMovingEnd (R.pattern ξ) ↑(R.usedArcs ξ))
    (hsurj : Surjective region)
    (hregion : ∀ e e', region e = region e' →
      Relation.EqvGen (fun a a' => ∃ c, R.doublePair c = (a, a')) e e')
    {s : ℤ}
    (hsig : ∀ (M : Link) (ec : τ → Fin M.numComponents) (dc : σ₃ ⊕ σ₂ → Fin M.numComponents),
      Bijective (Sum.elim ec dc) →
      ∀ (φ₀ φ₁ : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
        (h₀ : ∀ i, IsFraming (M.curve i) (φ₀ i)) (h₁ : ∀ i, IsFraming (M.curve i) (φ₁ i)),
        IsNumberedDiagram (F := ⟨M, φ₀, h₀⟩)
          (R.usedWord ec dc : SlicedTangle _ (NoCoupon _) [] []) →
        (∀ e, (⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber (ec e) -
          (⟨M, φ₀, h₀⟩ : SpatialFramedLink).framingNumber (ec e) = R.framing e) →
        (∀ c, (⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber (dc c) =
          (⟨M, φ₀, h₀⟩ : SpatialFramedLink).framingNumber (dc c)) →
        ((⟨M, φ₁, h₁⟩ : SpatialFramedLink).sigmaPos : ℤ) -
          (⟨M, φ₁, h₁⟩ : SpatialFramedLink).sigmaNeg = s)
    {ι : (Q → SimpleClass C) → σ₃ → Type*} [∀ φ c, Fintype (ι φ c)]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      ∀ φ c, Module.Basis (ι φ c) k (𝟙_ C ⟶ endsObject (fun X : C => X)
        (regionEnds R.threeEnds R.doublePair (fun c => R.dir (.inr c) 1) region φ (.inl c)))) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∃ turn : τ → ℝ → ℝ,
      (∀ Δ, Continuous (turn Δ) ∧ (∀ x ≤ 1 / 4, turn Δ x = 0) ∧
        ∀ x, 3 / 4 ≤ x → turn Δ x = R.framing Δ) ∧
      ∀ (Y : ClosedOrientedManifold 3) [ConnectedSpace Y.carrier] {reg : ν → Set Y.carrier}
        {face : σ₃ ⊕ σ₂ → Set Y.carrier} {H : σ₃ ⊕ σ₂ → Y.carrier → ℂ × ℝ}
        {rim : ν → Fin 10 → Set Y.carrier} {angle : ν → Fin 10 → Y.carrier → Circle}
        {torus : τ → Circle × ℂ → Y.carrier}
        (P : ∀ ξ, UsedPicture (R.pattern ξ).arcs (R.fingers ξ) (R.usedArcs ξ) (reg ξ)
          (fun l => face (R.side ξ l).1) (fun l => faceChart H (R.side ξ l)) (rim ξ) (angle ξ)),
        IsUsedSpace (fun ξ => (R.pattern ξ).arcs) (fun ξ => R.fingers ξ) (fun ξ => R.usedArcs ξ)
            R.side (fun ξ => (P ξ).picture) (R.turnAlong turn) reg face rim angle torus
            R.arcLabel →
        ∀ {ξ₀ : ν} {y₀ : Y.carrier}, reg ξ₀ ∈ 𝓝 y₀ → ∀ {z₀ : EuclideanSpace ℝ (Fin 3)},
          (P ξ₀).picture y₀ = toSphereThree z₀ → z₀ ∉ starOuter →
          IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
            (P ξ₀).picture y₀ →
          ∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
            {o : Manifold.Orientation (𝓡 3) M},
            AreOrientedHomeomorphic o.toOther Y.orientation →
            ReshetikhinTuraev.IsInvariant k θ D M o
              (TensorCat.gaussSum k θ (-1) ^ s *
                D ^ (-s + Fintype.card (σ₃ ⊕ σ₂) - Fintype.card τ - Fintype.card ν : ℤ) *
                ∑ φ : Q → SimpleClass C,
                  (∏ q, qdim k (φ q).rep ^
                    (((Finset.univ.filter fun e => region e = q).card : ℤ) -
                      (Finset.univ.filter fun c => region (R.doublePair c).1 = q).card)) *
                    (∏ e, twistScalar k (φ (region e)).rep ^ R.framing e) *
                    ∑ p : ∀ c, ι φ c, ∏ ξ, endScalar k (X := 𝟙_ C)
                      ((R.regionBlock hslots hdir region (fun q => (φ q).rep) ξ).eval
                          (fun X => X) (noCouponMap fun X : C => X) ≫
                        closeRow (fun X => X)
                          (sideEnds (regionEnds R.threeEnds R.doublePair
                            (fun c => R.dir (.inr c) 1) region φ))
                          (regionFunctional R.threeEnds R.doublePair (fun c => R.dir (.inr c) 1)
                            region hpair φ (fun c => traceDual (b φ c) (p c))
                            (fun c => b φ c (p c)))
                          (R.blockSides ξ))) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  obtain ⟨L, hL, φ₁, h₁, ec, dc, turn, hturn, hb, hused, hlab, hdc, hfr, hmer, hY⟩ :=
    R.exists_surgeryLink hne
  refine ⟨turn, hturn, fun Y _ reg face H rim angle torus P hS ξ₀ y₀ hy₀ z₀ hz₀ hz₀' hor
    M _ _ _ _ _ _ o hom => ?_⟩
  subst hθ
  have hmod : TensorCat.IsModular k (TensorCat.otherTwist C) :=
    TensorCat.isModular_of_otherModular k
  have hrib := TensorCat.isRibbon_otherTwist C
  have hD' : D ^ 2 = sphericalDim k C := by
    have h := TensorCat.otherSphericalDim_eq k hrib hmod.1
    rw [TensorCat.toOtherRibbonCategory_otherTwist] at h
    rw [hD, h]
  have hg := TensorCat.otherGaussSumInv_eq k hrib hmod.1
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at hg
  have hD0 : D ≠ 0 := fun h0 =>
    sphericalDim_ne_zero_of_isModularCategory (k := k) (C := C) (by rw [← hD', h0]; simp)
  have hU := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  -- the value of a presentation of `Y` is the invariant of `M`
  obtain ⟨x, hx⟩ := Modular.exists_isReshetikhinTuraevValue Y.carrier Y.orientation hD'
  obtain ⟨x', hx'⟩ := Modular.exists_isReshetikhinTuraevValue M o.toOther hD'
  obtain rfl : x' = x := Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic
    (P := { carrier := M, orientation := o.toOther }) hom hx' hx
  convert ReshetikhinTuraev.isInvariant_of_isReshetikhinTuraevValue hsimple hx' using 1
  -- the link of the data is that presentation with flat unknots
  obtain ⟨-, L₀, m₀, d₀, hd₀, hL₀, hr₀, rfl⟩ := hx
  obtain ⟨F, hF0, hsplit, hkirby⟩ := hY Y P hS hy₀ hz₀ hz₀' hor hL₀
  have hword : IsNumberedDiagram (F := L.blackboard hL)
      (R.usedWord ec dc : SlicedTangle _ (NoCoupon _) [] []) :=
    R.isNumberedDiagram_usedWord hused hne hmove hL hlab fun c => ⟨0, 0, by rw [hdc c]; simp⟩
  obtain ⟨d, hd⟩ := (⟨L, φ₁, h₁⟩ : SpatialFramedLink).exists_isNumberedDiagram
  have hσ : ((⟨L, φ₁, h₁⟩ : SpatialFramedLink).sigmaPos : ℤ) -
      (⟨L, φ₁, h₁⟩ : SpatialFramedLink).sigmaNeg = s :=
    hsig L ec dc hb _ φ₁ _ h₁ hword hfr hmer
  have hsum := R.colouringSum_usedWord_of_framings hslots hdir region hpair hsurj hregion ec dc hb
    hword hfr hmer hd.isComponentLabelled hd.representsFramed b
  rw [Modular.colouringSum_eq_linkValue_of_flatUnknots hD' hd.isComponentLabelled
    hd.representsFramed hsplit hkirby, hF0, Modular.linkValue_eq D hd₀ hr₀, hσ, ← hD'] at hsum
  have hm : L.numComponents = Fintype.card τ + Fintype.card (σ₃ ⊕ σ₂) := by
    rw [← Fintype.card_sum, Fintype.card_of_bijective hb, Fintype.card_fin]
  have hn : Nat.card ν - 1 + 1 = Fintype.card ν := by
    have := Fintype.card_pos_iff.2 ⟨ξ₀⟩
    rw [Nat.card_eq_fintype_card]
    omega
  have hexp : L.numComponents + (Nat.card ν - 1) + 1 =
      Fintype.card τ + Fintype.card (σ₃ ⊕ σ₂) + Fintype.card ν := by omega
  have hg0 := gaussSum_ne_zero hU
  have hi : gaussSum k C / D = D / gaussSumInv k C := by
    rw [div_eq_div_iff hD0 (gaussSumInv_ne_zero hU), gaussSum_mul_gaussSumInv hU, ← hD', sq]
  rw [hexp, hi, div_zpow] at hsum
  rw [← hg, zpow_sub₀ hD0, zpow_sub₀ hD0, zpow_add₀ hD0, zpow_neg, zpow_natCast, zpow_natCast,
    zpow_natCast]
  have hgi := zpow_ne_zero s (gaussSumInv_ne_zero (k := k) hU)
  have hDs := zpow_ne_zero s hD0
  rw [← pow_mul, pow_add, pow_add] at hsum
  field_simp at hsum ⊢
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card (σ₃ ⊕ σ₂)) hD0) ?_
  linear_combination -hsum

end Canon.ShadowRow.RowData

end
