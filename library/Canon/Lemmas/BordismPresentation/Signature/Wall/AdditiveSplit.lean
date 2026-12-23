/-
Additivity of the signature when the cocycles of the seam split.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Additive
import Canon.Lemmas.BordismPresentation.Signature.Wall.SplitEdge

/-!
# Additivity from split seams

When the cocycles of the seam split on a space they split on each open and closed part of it.
So the signatures of the halves of a piece gluing add up on every part when the piece is
homotopic in itself to a map into its edge which extends to maps of both outsides of the piece,
or when the classes on the edge from one outside come from the other.

## Main results

* `BordismPresentation.SignatureLayer.SplitsOnSeam.preimage_val`,
  `BordismB.IsPieceGluing.splitsOnSeam_of_outer_range_le`.
* `BordismB.IsPieceGluing.isSignature_add_of_split`,
  `BordismB.IsPieceGluing.isSignature_add_of_homotopy`.
* `BordismB.IsPieceGluing.isSignature_add_of_outer_range_le`.
-/

open Set Function Module TopologicalSpace AlgebraicTopology Topology BordismB
open BordismPresentation.Signature BordismPresentation.SignatureLayer
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- The cocycles of the seam split on every open and closed part. -/
theorem SplitsOnSeam.preimage_val {X : Type} [TopologicalSpace X] {V S A B : Set X}
    (h : SplitsOnSeam S A B) (hV : IsClopen V) :
    SplitsOnSeam (Subtype.val ⁻¹' S : Set V) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) := by
  intro α β hα hβ hγ
  let ι : C(V, X) := (ContinuousMap.id X).restrict V
  let ext := singularCochainExtend ℝ ℝ 1 ι
  have hext : ∀ θ, singularCochainMap ℝ ℝ 1 ι (ext θ) = θ := fun θ =>
    singularCochainMap_singularCochainExtend (R := ℝ) 1 ι Subtype.val_injective θ
  have hsub : ext α - ext β = ext (α - β) := (map_sub ext α β).symm
  obtain ⟨μ, π, ν, hμ, hπ, hν, hper⟩ := h (ext α) (ext β)
    (isVanishingOn_singularCoboundary_extend hV hα)
    (isVanishingOn_singularCoboundary_extend hV hβ)
    (hsub ▸ isVanishingOn_singularCoboundary_extend hV hγ)
  have hpull : ∀ {θ : singularCochain X ℝ 1} {T : Set X},
      IsVanishingOn (singularCoboundary ℝ X ℝ 1 θ) T →
        IsVanishingOn (singularCoboundary ℝ V ℝ 1 (singularCochainMap ℝ ℝ 1 ι θ))
          (Subtype.val ⁻¹' T) := fun {θ T} hθ => by
    rw [← singularCochainMap_singularCoboundary]
    exact hθ.singularCochainMap ℝ ι
  refine ⟨singularCochainMap ℝ ℝ 1 ι μ, singularCochainMap ℝ ℝ 1 ι π,
    singularCochainMap ℝ ℝ 1 ι ν, hpull hμ, hpull hπ, hpull hν, fun d hd hd0 => ?_⟩
  obtain ⟨h₁, h₂⟩ := hper (singularChainPush 1 ι d)
    (singularChainPush_mem_singularChainsIn 1 ι (T := S ∩ A ∩ B) (fun _ hy => hy) hd)
    (by rw [singularChainBoundary_singularChainPush, hd0, map_zero])
  simp only [← linearCombination_singularCochainMap_eq (R := ℝ), map_sub, hext] at h₁ h₂
  exact ⟨h₁, h₂⟩

end BordismPresentation.SignatureLayer

namespace BordismB.IsPieceGluing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {q : Manifold.Orientation I Q}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {W : Bounding I P o} {Y : Bounding I P' o'} {Z : Bounding I Q q} {e : F → P} {e' : F → P'}
  {j : W.carrier → Z.carrier} {j' : Y.carrier → Z.carrier}

/-- **The cocycles of the seam split** when the classes which the outside of the piece in the
second half gives on the edge come from the outside in the first half. -/
theorem splitsOnSeam_of_outer_range_le
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e) (he' : IsRetractiblePiece J I e')
    {A B : Set Z.carrier} {h : C(unitInterval × A, A)} {h' : C(unitInterval × B, B)}
    (hA : IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h)
    (hB : IsThickening (range j') (range j) (((𝓡∂ 1).prod I).boundary Z.carrier) B h')
    (hedge : MapsTo e (J.boundary F) (closure (range e)ᶜ))
    (hedge' : MapsTo e' (J.boundary F) (closure (range e')ᶜ))
    (hle : LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        (⟨hedge'.restrict, he'.1.continuous.restrict hedge'⟩ :
          C(↥(J.boundary F), ↥(closure (range e')ᶜ)))) ≤
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        (⟨hedge.restrict, he.1.continuous.restrict hedge⟩ :
          C(↥(J.boundary F), ↥(closure (range e)ᶜ))))) :
    SplitsOnSeam (((𝓡∂ 1).prod I).boundary Z.carrier) A B := by
  intro α β hα hβ hγ
  set S := ((𝓡∂ 1).prod I).boundary Z.carrier
  let k : C(↥(closure (range e)ᶜ), Z.carrier) :=
    ⟨fun x => j (W.collar (Manifold.halfLineMk 0, x.1)), hj.1.1.comp
      (W.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk continuous_subtype_val))⟩
  let k' : C(↥(closure (range e')ᶜ), Z.carrier) :=
    ⟨fun x => j' (Y.collar (Manifold.halfLineMk 0, x.1)), hj.1.2.comp
      (Y.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk continuous_subtype_val))⟩
  let edge : C(↥(J.boundary F), ↥(closure (range e)ᶜ)) :=
    ⟨hedge.restrict, he.1.continuous.restrict hedge⟩
  let edge' : C(↥(J.boundary F), ↥(closure (range e')ᶜ)) :=
    ⟨hedge'.restrict, he'.1.continuous.restrict hedge'⟩
  have hk : k'.comp edge' = k.comp edge := ContinuousMap.ext fun y =>
    ((hj.2.2.1.2 _ _).2 ⟨y.1, rfl, rfl⟩).symm
  let x := singularCochainMap ℝ ℝ 1 k α
  let y := singularCochainMap ℝ ℝ 1 k' β
  have hx : singularCoboundary ℝ _ ℝ 1 x = 0 := by
    rw [← singularCochainMap_singularCoboundary]
    exact isVanishingOn_univ_iff.1 ((hα.singularCochainMap ℝ k).mono fun w _ =>
      ⟨(hj.mem_boundary_left_iff (he.frontier_range W).ge _).2 ⟨(_, w.1), ⟨rfl, w.2⟩, rfl⟩,
        hA.subset (mem_range_self _)⟩)
  have hy : singularCoboundary ℝ _ ℝ 1 y = 0 := by
    rw [← singularCochainMap_singularCoboundary]
    exact isVanishingOn_univ_iff.1 ((hβ.singularCochainMap ℝ k').mono fun w _ =>
      ⟨(hj.symm.mem_boundary_left_iff (he'.frontier_range Y).ge _).2 ⟨(_, w.1), ⟨rfl, w.2⟩, rfl⟩,
        hB.subset (mem_range_self _)⟩)
  obtain ⟨x', hx', hx'y⟩ := exists_cocycle_of_range_le hle hy
  obtain ⟨μ, hμ, hμT⟩ := hj.exists_extension_of_periods he hA hB hedge hγ (k.comp edge)
    (fun _ => rfl) (x := x - x') (by rw [map_sub, hx, hx', sub_zero]) fun d hd => by
      rw [linearCombination_sub_cochain, linearCombination_sub_cochain, hx'y d hd,
        linearCombination_singularCochainMap_eq (R := ℝ), ← singularChainPush_comp,
        linearCombination_singularCochainMap_eq (R := ℝ), ← singularChainPush_comp, hk]
  refine ⟨μ, 0, 0, hμ, ?_, ?_, fun d hd hd0 => ⟨?_, rfl⟩⟩
  · rw [map_zero]; exact fun σ _ => rfl
  · rw [map_zero]; exact fun σ _ => rfl
  · rw [sub_zero, hμT d hd hd0]

/-- **The signatures of the halves of a piece gluing add up** when the cocycles of the seam split
for every two thickenings of the halves. -/
theorem isSignature_add_of_split (hE : finrank ℝ E = 3)
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e) (he' : IsRetractiblePiece J I e')
    (hsplit : ∀ (A B : Set Z.carrier) (h : C(unitInterval × A, A)) (h' : C(unitInterval × B, B)),
      IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h →
      IsThickening (range j') (range j) (((𝓡∂ 1).prod I).boundary Z.carrier) B h' →
      SplitsOnSeam (((𝓡∂ 1).prod I).boundary Z.carrier) A B)
    (V : Opens Z.carrier) (hV : IsClosed (V : Set Z.carrier)) {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (W.orientation.restrictOpens ⟨j ⁻¹' V, V.2.preimage hj.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (Y.orientation.restrictOpens ⟨j' ⁻¹' V, V.2.preimage hj.1.2⟩) t) :
    Manifold.IsSignature 1 (Z.orientation.restrictOpens V) (s + t) := by
  obtain ⟨A, h, hA, hAsub⟩ := hj.exists_isThickening he'
  obtain ⟨B, h', hB, hBsub⟩ := hj.symm.exists_isThickening he
  obtain ⟨U, -, hU⟩ := hj.exists_isHalf hA hBsub
  obtain ⟨U', -, hU'⟩ := hj.symm.exists_isHalf hB hAsub
  obtain ⟨u, hu⟩ := Z.exists_isSignature_restrictOpens hE V hV
  obtain ⟨z₀, -, hz₀, -, -⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hu
  have hbd : ((𝓡∂ 1).prod I).boundary V =
      Subtype.val ⁻¹' ((𝓡∂ 1).prod I).boundary Z.carrier := by
    rw [ModelWithCorners.boundary_open]
  obtain ⟨z, a, b, hz, hab, ha, hb, hsum⟩ :=
    IsHalf.exists_isSignature_add_exactClasses (hU.restrict V hV) (hU'.restrict V hV)
      (hA.isOpen.preimage continuous_subtype_val) (hB.isOpen.preimage continuous_subtype_val)
      (eq_univ_of_forall fun y => (hj.2.2.1.1.ge (mem_univ y.1)).imp
        (fun hy => hA.subset hy) (fun hy => hB.subset hy)) ⟨z₀, hz₀⟩
  have h₀ := hsum hs ht
  rwa [sigPos_sub_sigNeg_exactClasses_eq_zero_of_split hz.2.1 hab ha hb
      (hbd.symm ▸ (hsplit A B h h' hA hB).preimage_val (V := (V : Set Z.carrier)) ⟨hV, V.2⟩),
    add_zero] at h₀

/-- The signatures of the halves of a piece gluing add up when the piece is homotopic in itself to
a map into its edge which extends to maps of the outside of the piece on either side to itself. -/
theorem isSignature_add_of_homotopy (hE : finrank ℝ E = 3)
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e) (he' : IsRetractiblePiece J I e')
    (G : C(unitInterval × F, F)) (hG₀ : ∀ y, G (0, y) = y)
    (hG₁ : ∀ y, G (1, y) ∈ J.boundary F)
    (R : C(↥(closure (range e)ᶜ), ↥(closure (range e)ᶜ)))
    (hR : ∀ w : ↥(closure (range e)ᶜ), ∀ y ∈ J.boundary F, (w : P) = e y →
      (R w : P) = e (G (1, y)))
    (R' : C(↥(closure (range e')ᶜ), ↥(closure (range e')ᶜ)))
    (hR' : ∀ w : ↥(closure (range e')ᶜ), ∀ y ∈ J.boundary F, (w : P') = e' y →
      (R' w : P') = e' (G (1, y)))
    (V : Opens Z.carrier) (hV : IsClosed (V : Set Z.carrier)) {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (W.orientation.restrictOpens ⟨j ⁻¹' V, V.2.preimage hj.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (Y.orientation.restrictOpens ⟨j' ⁻¹' V, V.2.preimage hj.1.2⟩) t) :
    Manifold.IsSignature 1 (Z.orientation.restrictOpens V) (s + t) :=
  hj.isSignature_add_of_split hE he he'
    (fun _ _ _ _ hA hB => hj.splitsOnSeam_of_retraction he he' hA hB G hG₀ hG₁ R hR R' hR')
    V hV hs ht

/-- **The signatures of the halves of a piece gluing add up** when the classes which the outside
of the piece in the second half gives on the edge come from the outside in the first half. -/
theorem isSignature_add_of_outer_range_le (hE : finrank ℝ E = 3)
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e) (he' : IsRetractiblePiece J I e')
    (hedge : MapsTo e (J.boundary F) (closure (range e)ᶜ))
    (hedge' : MapsTo e' (J.boundary F) (closure (range e')ᶜ))
    (hle : LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        (⟨hedge'.restrict, he'.1.continuous.restrict hedge'⟩ :
          C(↥(J.boundary F), ↥(closure (range e')ᶜ)))) ≤
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        (⟨hedge.restrict, he.1.continuous.restrict hedge⟩ :
          C(↥(J.boundary F), ↥(closure (range e)ᶜ)))))
    (V : Opens Z.carrier) (hV : IsClosed (V : Set Z.carrier)) {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (W.orientation.restrictOpens ⟨j ⁻¹' V, V.2.preimage hj.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (Y.orientation.restrictOpens ⟨j' ⁻¹' V, V.2.preimage hj.1.2⟩) t) :
    Manifold.IsSignature 1 (Z.orientation.restrictOpens V) (s + t) :=
  hj.isSignature_add_of_split hE he he'
    (fun _ _ _ _ hA hB => hj.splitsOnSeam_of_outer_range_le he he' hA hB hedge hedge' hle)
    V hV hs ht

end BordismB.IsPieceGluing
