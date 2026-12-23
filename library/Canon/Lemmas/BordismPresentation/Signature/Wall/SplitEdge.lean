/-
Splitting the one-cocycles of the seam of a piece gluing.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Edge
import Canon.Lemmas.BordismPresentation.Signature.Wall.Split

/-!
# Pieces which push into their edge

Let the piece of a piece gluing be homotopic, inside itself, to a map into its edge which extends
to maps of the two outer halves of the boundary to themselves.  Then the cocycles of the seam
split: the pullback along the map of a difference of cocycles of the outer halves has on the
cycles of the edge the values of that difference, and its two terms extend.

## Main results

* `BordismB.IsPieceGluing.splitsOnSeam_of_retraction`.
-/

open Set Function Module TopologicalSpace AlgebraicTopology Topology BordismB
open BordismPresentation.Signature BordismPresentation.SignatureLayer
open scoped Manifold ContDiff

noncomputable section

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
  {A B : Set Z.carrier} {h : C(unitInterval × A, A)} {h' : C(unitInterval × B, B)}

/-- **The cocycles of the seam split** when the piece is homotopic in itself to a map `κ` into
its edge which extends to maps of the outside of the piece on either side to itself. -/
theorem splitsOnSeam_of_retraction
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e) (he' : IsRetractiblePiece J I e')
    (hA : IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h)
    (hB : IsThickening (range j') (range j) (((𝓡∂ 1).prod I).boundary Z.carrier) B h')
    (G : C(unitInterval × F, F)) (hG₀ : ∀ y, G (0, y) = y)
    (hG₁ : ∀ y, G (1, y) ∈ J.boundary F)
    (R : C(↥(closure (range e)ᶜ), ↥(closure (range e)ᶜ)))
    (hR : ∀ w : ↥(closure (range e)ᶜ), ∀ y ∈ J.boundary F, (w : P) = e y →
      (R w : P) = e (G (1, y)))
    (R' : C(↥(closure (range e')ᶜ), ↥(closure (range e')ᶜ)))
    (hR' : ∀ w : ↥(closure (range e')ᶜ), ∀ y ∈ J.boundary F, (w : P') = e' y →
      (R' w : P') = e' (G (1, y))) :
    SplitsOnSeam (((𝓡∂ 1).prod I).boundary Z.carrier) A B := by
  intro α β hα hβ hγ
  have := W.compactSpace_boundary
  have : T2Space P := (W.isOpenEmbedding_collar.isEmbedding.comp
    (isEmbedding_prodMkRight (X := EuclideanHalfSpace 1) (Manifold.halfLineMk 0))).t2Space
  have : CompactSpace F := he.1.compactSpace
  set S := ((𝓡∂ 1).prod I).boundary Z.carrier with hS
  have hfr : e '' J.boundary F ⊆ frontier (range e) := (he.frontier_range W).ge
  have hfr' : e' '' J.boundary F ⊆ frontier (range e') := (he'.frontier_range Y).ge
  have hedge : MapsTo e (J.boundary F) (closure (range e)ᶜ) := fun y hy =>
    (frontier_eq_closure_inter_closure.le (hfr (mem_image_of_mem e hy))).2
  have hedge' : MapsTo e' (J.boundary F) (closure (range e')ᶜ) := fun y hy =>
    (frontier_eq_closure_inter_closure.le (hfr' (mem_image_of_mem e' hy))).2
  -- the outer halves, the seam and the edge
  let k : C(↥(closure (range e)ᶜ), Z.carrier) :=
    ⟨fun x => j (W.collar (Manifold.halfLineMk 0, x.1)), hj.1.1.comp
      (W.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk continuous_subtype_val))⟩
  let k' : C(↥(closure (range e')ᶜ), Z.carrier) :=
    ⟨fun x => j' (Y.collar (Manifold.halfLineMk 0, x.1)), hj.1.2.comp
      (Y.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk continuous_subtype_val))⟩
  let θ : C(F, Z.carrier) :=
    ⟨fun y => j (W.collar (Manifold.halfLineMk 0, e y)), hj.1.1.comp
      (W.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk he.1.continuous))⟩
  have hkS : ∀ x, k x ∈ S ∩ A := fun x =>
    ⟨(hj.mem_boundary_left_iff hfr _).2 ⟨(_, x.1), ⟨rfl, x.2⟩, rfl⟩,
      hA.subset (mem_range_self _)⟩
  have hk'S : ∀ x, k' x ∈ S ∩ B := fun x =>
    ⟨(hj.symm.mem_boundary_left_iff hfr' _).2 ⟨(_, x.1), ⟨rfl, x.2⟩, rfl⟩,
      hB.subset (mem_range_self _)⟩
  have hglue : ∀ y, j (W.collar (Manifold.halfLineMk 0, e y)) =
      j' (Y.collar (Manifold.halfLineMk 0, e' y)) := fun y => (hj.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩
  have hθAB : ∀ y, θ y ∈ A ∩ B := fun y =>
    ⟨hA.subset (mem_range_self _), hB.subset ⟨_, (hglue y).symm⟩⟩
  let edge : C(↥(J.boundary F), ↥(closure (range e)ᶜ)) :=
    ⟨hedge.restrict, he.1.continuous.restrict hedge⟩
  let edge' : C(↥(J.boundary F), ↥(closure (range e')ᶜ)) :=
    ⟨hedge'.restrict, he'.1.continuous.restrict hedge'⟩
  let ι := (ContinuousMap.id F).restrict (J.boundary F)
  let κ : C(F, ↥(J.boundary F)) := ⟨fun y => ⟨G (1, y), hG₁ y⟩,
    (G.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let η : C(↥(J.boundary F), Z.carrier) := θ.comp ι
  have hη : η = k.comp edge := rfl
  have hη' : η = k'.comp edge' := ContinuousMap.ext fun y => hglue y.1
  have hRe : R.comp edge = edge.comp (κ.comp ι) := ContinuousMap.ext fun y =>
    Subtype.ext (hR _ y.1 y.2 rfl)
  have hRe' : R'.comp edge' = edge'.comp (κ.comp ι) := ContinuousMap.ext fun y =>
    Subtype.ext (hR' _ y.1 y.2 rfl)
  -- the cocycles of the two outer halves
  let x := singularCochainMap ℝ ℝ 1 k α
  let y := singularCochainMap ℝ ℝ 1 k' β
  have hx : singularCoboundary ℝ _ ℝ 1 x = 0 := by
    rw [← singularCochainMap_singularCoboundary]
    exact isVanishingOn_univ_iff.1 ((hα.singularCochainMap ℝ k).mono fun w _ => hkS w)
  have hy : singularCoboundary ℝ _ ℝ 1 y = 0 := by
    rw [← singularCochainMap_singularCoboundary]
    exact isVanishingOn_univ_iff.1 ((hβ.singularCochainMap ℝ k').mono fun w _ => hk'S w)
  -- the cocycle of the piece and its extension to the seam
  let γ₂ := singularCochainMap ℝ ℝ 1 (edge'.comp κ) y
  have hγ₂ : singularCoboundary ℝ F ℝ 1 γ₂ = 0 := by
    rw [← singularCochainMap_singularCoboundary, hy, map_zero]
  have hθ : IsClosedEmbedding θ := θ.continuous.isClosedEmbedding fun a b hab =>
    he.1.injective (congrArg Prod.snd (W.injective_collar (hj.2.1.1 hab)))
  have hθr : range θ = range j ∩ range j' := hj.range_inter_range.symm
  have hhB : ∀ w : ↥(A ∩ B), (h (1, ⟨w.1, w.2.1⟩) : Z.carrier) ∈ B := fun w => by
    rcases hj.2.2.1.1.ge (mem_univ w.1) with hw | hw
    · rw [hA.fixed 1 ⟨w.1, w.2.1⟩ hw]
      exact w.2.2
    · exact hB.subset (hA.keep 1 ⟨w.1, w.2.1⟩ hw)
  let r : C(↥(A ∩ B), F) :=
    ⟨fun w => hθ.isEmbedding.toHomeomorph.symm
      ⟨h' (1, ⟨h (1, ⟨w.1, w.2.1⟩), hhB w⟩),
        hθr.ge ⟨hB.keep 1 _ (hA.apply_one_mem _), hB.apply_one_mem _⟩⟩,
      hθ.isEmbedding.toHomeomorph.symm.continuous.comp ((continuous_subtype_val.comp
        (h'.continuous.comp (continuous_const.prodMk ((continuous_subtype_val.comp
          (h.continuous.comp (continuous_const.prodMk
            (continuous_subtype_val.subtype_mk _)))).subtype_mk _)))).subtype_mk _)⟩
  let θ' : C(F, ↥(A ∩ B)) := ⟨fun p => ⟨θ p, hθAB p⟩, θ.continuous.subtype_mk _⟩
  have hrθ : r.comp θ' = ContinuousMap.id F := ContinuousMap.ext fun p => by
    refine (Homeomorph.symm_apply_eq _).2 (Subtype.ext ?_)
    show (h' (1, ⟨h (1, ⟨θ p, (hθAB p).1⟩), hhB (θ' p)⟩) : Z.carrier) = θ p
    have e₁ := hA.fixed 1 ⟨θ p, (hθAB p).1⟩ (hθr.le (mem_range_self p)).1
    simp only [e₁]
    exact congrArg Subtype.val (hB.fixed 1 _ (hθr.le (mem_range_self p)).2)
  let v := (ContinuousMap.id Z.carrier).restrict (A ∩ B)
  let π := singularCochainExtend ℝ ℝ 1 v (singularCochainMap ℝ ℝ 1 r γ₂)
  have hπv : singularCochainMap ℝ ℝ 1 v π = singularCochainMap ℝ ℝ 1 r γ₂ :=
    singularCochainMap_singularCochainExtend (R := ℝ) 1 v Subtype.val_injective _
  have hπ : IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ 1 π) (A ∩ B) := by
    refine (singularCochainMap_restrict_eq_zero_iff ℝ).1 ?_
    rw [singularCochainMap_singularCoboundary, hπv, ← singularCochainMap_singularCoboundary,
      hγ₂, map_zero]
  have hπη : ∀ d, Finsupp.linearCombination ℤ π (singularChainPush 1 η d) =
      Finsupp.linearCombination ℤ β (singularChainPush 1 (η.comp (κ.comp ι)) d) := fun d => by
    rw [show η = v.comp (θ'.comp ι) from rfl, singularChainPush_comp,
      ← linearCombination_singularCochainMap_eq (R := ℝ) 1 v π, hπv,
      linearCombination_singularCochainMap_eq (R := ℝ), ← singularChainPush_comp,
      ← ContinuousMap.comp_assoc, hrθ, ContinuousMap.id_comp,
      linearCombination_singularCochainMap_eq (R := ℝ), ← singularChainPush_comp,
      linearCombination_singularCochainMap_eq (R := ℝ), ← singularChainPush_comp,
      show v.comp (θ'.comp ι) = η from rfl, hη']
    rfl
  -- moving along the homotopy inside the piece
  have hhom : ∀ d, singularChainBoundary _ 1 d = 0 →
      Finsupp.linearCombination ℤ (α - β) (singularChainPush 1 (η.comp (κ.comp ι)) d) =
        Finsupp.linearCombination ℤ (α - β) (singularChainPush 1 η d) := fun d hd => by
    let K : C(unitInterval × ↥(J.boundary F), Z.carrier) :=
      ⟨fun p => θ (G (p.1, p.2.1)), θ.continuous.comp (G.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩
    have h0 : homotopySlice K 0 = η := ContinuousMap.ext fun p => congrArg θ (hG₀ p.1)
    have h1 : homotopySlice K 1 = η.comp (κ.comp ι) := rfl
    have h := linearCombination_singularChainPush_eq_of_homotopy_real K (fun p => hθAB _) hγ hd
    rwa [h0, h1] at h
  -- the two extensions
  have hγπ : IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ 1 (α - β + π)) (A ∩ B) := by
    rw [map_add]
    exact hγ.add hπ
  obtain ⟨μ, hμ, hμT⟩ := hj.exists_extension_of_periods he hA hB hedge hγπ η (fun _ => rfl)
    (x := singularCochainMap ℝ ℝ 1 R x)
    (by rw [← singularCochainMap_singularCoboundary, hx, map_zero]) fun d hd => by
      rw [linearCombination_singularCochainMap_eq (R := ℝ), ← singularChainPush_comp, hRe,
        linearCombination_singularCochainMap_eq (R := ℝ), ← singularChainPush_comp,
        ← ContinuousMap.comp_assoc, ← hη, linearCombination_add_cochain, hπη, ← hhom d hd,
        linearCombination_sub_cochain, sub_add_cancel]
  obtain ⟨ν, hν, hνT⟩ := hj.symm.exists_extension_of_periods he' hB hA hedge'
    (show IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ 1 π) (B ∩ A) from inter_comm A B ▸ hπ)
    η (fun p => hglue p.1)
    (x := singularCochainMap ℝ ℝ 1 R' y)
    (by rw [← singularCochainMap_singularCoboundary, hy, map_zero]) fun d _ => by
      rw [linearCombination_singularCochainMap_eq (R := ℝ), ← singularChainPush_comp, hRe',
        linearCombination_singularCochainMap_eq (R := ℝ), ← singularChainPush_comp,
        ← ContinuousMap.comp_assoc, ← hη', hπη]
  refine ⟨μ, π, ν, hμ, hπ, hν, fun d hd hd0 => ⟨?_, ?_⟩⟩
  · rw [linearCombination_sub_cochain (φ := μ), hμT d hd hd0, linearCombination_add_cochain,
      add_sub_cancel_right]
  · exact (hνT d (inter_right_comm S A B ▸ hd) hd0).symm

end BordismB.IsPieceGluing
