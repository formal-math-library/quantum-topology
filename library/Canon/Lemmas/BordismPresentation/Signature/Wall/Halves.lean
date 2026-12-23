/-
The two halves of a piece gluing of bounding manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Half
import Canon.Lemmas.BordismPresentation.Signature.Wall.Thickening
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningPieces
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.CollarTwist

/-!
# The two halves of a piece gluing

A thin thickening of the first half of a piece gluing deforms into the interior of that half, away
from a thin thickening of the second half, so both halves satisfy `IsHalf`.

## Main definitions

* `BordismPresentation.SignatureLayer.IsThickening hj A h`: a thickening of the first half with
  its deformation onto the half.

## Main results

* `BordismB.IsPieceGluing.exists_isThickening`, `BordismB.IsPieceGluing.exists_isHalf`.
-/

open Set Function Module TopologicalSpace AlgebraicTopology Topology BordismB
open BordismPresentation.Signature
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- `h` deforms the open set `A ⊇ K` onto `K` inside itself, fixing `K` and keeping `L` and `S`
inside themselves. -/
structure IsThickening {X : Type} [TopologicalSpace X] (K L S A : Set X)
    (h : C(unitInterval × A, A)) : Prop where
  isOpen : IsOpen A
  subset : K ⊆ A
  apply_zero : ∀ z, h (0, z) = z
  apply_one_mem : ∀ z, (h (1, z) : X) ∈ K
  fixed : ∀ (t : unitInterval) (z : A), (z : X) ∈ K → h (t, z) = z
  keep : ∀ (t : unitInterval) (z : A), (z : X) ∈ L → (h (t, z) : X) ∈ L
  keep' : ∀ (t : unitInterval) (z : A), (z : X) ∈ S → (h (t, z) : X) ∈ S

end BordismPresentation.SignatureLayer

namespace BordismB.IsPieceGluing

open BordismPresentation.SignatureLayer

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

/-- The first half has a thickening inside any collar of the second half. -/
theorem exists_isThickening
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he' : IsRetractiblePiece J I e') :
    ∃ (A : Set Z.carrier) (h : C(unitInterval × A, A)),
      IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h ∧
        A ⊆ range j ∪ j' '' (Y.collar '' {p | Manifold.halfLineCoord p.1 < 1 / 4}) := by
  obtain ⟨A, hAo, hjA, hA, h, h0, h1, hfix, hk, hk'⟩ :=
    hj.exists_thickening (he'.frontier_range Y).ge he'.2.2 (ε := 1 / 4) (by norm_num)
  exact ⟨A, h, ⟨hAo, hjA, h0, h1, hfix, hk, hk'⟩, hA⟩

/-- **A thickened half is a half.** -/
theorem exists_isHalf
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    {A B : Set Z.carrier} {h : C(unitInterval × A, A)}
    (hA : IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h)
    (hB : B ⊆ range j' ∪ j '' (W.collar '' {p | Manifold.halfLineCoord p.1 < 1 / 4})) :
    ∃ U : Opens Z.carrier, (U : Set Z.carrier) ⊆ range j ∧ IsHalf W Z j U A B := by
  have := W.compactSpace_boundary
  obtain ⟨⟨hjc, -⟩, ⟨hji, -⟩, ⟨-, hagree⟩, hloc, -⟩ := id hj
  have hc := W.isOpenEmbedding_collar
  set N : Set W.carrier := W.collar '' {p | Manifold.halfLineCoord p.1 ≤ 1 / 2}
  have hN : IsClosed N := Manifold.isClosed_image_halfLineCoord_le hc.continuous _
  have hbd : ∀ x, x ∉ N → ((𝓡∂ 1).prod I).IsInteriorPoint x := fun x hx =>
    (((𝓡∂ 1).prod I).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => by
      have hb' : x ∈ ((𝓡∂ 1).prod I).boundary W.carrier := hb
      rw [W.boundary_eq] at hb'
      obtain ⟨p, hp, rfl⟩ := hb'
      exact hx ⟨p, (show p.1.1 0 = 0 from hp).trans_le (by norm_num), rfl⟩
  have hldiff : ∀ x, ((𝓡∂ 1).prod I).IsInteriorPoint x →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j x ∧
        W.orientation.PreservesAt Z.orientation j x := fun x hx =>
    hloc x fun ⟨p, hp, hpx⟩ => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
      (hpx ▸ (W.collar_mem_boundary_iff p.1 (e p.2)).2 hp)
  have hUo : IsOpen (j '' Nᶜ) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hldiff x (hbd x hx)).1.map_nhds_eq']
    exact Filter.image_mem_map (hN.isOpen_compl.mem_nhds hx)
  -- the push of the half into its interior
  let φ : ℝ → ℝ → ℝ := fun τ t => max t (min τ 1)
  have hφ := Manifold.continuous_collarTwist_family (T := ℝ) hc (φ := φ)
    (by unfold φ Function.uncurry; fun_prop) (R := 1)
    (fun τ t ht => max_eq_left ((min_le_right _ _).trans ht))
  let e₁ : W.carrier ≃ₜ range j := (hjc.isClosedEmbedding hji).isEmbedding.toHomeomorph
  have he₁ : ∀ x : range j, j (e₁.symm x) = x := fun x =>
    congrArg Subtype.val (e₁.apply_symm_apply x)
  let back : C(A, W.carrier) := ⟨fun x => e₁.symm ⟨h (1, x), hA.apply_one_mem x⟩,
    e₁.symm.continuous.comp ((continuous_subtype_val.comp (h.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _)⟩
  let f₁ : C(A, A) := ⟨fun x => h (1, x), h.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f₂ : C(A, A) := ⟨fun x => ⟨j (Manifold.collarTwist W.collar (φ 1) (back x)),
      hA.subset (mem_range_self _)⟩,
    (hjc.comp ((hφ.comp (Continuous.prodMk_right 1)).comp back.continuous)).subtype_mk _⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id A) f₁ :=
    { toContinuousMap := h
      map_zero_left := hA.apply_zero
      map_one_left := fun _ => rfl }
  let H₂ : ContinuousMap.Homotopy f₁ f₂ :=
    { toFun := fun p => ⟨j (Manifold.collarTwist W.collar (φ p.1) (back p.2)),
        hA.subset (mem_range_self _)⟩
      continuous_toFun := (hjc.comp (hφ.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (back.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by
        show j (Manifold.collarTwist W.collar (φ (0 : ℝ)) (back x)) = h (1, x)
        rw [Manifold.collarTwist_congr hc.injective (ψ := id) (fun t ht => by
          show max t (min 0 1) = t
          rw [min_eq_left zero_le_one, max_eq_left ht]), Manifold.collarTwist_id hc.injective]
        exact he₁ _)
      map_one_left := fun x => rfl }
  refine ⟨⟨j '' Nᶜ, hUo⟩, image_subset_range _ _, hjc, hji, hldiff, ?_, ?_, ?_,
    (H₁.trans H₂).toContinuousMap, (H₁.trans H₂).apply_zero, fun x => ?_⟩
  · exact image_mono fun x hx => hbd x hx
  · exact fun x hx => ⟨x, fun ⟨p, hp, hpx⟩ => hx ⟨p,
      lt_of_le_of_lt hp (by norm_num : (1 / 2 : ℝ) < 1), hpx⟩, rfl⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hxB
    rcases hB hxB with ⟨b, hb⟩ | ⟨x', ⟨p, hp, rfl⟩, hx'⟩
    · obtain ⟨y, rfl, -⟩ := (hagree x b).1 hb.symm
      exact hx ⟨(_, e y), by simp, rfl⟩
    · exact hx ⟨p, le_trans (le_of_lt hp) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2), hji hx'⟩
  · rw [show (H₁.trans H₂).toContinuousMap (1, x) = f₂ x from (H₁.trans H₂).apply_one x]
    refine ⟨_, ?_, rfl⟩
    rintro ⟨p, hp, hpx⟩
    by_cases hr : back x ∈ range W.collar
    · obtain ⟨p', hp'⟩ := hr
      rw [← hp', Manifold.collarTwist_apply hc.injective] at hpx
      obtain rfl := hc.injective hpx
      change Manifold.halfLineCoord (Manifold.halfLineMap (φ 1) p'.1) ≤ 1 / 2 at hp
      rw [Manifold.halfLineMap, Manifold.halfLineCoord_mk] at hp
      have : (1 : ℝ) ≤ max (φ 1 (Manifold.halfLineCoord p'.1)) 0 :=
        le_max_of_le_left (by simp [φ])
      linarith
    · rw [Manifold.collarTwist_of_notMem_range hr] at hpx
      exact hr ⟨p, hpx⟩

end BordismB.IsPieceGluing
