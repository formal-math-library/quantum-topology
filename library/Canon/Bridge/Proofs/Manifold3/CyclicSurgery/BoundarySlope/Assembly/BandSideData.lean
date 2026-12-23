/-
A side with a band is a band side of the tower.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.BandData
import Canon.Lemmas.GroupTheory.TreeSpelling.SurfaceGroup
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Sides

/-!
# The band side from a piece with a band

Let the surface tubed along a strand stay injective in the first piece with the other strands
filled, and let there be sections along these.  Then the group of the closed tubed surface with a
letter for each of the other strands lies in the group of the piece, and it is what the tower asks
of a band side: forgetting the letters is the capped tubed surface, which retracts onto the capped
surface and one free letter, and only the circle of the tube survives the forgetting.

## Main results

* `CyclicSurgery.Split.nonempty_bandData`
-/

open Set Function Topology Monoid
open scoped Manifold ContDiff
open Manifold3.CyclicSurgery (Tower.HasSections Tower.BandData)

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  {τ : Circle × Circle → M} (hτ : IsEmbedding τ) {Ψ : Circle × Circle ≃ₜ Circle × Circle}
  (hP : ∀ q, S.torus q = τ (Ψ q)) {a b : ℤ}
  (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
    ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
  (hmin : ∀ G' : Set M, Canon.IsSmoothTwoSidedSurface G' → IsConnected G' →
    (G' ∩ range τ).Nonempty → HasSlope τ a b G' → Manifold3.IsPi1Injective G' →
    IsCompressedWithin τ a b G' S.pieceOne (2 * S.num) →
    Nat.card (ConnectedComponents (τ ⁻¹' G')) < 2 * S.num →
      Manifold3.IsBoundaryParallel G')
  (hinj : Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
  (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range)
  (hmal : ∀ h, h * S.periodHom x₀ (.ofAdd (1, 0)) * h⁻¹ ∈ (S.periodHom x₀).range →
    h ∈ (S.periodHom x₀).range)
  (htwo : S.periodHom x₀ (.ofAdd (2, 0)) ≠ 1)
  (hgenus : ¬ Surface.IsOfType S.surface 0 (2 * S.num) 0)

include hor hbd h₁ h₂ hflat hτ hP hΨ hmin hinj hs hmal htwo hgenus in
/-- **The band side.** A tubed surface injective with the other strands filled, with sections
along these, gives the data of a band side. -/
theorem nonempty_bandData {i : ℕ} (hi : i < S.num)
    (hband : (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i))).comap (S.tubedHomOne x₀ i) ≤
      S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles ((Finset.range S.num).erase i)))
    (hsec : ∀ {n : ℕ} {ord : Fin n → ℕ}, Injective ord →
      Finset.univ.image ord = (Finset.range S.num).erase i →
      Tower.HasSections (QuotientGroup.mk' (S.circleKernel
          (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀)
          (filledCircles (Finset.univ.image ord)))) fun j => S.pieceLoop x₀ (ord j)) :
    Nonempty (Tower.BandData (S.surfaceHomOne x₀) (S.strandOne x₀)
      (fun j : Fin S.num => S.loop x₀ (2 * (j : ℕ)))
      (QuotientGroup.mk' (S.circleKernel x₀ univ))) := by
  classical
  obtain ⟨g, hg, hside⟩ := S.exists_bandSide hor hbd
    (isPathConnected_iff_pathConnectedSpace.2 ‹_›) hflat
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.2 fun h => hgenus (h ▸ hg)
  obtain ⟨-, ⟨eB⟩, pB, hpB, -, hfree, hker, hpp⟩ := hside hg1 (2 * i + 1) x₀
  obtain ⟨U, _, idx, h, hidx, hmod, hpair, -, hdef, hlet, hrange, -, -, hcirc⟩ :=
    S.exists_bandHom hor hbd x₀ h₁ h₂ hflat hτ hP hΨ hmin hinj hs hmal htwo
      (odd_two_mul_add_one i)
  let ord := ((Finset.range S.num).erase i).orderEmbOfFin rfl
  have himg : Finset.univ.image ord = (Finset.range S.num).erase i :=
    Finset.image_orderEmbOfFin_univ _ _
  have hh : Injective h := S.injective_bandHom x₀ hi idx hidx hmod hpair h hdef hlet hcirc hband
    himg (hsec ord.injective himg)
  obtain ⟨ip, str, σ, hip, hstr, hkill, hσ, hσi, hnone, hsome, hgen⟩ :=
    S.exists_bandData hor hbd x₀ h₁ h₂ hflat hτ hP hΨ hmin hinj hs hmal htwo hi idx hidx hmod
      hpair h hdef hrange hcirc hh
  obtain ⟨hpip, hfreeU, hnmem, hrest⟩ := hpp U ip hkill
  obtain ⟨hsect, hkerU⟩ := hrest σ hσ (fun j => S.loop x₀ (2 * (j : ℕ))) hnone hsome
  set kill := Coprod.lift (MonoidHom.id _) (1 : FreeGroup U →* FundamentalGroup
    (S.tubedAt (2 * i + 1)) (S.intoTubed (2 * i + 1) x₀) ⧸
      S.circleKernel (S.intoTubed (2 * i + 1) x₀) (S.otherCircles (2 * i + 1)))
  have hpinl : (pB.comp kill).comp Coprod.inl = pB := MonoidHom.ext fun c => by simp [kill]
  have hsurj : Surjective (pB.comp kill) := fun z =>
    let ⟨c, hc⟩ := hpB z
    ⟨Coprod.inl c, (DFunLike.congr_fun hpinl c).trans hc⟩
  have hothers : ∀ j : Fin S.num, j ≠ ⟨i, hi⟩ → kill (ip (S.loop x₀ (2 * (j : ℕ)))) = 1 :=
    fun j hj => by
      rcases hu : σ j with _ | u
      · exact absurd (hσ.1 (hu.trans hσi.symm)) hj
      · obtain ⟨z, ε, -, hz⟩ := hsome j u hu
        rw [hz]
        simp [kill]
  obtain ⟨u, v, huv⟩ : ∃ u v : FundamentalGroup (S.tubedAt (2 * i + 1))
      (S.intoTubed (2 * i + 1) x₀) ⧸ S.circleKernel (S.intoTubed (2 * i + 1) x₀)
        (S.otherCircles (2 * i + 1)), u * v ≠ v * u := by
    obtain ⟨u, v, huv⟩ := TreeSpelling.exists_not_commute_orientableWord (g := g + 1) (by omega)
    exact ⟨eB.symm u, eB.symm v, fun h => huv (eB.symm.injective
      ((eB.symm.map_mul u v).trans (h.trans (eB.symm.map_mul v u).symm)))⟩
  exact ⟨{ B := _
           notComm := ⟨u, v, huv⟩
           U := U
           h := h
           injective_h := hh
           ip := ip
           h_ip := hip
           str := str
           h_str := fun j _ => hstr j
           proj := pB.comp kill
           proj_ip := hpip
           proj_str := fun j _ => hnmem (str j) (hgen j)
           isFreeGroup_ker := hfreeU
           ker_le := hkerU
           sections := hsect
           surjective_proj := hsurj
           surjective_cap := QuotientGroup.mk'_surjective _
           tube := ⟨i, hi⟩
           circle := kill (ip (S.loop x₀ (2 * i)))
           proj_inl := fun z => DFunLike.congr_fun hpinl (kill z)
           lift_tube := rfl
           lift_ne := hothers
           isFreeGroup_ker_inl := hpinl.symm ▸ hfree
           ker_inl_le := by
             rw [hpinl]
             exact hkill (S.loop x₀ (2 * i)) ▸ hker _ (hnone ⟨i, hi⟩ hσi) }⟩

end CyclicSurgery.Split

end
