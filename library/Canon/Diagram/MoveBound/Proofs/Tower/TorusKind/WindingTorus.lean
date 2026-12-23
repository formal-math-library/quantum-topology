/-
A bounded torus that separates the two boundary tori of a piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledSeparation
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.ApexTorus
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.BoundedTorus
import Canon.Lemmas.LowDimensionalTopology.Tower.LatticeWinding

/-!
# Bounded tori on which two windings are independent

In a polyhedral toral piece in space with two boundary parts take two maps to the circle whose
windings are independent on every inner torus that separates the two parts, and dependent on every
one with a side without frontier points.  If some inner torus that is not peripheral has
independent windings, then so has the torus of least coordinates among the states carried by such
groups.  So it separates and is not peripheral.  Each part of a split of them that tells the
apexes apart separates too, so it is of the class or peripheral: the coordinates are
indecomposable, and the torus is bounded.

## Main results

* `LowDimensionalTopology.Tower.exists_windingTorus`: **the bounded separating torus**.
-/

open Set Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.TorusUniqueness LowDimensionalTopology.Tower.Carried
open FundamentalGroup (map fundamentalGroupMulEquivOfPath)
open Port (IsPLManifoldSet)
open Diagram (iteratedExp)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **A bounded torus that separates the two parts of the frontier**, when two windings tell such
tori from those with a side in the interior and some torus that is not peripheral has independent
windings. -/
theorem exists_windingTorus {u : ℕ} {P : Set E3} (hu : IsPolyhedronWith u P) (hPc : IsConnected P)
    (hman : TopManifold.IsTopologicalManifold 3 P) (hirr : Manifold3.IsIrreducible P)
    (hT : IsToralPiece P) (f φ : C(P, Circle)) {A B : Set P} (hA : IsPreconnected A)
    (hB : IsPreconnected B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB : ∀ p : P, (p : E3) ∈ frontier P ↔ p ∈ A ∪ B)
    (hsep : ∀ F : Set P, IsInnerTorus F → Subtype.val '' F ⊆ interior P → ∀ a ∈ A, ∀ b ∈ B,
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b → ∀ y : F,
        let ι : C(F, P) := ⟨Subtype.val, continuous_subtype_val⟩
        ∃ s t, (circleHom f y (map ι y s)).toAdd * (circleHom φ y (map ι y t)).toAdd ≠
          (circleHom f y (map ι y t)).toAdd * (circleHom φ y (map ι y s)).toAdd)
    (hside : ∀ F : Set P, IsInnerTorus F → ∀ q ∉ F,
      (∀ p ∈ connectedComponentIn Fᶜ q, (p : E3) ∉ frontier P) → ∀ (y : F) s t,
        let ι : C(F, P) := ⟨Subtype.val, continuous_subtype_val⟩
        (circleHom f y (map ι y s)).toAdd * (circleHom φ y (map ι y t)).toAdd =
          (circleHom f y (map ι y t)).toAdd * (circleHom φ y (map ι y s)).toAdd)
    (hex : ∃ (S : Set P) (x : S) (x₀ : P) (p : Path (x : P) x₀), IsInnerTorus S ∧
      let M := (map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, P)) x).range.map
        (fundamentalGroupMulEquivOfPath p).toMonoidHom
      ¬ IsPeripheral x₀ M ∧ ∃ a ∈ M, ∃ b ∈ M,
        (circleHom f x₀ a).toAdd * (circleHom φ x₀ b).toAdd ≠
          (circleHom f x₀ b).toAdd * (circleHom φ x₀ a).toAdd) :
    ∃ T ⊆ interior P, IsPolyhedronWith (iteratedExp 60 (u + 10)) T ∧
      IsInnerTorus (Subtype.val ⁻¹' T : Set P) ∧
      (∀ y : (Subtype.val ⁻¹' T : Set P), ¬ IsPeripheral (y : P)
        (map (⟨Subtype.val, continuous_subtype_val⟩ :
          C((Subtype.val ⁻¹' T : Set P), P)) y).range) ∧
      ∀ a ∈ A, ∀ b ∈ B, connectedComponentIn (Subtype.val ⁻¹' T : Set P)ᶜ a ≠
        connectedComponentIn (Subtype.val ⁻¹' T : Set P)ᶜ b := by
  classical
  obtain ⟨K, hK, rfl, hX, hpc, hcardT, hcardV, c, ci, hc, hcX, hinv, hc0, htop, hP, hL⟩ :=
    exists_conedInput hu hPc hman
  obtain ⟨S, z₀, x₀, p₀, hS, hnp₀, hdet₀⟩ := hex
  set κ := conedTranslation hK hX x₀
  have hκ := isEdgePlaced_conedTranslation hK hX x₀
  have hrev := hasNoReversedEdge_conedGluing hK hX
  have hint : ∀ d : Fin (conedTets hK).card → Fin 4 → Fin 4 → ℤ,
      IsEdgeCocycle (conedGluing hK hX) d → IsExactCocycle (conedGluing hK hX) d :=
    fun d hd => isExactCocycle_conedGluing hK hX finrank_euclideanSpace_fin hd
  have hG : ∀ a : FundamentalGroup K.space x₀, a * a = 1 → a = 1 := fun a ha =>
    eq_one_of_mul_self_piece_in_space (isCompact_iff_compactSpace.2 hT.compactSpace) hman hirr ha
  -- least coordinates of the class
  let 𝒦 : Set (Subgroup (FundamentalGroup K.space x₀)) :=
    {M | Nonempty (M ≃* Multiplicative (ℤ × ℤ)) ∧ ¬ IsPeripheral x₀ M ∧ ∃ a ∈ M, ∃ b ∈ M,
      (circleHom f x₀ a).toAdd * (circleHom φ x₀ b).toAdd ≠
        (circleHom f x₀ b).toAdd * (circleHom φ x₀ a).toAdd}
  obtain ⟨hfree, m, Q, hQ, hQs, hQC⟩ :=
    exists_carried_state_of_isInnerTorus hK hX hman x₀ hS z₀ p₀
  obtain ⟨x, hx, hcon, Λ, hΛ𝒦, hcar⟩ :=
    exists_isLeastAmong_connected hrev hκ hint (𝒦 := 𝒦) Q hQ hQs
      ⟨_, ⟨hfree, hnp₀, hdet₀⟩, hQC⟩
  obtain ⟨hΛ, hnp, hdet⟩ := id hΛ𝒦
  obtain ⟨hflat, hχ⟩ := isFlatCoordinates_of_isLeastAmong hK hX x₀ hx hcon hG hΛ hcar
  have hV : ∀ {y}, IsFlatCoordinates (conedGluing hK hX) y →
      flatSurface y (conedGluing hK hX) ⊆ apexFree hK hX := fun hy q hq => by
    obtain ⟨b, -, hb1, hb⟩ := exists_apexWeight_lt_of_flatSurface hK hX hy
    exact ((hb q hq).trans hb1).ne
  -- the least coordinates tell the apexes apart
  have hsepx : IsApexSeparating hK hX x := by
    by_contra hns
    obtain ⟨htor, F, hF, -, -, hgroup, -, hno⟩ := exists_apexTorus hK hX x₀ hc hcX hinv hc0 htop
      hP hL hA hB hAB hflat hcon hx.develops hχ (w := ∑ i, x i) fun t k =>
        Finset.single_le_sum (f := x) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
    obtain ⟨χ₀⟩ := nonempty_cellFlag hflat.compatible fun e => by
      obtain ⟨i, hi⟩ := hcon.1
      simp [e] at hi
    obtain ⟨k, a, b, -, -, ha, hb, -, hind, hkeep, -⟩ :=
      hx.exists_lattice hκ hG hcon hΛ hcar (χ₀, 1)
    obtain ⟨M, -, hM⟩ := exists_classGroup hflat (hV hflat)
      (followsInTetrahedra_conedPlace hK hX x₀) (differsByTranslations_conedPlace hK hX x₀)
      hκ.mul_partner hcon hx.develops htor (liftFlag χ₀ 1)
    obtain ⟨q, hq, hmiss⟩ := hno hns
    obtain ⟨y, r, hr⟩ := hgroup _ M hM
    have hmem : ∀ i j : ℤ, k * (a ^ i * b ^ j) * k⁻¹ ∈ M := fun i j =>
      (hM _).2 ((Carried.liftSetoid_iff hκ.mul_partner hx.matching χ₀ χ₀ 1 _).1 (hkeep i j))
    have ha' : k * a * k⁻¹ ∈ M := by simpa using hmem 1 0
    have hb' : k * b * k⁻¹ ∈ M := by simpa using hmem 0 1
    rw [hr] at ha' hb'
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := ha'
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hb'
    have hconj : ∀ (g : C(K.space, Circle)) v,
        circleHom g x₀ (k * v * k⁻¹) = circleHom g x₀ v := fun g v => by
      rw [map_mul, map_mul, map_inv]
      exact mul_inv_cancel_comm _ _
    obtain ⟨θ⟩ := hΛ
    refine toAdd_mul_ne_of_independent θ hdet ha hb hind ?_
    have hs' : ∀ g : C(K.space, Circle), circleHom g y
        (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, K.space)) y s) = circleHom g x₀ a :=
      fun g => by rw [← hconj g a, ← hs, MulEquiv.coe_toMonoidHom, circleHom_mulEquivOfPath]
    have ht' : ∀ g : C(K.space, Circle), circleHom g y
        (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, K.space)) y t) = circleHom g x₀ b :=
      fun g => by rw [← hconj g b, ← ht, MulEquiv.coe_toMonoidHom, circleHom_mulEquivOfPath]
    have := hside F hF q hq hmiss y s t
    simpa only [hs', ht'] using this
  -- so they are indecomposable
  have hind' := isIndecomposableSolution_of_class hK hX x₀ hc hcX hinv hc0 htop hP hL hx hcon hG
    hΛ hcar hΛ𝒦 hT (IsApexSeparating hK hX) (fun y hy hm => hsepx.pick hy hm)
    (fun z hz R hR h => h.part (hx.compatible.mono hz) hR)
    fun z _ hz hzcon hPz hDz hχz ψ M hM hMiff => by
      refine or_iff_not_imp_right.2 fun hMp => ⟨hM, hMp, ?_⟩
      obtain ⟨-, F, hF, hFi, -, hgroup, hFsep, -⟩ := exists_apexTorus hK hX x₀ hc hcX hinv hc0
        htop hP hL hA hB hAB hz hzcon hDz hχz (w := ∑ i, z i) fun t k =>
          Finset.single_le_sum (f := z) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
      obtain ⟨y, r, rfl⟩ := hgroup ψ M hMiff
      obtain ⟨a, ha⟩ := hAne
      obtain ⟨b, hb⟩ := hBne
      obtain ⟨s, t, hst⟩ := hsep F hF hFi a ha b hb (hFsep hPz a ha b hb) y
      refine ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, _, ⟨_, ⟨t, rfl⟩, rfl⟩, ?_⟩
      rwa [MulEquiv.coe_toMonoidHom, circleHom_mulEquivOfPath, circleHom_mulEquivOfPath,
        circleHom_mulEquivOfPath, circleHom_mulEquivOfPath]
  -- and bounded
  have hw : ∀ t (k : Fin 7),
      x (t, k.castLE (by norm_num)) ≤ 2 * solutionBound 1 (16 * (conedTets hK).card) :=
    fun t k => ((Finset.single_le_sum (f := x) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ _)).trans ((conedGluing hK hX).sum_le_of_indecomposable hind')).trans
        (Nat.le_mul_of_pos_left _ two_pos)
  obtain ⟨htor, F, hF, hFi, hpoly, hgroup, hFsep, -⟩ := exists_apexTorus hK hX x₀ hc hcX hinv hc0
    htop hP hL hA hB hAB hflat hcon hx.develops hχ hw
  refine ⟨Subtype.val '' F, hFi, hpoly.mono (flatSize_le hcardT hcardV), ?_⟩
  rw [preimage_image_eq _ Subtype.val_injective]
  refine ⟨hF, fun y hy => ?_, hFsep hsepx⟩
  obtain ⟨a, -, W, hW⟩ := hy.exists_isParallelBy hT hF
  exact not_isParallelBy_of_isLeastAmong hK hX x₀ hx hcon hG hΛ hcar hnp hgroup htor (hV hflat)
    a W hW

end LowDimensionalTopology.Tower

end
