/-
Exteriors of two links from normalised tubes in a pyramid.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.SlotSphere
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Normalised
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.SlotExterior

/-!
# Exteriors from normalised tubes

Two links are brought to polygons with thin tubes that meet a slot in the same way, and a
homeomorphism of space carries one tube to the other, keeping the parameters and fixing the side of
the slot.  The exteriors of the tubes in the pyramid without the rod are bounded polyhedra,
connected irreducible manifolds bounded by tori, the standard map is their map on the frontiers,
and a map of them with these values gives a bounded homeomorphism of space between the links.

## Main results

* `LowDimensionalTopology.Tower.Exteriors.exists_exteriors_of_tubes`.
-/

open Set Diagram Reidemeister Bornology

noncomputable section

namespace LowDimensionalTopology.Tower.Exteriors

open Tube

variable {k m m' n : ℕ}

/-- The middle of the tube lies in the open tube. -/
theorem polyCurve_mem_openTube (v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3))
    (o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : Fin k) (t : ℝ) :
    polyCurve v i t ∈ openTube (cyclicNext (Fin k) n) v o ε :=
  mem_iUnion.2 ⟨(i, ((⌊t⌋ : ℤ) : ZMod n)), (Int.fract t, 0),
    ⟨⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, fun _ => le_rfl, by simp, 0, rfl⟩, by simp⟩,
    by rw [tubePoint_centre, polyCurve_eq_edgePoint]⟩

/-- **Exteriors from normalised tubes.**  The conclusion is the one asked of the exteriors of an
unsplit link by the tower bound. -/
theorem exists_exteriors_of_tubes [NeZero m] [NeZero m'] [NeZero n] (hn : 2 ≤ n)
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)}
    {A B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : 0 < LinearMap.det A.linear) (hB : 0 < LinearMap.det B.linear)
    {v₁ w₁ : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
    (hv : IsImage A v v₁) (hw : IsImage B w w₁)
    (hsize : (2 * (1215 * (k * n) + 10) + 2) ^ 12 ≤ (100 * (k * m + k * m' + 2)) ^ 70)
    {o o' : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε R : ℝ}
    (htube : IsEmbeddedTube (cyclicNext (Fin k) n) v₁ o ε)
    (htube' : IsEmbeddedTube (cyclicNext (Fin k) n) w₁ o' ε)
    (Z : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] (ℝ × ℝ) × ℝ)
    (hO : IsSlotted R (Z '' openTube (cyclicNext (Fin k) n) v₁ o ε))
    (hO' : IsSlotted R (Z '' openTube (cyclicNext (Fin k) n) w₁ o' ε))
    (τ : SolidTori k) (hτ : τ.openSet = openTube (cyclicNext (Fin k) n) v₁ o ε)
    (hcore : ∀ i, polyCurve v₁ i 0 ∈ τ.openPart i) (hu : IsUnsplit v₁)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hfix : ∀ x, ‖Z x‖ ≤ 2 → (Z x).2 ≤ 1 → Φ x = x)
    (hΦ : ∀ a, ∀ p ∈ PrismParam, Φ (tubePoint (cyclicNext (Fin k) n) v₁ o ε a p) =
      tubePoint (cyclicNext (Fin k) n) w₁ o' ε a p) :
    let N₀ := (100 * (k * m + k * m' + 2)) ^ 70
    ∃ (M : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H₁ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      IsPolyhedronWith N₀ M ∧ IsPolyhedronWith N₀ (H₁ '' M) ∧ IsConnected M ∧
      Manifold3.IsIrreducible M ∧ TopManifold.IsTopologicalManifold 3 M ∧
      (∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle)) ∧
      HasPiecesOn N₀ g (frontier M) ∧ EqOn g H₁ (frontier M) ∧
      ∀ (N : ℕ) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        HasPiecesOn N f M → ContinuousOn f M → BijOn f M (H₁ '' M) →
        EqOn f g (frontier M) →
        ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
          IsPLWithin (iteratedExp 10 (k * m + k * m' + N + 10)) h ∧ IsImage h v w := by
  intro N₀
  have : Fact (1 < n) := ⟨hn⟩
  have hne : ∀ a : Fin k × ZMod n, cyclicNext (Fin k) n a ≠ a := fun a h => by
    simp [cyclicNext, Prod.ext_iff] at h
  set next := cyclicNext (Fin k) n
  set O := openTube next v₁ o ε
  set O' := openTube next w₁ o' ε
  set F := Z ⁻¹' slotRemoved R
  set M := tubeExterior F next v₁ o ε
  set M' := tubeExterior F next w₁ o' ε
  let Zh := Z.toContinuousAffineEquiv.toHomeomorph
  have hZ : ∀ x, Zh x = Z x := fun _ => rfl
  have hinj := htube.injOn hne
  have hinj' := htube'.injOn hne
  have hcard : Fintype.card (Fin k × ZMod n) = k * n := by simp
  set Y := 2 * (1215 * (k * n) + 10)
  have hY : ((Y + 1) ^ 3 + 1) ^ 4 ≤ N₀ := by
    refine le_trans ?_ hsize
    rw [show (Y + 2) ^ 12 = ((Y + 2) ^ 3) ^ 4 from pow_mul _ 3 4]
    exact Nat.pow_le_pow_left (Nat.pow_lt_pow_left (Nat.lt_succ_self (Y + 1)) (by norm_num)) 4
  have hsmall : k * n * 81 + 1 ≤ N₀ := by
    refine le_trans ?_ ((Nat.le_self_pow (by norm_num) (Y + 2)).trans hsize)
    omega
  -- the map of space in slot coordinates
  set Φz : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) := Zh.symm.trans (Φ.trans Zh)
  have hΦz : ∀ x, Φz (Z x) = Z (Φ x) := fun x => by
    rw [← hZ, ← hZ]
    simp [Φz]
  have hfixz : ∀ y, ‖y‖ ≤ 2 → y.2 ≤ 1 → Φz y = y := fun y hy hy' => by
    obtain ⟨x, rfl⟩ := Z.surjective y
    rw [hΦz, hfix x hy hy']
  have himg : Φ '' O = O' := by
    simp only [O, O', openTube, image_iUnion, image_image]
    exact iUnion_congr fun a => image_congr fun p hp => hΦ a p hp.1
  have himgz : Φz '' (Z '' O) = Z '' O' := by
    rw [← himg, image_image, image_image]
    exact image_congr fun x _ => hΦz x
  obtain ⟨Hz, -, hHM, hHid, hHΦ⟩ := exists_slot_homeomorph hO hO' Φz himgz hfixz
  set H₁ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := Zh.trans (Hz.trans Zh.symm)
  have hH₁ : ∀ x, Z (H₁ x) = Hz (Z x) := fun x => by
    rw [← hZ, ← hZ]
    simp [H₁]
  have hM' : H₁ '' M = M' := Z.injective.image_injective <| by
    rw [image_image, image_tubeExterior_slot, ← hHM, ← image_tubeExterior_slot, image_image]
    exact image_congr fun x _ => hH₁ x
  -- agreement near the removed set
  have hoff : AgreesOff F next v₁ w₁ o o' ε :=
    agreesOff_slot hO hO' Φz hfixz fun a p hp => by rw [hΦz, hΦ a p hp]
  have hclosed : IsClosed M := isClosed_tubeExterior_slot hO
  -- the exterior in the sphere
  have himage : Zh '' τ.openSet = Z '' O := by rw [hτ]; rfl
  obtain ⟨e, he⟩ := exists_isSphereExterior (τ := τ) (R := R) Zh (himage ▸ hO)
  have hMeq : Zh ⁻¹' slotExterior R (Zh '' τ.openSet) = M := by
    rw [himage, ← image_tubeExterior_slot]
    exact preimage_image_eq _ Z.injective
  rw [hMeq] at he
  refine ⟨M, standardMap next v₁ w₁ o o' ε, H₁, ?_, ?_, he.isConnected,
    he.isIrreducible hcore (fun i t => hτ ▸ polyCurve_mem_openTube v₁ o ε i t) hu,
    he.isTopologicalManifold, he.frontier_tori, ?_, fun x hx => ?_,
    fun N f hf hfc hfb hfg => ?_⟩
  · have := isPolyhedronWith_slotExterior Z hinj hO
    rw [hcard] at this
    exact this.mono hY
  · have := isPolyhedronWith_slotExterior Z hinj' hO'
    rw [hcard] at this
    rw [hM']
    exact this.mono hY
  · have := hasPieces_standardMap (v' := w₁) (o' := o') htube hinj
    rw [hcard] at this
    exact (this.mono_set (subset_univ _)).mono hsmall
  · have hxM : x ∈ M := hclosed.frontier_subset hx
    have hx' : x ∈ closure (O ∪ F) := by
      rw [show M = (O ∪ F)ᶜ from rfl, frontier_compl] at hx
      exact frontier_subset_closure hx
    rw [closure_union] at hx'
    apply Z.injective
    rw [hH₁]
    rcases hx' with hxO | hxF
    · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1
        (closure_minimal openTube_subset_tubeSet isCompact_tubeSet.isClosed hxO)
      have hc : Z (tubePoint next v₁ o ε a p) ∈ closure (Z '' O) :=
        image_closure_subset_closure_image Z.continuous_of_finiteDimensional
          (mem_image_of_mem Z hxO)
      have hm : Z (tubePoint next v₁ o ε a p) ∈ slotExterior R (Z '' O) :=
        (image_tubeExterior_slot Z).subset (mem_image_of_mem Z hxM)
      rw [standardMap_tubePoint htube a hp, hHΦ ⟨hc, hm⟩, hΦz, hΦ a p hp]
    · rw [standardMap_of_mem_closure htube hoff hxF,
        hHid (Z.continuous_of_finiteDimensional.closure_preimage_subset _ hxF)]
      rfl
  · rw [hM'] at hfb
    have hE : k * n ≤ (100 * (k * m + k * m' + 2)) ^ 100 := by
      refine le_trans ((le_trans ?_ (Nat.le_self_pow (by norm_num) (Y + 2))).trans hsize)
        (Nat.pow_le_pow_right (by omega) (by norm_num))
      omega
    exact exists_isPLWithin_of_exterior hA hB hv hw hE hclosed (isBounded_compl_slot Z R) htube
      htube' hinj hoff hf hfc hfb hfg

end LowDimensionalTopology.Tower.Exteriors
