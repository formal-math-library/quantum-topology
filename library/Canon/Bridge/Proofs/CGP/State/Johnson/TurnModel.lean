import Canon.Bridge.Proofs.CGP.State.Johnson.TurnDiscs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.TwistModel

/-!
# Twist models turned along finitely many discs

A twist model gives a test and a state whose pairing a relabelling by the twists along finitely
many bands, each bounding a disc round a turn axis of the graph in space, multiplies by the product
of the powers of the scalars and the quotient of the values of the new and the old degree.

## Main results

* `Canon.IsStatePairing.exists_eq_mul_of_turns`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r} (hP : IsStatePairing P)
  (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
    ∃! x, X.IsExtendedCGPInvariant x)
  (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
    Y.IsExtendedCGPInvariant x)
  (hr : ¬ 4 ∣ r)

include hP hE hI hr in
/-- **A turned twist model.** Bands of the level bound twist discs round turn axes of the model,
and a meridian of the knot has its lower half off their cylinders. Then a relabelling by the
twists along the bands multiplies the pairing of the halves of the model, which is not zero, by the
powers of the scalars and the change of the phase. -/
theorem IsStatePairing.exists_eq_mul_of_turns {S : DecoratedSurface r} [Nonempty S.surface.carrier]
    {a b : ℝ × ℝ → S.surface.carrier} {x₀ x₁ : S.Punctured} {θa θb : ℂ} {phase : ℂ → ℂ}
    (M : TwistModel S a b x₀ x₁ θa θb phase)
    (hphase : ∀ α : ℂ, (∀ k : ℤ, α ≠ k) → phase α ≠ 0) {N : ℕ}
    {d : Fin N → ℝ × ℝ → S.surface.carrier} {φ : Fin N → E3 → E3} {ρ : Fin N → ℝ}
    {c : Fin N → ℂ}
    (hdisc : ∀ j, M.triple.IsTwistDisc M.level M.param (d j)
      (M.glue ∘ toSphereThree ∘ φ j) (ρ j))
    (haxis : ∀ j, M.graph.IsTurnAxis (φ j) (c j))
    (hoff : ∀ j, Disjoint M.link.toLink.image (range (φ j)))
    (hmer : ∀ i, ∃ (γ : C(Circle, ↥(M.link.toLink.image ∪ M.graph.1.image)ᶜ))
      (γ₁ : C(Circle, ↥M.triple.graph.imageᶜ)),
      IsMeridianLoop (standardOrientation 3) (M.link.toLink.image ∪ M.graph.1.image)
          (M.link.curve i) univ γ ∧
        (∀ w, (γ₁ w : M.triple.manifold.carrier) = M.glue (toSphereThree (γ w))) ∧
        (∀ w : Circle, 0 ≤ (w : ℂ).im → 0 ≤ M.level (γ₁ w)) ∧
        (∀ w : Circle, (w : ℂ).im ≤ 0 → M.level (γ₁ w) ≤ 0 ∧ ∀ j,
          (γ₁ w : M.triple.manifold.carrier) ∉ M.glue ∘ toSphereThree ∘ φ j '' twistCylinder) ∧
        (γ₁ 1 : M.triple.manifold.carrier) = M.param x₀ ∧
        (γ₁ (Circle.exp Real.pi) : M.triple.manifold.carrier) = M.param x₁)
    (k : Fin N → ℤ) (L : DecoratedSurface.Relabelling S S)
    (hL : ⇑L.toDiffeomorph = composeMaps fun j ↦ Band.twist (d j) (k j))
    {b₀ b₁ : S.Punctured} (h₀ : b₀ ∈ S.baseSet) (h₁ : b₁ ∈ S.baseSet) (δ₀ : Path b₀ x₀)
    (δ₁ : Path b₁ x₁) (k₀ : L.punctured x₀ = x₀) (k₁ : L.punctured x₁ = x₁) {α : ℂ}
    (hα : (QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      QuotientAddGroup.mk (1 / 2 : ℂ) + (RelativeCohomologyOne.pathValue
          (((δ₁.map L.punctured.continuous).cast rfl k₁.symm).trans δ₁.symm)
          (L.mapsTo_punctured h₁) h₁ S.omega -
        RelativeCohomologyOne.pathValue
          (((δ₀.map L.punctured.continuous).cast rfl k₀.symm).trans δ₀.symm)
          (L.mapsTo_punctured h₀) h₀ S.omega))
    (hα' : ∀ k : ℤ, (QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      QuotientAddGroup.mk (k : ℂ)) :
    ∃ (W : DecoratedCobordism (DecoratedSurface.empty r) S)
      (V : DecoratedCobordism S (DecoratedSurface.empty r)),
      P S V W ≠ 0 ∧
        P S V (W.relabel L) = (∏ j, c j ^ k j) * (phase α / phase (1 / 2)) * P S V W := by
  have := M.connectedSpace
  obtain ⟨cl, hcl⟩ := M.isSplit.exists_class
  obtain ⟨W, V, C, jW, jV, hW, hV, hgl, ι, hdec⟩ := M.isSplit.exists_isGluing hcl
  obtain ⟨U, ht⟩ := ColouredTriple.exists_isSublevelTwist_composeMaps M.isSplit k hdisc
  obtain ⟨G, hG, ω', him, hcar, hs', -, harc, W₁, V₁, C₁, ι₁, hW₁, hV₁, hgl₁, hdec₁, hw⟩ :=
    hW.exists_twisted M.isSplit hcl hV hgl L (hL.symm ▸ ht)
  obtain ⟨T₂, g₂, him₂, hR₂, hval⟩ := M.isReadBy.exists_turned M.isSurgeryGluing k haxis hoff hG him
    ht.isOpen ht.image_subset ht.isLocalDiffeomorphAt hcar ω'
  have hαk : ∀ k : ℤ, α ≠ k := fun k e ↦ hα' k (by rw [e])
  have hhalf : ∀ k : ℤ, (QuotientAddGroup.mk (1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      QuotientAddGroup.mk (k : ℂ) := fun k h ↦ by
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    rw [zsmul_eq_mul] at hj
    exact one_half_ne_int (k - 2 * j) (by push_cast; linear_combination hj)
  obtain rfl : g₂ = fun _ ↦ QuotientAddGroup.mk α := by
    funext i
    obtain ⟨γ, γ₁, hγ, hγ₁, hup, hlow, he₀, he₁⟩ := hmer i
    let γ₂ : C(Circle, ↥G.imageᶜ) :=
      ⟨fun w ↦ ⟨γ₁ w, fun h ↦ (γ₁ w).2 (him.subset h)⟩,
        (continuous_subtype_val.comp γ₁.continuous).subtype_mk _⟩
    rw [hα]
    refine M.isReadBy.degree_eq_add hR₂ him₂ i γ γ₁ γ₂ hγ hγ₁ (fun _ ↦ rfl) ?_
    refine harc γ₁ γ₂ (fun _ ↦ rfl) hup (fun w hw ↦ ?_) x₀ x₁ b₀ b₁ h₀ h₁ he₀ he₁ δ₀ δ₁ k₀ k₁
    exact ⟨(hlow w hw).1, composeMaps_eq_self fun j ↦
      cylinderTwist_of_notMem (hdisc j).injective _ ((hlow w hw).2 j)⟩
  set Ω : Fin M.link.numComponents → UnrolledWeightModule r →₀ ℂ :=
    fun _ ↦ UnrolledWeightModule.kirbyColour r (1 / 2)
  set Ω' : Fin M.link.numComponents → UnrolledWeightModule r →₀ ℂ :=
    fun _ ↦ UnrolledWeightModule.kirbyColour r α
  have hL0 : M.link.numComponents ≠ 0 := by rw [M.numComponents_eq]; exact one_ne_zero
  have hne : M.graph.valueWithLoops M.link.toFramedLink Ω ≠ 0 := fun e ↦
    mul_ne_zero (hphase _ one_half_ne_int) M.weight_ne_zero
      ((M.valueWithLoops_eq _ one_half_ne_int).symm.trans e)
  have hx := M.isReadBy.isCGPInvariant_valueWithLoops hr M.isSplit.isCompatible M.hasTubeFramings
    M.isSurgeryGluing (.inl hL0) (fun _ ↦ hhalf) (Ω := Ω)
    fun _ ↦ ⟨1 / 2, one_half_ne_int, rfl, rfl⟩
  have hx₁ := hR₂.isCGPInvariant_valueWithLoops hr hs'.isCompatible M.hasTubeFramings
    M.isSurgeryGluing (.inl hL0) (fun _ ↦ hα') (Ω := Ω') fun _ ↦ ⟨α, hαk, rfl, rfl⟩
  have hdiv : M.link.normalizedValue r (T₂.valueWithLoops M.link.toFramedLink Ω') =
      (∏ j, c j ^ k j) * (phase α / phase (1 / 2)) *
        M.link.normalizedValue r (M.graph.valueWithLoops M.link.toFramedLink Ω) := by
    have := hphase _ one_half_ne_int
    have := M.weight_ne_zero
    rw [hval, show M.graph.valueWithLoops M.link.toFramedLink Ω' = _ from M.valueWithLoops_eq _ hαk,
      show M.graph.valueWithLoops M.link.toFramedLink Ω = _ from
        M.valueWithLoops_eq _ one_half_ne_int,
      SpatialFramedLink.normalizedValue, SpatialFramedLink.normalizedValue]
    field_simp
  have hZ := fun C ↦ DecoratedCobordism.existsUnique_isZValue hE hI C
  refine ⟨W, V, fun e ↦ ?_, ?_⟩
  · have h0 := (hP.eq_zero_iff_of_isGluing hE hI hgl hdec hx).1 e
    rw [SpatialFramedLink.normalizedValue, div_eq_zero_iff, or_iff_right hne] at h0
    exact mul_ne_zero (pow_ne_zero _ (UnrolledWeightModule.deltaPlus_ne_zero hx.2.1))
      (pow_ne_zero _ (UnrolledWeightModule.deltaMinus_ne_zero hx.2.1)) h0
  · rw [hP.eq_of_isDiffeomorphic hZ hW₁ hV₁, hP.eq_of_isGluing hE hI hgl₁ hdec₁ hx₁,
      hP.eq_of_isGluing hE hI hgl hdec hx, hw, hdiv]
    ring

end Canon

end
