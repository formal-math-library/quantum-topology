/-
Values of linked families of functions on a bordism.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.Smoothing
import Canon.Lemmas.DefectTQFT.SmoothBord.LinkedFamilies

/-!
# Values of linked families

If a functor on decorated bordisms takes one value on the duals of families of functions that differ
by an exchange in normal form, then it takes one value on the duals of all linked smooth families.

## Main definition

* `DefectTQFT.IsExchangeInvariant`

## Main result

* `DefectTQFT.IsExchangeInvariant.map_dual_eq`
-/

open Set Filter Topology Metric CategoryTheory
open scoped Manifold ContDiff

namespace DefectTQFT

open Manifold OrientedStratified MaximalAtlas

universe u v w v₁ v₂

variable {m : ℕ} {L : Fin (m + 2) → Type u} {A : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L} {X Y : BordismB.ClosedOrientedManifold m}
  {W : BordismB X Y} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [LinearOrder V₁] [Fintype V₂]
  [LinearOrder V₂] {l₁ : X.carrier → V₁ → ℝ} {l₂ : Y.carrier → V₂ → ℝ} {N : ℕ}
  {l l' : W.carrier → Fin N → ℝ} (hA : A.HasDualModels F)
  (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x)
  (h₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) l₂ x)
  {C : Type v} [Category.{w} C] {Z : DecoratedClosed F ⥤ C}

variable (W Z) in
/-- The functor `Z` takes one value on the duals of any two families on `W` that differ by an
exchange in normal form. -/
def IsExchangeInvariant : Prop :=
  ∀ {N : ℕ} (i : Euc (m + 1) → W.carrier) (q : Fin (m + 3) ↪o Fin N)
    (p : Fin (m + 3) → Euc (m + 1)) (c : Fin (m + 3) → ℝ), InjOn i (ball 0 2) →
    (∀ z ∈ ball 0 2, i z ∈ (𝓡∂ (m + 1)).interior W.carrier ∧
      IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ i z ∧
      (Manifold.Orientation.euclidean (m + 1)).PreservesAt W.orientation i z) →
    (∀ v, AffineIndependent ℝ fun w : {w : Fin (m + 3) // w ≠ v} => p w) → c ≠ 0 →
    ∑ v, c v = 0 → ∑ v, c v • p v = 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (G G' : W.carrier → Fin N → ℝ)
      (hG : W.IsTransverseFamily l₁ l₂ G) (hG' : W.IsTransverseFamily l₁ l₂ G'),
      IsRaised 2 G i q p (s • c) → IsRaised 2 G' i q p (-s • c) →
      (∀ y ∉ i '' closedBall 0 (2 / 3), G' y = G y) →
      Z.map (hG.dual hA h₁ h₂).toHom = Z.map (hG'.dual hA h₁ h₂).toHom

variable {hA h₁ h₂}

theorem IsExchangeInvariant.map_dual_eq_of_areJoined (hZ : IsExchangeInvariant W hA h₁ h₂ Z)
    (h : W.IsTransverseFamily l₁ l₂ l) (h' : W.IsTransverseFamily l₁ l₂ l')
    (hl : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ l)
    (hl' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ l')
    (hs : IsSmoothable (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) l)
    (hll : AreJoined (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) l l') :
    Z.map (h.dual hA h₁ h₂).toHom = Z.map (h'.dual hA h₁ h₂).toHom := by
  have hU : IsOpen ((𝓡∂ (m + 1)).interior W.carrier) :=
    (𝓡∂ (m + 1)).isOpen_interior (n := ∞) (by simp)
  refine (AreJoined.rel_of_smooth (R := fun k k' =>
    (W.IsTransverseFamily l₁ l₂ k ↔ W.IsTransverseFamily l₁ l₂ k') ∧
      ∀ (h : W.IsTransverseFamily l₁ l₂ k) (h' : W.IsTransverseFamily l₁ l₂ k'),
        Z.map (h.dual hA h₁ h₂).toHom = Z.map (h'.dual hA h₁ h₂).toHom) hU subset_rfl ?_ ?_ ?_ ?_ hs
    hl hl' hll).2 h h'
  · exact fun k k' h => ⟨h.1.symm, fun h₁ h₂ => (h.2 h₂ h₁).symm⟩
  · exact fun k k' k'' h h' => ⟨h.1.trans h'.1, fun h₁ h₂ =>
      (h.2 h₁ (h.1.1 h₁)).trans (h'.2 (h.1.1 h₁) h₂)⟩
  · refine fun k k' hk hk' hs hkk => ⟨BordismB.isTransverseFamily_iff_of_areJoined hk hk' hs
      (Relation.EqvGen.mono (fun _ _ => Or.inl) _ _ hkk), fun h₃ h₄ => congrArg Z.map
        (h₃.toHom_dual_eq_of_haveSameLargest hA h₁ h₂ h₄
          (haveSameLargest_of_eqvGen hU subset_rfl hs hk hk' hkk))⟩
  · intro K K' hK hKK
    obtain ⟨i, q, p, c, hi, hid, hp, hc, hc₀, hcp, hex⟩ := hKK.exists_isRaised (n := m) (by simp)
      W.orientation hU subset_rfl (R := 3) (by norm_num)
    have hsub {z : Euc (m + 1)} (hz : z ∈ ball 0 2) : z ∈ ball 0 3 :=
      ball_subset_ball (by norm_num) hz
    obtain ⟨s, ⟨G, G', hKG, hKG', hG, hG', heq⟩, hs⟩ := (hex.and (hZ i q p c
      (hi.mono fun _ => hsub) (fun z hz => hid z (hsub hz)) hp hc hc₀ hcp)).exists
    have hGs := (isSmoothable_iff_of_eqvGen hKG).1 hK
    obtain ⟨k, k', hk, hk', hGk, hGk', hr, hr', hkk⟩ := hG.exists_smooth hU subset_rfl hGs
      (r' := 2) (by norm_num) (by norm_num) (fun z hz => (hid z hz).2.1) hG' heq
    have h3 := Relation.EqvGen.trans _ _ _ hKG (.rel _ _ hGk)
    have h4 := Relation.EqvGen.trans _ _ _ hKG'.symm (.rel _ _ hGk')
    refine ⟨k, k', hk, hk', h3, h4, BordismB.isTransverseFamily_iff_of_areJoined hk hk'
      ((isSmoothable_iff_of_eqvGen h3).1 hK) ?_, fun h5 h6 => hs k k' h5 h6 hr hr' hkk⟩
    exact .trans _ _ _ (Relation.EqvGen.mono (fun _ _ => Or.inl) _ _ h3.symm)
      (.trans _ _ _ (.rel _ _ (.inr hKK)) (Relation.EqvGen.mono (fun _ _ => Or.inl) _ _ h4))

/-- The duals of linked smooth families have one value. -/
theorem IsExchangeInvariant.map_dual_eq (hZ : IsExchangeInvariant W hA h₁ h₂ Z)
    (h : W.IsTransverseFamily l₁ l₂ l) (h' : W.IsTransverseFamily l₁ l₂ l')
    (hl : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ l)
    (hl' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ l')
    (hs : IsSmoothable (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) l)
    (hpos : ∀ x, ∃ i, 0 < l x i) (hpos' : ∀ x, ∃ i, 0 < l' x i)
    (hll : AreLinked (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) l l') :
    Z.map (h.dual hA h₁ h₂).toHom = Z.map (h'.dual hA h₁ h₂).toHom := by
  obtain ⟨k, hk⟩ := hll.exists
  have key {l : W.carrier → Fin N → ℝ} (hl : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ l) :
      ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin (N + k) → ℝ) ∞ fun x => Fin.append (l x) (0 : Fin k → ℝ) :=
    contMDiff_pi_space.2 (Fin.addCases
      (fun i => by simpa only [Fin.append_left] using contMDiff_pi_space.1 hl i)
      fun i => by simpa only [Fin.append_right] using contMDiff_const)
  have hs' : IsSmoothable (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier)
      fun x => Fin.append (l x) (0 : Fin k → ℝ) := by
    simpa only [append_zero_eq_extend] using hs.extend_zero hpos (Fin.castAdd_injective N k)
  have hk₀ := h.append_zero hl hs hpos k
  have hk₁ := (BordismB.isTransverseFamily_iff_of_areJoined (key hl) (key hl')
    hs' hk).1 hk₀
  rw [h.toHom_dual_append_zero hA h₁ h₂ hk₀ hpos, h'.toHom_dual_append_zero hA h₁ h₂ hk₁ hpos']
  exact hZ.map_dual_eq_of_areJoined hk₀ hk₁ (key hl) (key hl') hs' hk

end DefectTQFT
