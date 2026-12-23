/-
The action of the mapping class group of genus two through six elements with the relations of
six points.
-/
import Canon.Bridge.Proofs.Surface.GenusTwo.TwistKernel

/-!
# Homomorphisms out of the mapping class group of genus two

If five twists along a plumbed chain of bands generate, six elements of a group that satisfy the
relations of six points are the images of the six twists under exactly one homomorphism.

## Main results

* `Surface.GenusTwo.IsPlumbed.existsUnique_hom`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Surface.GenusTwo.IsPlumbed

variable {T : Canon.ClosedOrientedManifold 2} {b : ℕ → ℝ × ℝ → T.carrier} {t : ℕ → ℝ} {ε : ℝ}
  (H : IsPlumbed b t ε 5) {c : ℕ → Canon.SimpleClosedCurve (𝓡 2) T.carrier}
  (hc : Canon.IsTransverseChain c 4) (hb : ∀ i ≤ 5, range (fun x => b i (x, 0)) = (c i).range)
  {M G : Type*} [Group M] [Group G]

include hc hb

/-- **The universal property of six plumbed twists.**  Six elements `y` with the relations of six
points are the values at `x` of exactly one homomorphism, the inverses of the `x` being carried
to the twists and the last five of them generating. -/
theorem existsUnique_hom (hT : Surface.IsOfType T.carrier 2 0 0)
    (e : M ≃* Canon.MappingClassGroup T.orientation (∅ : Set T.carrier)) (x : ℕ → M)
    (hx : ∀ (i : ℕ) (hi : i ≤ 5),
      (e (x i))⁻¹ = Canon.Band.twistClass T.orientation (H.isAnnularBand hi) 1)
    (hgen : Subgroup.closure {x 1, x 2, x 3, x 4, x 5} = ⊤) (y : ℕ → G)
    (hy : SphereBraid.IsSixPoint fun i => (y i)⁻¹)
    (hrev : y 5 * y 4 * y 3 * y 2 * y 1 * (y 1 * y 2 * y 3 * y 4 * y 5) = 1)
    (h0 : y 1 * y 2 * y 3 * y 4 * y 5 * y 5 = y 0 * (y 1 * y 2 * y 3 * y 4 * y 5)) :
    ∃! ρ : M →* G, ∀ i ≤ 5, ρ (x i) = y i := by
  let φ : FreeGroup (Fin 5) →* M := FreeGroup.lift fun k => (x (k.val + 1))⁻¹
  let ψ : FreeGroup (Fin 5) →* G := FreeGroup.lift fun k => (y (k.val + 1))⁻¹
  -- the words are words in the twists
  have hφ : ∀ w, e (φ w) =
      Canon.MappingClassGroup.mk T.orientation ∅ (H.twistWord (FreeGroup.map Fin.succ w)) := by
    refine DFunLike.congr_fun (FreeGroup.ext_hom (e.toMonoidHom.comp φ)
      (((Canon.MappingClassGroup.mk T.orientation ∅).comp H.twistWord).comp
        (FreeGroup.map Fin.succ)) fun k => ?_)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, φ, FreeGroup.lift_apply_of,
      FreeGroup.map.of]
    rw [map_inv, hx _ (by omega), H.mk_twistWord_of]
  have hker : φ.ker ≤ ψ.ker := fun w hw => H.lift_eq_one hc hb hT hy (by
    rw [← hφ, MonoidHom.mem_ker.1 hw, map_one])
  have hmem : ∀ i, 1 ≤ i → i ≤ 5 → x i ∈ φ.range := fun i h h' =>
    inv_mem_iff.1 ⟨FreeGroup.of ⟨i - 1, by omega⟩, by simp [φ, show i - 1 + 1 = i by omega]⟩
  have hsurj : Surjective φ := MonoidHom.range_eq_top.1 <| eq_top_iff.2 <| hgen ▸
    (Subgroup.closure_le _).2 (by
      intro z hz
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hmem _ (by norm_num) (by norm_num))
  let ρ : M →* G := φ.liftOfSurjective hsurj ⟨ψ, hker⟩
  have hρ : ∀ w, ρ (φ w) = ψ w := MonoidHom.liftOfRightInverse_comp_apply φ _ _ ⟨ψ, hker⟩
  have hfive : ∀ i, 1 ≤ i → i ≤ 5 → ρ (x i) = y i := fun i h h' => by
    have := hρ (FreeGroup.of ⟨i - 1, by omega⟩)
    simpa [φ, ψ, show i - 1 + 1 = i by omega] using this
  refine ⟨ρ, fun i hi => ?_, fun ρ' hρ' => MonoidHom.eq_of_eqOn_dense hgen fun z hz => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h
    · -- the first twist
      have hm := H.twistClass_zero_mul hc hb hT.isSurfaceOfType_other
      simp only [map_mul, H.mk_twistWord_of, Fin.isValue, Fin.coe_ofNat_eq_mod] at hm
      rw [← hx 0 (Nat.zero_le 5), ← hx 1 (by norm_num), ← hx 2 (by norm_num),
        ← hx 3 (by norm_num), ← hx 4 (by norm_num), ← hx 5 le_rfl] at hm
      simp only [← map_inv, ← map_mul] at hm
      have hm' := congrArg ρ (e.injective hm)
      simp only [map_mul, map_inv, hfive 1 le_rfl (by norm_num), hfive 2 (by norm_num) (by norm_num),
        hfive 3 (by norm_num) (by norm_num), hfive 4 (by norm_num) (by norm_num),
        hfive 5 (by norm_num) le_rfl] at hm'
      have hQ : (y 1)⁻¹ * (y 2)⁻¹ * (y 3)⁻¹ * (y 4)⁻¹ * (y 5)⁻¹ =
          y 1 * y 2 * y 3 * y 4 * y 5 := by
        rw [eq_inv_of_mul_eq_one_right hrev]
        group
      rw [hQ] at hm'
      have h0' : y 1 * y 2 * y 3 * y 4 * y 5 * (y 5)⁻¹ =
          (y 0)⁻¹ * (y 1 * y 2 * y 3 * y 4 * y 5) := by
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h0, mul_inv_cancel_right]
      exact inv_injective (mul_right_cancel (hm'.trans h0'))
    · exact hfive i h hi
  · simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      rw [hρ' _ (by norm_num), hfive _ (by norm_num) (by norm_num)]

end Surface.GenusTwo.IsPlumbed
