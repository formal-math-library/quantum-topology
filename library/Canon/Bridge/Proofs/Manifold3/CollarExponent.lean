/-
A central element in the group of a space cut along a collared wall.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.GroupTheory.CentreSplitting
import Canon.Other.Proofs.Lemmas.Topology.CollarHom

/-!
# Central elements and walls

Let a space be cut along a collared wall whose group injects into that of the complement on both
sides, and let the complement have a group without centre. A non-trivial central element of the
group of the space then shows that the space fibres on the level of groups: the group of the
complement is the kernel of the number of crossings, it is the group of the wall, and the central
element crosses.

## Main results

* `Canon.Collar.exists_exponent_of_center`
-/

open Set Function Topology FundamentalGroup

noncomputable section

namespace Canon.Collar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyPathConnectedSpace X]
  [PathConnectedSpace Y] {e : C(Y × ℝ, X)} (he : IsOpenEmbedding e) (y₀ : Y)
  (β : Path (level he (neg_ne_zero.2 one_ne_zero) y₀ : rest e) (level he one_ne_zero y₀))

/-- **A central element sees a fibration.** -/
theorem exists_exponent_of_center (hclosed : IsClosed (e '' (univ ×ˢ {0})))
    (hR : IsPathConnected (rest e))
    (hsmall : ∀ U : Set X, IsOpen U → ∀ x : U, ∃ V ∈ 𝓝 x, ∀ (a : U) (l : Path a a),
      (∀ t, l t ∈ V) → l.Homotopic (Path.refl a))
    (hplus : Injective (FundamentalGroup.map (level he one_ne_zero) y₀))
    (hminus : Injective (FundamentalGroup.map (level he (neg_ne_zero.2 one_ne_zero)) y₀))
    (hcentre : Subgroup.center (FundamentalGroup (rest e) (level he one_ne_zero y₀)) = ⊥)
    {z : FundamentalGroup X (e (y₀, 1))} (hz : z ∈ Subgroup.center _) (hz1 : z ≠ 1) :
    ∃ θ : FundamentalGroup X (e (y₀, 1)) →* Multiplicative ℤ,
      θ (crossing he y₀ β) = Multiplicative.ofAdd 1 ∧ θ z ≠ 1 ∧
        θ.ker = (inclHom he y₀).range ∧ Injective (inclHom he y₀) ∧
        Surjective (FundamentalGroup.map (level he one_ne_zero) y₀) := by
  let P₁ := FundamentalGroup.map (level he one_ne_zero) y₀
  let P₂ := (fundamentalGroupMulEquivOfPath β).toMonoidHom.comp
    (FundamentalGroup.map (level he (neg_ne_zero.2 one_ne_zero)) y₀)
  let φ : P₁.range ≃* P₂.range :=
    (MonoidHom.ofInjective hplus).symm.trans
      (MonoidHom.ofInjective (f := P₂) ((fundamentalGroupMulEquivOfPath β).injective.comp hminus))
  let D := FundamentalGroup (rest e) (level he one_ne_zero y₀)
  let Γ := HNNExtension D P₁.range P₂.range φ
  have hpush : ∀ c : Path y₀ y₀, pushPlus he y₀ c = P₁ (fromPath (.mk c)) ∧
      pushMinus he y₀ β c = P₂ (fromPath (.mk c)) := fun c => ⟨rfl, rfl⟩
  have hφ : ∀ (a : P₁.range) c, P₁ c = a → (φ a : D) = P₂ c := fun a c hc => by
    have : (MonoidHom.ofInjective hplus).symm a = c :=
      (MulEquiv.symm_apply_eq _).2 (Subtype.ext hc.symm)
    simp only [φ, MulEquiv.trans_apply, this]
    rfl
  obtain ⟨ρ, hρ, hρt⟩ := exists_hom he y₀ β hclosed hR hsmall
    (HNNExtension.of : D →* Γ) HNNExtension.t fun c => by
      obtain ⟨h1, h2⟩ := hpush c
      rw [h1, h2, ← hφ (P₁.rangeRestrict _) _ rfl]
      exact HNNExtension.t_mul_of (P₁.rangeRestrict _)
  let Λ : Γ →* FundamentalGroup X (e (y₀, 1)) :=
    HNNExtension.lift (inclHom he y₀) (crossing he y₀ β) fun a => by
      obtain ⟨c, hc⟩ := a.2
      obtain ⟨c, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
      rw [hφ a _ hc, ← hc]
      obtain ⟨h1, h2⟩ := hpush c
      rw [← h2, ← h1]
      exact relation he y₀ β c
  have hback : Λ.comp ρ = MonoidHom.id _ :=
    hom_ext he y₀ β hclosed hR (fun a => (congrArg Λ (hρ a)).trans (HNNExtension.lift_of _ _ _ _))
      ((congrArg Λ hρt).trans (HNNExtension.lift_t _ _ _))
  have hback' : ρ.comp Λ = MonoidHom.id _ :=
    HNNExtension.hom_ext
      (MonoidHom.ext fun a => (congrArg ρ (HNNExtension.lift_of _ _ _ _)).trans (hρ a))
      ((congrArg ρ (HNNExtension.lift_t _ _ _)).trans hρt)
  have hinv : ∀ x, Λ (ρ x) = x := DFunLike.congr_fun hback
  have hinv' : ∀ x, ρ (Λ x) = x := DFunLike.congr_fun hback'
  have hz' : ρ z ∈ Subgroup.center Γ := Subgroup.mem_center_iff.2 fun x => by
    rw [← hinv' x, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz]
  have hz1' : ρ z ≠ 1 := fun h => hz1 (by rw [← hinv z, h, map_one])
  obtain ⟨hA, hB⟩ := HNNExtension.eq_top_of_mem_center hcentre hz' hz1'
  obtain ⟨f, hf, hft⟩ : ∃ f : Γ →* Multiplicative ℤ, _ := HNNExtension.exists_exponent
  refine ⟨f.comp ρ, by simp [hρt, hft], fun h => ?_, ?_, fun a b h => ?_, fun x => ?_⟩
  · obtain ⟨g, hg⟩ := HNNExtension.mem_range_of_of_exponent_eq_one hA hB hf hft h
    have hg1 : g = 1 := Subgroup.mem_bot.1 (hcentre.le (Subgroup.mem_center_iff.2 fun d =>
      HNNExtension.of_injective φ (by
        rw [map_mul, map_mul, hg, Subgroup.mem_center_iff.1 hz'])))
    exact hz1' (by rw [← hg, hg1, map_one])
  · refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨g, hg⟩ := HNNExtension.mem_range_of_of_exponent_eq_one hA hB hf hft hx
      exact ⟨g, (HNNExtension.lift_of _ _ _ g).symm.trans ((congrArg Λ hg).trans (hinv x))⟩
    · rintro _ ⟨g, rfl⟩
      simp [hρ, hf]
  · exact HNNExtension.of_injective φ (by rw [← hρ, ← hρ, h])
  · obtain ⟨c, hc⟩ : x ∈ P₁.range := hA ▸ Subgroup.mem_top x
    exact ⟨c, hc⟩

end Canon.Collar

end
