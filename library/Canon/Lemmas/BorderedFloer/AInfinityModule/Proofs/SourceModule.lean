import Canon.BorderedFloer.AInfinityModule.Witnesses.SourceModule

/-!
# The A∞ modules of the source

The source defines right A∞ modules over an A∞ algebra without a basis.  Over a differential algebra
the strictly unital ones are the modules of the definition, written in a basis whose elements each
lie in one idempotent.

## Main results

* `BorderedFloer.isSourceModule_iff_exists_aInfinityModule`
-/

open MulOpposite

namespace BorderedFloer

open AInfinityModuleTest GroundedAlgebraTest

/-- **The source's A∞ modules, written in a basis.**  Operations `m` on a right module `V` over the
ground ring `F₂^I` make it a strictly unital A∞ module over the differential algebra `D` in the
sense of the source exactly when `V` has a basis in which they are those of an `AInfinityModule`. -/
theorem isSourceModule_iff_exists_aInfinityModule {A I V : Type} [Ring A] [Algebra (ZMod 2) A]
    [Fintype I] [DecidableEq I] {D : GroundedDGA A I} [Module (I → ZMod 2) A]
    [Module (I → ZMod 2)ᵐᵒᵖ A] [AddCommGroup V] [Module (I → ZMod 2)ᵐᵒᵖ V] (hD : IsGround D)
    (m : List A → V →+ V) :
    IsSourceModule (I → ZMod 2) (lowProducts D.d) m ∧ IsUnital 1 m ↔
      ∃ (M : AInfinityModule D) (e : V ≃+ (M.Gen →₀ ZMod 2)),
        (∀ i v x, e (op (Pi.single i 1 : I → ZMod 2) • v) x = if M.idem x = i then e v x else 0) ∧
          ∀ as v, e (m as v) = Finsupp.linearCombination (ZMod 2) (M.op as) (e v) := by
  refine ⟨fun h => h.1.exists_module hD h.2, ?_⟩
  rintro ⟨M, e, h₁, h₂⟩
  obtain ⟨_, m', hs, hm, hM, hu⟩ := exists_isSourceModule hD M
  have hc (c : I → ZMod 2) (v : V) : e (op c • v) = op c • e v := by
    induction c using ground_induction with
    | h₀ => simp
    | h₁ i =>
      ext x
      rw [h₁, hs, Pi.single_apply]
      split_ifs <;> simp
    | h₂ c d hc hd => rw [op_add, add_smul, add_smul, map_add, hc, hd]
  have h (as v) : e (m as v) = m' as (e v) := (h₂ as v).trans (hm as _).symm
  refine ⟨⟨fun pre a b post => AddMonoidHom.ext fun v => e.injective ?_,
    fun pre a c b post => AddMonoidHom.ext fun v => e.injective ?_,
    fun c a post v => e.injective ?_, fun pre a c v => e.injective ?_,
    fun c v => e.injective ?_, fun as v => e.injective ?_⟩, fun v => e.injective ?_,
    fun as h₃ h₄ => AddMonoidHom.ext fun v => e.injective ?_⟩
  · rw [AddMonoidHom.add_apply, map_add, h, h, h, hM.add, AddMonoidHom.add_apply]
  · rw [h, h, hM.middle]
  · rw [h, h, hM.head, hc]
  · rw [h, hM.tail, hc, h]
  · rw [h, hc, hM.nil, hc, h]
  · have := hM.relation as (e v)
    simp only [insertSum] at this ⊢
    simpa only [map_add, map_sum, h, map_zero] using this
  · rw [h, hu.one]
  · rw [h, hu.other as h₃ h₄]
    simp

end BorderedFloer
