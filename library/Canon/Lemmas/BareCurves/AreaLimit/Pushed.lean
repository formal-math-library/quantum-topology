/-
Functions that are carried over by a map that is injective on their support.
-/
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Functions carried over by a map

## Main definition

* `BareCurves.pushed ψ h`: the function `h ∘ ψ⁻¹`, continued by zero.

## Main results

* `BareCurves.pushed_apply`: its values, if `ψ` is injective on the support of `h`.
* `BareCurves.continuous_pushed`: it is continuous if `ψ` is an open embedding near this support.
-/

open Function Set Topology

noncomputable section

namespace BareCurves

variable {S T : Type*} {ψ : S → T} {h h' : S → ℝ} {K : Set S} {p : S} {x : T}

/-- The function `h ∘ ψ⁻¹`, continued by zero, for a map `ψ` that is injective on the support
of `h`. -/
def pushed (ψ : S → T) (h : S → ℝ) : T → ℝ :=
  extend (fun p : support h => ψ p) (fun p => h p) 0

theorem pushed_eq_zero (hx : x ∉ ψ '' support h) : pushed ψ h x = 0 :=
  extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, p.2, hp⟩

theorem pushed_apply (hψ : InjOn ψ K) (hK : support h ⊆ K) (hp : p ∈ K) :
    pushed ψ h (ψ p) = h p := by
  by_cases h0 : p ∈ support h
  · exact Injective.extend_apply (f := fun p : support h => ψ p)
      (fun a b hab => Subtype.ext (hψ (hK a.2) (hK b.2) hab)) (fun p => h p) 0 ⟨p, h0⟩
  · rw [pushed_eq_zero, notMem_support.1 h0]
    rintro ⟨q, hq, hqp⟩
    exact h0 (hψ (hK hq) hp hqp ▸ hq)

/-- The values of such a function. -/
theorem pushed_mem {s : Set ℝ} (h0 : (0 : ℝ) ∈ s) (hs : ∀ p, h p ∈ s) (x : T) :
    pushed ψ h x ∈ s := by
  by_cases hx : x ∈ ψ '' support h
  · obtain ⟨p, hp, rfl⟩ := hx
    classical
    have hx : ∃ q : support h, ψ q = ψ p := ⟨⟨p, hp⟩, rfl⟩
    rw [pushed, extend_def, dif_pos hx]
    exact hs _
  · rwa [pushed_eq_zero hx]

/-- The values at a point are zero, or those at a point of `S`. -/
theorem pushed_eq (hψ : InjOn ψ K) (x : T) : (∀ h, support h ⊆ K → pushed ψ h x = 0) ∨
    ∃ p, ∀ h, support h ⊆ K → pushed ψ h x = h p := by
  by_cases hx : x ∈ ψ '' K
  · obtain ⟨p, hp, rfl⟩ := hx
    exact .inr ⟨p, fun h hh => pushed_apply hψ hh hp⟩
  · exact .inl fun h hh => pushed_eq_zero fun h1 => hx (image_mono hh h1)

variable [TopologicalSpace S] [TopologicalSpace T]

theorem continuous_pushed [CompactSpace S] [T2Space T] {O : Set S}
    (hψ : IsOpenEmbedding fun p : O => ψ p) (hh : Continuous h) (hO : tsupport h ⊆ O) :
    Continuous (pushed ψ h) := by
  have hi : InjOn ψ O := fun a ha b hb hab =>
    congrArg Subtype.val (hψ.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ ψ '' tsupport h
  · obtain ⟨p, hp, rfl⟩ := hx
    refine (hψ.continuousAt_iff (x := ⟨p, hO hp⟩)).1 ?_
    have h1 : pushed ψ h ∘ (fun p : O => ψ p) = fun p : O => h p := funext fun p =>
      pushed_apply hi ((subset_tsupport h).trans hO) p.2
    rw [h1]
    exact (hh.comp continuous_subtype_val).continuousAt
  · have h1 : IsCompact (ψ '' tsupport h) := (isClosed_tsupport h).isCompact.image_of_continuousOn
      ((continuousOn_iff_continuous_domRestrict.2 hψ.continuous).mono hO)
    refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
    filter_upwards [h1.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (pushed_eq_zero fun h2 => hy (image_mono (subset_tsupport h) h2)).symm

end BareCurves
