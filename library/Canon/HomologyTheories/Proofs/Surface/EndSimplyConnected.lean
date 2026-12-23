/-
One side of a domain, closed by a point, is simply connected.
-/
import Canon.Other.Proofs.Lemmas.Topology.LoopsThroughCover
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A collapse onto a capped piece

A path connected piece of a space is closed by one point, which has a plane as neighbourhood, and
the rest of the space is collapsed to that point. When the collapse kills all loops, the capped
piece is simply connected: a loop off the added point is the collapse of a loop of the piece, and
the plane meets the piece in a punctured plane.

* `HomologyTheories.simplyConnectedSpace_of_collapse`
-/

open Set Topology

namespace HomologyTheories

/-- A space `Y` is simply connected if a map `f : X → Y` that kills all loops maps a path connected
piece `U` of `X` by an open embedding onto the complement of a point and that point has a plane
chart. -/
theorem simplyConnectedSpace_of_collapse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {U : Set X} {y₀ : Y} (hU : IsPathConnected U)
    (hf : IsOpenEmbedding fun x : U => f x) (hrange : f '' U = {y₀}ᶜ) {d : ℂ → Y}
    (hd : IsOpenEmbedding d) (hd₀ : d 0 = y₀)
    (hkill : ∀ (x : X) (q : Path x x), (q.map f.continuous).Homotopic (Path.refl (f x))) :
    SimplyConnectedSpace Y := by
  have hV : range (fun x : U => f x) = {y₀}ᶜ := (image_eq_range f U).symm.trans hrange
  have hVo : IsOpen ({y₀}ᶜ : Set Y) := hV ▸ hf.isOpen_range
  have hplane : IsSimplyConnected (range d) := by
    rw [← image_univ]
    exact hd.isEmbedding.isSimplyConnected_image.2
      ((Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace)
  have hcov : range d ∪ {y₀}ᶜ = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases eq_or_ne y y₀ with rfl | hy
    exacts [.inl ⟨0, hd₀⟩, .inr hy]
  have hmeet : range d ∩ {y₀}ᶜ = d '' {0}ᶜ := by
    rw [image_compl_eq_range_sdiff_image hd.injective, image_singleton, hd₀, sdiff_eq]
  have hi : IsPathConnected (range d ∩ {y₀}ᶜ) := by
    rw [hmeet]
    exact (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (0 : ℂ)).image hd.continuous
  obtain ⟨a, ha⟩ := hU.nonempty
  refine Canon.simplyConnectedSpace_of_union hd.isOpen_range hVo hcov hplane
    (hrange ▸ hU.image f.continuous) hi (hrange ▸ mem_image_of_mem f ha) fun γ hγ => ?_
  let e := hf.isEmbedding.toHomeomorph
  let lift : unitInterval → U := fun t =>
    e.symm ⟨γ t, hV.symm ▸ hγ (mem_range_self t)⟩
  have hlift : ∀ t, f (lift t) = γ t := fun t => congrArg Subtype.val (e.apply_symm_apply _)
  have hends : ∀ t, γ t = f a → (lift t : X) = a := fun t ht =>
    congrArg Subtype.val (hf.injective (a₁ := lift t) (a₂ := ⟨a, ha⟩) ((hlift t).trans ht))
  let δ : Path a a :=
    { toFun := fun t => lift t
      continuous_toFun := continuous_subtype_val.comp
        (e.symm.continuous.comp (γ.continuous.subtype_mk _))
      source' := hends 0 γ.source
      target' := hends 1 γ.target }
  have hδ : δ.map f.continuous = γ := Path.ext (funext hlift)
  exact hδ ▸ hkill a δ

end HomologyTheories
