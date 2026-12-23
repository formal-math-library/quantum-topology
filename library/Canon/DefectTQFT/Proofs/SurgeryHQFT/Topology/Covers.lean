/-
Homeomorphisms between two coverings of a compact space that differ on one piece.
-/
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Coverings that differ on one piece

Two embeddings of a compact space that cover, with one closed set, a compact Hausdorff space and
are joined by maps that stay where the first meets that set differ by a homeomorphism homotopic to
the identity relative to the set.

## Main results

* `DefectTQFT.exists_homeomorph_of_covers`: the homeomorphism and the homotopy.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace DefectTQFT

/-- Two injective maps `g` and `f` of a compact space, each covering `W` together with the closed
set `O` and joined by a family `R` that does not move the points that `g` sends into `O`, differ
by a homeomorphism homotopic to the identity relative to `O`. -/
theorem exists_homeomorph_of_covers {W K : Type*} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [TopologicalSpace K] [CompactSpace K] (f g : C(K, W)) (R : C(I × K, W))
    (hR0 : ∀ y, R (0, y) = g y) (hR1 : ∀ y, R (1, y) = f y) (hf : Injective f) (hg : Injective g)
    {O : Set W} (hO : IsClosed O) (hfc : range f ∪ O = univ) (hgc : range g ∪ O = univ)
    (hfix : ∀ y, g y ∈ O → ∀ t, R (t, y) = g y) (hfO : ∀ y, f y ∈ O → g y ∈ O) :
    ∃ (e : W ≃ₜ W) (H : (ContinuousMap.id W).Homotopy (e : C(W, W))),
      (∀ y, e (g y) = f y) ∧ (∀ x ∈ O, e x = x) ∧ ∀ x ∈ O, ∀ t, H (t, x) = x := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 hO.isCompact
  let π : C(I × (K ⊕ O), I × W) := ⟨fun z => (z.1, Sum.elim g Subtype.val z.2),
    continuous_fst.prodMk ((g.continuous.sumElim continuous_subtype_val).comp continuous_snd)⟩
  have hπs : Surjective π := fun ⟨t, x⟩ => by
    rcases hgc.symm ▸ mem_univ x with ⟨y, rfl⟩ | hx
    · exact ⟨(t, Sum.inl y), rfl⟩
    · exact ⟨(t, Sum.inr ⟨x, hx⟩), rfl⟩
  have hπ : IsQuotientMap π := IsQuotientMap.of_surjective_continuous hπs π.continuous
  let h₀ : C(I × K ⊕ I × O, W) := ⟨Sum.elim R fun z => z.2.1,
    R.continuous.sumElim (continuous_subtype_val.comp continuous_snd)⟩
  let h : C(I × (K ⊕ O), W) :=
    h₀.comp ⟨Homeomorph.prodSumDistrib, Homeomorph.prodSumDistrib.continuous⟩
  have hh : FactorsThrough h π := by
    rintro ⟨t, a⟩ ⟨t', b⟩ he
    obtain rfl : t = t' := congrArg Prod.fst he
    have e : Sum.elim g Subtype.val a = Sum.elim g Subtype.val b := congrArg Prod.snd he
    rcases a with y | o <;> rcases b with y' | o'
    · exact congrArg (fun y => R (t, y)) (hg e)
    · have e' : g y = o' := e
      exact (hfix y (e' ▸ o'.2) t).trans e'
    · have e' : (o : W) = g y' := e
      exact e'.trans (hfix y' (e' ▸ o.2) t).symm
    · exact e
  obtain ⟨H, hH⟩ : ∃ H : C(I × W, W), ∀ z, H (π z) = h z :=
    ⟨hπ.lift h hh, fun z => DFunLike.congr_fun (hπ.lift_comp h hh) z⟩
  have hHg : ∀ t y, H (t, g y) = R (t, y) := fun t y => hH (t, Sum.inl y)
  have hHO : ∀ x ∈ O, ∀ t, H (t, x) = x := fun x hx t => hH (t, Sum.inr ⟨x, hx⟩)
  let e₁ : C(W, W) := H.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have he₁ : ∀ x, e₁ x = H (1, x) := fun _ => rfl
  have hcases : ∀ x, (∃ y, g y = x) ∨ x ∈ O := fun x => (Set.eq_univ_iff_forall.1 hgc x :)
  have hinj : Injective e₁ := by
    intro x x' e
    rw [he₁, he₁] at e
    rcases hcases x with ⟨y, rfl⟩ | hx <;> rcases hcases x' with ⟨y', rfl⟩ | hx'
    · rw [hHg, hHg, hR1, hR1] at e
      rw [hf e]
    · rw [hHg, hHO x' hx', hR1] at e
      have hy : f y = g y := (hR1 y).symm.trans (hfix y (hfO y (e.symm ▸ hx')) 1)
      exact hy.symm.trans e
    · rw [hHg, hHO x hx, hR1] at e
      have hy : f y' = g y' := (hR1 y').symm.trans (hfix y' (hfO y' (e ▸ hx)) 1)
      exact e.trans hy
    · rwa [hHO x hx, hHO x' hx'] at e
  have hsurj : Surjective e₁ := fun x => by
    rcases hfc.symm ▸ mem_univ x with ⟨y, rfl⟩ | hx
    · exact ⟨g y, ((he₁ _).trans (hHg 1 y)).trans (hR1 y)⟩
    · exact ⟨x, hHO x hx 1⟩
  let e : W ≃ₜ W :=
    e₁.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₁ ⟨hinj, hsurj⟩)
  refine ⟨e, { toContinuousMap := H, map_zero_left := fun x => ?_, map_one_left := fun x => rfl },
    fun y => ((he₁ _).trans (hHg 1 y)).trans (hR1 y), fun x hx => hHO x hx 1, hHO⟩
  rcases hcases x with ⟨y, rfl⟩ | hx
  · exact (hHg 0 y).trans (hR0 y)
  · exact hHO x hx 0

end DefectTQFT

end
