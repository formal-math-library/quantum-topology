/-
Products of covering maps.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Products of covering maps

The product `Prod.map f g : E × E' → X × X'` of two covering maps is a covering map
(`IsCoveringMap.prodMap`): over the product of two evenly covered open sets, with fibres `I`
and `J`, it is the trivial covering with fibre `I × J` (`IsEvenlyCovered.prodMap`).  The
identity is a covering map (`IsCoveringMap.id`), so the product of a covering map with an
identity map is one.
-/

open Topology

variable {E X E' X' I J : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace E']
  [TopologicalSpace X'] [TopologicalSpace I] [TopologicalSpace J] {f : E → X} {g : E' → X'}

/-- If `x` is evenly covered by `f` with fibre `I` and `y` is evenly covered by `g` with fibre
`J`, then `(x, y)` is evenly covered by `Prod.map f g` with fibre `I × J`. -/
theorem IsEvenlyCovered.prodMap {x : X} {y : X'} (hf : IsEvenlyCovered f x I)
    (hg : IsEvenlyCovered g y J) : IsEvenlyCovered (Prod.map f g) (x, y) (I × J) := by
  obtain ⟨_, U, hxU, hU, hfU, Φ, hΦ⟩ := hf
  obtain ⟨_, V, hyV, hV, hgV, Ψ, hΨ⟩ := hg
  let Θ : ↥(Prod.map f g ⁻¹' U ×ˢ V) ≃ₜ ↥(U ×ˢ V) × (I × J) :=
    (Homeomorph.Set.prod (f ⁻¹' U) (g ⁻¹' V)).trans <|
      (Φ.prodCongr Ψ).trans <|
        (Homeomorph.prodProdProdComm ↥U I ↥V J).trans <|
          (Homeomorph.Set.prod U V).symm.prodCongr (Homeomorph.refl (I × J))
  exact ⟨inferInstance, U ×ˢ V, Set.mk_mem_prod hxU hyV, hU.prod hV, hfU.prod hgV, Θ,
    fun e => Prod.ext (hΦ ⟨e.1.1, e.2.1⟩) (hΨ ⟨e.1.2, e.2.2⟩)⟩

/-- The product of two covering maps is a covering map. -/
theorem IsCoveringMap.prodMap (hf : IsCoveringMap f) (hg : IsCoveringMap g) :
    IsCoveringMap (Prod.map f g) :=
  fun z => ((hf z.1).prodMap (hg z.2)).to_isEvenlyCovered_preimage

/-- The identity map is a covering map. -/
protected theorem IsCoveringMap.id : IsCoveringMap (id : X → X) := fun _ =>
  IsEvenlyCovered.to_isEvenlyCovered_preimage (I := PUnit.{1})
    ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
      ((Homeomorph.prodPUnit ↥(Set.univ : Set X)).symm :
        ↥(id ⁻¹' (Set.univ : Set X)) ≃ₜ ↥(Set.univ : Set X) × PUnit.{1}), fun _ => rfl⟩
