/-
Two lifts of one class of simple multicurves.
-/
import Canon.Bridge.Proofs.Export.Skein.ClassLift
import Canon.Lemmas.Export.Skein.CurveStack.Homotopic

/-!
# Two lifts of one class of simple multicurves

The classes in Muller's skein algebra of two tangles over homotopic simple multicurves differ by a
power of the square root of the parameter: the two multicurves carry isotopic tangles.

## Main results

* `Export.IsClassLift.exists_mk_eq_smul_mk`: two lifts of one class.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

open _root_.Skein _root_.Skein.HomotopicMulticurves CurveStack

/-- **Two lifts of one class of simple multicurves** have classes that differ by a power of the
square root of the parameter. -/
theorem IsClassLift.exists_mk_eq_smul_mk {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}
    {T T' : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ} {x : SimpleMulticurveClass (𝓡∂ 2) (U : Set S)ᶜ}
    (h : IsClassLift T x) (h' : IsClassLift T' x) (o : Manifold.Orientation (𝓡∂ 2) S)
    (hfin : (U : Set S)ᶜ.Finite) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) {k : Type*} [CommRing k]
    (v : kˣ) : ∃ z : ℤ, MullerSkein.mk o (U : Set S)ᶜ k (v ^ 2) T =
      ((v ^ z : kˣ) : k) • MullerSkein.mk o (U : Set S)ᶜ k (v ^ 2) T' := by
  obtain ⟨n, D, hs, hT, hx⟩ := h
  obtain ⟨n', D', hs', hT', hx'⟩ := h'
  obtain ⟨e, he⟩ := exists_equiv_homotopic (homotopicMulticurves_of_mk_eq (hx.trans hx'.symm))
  obtain rfl : n = n' := by simpa using Fintype.card_congr e
  have hmap : Finset.univ.val.map (fun i => D' (e i)) = Finset.univ.val.map D' :=
    (Multiset.map_map D' e _).symm.trans (congrArg _ (Multiset.map_univ_val_equiv e))
  -- the second tangle over the curves in the order of the first
  have hT₁ : IsSimpleDiagramTangle T' (fun i => (D' (e i)).loop) fun i => (D' (e i)).toFun := by
    obtain ⟨⟨c, hc, -, ht⟩, η, r, hr, hη, hset⟩ := hT'
    obtain rfl : c = D' := funext fun i => Subtype.ext (Prod.ext (hc i).1 (hc i).2)
    exact ⟨⟨fun i => c (e i), fun i => ⟨rfl, rfl⟩, by rwa [hmap], fun i => ht (e i)⟩,
      fun i => η (e i), r, hr, fun i => hη (e i), hset.trans (e.surjective.iUnion_comp _).symm⟩
  obtain ⟨c, hl, hf, hD⟩ := hT.exists_curves
  obtain rfl : c = D := funext fun i =>
    Subtype.ext (Prod.ext (congrFun hl i).symm (congrFun hf i).symm)
  obtain ⟨c', hl', hf', hD'⟩ := hT₁.exists_curves
  obtain rfl : c' = fun i => D' (e i) := funext fun i =>
    Subtype.ext (Prod.ext (congrFun hl' i).symm (congrFun hf' i).symm)
  obtain ⟨T₀, T₁, η, η', r, hr, hη, hs₀, hs₁, hmk⟩ := hD.exists_isotopic hD' he o hfin hb
  have h₀ : IsSimpleDiagramTangle T₀ (fun i => (c i).loop) fun i => (c i).toFun :=
    ⟨⟨c, fun i => ⟨rfl, rfl⟩, hD.simple, hD.transverse⟩, η, r, hr,
      fun i => ⟨(hη i).1.1.contDiffOn, (hη i).1.2⟩, hs₀⟩
  have h₁ : IsSimpleDiagramTangle T₁ (fun i => (D' (e i)).loop) fun i => (D' (e i)).toFun :=
    ⟨⟨fun i => D' (e i), fun i => ⟨rfl, rfl⟩, hD'.simple, hD'.transverse⟩, η', r, hr,
      fun i => ⟨(hη i).2.1.contDiffOn, (hη i).2.2⟩, hs₁⟩
  obtain ⟨z, hz⟩ := hT.exists_mk_eq_smul_mk h₀ o hfin hb v
  obtain ⟨z', hz'⟩ := h₁.exists_mk_eq_smul_mk hT₁ o hfin hb v
  have h2 : MullerSkein.mk o (U : Set S)ᶜ k (v ^ 2) T₀ =
      MullerSkein.mk o (U : Set S)ᶜ k (v ^ 2) T₁ :=
    congrArg (fun y => Submodule.Quotient.mk (Finsupp.single y 1)) hmk
  exact ⟨z + z', by rw [hz, h2, hz', smul_smul, ← Units.val_mul, ← zpow_add]⟩

end Export

end
