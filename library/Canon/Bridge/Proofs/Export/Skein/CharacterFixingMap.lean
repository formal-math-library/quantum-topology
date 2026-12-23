/-
Maps of a closed surface that fix the characters of the fundamental group, on the skein algebra
at `A = -1`.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Involution
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Moved

/-!
# Character-fixing maps on the skein algebra

The result of the older part of the library that a self-map of a closed connected oriented surface which
fixes every `SL(2, ℂ)` trace of the fundamental group fixes the skein algebra at `A = -1`, read
on the skein module of `S × ℝ`.

## Main results

* `Export.Skein.map_eq_self_of_trace_eq`
-/

open Function
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Export.Skein

/-- A smooth injective orientation-preserving self-map of a closed connected oriented surface
whose action on the fundamental group, read back along a path, keeps the trace of every
representation in `SL(2, ℂ)`, induces the identity on the skein algebra at `A = -1`.  The proof
of the older part of the library is repeated for a surface in any universe: the traces of a skein and of its
image agree, and the traces detect skeins since the character ring is reduced. -/
theorem map_eq_self_of_trace_eq {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S)
    {f : S → S} (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f) (ho : o.Preserves o f)
    {x : S} (p : Path (f x) x)
    (h : ∀ (ρ : FundamentalGroup S x →* SL(2, ℂ)) (γ : FundamentalGroup S x),
      Matrix.trace (ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map ⟨f, hf.continuous⟩ x γ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.trace (ρ γ : Matrix (Fin 2) (Fin 2) ℂ))
    (y : _root_.Skein.SkeinModule (_root_.Skein.thickenedOrientation o) ℂ (-1)) :
    _root_.Skein.SkeinModule.map (_root_.Skein.thickenedOrientation o)
      (_root_.Skein.thickenedOrientation o) ℂ (-1) (Prod.map f id) y = y := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : LocallyPathConnectedSpace S := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2)
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := Canon.CharacterVariety.Relator.isReduced_characterRing_of_surfaceGroup
    (Canon.SurfaceCells.isFreeGroup_or_surfaceGroup (𝓡 2) hE x)
  have ho' := (o.preserves_toOther_iff o f).2 ho
  refine QuantumRep.AsymptoticFaithfulness.map_eq_self_of_inducedMap_eq_self
    (_root_.Skein.OtherBridge.skeinModuleEquiv (_root_.Skein.thickenedOrientation o)
      (_root_.Skein.OtherBridge.finrank_thickening hE) ℂ (-1)).toLinearMap
    (_root_.Skein.OtherBridge.skeinModuleEquiv_mk _ _ _ _) hf hinj ho' (fun v => ?_) y
  have htr : ∀ (ρ : FundamentalGroup S x →* SL(2, ℂ)) v,
      Canon.Skein.traceHom ρ o.toOther (Canon.SkeinAlgebra.inducedMap ℂ (-1) hf hinj ho' v) =
        Canon.Skein.traceHom ρ o.toOther v := by
    intro ρ v
    induction v using Canon.SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hmk r L =>
      have hg : ∀ i, ∃ γ : FundamentalGroup S x,
          Canon.LoopRepresents (fun t => (L.curve i t).1) γ := fun i =>
        Canon.Skein.exists_loopRepresents
          ((Canon.Skein.thickeningProjection S).comp (Canon.Skein.curveMap L i))
          ((Canon.Skein.isCircuit_curveMap L i).periodic.comp Prod.fst) x
      choose γ hγ using hg
      have hγ' : ∀ i, Canon.LoopRepresents
          (fun t => ((L.map (Canon.Skein.contMDiff_thicken hf) (hinj.prodMap injective_id)
            (Canon.Skein.isOrientationPreserving_thicken hf ho').injective_mfderiv).curve i t).1)
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
            (FundamentalGroup.map ⟨f, hf.continuous⟩ x) (γ i)) := fun i => by
        have h' := (Canon.Skein.TwicePuncturedDisc.loopRepresents_map ⟨f, hf.continuous⟩ rfl
          (hγ i)).mulEquivOfPath p
        rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h'
        exact h'
      rw [map_smul, map_smul, map_smul, Canon.SkeinAlgebra.inducedMap_mk,
        Canon.Skein.traceHom_mk ρ _ _ _ hγ', Canon.Skein.traceHom_mk ρ _ L γ hγ]
      exact congrArg (r • ·) (Finset.prod_congr rfl fun i _ => congrArg Neg.neg (h ρ (γ i)))
  by_contra hne
  obtain ⟨ρ, hρ⟩ := Canon.SkeinAlgebra.exists_traceHom_ne_zero hE o.toOther x (sub_ne_zero.2 hne)
  exact hρ (by rw [map_sub, htr, sub_self])

end Export.Skein
