import Canon.Export.Skein.CharacterFixingSkeinMap.Statements
import Canon.Bridge.Proofs.Export.Skein.CharacterFixingMap

/-!
# Maps fixing the characters of a closed surface: proof

The skein algebra at `A = -1` is separated by the traces of representations, and a map that
fixes the characters keeps the traces.
-/

open scoped Manifold ContDiff MatrixGroups

universe u

namespace Export

/- The imports of this file bring in an equal manifold structure of the line which would be found
before that of the statements file; the priority restores its choice. -/
attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- Let `S` be a closed connected oriented smooth surface, `f` a smooth injective
orientation-preserving map of `S` to itself, `x` a point and `p` a path from `f x` to `x`.  If
`f_*` followed by the change of base point along `p` keeps the trace of every representation of
the fundamental group at `x` in `SL(2, ℂ)`, then the map that `f` induces on the Kauffman bracket
skein algebra of `S` over `ℂ` at `A = -1` is the identity.

Route: the older theorem `Canon.SkeinAlgebra.map_eq_self_of_fixesCharacters`, whose proof
`Export.Skein.map_eq_self_of_trace_eq` repeats for a surface in any universe.  Traces of a skein
and of its image agree by `Canon.Skein.traceHom_mk`; the character ring is reduced by
`Canon.CharacterVariety.Relator.isReduced_characterRing_of_surfaceGroup` and
`Canon.SurfaceCells.isFreeGroup_or_surfaceGroup`; traces then detect skeins by
`Canon.SkeinAlgebra.exists_traceHom_ne_zero`, which rests on Bullock's isomorphism; the two skein
algebras are compared by
`QuantumRep.AsymptoticFaithfulness.map_eq_self_of_inducedMap_eq_self`. -/
theorem skeinMap_eq_id_of_fixes_characters_proved {S : Type u} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (f : C(S, S))
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hinj : Function.Injective f) (ho : o.Preserves o f)
    (x : S) (p : Path (f x) x)
    (h : ∀ (ρ : FundamentalGroup S x →* SL(2, ℂ)) (γ : FundamentalGroup S x),
      Matrix.trace (ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map f x γ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.trace (ρ γ : Matrix (Fin 2) (Fin 2) ℂ)) :
    Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) ℂ
      (-1 : ℂˣ) (Prod.map f id) = LinearMap.id :=
  LinearMap.ext fun y => Export.Skein.map_eq_self_of_trace_eq o hf hinj ho p h y

end Export
