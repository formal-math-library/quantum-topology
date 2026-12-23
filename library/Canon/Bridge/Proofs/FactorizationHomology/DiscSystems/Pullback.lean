/-
Values on a system of discs pulled back along a map of systems.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Transfer

/-!
# Pulling back along maps of systems

Values and operations on a system pull back along a map of systems, and the pulled back ones are
compared with the given ones over the map.

## Main definitions

* `DiscSystem.Ops.pullback`: the pulled back operations.
* `DiscSystem.Ops.pullbackComparison`: their comparison with the given ones.
-/

open CategoryTheory MonoidalCategory Canon DiscConfiguration

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe uY uZ uA vA uE vE

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  {E : Type uE} [Category.{vE} E] (φ : Map S T)

theorem Map.preFunctor_comp {s r : ℕ} (c : DiscConfiguration s r) :
    S.preFunctor c ⋙ FundamentalGroupoid.map (φ.toMap s) =
      FundamentalGroupoid.map (φ.toMap r) ⋙ T.preFunctor c := by
  have h : (φ.toMap s).comp (S.pre c) = (T.pre c).comp (φ.toMap r) :=
    ContinuousMap.ext fun y => φ.toMap_pre c y
  exact (FundamentalGroupoid.map_comp _ _).symm.trans
    ((congrArg FundamentalGroupoid.map h).trans (FundamentalGroupoid.map_comp _ _))

/-- A map of systems commutes with smaller discs on paths of families. -/
def Map.preIso {s r : ℕ} (c : DiscConfiguration s r) :
    S.preFunctor c ⋙ FundamentalGroupoid.map (φ.toMap s) ≅
      FundamentalGroupoid.map (φ.toMap r) ⋙ T.preFunctor c :=
  eqToIso (φ.preFunctor_comp c)

/-- The values pulled back along a map of systems. -/
abbrev Value.pullback (V : Value T A E) : Value S A E :=
  fun r => FundamentalGroupoid.map (φ.toMap r) ⋙ V r

variable [MonoidalCategory A] {V : Value T A E}

/-- The operations pulled back along a map of systems. -/
def Ops.pullback (O : Ops V) : Ops (V.pullback φ) where
  relabel {r} τ :=
    Functor.isoWhiskerRight (φ.preIso (DiscConfiguration.relabel τ))
        (V r ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ)) ≪≫
      Functor.isoWhiskerLeft (FundamentalGroupoid.map (φ.toMap r)) (O.relabel τ)
  fuse r :=
    Functor.isoWhiskerRight (φ.preIso (pair r)) (V (r + 2)) ≪≫
      Functor.isoWhiskerLeft (FundamentalGroupoid.map (φ.toMap (r + 1))) (O.fuse r)
  unit r :=
    Functor.isoWhiskerRight (φ.preIso (drop r)) (V r) ≪≫
      Functor.isoWhiskerLeft (FundamentalGroupoid.map (φ.toMap (r + 1))) (O.unit r)

/-- The pulled back operations correspond to the given ones. -/
def Ops.pullbackComparison (O : Ops V) : Comparison (O.pullback φ) O φ (𝟭 E) where
  app r := NatIso.ofComponents (fun x => NatIso.ofComponents (fun _ => Iso.refl _)
    fun f => (Category.comp_id _).trans (Category.id_comp _).symm) fun f => by
      ext X
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  relabel_comm τ e X := by
    simp [Ops.pullback, Ops.relabelAt, Map.preIso, Value.cast, eqToHom_map, eqToHom_app]
    exact Category.comp_id _
  fuse_comm e X := by
    simp [Ops.pullback, Ops.fuseAt, Map.preIso, Value.cast, eqToHom_map, eqToHom_app]
    exact Category.comp_id _
  unit_comm e X := by
    simp [Ops.pullback, Ops.unitAt, Map.preIso, Value.cast, eqToHom_map, eqToHom_app]
    exact Category.comp_id _

end FactorizationHomology.Bridge.DiscSystem

end
