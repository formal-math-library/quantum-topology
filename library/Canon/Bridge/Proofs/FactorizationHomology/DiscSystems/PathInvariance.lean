/-
The laws of operations on values over a system of discs are kept along paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Pullback
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Laws along paths of families

The paths of families of a system form a system, and its two evaluations at the ends are compared
by transport.  So a law which holds at a family holds at every family joined to it.

## Main definitions

* `DiscSystem.paths`: the system of paths.
* `DiscSystem.Ops.endsComparison`: the comparison of the two evaluations.

## Main results

* `DiscSystem.Ops.LawsOn.of_joined`: laws are kept along paths.
-/

open CategoryTheory MonoidalCategory Canon DiscConfiguration
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe uY uA vA uE vE

variable (S : DiscSystem.{uY})

/-- The paths of families, with the smaller discs inside them taken at each time. -/
@[reducible]
def paths : DiscSystem.{uY} where
  Y r := C(I, S.Y r)
  pre c := ⟨fun γ => (S.pre c).comp γ, ContinuousMap.continuous_postcomp _⟩
  pre_pre c d γ := ContinuousMap.ext fun t => S.pre_pre c d (γ t)
  pre_one γ := ContinuousMap.ext fun t => S.pre_one (γ t)
  continuous_pre := ContinuousMap.continuous_of_continuous_uncurry _
    (S.continuous_pre.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

/-- The family at a time. -/
def evalMap (t : I) : Map S.paths S where
  toMap _ := ⟨fun γ => γ t, continuous_eval_const t⟩
  toMap_pre _ _ := rfl

/-- The evaluations at the two ends are homotopic. -/
def endsHomotopy (r : ℕ) :
    ContinuousMap.Homotopy ((S.evalMap 0).toMap r) ((S.evalMap 1).toMap r) where
  toFun p := p.2 p.1
  continuous_toFun := continuous_eval.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left _ := rfl
  map_one_left _ := rfl

variable {S} {A : Type uA} [Category.{vA} A] {E : Type uE} [Category.{vE} E]

/-- Transport from the start of a path of families to its end. -/
def Value.endsTransport (V : Value S A E) (r : ℕ) :
    V.pullback (S.evalMap 0) r ≅ V.pullback (S.evalMap 1) r :=
  Functor.isoWhiskerRight (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso
    (S.endsHomotopy r))) (V r)

/-- Smaller discs carry the path of a path of families to the path of the smaller discs. -/
theorem preFunctor_map_endsHomotopy {s r : ℕ} (c : DiscConfiguration s r) (γ : S.paths.Y r) :
    (S.preFunctor c).map (X := ⟨γ 0⟩) (Y := ⟨γ 1⟩)
        (Path.Homotopic.Quotient.mk ((S.endsHomotopy r).evalAt γ)) =
      Path.Homotopic.Quotient.mk ((S.endsHomotopy s).evalAt (S.paths.pre c γ)) :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

variable [MonoidalCategory A] {V : Value S A E}

/-- The operations at the starts of paths correspond to those at their ends. -/
def Ops.endsComparison (O : Ops V) :
    Comparison (O.pullback (S.evalMap 0)) O (S.evalMap 1) (𝟭 E) where
  app r := NatIso.ofComponents (fun x => NatIso.ofComponents (fun _ => Iso.refl _)
    fun f => (Category.comp_id _).trans (Category.id_comp _).symm) (fun f => by
      ext X
      exact (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫ Value.endsTransport V r
  relabel_comm {r} τ γ X := by
    have h := congr_app ((O.relabel τ).hom.naturality (X := ⟨γ 0⟩) (Y := ⟨γ 1⟩)
      (Path.Homotopic.Quotient.mk ((S.endsHomotopy r).evalAt γ))) X
    rw [Functor.comp_map, preFunctor_map_endsHomotopy] at h
    simp [Ops.pullback, Ops.relabelAt, Map.preIso, Value.endsTransport, Value.cast, eqToHom_map,
      eqToHom_app, FundamentalGroupoidFunctor.homotopicMapsNatIso]
    exact ((congrArg (· ≫ _) (Category.id_comp _)).trans h.symm).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  fuse_comm {r} γ X := by
    have h := congr_app ((O.fuse r).hom.naturality (X := ⟨γ 0⟩) (Y := ⟨γ 1⟩)
      (Path.Homotopic.Quotient.mk ((S.endsHomotopy (r + 1)).evalAt γ))) X
    rw [Functor.comp_map, preFunctor_map_endsHomotopy] at h
    simp [Ops.pullback, Ops.fuseAt, Map.preIso, Value.endsTransport, Value.cast, eqToHom_map,
      eqToHom_app, FundamentalGroupoidFunctor.homotopicMapsNatIso]
    exact ((congrArg (· ≫ _) (Category.id_comp _)).trans h.symm).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  unit_comm {r} γ X := by
    have h := congr_app ((O.unit r).hom.naturality (X := ⟨γ 0⟩) (Y := ⟨γ 1⟩)
      (Path.Homotopic.Quotient.mk ((S.endsHomotopy (r + 1)).evalAt γ))) X
    rw [Functor.comp_map, preFunctor_map_endsHomotopy] at h
    simp [Ops.pullback, Ops.unitAt, Map.preIso, Value.endsTransport, Value.cast, eqToHom_map,
      eqToHom_app, FundamentalGroupoidFunctor.homotopicMapsNatIso]
    exact ((congrArg (· ≫ _) (Category.id_comp _)).trans h.symm).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm)

variable [BraidedCategory A] [BalancedBraided A]

/-- Laws at families hold at the families joined to them. -/
theorem Ops.LawsOn.of_joined {O : Ops V} {P : ∀ r, Set (S.Y r)} (h : O.LawsOn P) :
    O.LawsOn fun r => {e | ∃ x ∈ P r, Joined x e} :=
  (O.endsComparison.lawsOn_image
    ((O.pullbackComparison (S.evalMap 0)).lawsOn_preimage h)).mono fun r _ ⟨_, hx, ⟨p⟩⟩ =>
      ⟨p.toContinuousMap, (show p 0 ∈ P r from p.source.symm ▸ hx), p.target⟩

end FactorizationHomology.Bridge.DiscSystem

end
