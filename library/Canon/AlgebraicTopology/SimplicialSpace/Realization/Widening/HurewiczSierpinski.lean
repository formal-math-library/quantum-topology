import Canon.AlgebraicTopology.SimplicialSpace.Realization
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Order

namespace SimplicialSpaceWidening

open CategoryTheory Opposite Simplicial unitInterval

/-- The simplicial space `n ↦ Bool^{n+1} × S` (`S` the Sierpinski space `Prop`): a simplicial
operator reindexes the `Bool` coordinates and fixes the `S` coordinate. -/
def hurewiczTotal : SimplicialObject TopCat.{0} where
  obj n := TopCat.of ((Fin (n.unop.len + 1) → Bool) × Prop)
  map θ := TopCat.ofHom ⟨fun x ↦ (x.1 ∘ θ.unop.toOrderHom, x.2), by fun_prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection `Bool^{n+1} × S → S` onto the constant simplicial space at `S`. -/
def hurewiczProj : hurewiczTotal ⟶ (SimplicialObject.const TopCat.{0}).obj (TopCat.of Prop) where
  app _ := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  naturality _ _ _ := rfl

/-- The lifting function `λ((d, s), f) = (d, f(·))` of the projection `D × S → S`: it keeps the
coordinate `d` and follows the path `f` in the coordinate `s`. -/
def sndLift (D : Type) [TopologicalSpace D] :
    ContinuousMap.LiftingFunction (⟨Prod.snd, continuous_snd⟩ : C(D × Prop, Prop)) where
  lift := ContinuousMap.curry ⟨fun r ↦ (r.1.1.1.1, r.1.1.2 r.2),
    (continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
      (continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
        continuous_fst)).prodMk continuous_snd))⟩
  lift_zero ef := Prod.ext rfl ef.2.symm
  comp_lift _ := rfl

/-- The projection `(n ↦ Bool^{n+1} × S) ⟶ const S` is a simplicial Hurewicz fibration, with
`sndLift` in every degree and `H` the constant homotopy at `e ↦ λ(e, γ(gf))(1) = (e₁, z)`.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem isSimplicialHurewiczFibration_hurewiczProj :
    SimplicialObject.IsSimplicialHurewiczFibration hurewiczProj := by
  refine ⟨⟨fun i ↦ sndLift (Fin (i + 1) → Bool), fun _ _ _ _ _ ↦ rfl⟩, fun {q x y z} f g ↦
    ⟨⟨fun {i} γ ↦ ⟨fun r ↦ ⟨((Prod.fst (α := Fin (i + 1) → Bool) (β := Prop) r.2.1), z), rfl⟩, ?_⟩,
      fun _ _ _ _ _ ↦ rfl⟩, fun γ e ↦ ⟨Subtype.ext (Prod.ext rfl g.target.symm),
        Subtype.ext (Prod.ext rfl (f.trans g).target.symm)⟩⟩⟩
  have hc : Continuous fun w : (Fin (i + 1) → Bool) × Prop ↦ (w.1, (z : Prop)) :=
    continuous_fst.prodMk continuous_const
  exact Continuous.subtype_mk (hc.comp ((continuous_subtype_val (p := fun w ↦ w ∈
    (hurewiczProj.app (op ⦋i⦌)).hom ⁻¹' {x})).comp continuous_snd)) _

/-- Level `0` of the base, the Sierpinski space, is not compactly generated weak Hausdorff: the
image `{True}` of the one-point compact Hausdorff space is not closed (its complement `{False}`
is not open).
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem not_cgwh_hurewiczBase_zero :
    ¬ (UCompactlyGeneratedSpace.{0}
        (((SimplicialObject.const TopCat.{0}).obj (TopCat.of Prop)) _⦋0⦌) ∧
      ∀ (K : CompHaus.{0})
        (f : C(K, ((SimplicialObject.const TopCat.{0}).obj (TopCat.of Prop)) _⦋0⦌)),
        IsClosed (Set.range f)) := by
  rintro ⟨-, h⟩
  have hc := h (CompHaus.of PUnit.{1}) (ContinuousMap.const _ True)
  have hrange : Set.range (ContinuousMap.const (CompHaus.of PUnit.{1})
      (show ((SimplicialObject.const TopCat.{0}).obj (TopCat.of Prop)) _⦋0⦌ from True)) =
        ({True} : Set Prop) := by
    ext t
    simp only [Set.mem_range, ContinuousMap.const_apply, exists_const, Set.mem_singleton_iff]
    exact eq_comm
  have hT : IsClosed ({True} : Set Prop) := hrange ▸ hc
  have hmem : ({True} : Set Prop)ᶜ ∈ nhds False := hT.isOpen_compl.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at hmem
  exact (hmem ▸ Set.mem_univ True : True ∈ ({True} : Set Prop)ᶜ) rfl

end SimplicialSpaceWidening
