import Canon.InfinityCat.PowerFunctor
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechSplit
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.DiscreteCoconeLifting
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.Slice

/-!
# Coproducts of one vertex as initial tuples

The slice under a constant diagram on a finite nonempty discrete shape is the fibre power of the
slice under its value.  So a colimit cocone of copies of a vertex gives a strongly initial tuple.

## Main results

* `DerivedGeometry.isStronglyInitial_tuple_of_isColimitCocone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

variable {L : SSet.{u}}

/-- The discrete shape of the positions of a simplex. -/
abbrev positions (n : SimplexCategory) : SSet.{u} :=
  nerve (Discrete (ULift.{u} (Fin (n.len + 1))))

/-- A position, as a map from the point. -/
noncomputable abbrev position (n : SimplexCategory) (a : Fin (n.len + 1)) :
    Δ[0] ⟶ positions.{u} n :=
  SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up a)))

variable {n : SimplexCategory} {p : positions.{u} n ⟶ L} {s : L _⦋0⦌} (hp : p = SSet.const s)

/-- A constant diagram restricts at each position to the vertex. -/
theorem position_comp (hp : p = SSet.const s) (a : Fin (n.len + 1)) :
    position n a ≫ p = SSet.const s := by
  subst hp
  exact comp_const _ _

/-- The tuple of the restrictions to the positions. -/
noncomputable def sliceTuples :
    altSlice p ⟶ fibrePowerObj (altSlice.forget (SSet.const s : Δ[0] ⟶ L)) n where
  app m := ↾fun z ↦ ⟨((altSlice.forget p).app m z,
    fun a ↦ (altSlice.precompOf (position n a) (position_comp hp a)).app m z), fun _ ↦ rfl⟩
  naturality m l φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (Prod.ext ?_ (funext fun a ↦ ?_))
    · exact NatTrans.naturality_apply (altSlice.forget p) φ z
    · exact NatTrans.naturality_apply
        (altSlice.precompOf (position n a) (position_comp hp a)) φ z

/-- A component, through the position. -/
theorem incl_eq_position (Z : SSet.{u}) (a : Fin (n.len + 1)) :
    DiscreteShape.incl (ULift.up a) Z =
      lift (SSet.stdSimplex.isTerminalObj₀.from Z) (𝟙 Z) ≫ position n a ▷ Z :=
  rfl

/-- **The slice under a constant discrete diagram is a fibre power.** -/
instance isIso_sliceTuples : IsIso (sliceTuples hp) := by
  have : ∀ m, IsIso ((sliceTuples hp).app m) := fun m => (isIso_iff_bijective _).2
    ⟨fun z z' h => ?_, fun t => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · obtain ⟨⟨⟨G, v⟩, hG⟩, hv⟩ := z, congrArg (fun t => t.1.1) h
    obtain ⟨⟨G', v'⟩, hG'⟩ := z'
    obtain rfl : v = v' := yonedaEquiv.injective hv
    refine Subtype.ext (Prod.ext (DiscreteShape.cylinder_hom_ext fun i => ?_) rfl)
    have hi := congrArg (fun t => (t.1.2 i.down).1.1) h
    rw [show i = ULift.up i.down from rfl, incl_eq_position, comp_whiskerRight_assoc,
      comp_whiskerRight_assoc]
    exact congrArg (_ ≫ ·) hi
  · obtain ⟨G, hG⟩ := DiscreteShape.exists_desc fun i : ULift.{u} (Fin (n.len + 1)) =>
      lift (SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj m.unop)) (𝟙 _) ▷ Δ[1] ≫
        (t.1.2 i.down).1.1
    have hv : ∀ a, (t.1.2 a).1.2 = (yonedaEquiv (n := m.unop)).symm t.1.1 := fun a => by
      rw [← t.2 a]
      exact ((yonedaEquiv (n := m.unop)).symm_apply_apply _).symm
    refine ⟨⟨(G, (yonedaEquiv (n := m.unop)).symm t.1.1), ?_, ?_⟩, ?_⟩
    · refine DiscreteShape.hom_ext fun i => ?_
      rw [← ι₀_comp_assoc, hG, ι₀_comp_assoc, (t.1.2 i.down).2.1, hp]
      simp only [DiscreteShape.incl, comp_const]
    · refine DiscreteShape.hom_ext fun i => ?_
      rw [← ι₁_comp_assoc, hG, ι₁_comp_assoc, (t.1.2 i.down).2.2, hv]
      simp only [DiscreteShape.incl, lift_snd_assoc, Category.id_comp]
    · refine Subtype.ext (Prod.ext ((yonedaEquiv (n := m.unop)).apply_symm_apply _)
        (funext fun a => Subtype.ext (Prod.ext ?_ (hv a).symm)))
      change (position n a ▷ _) ▷ Δ[1] ≫ G = _
      have h := congrArg ((snd (Δ[0] : SSet.{u}) (stdSimplex.obj m.unop) ▷ Δ[1]) ≫ ·)
        (hG (ULift.up a))
      have e : snd (Δ[0] : SSet.{u}) (stdSimplex.obj m.unop) ≫
          lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) = 𝟙 _ :=
        CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp)
      simp only [incl_eq_position, ← comp_whiskerRight_assoc, reassoc_of% e] at h
      refine h.trans ?_
      erw [e, id_whiskerRight, Category.id_comp]

/-- A coproduct of copies of a vertex, as a tuple of objects under it, is strongly initial. -/
theorem isStronglyInitial_tuple_of_isColimitCocone {h : positions.{u} n ⊗ Δ[1] ⟶ L} {x : L _⦋0⦌}
    (hc : IsColimitCocone h x) (hp : ι₀ ≫ h = SSet.const s)
    (t : (fibrePowerObj (altSlice.forget (SSet.const s : Δ[0] ⟶ L)) n) _⦋0⦌) (htx : t.1.1 = x)
    (htG : ∀ a, (t.1.2 a).1.1 = position n a ▷ Δ[0] ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ h) :
    IsStronglyInitial t := by
  obtain ⟨hx, hi⟩ := hc
  have he : (sliceTuples hp).app _ (altSlice.coconeVertex h x hx) = t := by
    refine Subtype.ext (Prod.ext ?_ (funext fun a => ?_))
    · exact (yonedaEquiv_const x).trans htx.symm
    · refine Subtype.ext (Prod.ext (htG a).symm ?_)
      refine yonedaEquiv.injective ?_
      exact ((yonedaEquiv_const x).trans htx.symm).trans (t.2 a).symm
  exact he ▸ (isStronglyInitial_app_iff_of_isIso (sliceTuples hp) _).2 hi

end DerivedGeometry
