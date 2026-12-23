import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure.UnitObject
import Canon.Models.NatGammaTensor
import Canon.Models.FurtherNotions.UnitObject.Associative
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital.Trivial.Sanity
import Canon.AlgebraicTopology.SimplicialSet.Cone.Sanity

noncomputable section

namespace OperadUnitObjectSanity

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SSet

variable {C O : SSet.{0}}

/-- An edge, read as a diagram on `(Δ⁰)▷`, lies in the active part if it is active. -/
theorem range_le_activeSubcategory {r : C ⟶ finPointedNerve.{0}} {f : C _⦋1⦌}
    (hf : IsActiveOver r f) {A : SSet.{0}} (φ : A ⟶ Δ[1]) :
    Subcomplex.range (φ ≫ yonedaEquiv.symm f) ≤ activeSubcategory r := by
  rintro m _ ⟨x, rfl⟩
  have h := (OperadBasicSanity.mem_activeSubcategory_one_iff r f).2 hf
  have e : (φ ≫ yonedaEquiv.symm f).app m x = C.map (stdSimplex.objEquiv (φ.app m x)).op f := rfl
  rw [e]
  exact (activeSubcategory r).map _ h

/-- An edge out of an object over `⟨0⟩` is active. -/
theorem isActiveOver_of_source_zero {r : C ⟶ finPointedNerve.{0}} {f : C _⦋1⦌}
    (h : r.app _ (C.δ 1 f) = finStarVertex 0) : IsActiveOver r f := by
  rintro (_ | i) -
  · rfl
  · have hc : (r.app _ f).down.left = FinPointed.of 0 :=
      congrArg (fun a : finPointedNerve.{0} _⦋0⦌ => (a.down.obj 0 : FinPointed))
        ((δ_naturality_apply r 1 f).symm.trans h)
    obtain ⟨k, hk⟩ := i
    rw [hc] at hk
    exact (Nat.not_lt_zero k hk).elim

/-- Over itself, an ∞-operad has one unit object for each of its colours: every edge from an object
over `⟨0⟩` to an object over `⟨1⟩` exhibits its target as a unit object. -/
theorem isUnitEdge_id (pO : O ⟶ finPointedNerve.{0}) {f : O _⦋1⦌}
    (h0 : pO.app _ (O.δ 1 f) = finStarVertex 0) (h1 : pO.app _ (O.δ 0 f) = finStarVertex 1) :
    IsUnitEdge pO (𝟙 O) f := by
  obtain ⟨φ⟩ := ConeSanity.rightCone_stdSimplex_zero
  have ha : IsActiveOver (𝟙 O ≫ pO) f := isActiveOver_of_source_zero h0
  exact ⟨h0, h1, φ, Subcomplex.lift _ (range_le_activeSubcategory ha φ.hom), Subcomplex.lift_ι _ _,
    fun _ T _ => QuasiUnitalTrivialSanity.isWeakOperadicColimit_id pO _⟩

/-- Over itself, every edge of an ∞-operad out of an object over `⟨0⟩` exhibits its target as a unit
object. -/
theorem exhibitsUnitObject_id (pO : O ⟶ finPointedNerve.{0}) {f : O _⦋1⦌}
    (hf : pO.app _ (O.δ 1 f) = finStarVertex 0) : ExhibitsUnitObject pO (𝟙 O) f := by
  refine ⟨hf, fun s hs _ h1 => isUnitEdge_id pO ?_ ?_⟩
  · have e : O.δ 1 (O.δ 1 s) = O.δ 1 (O.δ 2 s) := δ_comp_δ_self_apply (i := 1) s
    rw [e, hs]
    exact hf
  · have e : O.δ 0 (O.δ 1 s) = O.δ 0 (O.δ 0 s) := (δ_comp_δ_self_apply (i := 0) s).symm
    rw [e]
    exact h1

/-- The commutative ∞-operad has unit objects over itself: the map `⟨0⟩ → X` for each `X`. -/
theorem hasUnitObjects_id : HasUnitObjects (𝟙 finPointedNerve.{0}) (𝟙 _) := fun X =>
  ⟨finStarEdge (FinPointed.ofPartial (fun i => i.elim0) : FinPointed.of 0 ⟶ X.down.obj 0),
    ULift.ext _ _ (ComposableArrows.ext₀ rfl),
    exhibitsUnitObject_id _ (ULift.ext _ _ (ComposableArrows.ext₀ rfl))⟩

/-- The one object `⟨1⟩` with its identity has no unit objects over `N(Fin∗)`: none of its edges
starts over `⟨0⟩`. -/
theorem not_hasUnitObjects_const :
    ¬ HasUnitObjects (𝟙 finPointedNerve.{0}) (const (finStarVertex 1) : Δ[0] ⟶ _) := by
  intro h
  obtain ⟨f, -, h0, -⟩ := h (finStarVertex 1)
  have := congrArg (fun a : finPointedNerve.{0} _⦋0⦌ => (a.down.obj 0 : FinPointed)) h0
  exact absurd this (by decide : (1 : ℕ) ≠ 0)

/-- No edge of the associative ∞-operad exhibits a unit object over the commutative one: slotted in
beside a second factor, the empty product does not tell `xy` from `yx`. -/
theorem not_isUnitEdge_assProj (f : assNerve.{0} _⦋1⦌) :
    ¬ IsUnitEdge (𝟙 finPointedNerve.{0}) assProj.{0} f := by
  intro h
  obtain ⟨m, n, f, rfl⟩ := SymmetricMonoidalBasicSanity.exists_eq_edge f
  obtain rfl : m = 0 :=
    congrArg (fun a : finPointedNerve.{0} _⦋0⦌ => (show ℕ from a.down.obj 0)) h.1
  obtain rfl : n = 1 :=
    congrArg (fun a : finPointedNerve.{0} _⦋0⦌ => (show ℕ from a.down.obj 0)) h.2.1
  obtain rfl : f = AdditionalLemmas.AssocUnit.emptyProduct := by
    refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
      (funext fun j => ?_)
    · rcases o with _ | i
      · exact f.toFinPointed.hom.map_point
      · exact i.elim0
    · exact List.eq_nil_iff_forall_not_mem.2 fun i => i.elim0
  exact AdditionalLemmas.AssocUnit.not_isUnitEdge_emptyProduct h

/-- No object of the associative ∞-operad over `⟨1⟩` is a unit object over the commutative one. -/
theorem not_exhibitsUnitObject_assProj {f : assNerve.{0} _⦋1⦌}
    (hf : assProj.{0}.app _ (assNerve.δ 0 f) = finStarVertex 1) :
    ¬ ExhibitsUnitObject (𝟙 finPointedNerve.{0}) assProj.{0} f := by
  intro h
  obtain ⟨m, n, f, rfl⟩ := SymmetricMonoidalBasicSanity.exists_eq_edge f
  obtain ⟨e2, e0, -⟩ := AdditionalLemmas.AssocUnit.δ_triangle f (𝟙 (show Assoc from n))
  refine not_isUnitEdge_assProj _ (h.2 _ e2 ?_ ?_)
  · rw [e0]
    exact AdditionalLemmas.AssocUnit.isInertOver_edge _ id fun _ => rfl
  · have e : assNerve.{0}.δ 0 (assEdge (𝟙 (show Assoc from n))) = assNerve.δ 0 (assEdge f) :=
      ULift.ext _ _ (ComposableArrows.ext₀ rfl)
    rw [e0, e]
    exact hf

/-- The associative ∞-operad has no unit objects over the commutative one. -/
theorem not_hasUnitObjects_assProj : ¬ HasUnitObjects (𝟙 finPointedNerve.{0}) assProj.{0} := by
  intro h
  obtain ⟨f, hf, h⟩ := h (finStarVertex 1)
  exact not_exhibitsUnitObject_assProj hf h

/-- In the natural numbers under addition, as a symmetric monoidal ∞-category, every edge from an
object over `⟨0⟩` to an object over `⟨1⟩` exhibits its target as a unit object. -/
theorem isUnitEdge_natProj {f : NatGammaTensor.natTotal _⦋1⦌}
    (h0 : NatGammaTensor.natProj.app _ (NatGammaTensor.natTotal.δ 1 f) = finStarVertex 0)
    (h1 : NatGammaTensor.natProj.app _ (NatGammaTensor.natTotal.δ 0 f) = finStarVertex 1) :
    IsUnitEdge (𝟙 finPointedNerve.{0}) NatGammaTensor.natProj f := by
  obtain ⟨φ⟩ := ConeSanity.rightCone_stdSimplex_zero
  have ha : IsActiveOver (NatGammaTensor.natProj ≫ 𝟙 _) f := isActiveOver_of_source_zero h0
  refine ⟨h0, h1, φ, Subcomplex.lift _ (range_le_activeSubcategory ha φ.hom), Subcomplex.lift_ι _ _,
    fun _ T _ => AdditionalLemmas.LeftCone.isWeakOperadicColimit_of_unique_lift
      (fun m G x hx => ?_) (fun m s t hst h => ?_) _⟩
  · have h : (x.down.obj 0).1 = G.down.obj 0 :=
      congrArg (fun y : finPointedNerve.{0} _⦋0⦌ => (y.down.obj 0 : FinPointed)) hx
    exact ⟨ULift.up (NatGammaTensor.liftSimplex G.down (x.down.obj 0) h),
      ULift.ext _ _ (ComposableArrows.ext₀ (NatGammaTensor.liftSimplex_obj_zero _ _ _)),
      ULift.ext _ _ (NatGammaTensor.liftSimplex_π _ _ _)⟩
  · exact ULift.ext _ _ (NatGammaTensor.simplex_eq _ _ (congrArg ULift.down hst)
      (congrArg (fun y : NatGammaTensor.natTotal _⦋0⦌ => y.down.obj 0) h))

/-- The unit object of the natural numbers under addition is `0`, and nothing else. -/
theorem exists_isUnitEdge_natProj_iff (a : ℕ) :
    (∃ f : NatGammaTensor.natTotal _⦋1⦌, IsUnitEdge (𝟙 finPointedNerve.{0}) NatGammaTensor.natProj f ∧
      NatGammaTensor.natTotal.δ 0 f = ULift.up (ComposableArrows.mk₀ (NatGammaTensor.unitObj a))) ↔
      a = 0 := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨⟨n, x⟩, Y, g, hg⟩ := ComposableArrows.mk₁_surjective f.down
    obtain rfl : f = ULift.up (ComposableArrows.mk₁ g) := ULift.ext _ _ hg
    obtain rfl : n = (0 : ℕ) :=
      congrArg (fun y : finPointedNerve.{0} _⦋0⦌ => (y.down.obj 0 : FinPointed)) hf.1
    obtain rfl : Y = NatGammaTensor.unitObj a :=
      congrArg (fun y : NatGammaTensor.natTotal _⦋0⦌ => y.down.obj 0) h
    have h0 : NatGammaTensor.push g.1 x (0 : Fin 1) = 0 := Fin.sum_univ_zero _
    exact (congrFun g.2 (0 : Fin 1)).symm.trans h0
  · rintro rfl
    let x : NatGammaTensor.natGamma.Elements := ⟨FinPointed.of 0, fun i => i.elim0⟩
    let g : x ⟶ NatGammaTensor.unitObj 0 :=
      ⟨(FinPointed.ofPartial fun i => i.elim0 : FinPointed.of 0 ⟶ FinPointed.of 1),
        funext fun _ => Fin.sum_univ_zero fun _ => 0⟩
    exact ⟨NatGammaTensor.edgeOf g, isUnitEdge_natProj (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
      (ULift.ext _ _ (ComposableArrows.ext₀ rfl)), ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

end OperadUnitObjectSanity

end
