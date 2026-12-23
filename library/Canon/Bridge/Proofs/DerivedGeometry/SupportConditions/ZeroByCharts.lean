import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.Assembly
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.OrthogonalModules
import Canon.Lemmas.InfinityCat.StableSections.ZeroDetection

/-!
# Vanishing of Ind-coherent sections on a chart atlas

A coCartesian section of a fibrewise Ind-completion of the supported coherent modules is zero as
soon as on each chart of an atlas all supported modules are orthogonal to its value.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.isZeroVertex_of_isOrthogonalModule_charts`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}

omit [CharZero k] in
/-- The value at a point of a section over all points, as an object of the fibre there. -/
theorem exists_fibreVertex_eval (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (F : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) _⦋0⦌) :
    ∃ x : (InfinityCat.fibre q y : SSet.{u + 1}) _⦋0⦌,
      x.1 = (coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) y).app _ F :=
  ⟨⟨_, (vertex_mem_fibre_iff q y _).2 (by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coCartesianSectionsEval_comp, lift_fst]
    exact SSet.const_app_vertex y F)⟩, rfl⟩

/-- **Vanishing on a chart atlas.**  Suppose that restriction of sections along `j` is fully
faithful, that every vertex of `j` receives an edge from `y₀`, that a section with zero values at
the charts `yc` has zero value at `y₀`, and that on every chart all supported modules are
orthogonal to the value of `F`.  Then `F` is zero. -/
theorem isZeroVertex_of_isOrthogonalModule_charts (hN : IsConicalSupportCondition Y N)
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ))
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    {K : SSet.{u + 1}} (j : K ⟶ (smoothPoints Y : SSet.{u + 1}))
    [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})]
    [Quasicategory (coCartesianSections q
      (j ▷ Δ[0] ≫ fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})]
    (hres : Quasicategory.IsFullyFaithful
      (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) j))
    (y₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hlev : ∀ c : K _⦋0⦌, Nonempty (Edge y₀ (j.app _ c)))
    {ι : Type*} (yc : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (F : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) _⦋0⦌)
    (hdet : (∀ c, IsFibreZero q ((coCartesianSectionsEval q
        (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) (yc c)).app _ F)) →
      IsFibreZero q ((coCartesianSectionsEval q
        (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) y₀).app _ F))
    (horth : ∀ (c : ι) (x : (InfinityCat.fibre q (yc c) : SSet.{u + 1}) _⦋0⦌),
      x.1 = (coCartesianSectionsEval q
        (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) (yc c)).app _ F →
      ∀ M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1.obj,
        M.toDGModule.IsCoherent → DG.mapSupport M ⊆ N (yc c) →
          IsOrthogonalModule hi (yc c) x M) :
    IsZeroVertex (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1}) F := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_smoothPoints Y
  have hst : ∀ y, IsStableCategory
      (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}) := fun y =>
    have := hnoeth y; isStableCategory_supportedModulesFibre (N := N) (y := y)
  have hsmall := exists_small_equivalence_supportedModules Y N
  have hex : ∀ {s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : Edge s t), ∃ G,
      IsAssociatedFunctor (supportedModulesProj Y N) f G ∧ SSet.IsRightExact G := fun f =>
    let ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hi.1 f
    ⟨G, hG, isRightExact_supportedModulesTransport hN hnoeth hfin hrel hG⟩
  have hZ := fun y => (hi.isStableCategory_isPresentable_fibre hst hsmall y).1
  have hzero := fun e => isFibreZero_of_isCoCartesianEdge (q := q) hi.2.1 (fun f => by
    obtain ⟨G, hG, -, hG₀⟩ := hi.exists_transport_preservesColimitsOfShape hst hsmall hex f
    exact ⟨G, hG, hG₀⟩) e
  have hg : fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) = fst _ _ ≫ 𝟙 _ :=
    (Category.comp_id _).symm
  have hy₀ := hdet fun c => by
    obtain ⟨x, hx⟩ := exists_fibreVertex_eval (q := q) (yc c) F
    have := hnoeth (yc c)
    exact ⟨yc c, x, isZeroVertex_of_forall_isOrthogonalModule (hZ _) (horth c x hx), hx⟩
  refine isZeroVertex_of_restriction_values hi.2.1 (fun s => (hZ s).exists_zero) hzero (𝟙 _) hg j
    hres (hi.isStableCategory_coCartesianSections hst hsmall hex hg).exists_zero fun c => ?_
  obtain ⟨e⟩ := hlev c
  exact isFibreZero_eval_of_edge hzero F e hy₀

end DerivedGeometry.Prestack

end
