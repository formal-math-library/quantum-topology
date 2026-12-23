import Canon.Lemmas.DerivedGeometry.NegatedSheaves.LoopAction
import Canon.Lemmas.DerivedGeometry.StableSheaves.Colimits
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts

/-!
# Retracts and direct sums of sheaves negated by a loop

The action of a loop of dg points on the values of sheaves is natural.  So retracts and direct
sums of sheaves that the loop negates are negated by it.

## Main results

* `DerivedGeometry.Prestack.IsNegatedBy.of_retract`
* `DerivedGeometry.Prestack.IsNegatedBy.of_jointly_epi`
* `DerivedGeometry.Prestack.IsNegatedBy.of_isColimitCocone`
-/

universe u w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

section Natural

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌}

/-- A sheaf whose value is jointly covered, in the homotopy category of modules, by those of
sheaves that a loop negates is negated by it. -/
theorem IsNegatedBy.of_jointly_epi {ι : Type w}
    (he : (dgPoints Y : SSet.{u + 1}).δ 0 e = (dgPoints Y : SSet.{u + 1}).δ 1 e)
    (ha : (dgPoints.algebra Y).app _ e = (DGAlgebra k).σ 0
      ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e)))
    {F : ι → (QCoh Y : SSet.{u + 1}) _⦋0⦌} {G : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (f : ∀ i, (SSet.hoObj (F i) : hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ SSet.hoObj G)
    (hf : let T := (hoFunctor.map (underlyingEvaluation Y
        ((dgPoints Y : SSet.{u + 1}).δ 1 e))).toFunctor
      ∀ a b : T.obj (SSet.hoObj G) ⟶ T.obj (SSet.hoObj G),
        (∀ i, T.map (f i) ≫ a = T.map (f i) ≫ b) → a = b)
    (hF : ∀ i, IsNegatedBy Y (F i) e) : IsNegatedBy Y G e := by
  have hM := StableSheaves.isStableCategory_underlying
    ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e))
  have := hM.quasicategory
  let _ := hoPreadditive hM
  refine (isNegatedBy_iff rfl he ha G).2 (hf _ _ fun i => ?_)
  refine ((loopAction rfl he ha).naturality (f i)).trans ?_
  rw [(isNegatedBy_iff rfl he ha (F i)).1 (hF i), Preadditive.neg_comp, Preadditive.comp_neg]
  exact congrArg Neg.neg ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- A retract of a sheaf that a loop negates is negated by it. -/
theorem IsNegatedBy.of_retract
    (he : (dgPoints Y : SSet.{u + 1}).δ 0 e = (dgPoints Y : SSet.{u + 1}).δ 1 e)
    (ha : (dgPoints.algebra Y).app _ e = (DGAlgebra k).σ 0
      ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e)))
    {F G : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (i : (SSet.hoObj F : hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ SSet.hoObj G)
    (r : (SSet.hoObj G : hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ SSet.hoObj F)
    (hir : i ≫ r = 𝟙 _) (hG : IsNegatedBy Y G e) : IsNegatedBy Y F e := by
  refine IsNegatedBy.of_jointly_epi he ha (ι := Unit) (fun _ => r) (fun a b h => ?_) fun _ => hG
  have : IsSplitEpi r := ⟨⟨i, hir⟩⟩
  exact (cancel_epi _).1 (h ())

end Natural

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌}

/-- **Direct sums of sheaves that a loop negates are negated by it.** -/
theorem IsNegatedBy.of_isColimitCocone
    (he : (dgPoints Y : SSet.{u + 1}).δ 0 e = (dgPoints Y : SSet.{u + 1}).δ 1 e)
    (ha : (dgPoints.algebra Y).app _ e = (DGAlgebra k).σ 0
      ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e)))
    {S : Type (u + 1)} [Small.{u} S]
    {h : DiscreteDiagram.sset S ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})}
    {G : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h G)
    (hF : ∀ s, IsNegatedBy Y ((ι₀ ≫ h).app _ s) e) : IsNegatedBy Y G e := by
  let y := (dgPoints Y : SSet.{u + 1}).δ 1 e
  have := (StableSheaves.isStableCategory_underlying ((dgPoints.algebra Y).app _ y)).quasicategory
  have hy : InfinityCat.IsColimitCocone (h ≫ underlyingEvaluation Y y)
      ((underlyingEvaluation Y y).app _ G) :=
    ((StableSheaves.exists_colimits_qcoh Y).2 (fun _ => ‹Small.{u} S›) hh.1).1 hh y
  obtain ⟨L⟩ := DiscreteDiagram.nonempty_isColimit_cofan hy
  refine IsNegatedBy.of_jointly_epi he ha (fun s : S =>
    Truncated.HomotopyCategory.homMk (DiscreteDiagram.leg hh s).toTruncated) (fun a b hab => ?_) hF
  refine L.hom_ext fun ⟨s⟩ => ?_
  exact hab s


end DerivedGeometry.Prestack

end
