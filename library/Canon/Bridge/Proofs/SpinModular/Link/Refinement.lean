import Canon.Bridge.Proofs.ReshetikhinTuraev.Components
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Surgery
import Canon.Bridge.Proofs.SpinModular.Link.GradedVanishing

/-!
# The graded values of the classes of a surgery sum to its invariant

In a surgery along a framed link in space the classes of frames with the value `c` on turns
correspond to the solutions of the linking equations, and the graded values off these solutions
vanish.  So the graded values of the classes sum to the number of the link, which is the
invariant of the manifold.

## Main results

* `Canon.SpinModular.hasSurgeryValues_neg`
* `Canon.SpinModular.surgeryValuesEquiv`
* `Canon.SpinModular.finsum_gradedValue_eq_linkValue`
* `Canon.SpinModular.isInvariant_iff_eq_linkValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Function
open scoped Manifold ContDiff

universe v u

namespace Canon.SpinModular

open _root_.SpinModular

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {G : Type*} [AddCommGroup G] {c : G}
  {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

omit [T2Space M] in
/-- The negative of a class has the negated surgery values, `c` being its own negative. -/
theorem hasSurgeryValues_neg {s : singularHomology 1 (PositiveFrames o 3) →+ G}
    {v : Fin F.numComponents → G} (hc : c + c = 0) (hv : HasSurgeryValues F ψ c s v) :
    HasSurgeryValues F ψ c (-s) (-v) := fun K i hoff γ hγ lk hlk => by
  rw [AddMonoidHom.neg_apply, hv K i hoff γ hγ lk hlk, neg_add, ← smul_neg,
    neg_eq_of_add_eq_zero_left hc, ← Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, smul_neg]

/-- The classes with the value `c` on turns are the solutions of the linking equations, by their
surgery values. -/
def surgeryValuesEquiv (hc : c + c = 0) (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) :
    {s : singularHomology 1 (PositiveFrames o 3) →+ G //
        ∀ γ : C(Circle, PositiveFrames o 3), IsPlaneTurn γ → s (closedCurveClass γ) = c} ≃
      {v : Fin F.numComponents → G //
        ∀ i, ∑ j, F.linkingMatrix i j • v j = F.linkingMatrix i i • c} where
  toFun s := ⟨(existsUnique_surgeryValues hc s.2 hτ g).choose,
    (existsUnique_surgeryValues hc s.2 hτ g).choose_spec.1.2⟩
  invFun v := ⟨(existsUnique_class_surgeryValues hc hτ g v.2).choose,
    (existsUnique_class_surgeryValues hc hτ g v.2).choose_spec.1.1⟩
  left_inv s := by
    have h := (existsUnique_surgeryValues hc s.2 hτ g).choose_spec.1
    exact Subtype.ext ((existsUnique_class_surgeryValues hc hτ g h.2).choose_spec.2 _
      ⟨s.2, h.1⟩).symm
  right_inv v := by
    have h := (existsUnique_class_surgeryValues hc hτ g v.2).choose_spec.1
    exact Subtype.ext ((existsUnique_surgeryValues hc h.1 hτ g).choose_spec.2 _ ⟨h.2, v.2⟩).symm

omit [T2Space M] in
/-- The equivalence gives the surgery values. -/
theorem hasSurgeryValues_surgeryValuesEquiv (hc : c + c = 0)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (s : {s : singularHomology 1 (PositiveFrames o 3) →+ G //
      ∀ γ : C(Circle, PositiveFrames o 3), IsPlaneTurn γ → s (closedCurveClass γ) = c}) :
    HasSurgeryValues F ψ c s.1 (surgeryValuesEquiv hc hτ g s).1 :=
  (existsUnique_surgeryValues hc s.2 hτ g).choose_spec.1.1

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep] [Fintype (SimpleClass C)]
  {deg : SimpleClass C → G}

omit [T2Space M] in
/-- **The graded values of the classes, the degrees negated, sum to the number of the link.** -/
theorem finsum_gradedValue_eq_linkValue [IsFusionCategory ℂ C] [Finite G] (hS : IsUnit (sMatrix ℂ C))
    (hdeg : IsDegree ℂ deg) (J : AddChar G ℂ → SimpleClass C)
    (hJ : ∀ χ, IsBraidingClass deg χ (J χ)) (hd : ∀ χ, deg (J χ) = 0)
    (hθ : ∀ χ, twistScalar ℂ (J χ).rep = χ c) (D : ℂ) (hc : c + c = 0)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ) :
    ∑ᶠ s, gradedValue ℂ D deg F (-(surgeryValuesEquiv hc hτ g s).1) =
      Modular.linkValue ℂ C D F := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [finsum_comp_equiv (surgeryValuesEquiv hc hτ g) (f := fun v => gradedValue ℂ D deg F (-v.1)),
    finsum_eq_sum_of_fintype, ← sum_gradedValue D deg F,
    ← Equiv.sum_comp (Equiv.neg (Fin F.numComponents → G)) fun v => gradedValue ℂ D deg F v,
    ← Finset.sum_subtype ((Finset.univ : Finset (Fin F.numComponents → G)).filter
      fun v => ∀ i, ∑ j, F.linkingMatrix i j • v j = F.linkingMatrix i i • c) (fun _ => by simp)
      fun v => gradedValue ℂ D deg F (-v)]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
  refine gradedValue_eq_zero hS hdeg J hJ c hd hθ D (-v) fun h => hv ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  have hii : F.linkingMatrix i i = F.framingNumber i := dif_pos rfl
  have h' := h i
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, ← hii] at h'
  exact (neg_add_eq_zero.1 h')

/-- The invariant of a connected manifold is the number of a link that presents it. -/
theorem isInvariant_iff_eq_linkValue [IsModularCategory ℂ C] [CompactSpace M] [ConnectedSpace M]
    (o' : Manifold.Orientation (𝓡 3) M) {D : ℂ} (hD : D ^ 2 = sphericalDim ℂ C)
    (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C))
    (hsimple : ∀ X : C, Simple X → IsSimpleObject ℂ X)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o'.toOther τ ψ σ) (z : ℂ) :
    ReshetikhinTuraev.IsInvariant ℂ (TensorCat.otherTwist C) D M o' z ↔
      z = Modular.linkValue ℂ C D F := by
  classical
  let X : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o' }
  obtain ⟨d, hd⟩ := F.exists_isNumberedDiagram
  have hX : IsReshetikhinTuraevValue ℂ C D X.toOther.orientation (Modular.linkValue ℂ C D F) :=
    ⟨hD, F, _, d, hd.isComponentLabelled,
      ⟨F, SpatialFramedLink.isIsotopicUnoriented_refl F, τ, ψ, σ, hτ, g⟩, hd.representsFramed,
      Modular.linkValue_eq D hd.isComponentLabelled hd.representsFramed⟩
  have hmult : IsMultiplicativeReshetikhinTuraevValue ℂ C D X.toOther
      (Modular.linkValue ℂ C D F) :=
    ⟨hD, 1, fun _ => X.toOther, fun _ => Modular.linkValue ℂ C D F,
      AreOrientedHomeomorphic.disjointUnion_empty X.toOther, fun _ => hX, by simp⟩
  refine (ReshetikhinTuraev.isInvariant_iff_multiplicativeValue hD hmod hsimple X z).trans
    ⟨fun hz => IsMultiplicativeReshetikhinTuraevValue.unique (fun _ _ _ _ h hy hy' =>
      Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic h hy hy') hz hmult,
      fun h => h ▸ hmult⟩

end Canon.SpinModular

end
