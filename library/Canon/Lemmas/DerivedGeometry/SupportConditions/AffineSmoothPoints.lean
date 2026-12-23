import Canon.Lemmas.DerivedGeometry.SmoothPoints.AlgebraPoint
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.IdentityPoint
import Canon.Lemmas.DerivedGeometry.SmoothPoints.QuasiSmooth
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# The affines smooth over an affine

The identity point of an affine is initial among the affines smooth over it with the smooth maps
between them.  So sections descend to these affines, and these affines are quasi-smooth of finite
type if the given one is.

## Main results

* `InfinityCat.IsStronglyInitial.edgeSubcomplex`
* `DerivedGeometry.Prestack.isStronglyInitial_smoothPoints_spec`
* `DerivedGeometry.Prestack.descends_smoothPoints_spec`
* `DerivedGeometry.Prestack.finiteType_smoothPoints_spec`
* `DerivedGeometry.Prestack.finiteType_isQuasiSmooth_smoothPoints_spec`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)

noncomputable section

namespace InfinityCat

/-- A strongly initial vertex is strongly initial in a simplicial subset cut out by edges that
contains the edges from it to the vertices of the subset. -/
theorem IsStronglyInitial.edgeSubcomplex {X : SSet.{u}} {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    {P : Set (X _⦋1⦌)} (h : x ∈ (InfinityCat.edgeSubcomplex X P).obj (op ⦋0⦌))
    (hP : ∀ y ∈ (InfinityCat.edgeSubcomplex X P).obj (op ⦋0⦌), ∀ e : Edge x y, e.edge ∈ P) :
    IsStronglyInitial (X := (InfinityCat.edgeSubcomplex X P : SSet.{u})) ⟨x, h⟩ := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ (InfinityCat.edgeSubcomplex X P).ι) (congrArg Subtype.val hσ)
  have hmem : ∀ w : (Δ[n + 1] : SSet.{u}) _⦋1⦌, τ.app _ w ∈ P := fun w => by
    by_cases hw : w ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌)
    · rw [show τ.app _ w = (σ.app (op ⦋1⦌) ⟨w, hw⟩).1 from
        ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋1⦌)) ⟨w, hw⟩]
      exact edge_mem_of_mem_edgeSubcomplex (σ.app (op ⦋1⦌) ⟨w, hw⟩).2
    obtain _ | n := n
    · obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective w
      have hφ : Epi φ := SimplexCategory.epi_iff_surjective.2 (not_not.1 hw)
      obtain rfl := SimplexCategory.eq_id_of_epi φ
      have hv : ∀ i : Fin 2, X.δ i (τ.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
          (σ.app (op ⦋0⦌) (boundaryVertex 0 i.rev)).1 := fun i => by
        have he : (Δ[1] : SSet.{u}).δ i (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
            stdSimplex.obj₀Equiv.symm i.rev := by
          fin_cases i <;> exact stdSimplex.obj₀Equiv.injective rfl
        exact (SSet.δ_naturality_apply τ i _).symm.trans ((congrArg (τ.app _) he).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) (boundaryVertex 0 i.rev)))
      exact hP _ (σ.app (op ⦋0⦌) (boundaryVertex 0 1)).2
        (Edge.mk _ ((hv 1).trans (congrArg Subtype.val hσ)) (hv 0))
    · exact absurd (by simp [SSet.boundary_obj_eq_univ]) hw
  refine ⟨Subcomplex.lift τ (range_le_edgeSubcomplex τ P hmem), ?_⟩
  rw [← cancel_mono (InfinityCat.edgeSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι]
  exact hτ

/-- Sections descend to a strongly initial vertex. -/
theorem IsStronglyInitial.descends {X S K : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    (hq : IsCoCartesianFibration q) {x : K _⦋0⦌} (hx : IsStronglyInitial x) (v : K ⟶ S) :
    Descends q v (SSet.yonedaEquiv.symm x) :=
  have := mono_of_point (SSet.yonedaEquiv.symm x)
  MarkedPair.descends_of_leftAnodyne hq hx.leftAnodyne v

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (R : (DGAlgebra k) _⦋0⦌) [Algebra ℚ k]

/-- The identity point is initial among the affines smooth over an affine with the smooth maps
between them. -/
theorem isStronglyInitial_smoothPoints_spec : IsStronglyInitial
    (X := (smoothPoints (Spec ((toAnimated k).app _ R)) : SSet.{u + 1}))
      ⟨_, Spec.dgIdentityPoint_mem_smoothPoints R⟩ := by
  have h := Spec.dgIdentityPoint_mem_smoothPoints R
  have := animatedAlgebras.quasicategory k
  refine (SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint R).edgeSubcomplex h
    fun y hy e => ?_
  have hy' := isSmoothPoint_of_mem_smoothPoints ⟨y, hy⟩
  have h' := isSmoothPoint_of_mem_smoothPoints ⟨_, h⟩
  refine ⟨e.src_eq.symm ▸ h', e.tgt_eq.symm ▸ hy', ?_⟩
  have hs := hy'.isSmooth_of_isStronglyInitial
    (HomInitial.isStronglyInitial_identity ((toAnimated k).app _ R)) (e.map (dgPoints.point _))
  exact hs

/-- **Sections descend to the affines smooth over an affine.** -/
theorem descends_smoothPoints_spec :
    Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra (Spec ((toAnimated k).app _ R)) ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (smoothPoints (Spec ((toAnimated k).app _ R))).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj k
  exact Descends.of_comp_right ((isStronglyInitial_smoothPoints_spec R).descends hq _)
    ((SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint R).descends hq _)

/-- The affines smooth over an affine of finite type are of finite type. -/
theorem finiteType_smoothPoints_spec {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : Algebra.FiniteType k R.1.zeroHomology)
    (y : (smoothPoints (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌) :
    Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra _).app _ y)).1) := by
  let Y := Spec ((toAnimated k).app _ (algebraVertex R))
  let π := animatedAlgebras.piZero k
  have := animatedAlgebras.quasicategory k
  have hi := HomInitial.isStronglyInitial_identity ((toAnimated k).app _ (algebraVertex R))
  obtain ⟨e⟩ := hi.nonempty_edge (show Y.points _⦋0⦌ from y.1.1.1)
  have hs : (pointMap π Y.proj e).hom.toRingHom.Smooth :=
    nerve_homEquiv_of_edge (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ f.hom.toRingHom.Smooth)
      (e.map (Y.proj ≫ π))
      ((isSmoothPoint_of_mem_smoothPoints y).isSmooth_of_isStronglyInitial hi e).2
  have h : Algebra.FiniteType k (pointRing π Y.proj _) :=
    hR.equiv (dgPoints.piZeroEquiv (Spec.dgIdentityPoint (algebraVertex R)))
  have : Algebra.FiniteType k (pointRing π Y.proj y.1.1.1) :=
    RingHom.finiteType_algebraMap.1 ((pointMap π Y.proj e).hom.comp_algebraMap ▸
      (RingHom.FiniteType.of_finitePresentation hs.finitePresentation).comp
        (RingHom.finiteType_algebraMap.2 h))
  exact this.equiv (dgPoints.piZeroEquiv y.1).symm

/-- The affines smooth over a quasi-smooth affine of finite type are quasi-smooth and of finite
type. -/
theorem finiteType_isQuasiSmooth_smoothPoints_spec [IsNoetherianRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : Algebra.FiniteType k R.1.zeroHomology ∧ DG.IsQuasiSmoothAlgebra R)
    (y : (smoothPoints (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌) :
    Algebra.FiniteType k
        (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra _).app _ y)).1) ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra _).app _ y)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e⟩ := (SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint
    (algebraVertex R)).nonempty_edge y.1
  exact finiteType_isQuasiSmooth_of_edge e ((isSmoothPoint_of_mem_smoothPoints
    y).isSmooth_of_isStronglyInitial (HomInitial.isStronglyInitial_identity _)
      (e.map (dgPoints.point _))) hR

end DerivedGeometry.Prestack

end
