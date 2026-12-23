import Canon.Lemmas.DerivedGeometry.SmoothPoints.RootLocus
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreOnCharts
import Canon.Lemmas.LanglandsSpectral.LS.SmoothChartExistence

/-!
# A chart over a larger ring

A point of a locus of algebras with values in `K` passes through a smooth affine `Spec S` over a
`K`-algebra `F` when `S` maps to `F`.

## Main results

* `DerivedGeometry.Prestack.exists_pointAbove_algebraLocus`;
* `DerivedGeometry.Prestack.exists_pointAbove_rootLocus`: the origin of `rootLocus`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

section Maps

/-- The map of rings of an edge moved along invertible edges. -/
private theorem pointMap_comp_inverse {Y : Prestack k} [Quasicategory Y.points]
    {a b c d : Y.points _⦋0⦌} {f : Edge a b} {e : Edge b c} {i : Edge c d} {i' : Edge d c}
    {p : Edge a c} {q γ : Edge a d} (t : Edge.CompStruct f e p) (s : Edge.CompStruct p i q)
    (r : Edge.CompStruct q (.id d) γ) (h : edgeClass i ≫ edgeClass i' = 𝟙 _) :
    pointMap (animatedAlgebras.piZero k) Y.proj γ ≫ pointMap (animatedAlgebras.piZero k) Y.proj i' =
      pointMap (animatedAlgebras.piZero k) Y.proj f ≫
        pointMap (animatedAlgebras.piZero k) Y.proj e := by
  obtain ⟨u⟩ := (TwoCells.nonempty_compStruct_iff i i' (.id c)).2
    (h.trans (Truncated.HomotopyCategory.homMk_id _).symm)
  have hid (x : Y.points _⦋0⦌) : pointMap (animatedAlgebras.piZero k) Y.proj (.id x) = 𝟙 _ := by
    rw [pointMap, Edge.map_id]
    exact nerve.homEquiv_id _
  have hcomp {x y z : Y.points _⦋0⦌} {g : Edge x y} {g' : Edge y z} {g'' : Edge x z}
      (v : Edge.CompStruct g g' g'') : pointMap (animatedAlgebras.piZero k) Y.proj g ≫
        pointMap (animatedAlgebras.piZero k) Y.proj g' =
          pointMap (animatedAlgebras.piZero k) Y.proj g'' :=
    nerve.homEquiv_comp (v.map (Y.proj ≫ animatedAlgebras.piZero k))
  rw [← hcomp r, hid, Category.comp_id, ← hcomp s, Category.assoc, hcomp u, hid, Category.comp_id,
    hcomp t]

private theorem toRingHom_comp_apply {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] (e : A ≃ₐ[k] B) (f : B →ₐ[k] C) (x : A) :
    (f.comp e.toAlgHom).toRingHom x = f (e x) := rfl

private theorem algebraMap_apply_of_comp_eq {R R' : CommAlgCat.{u} k} {K F : Type u} [CommRing K]
    [CommRing F] [Algebra k K] [Algebra K F] [Algebra k F] [IsScalarTower k K F] {α : R ⟶ .of k K}
    {f : R ⟶ R'} {β : R' ⟶ .of k F}
    (h : α ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k K F) = f ≫ β) (r : R) :
    algebraMap K F (α.hom r) = β.hom (f.hom r) :=
  congrArg (fun f => f.hom r) h

end Maps

variable [Algebra ℚ k]

section Evaluation

variable {Y : Prestack k} {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {γ : Edge w w'}
  {K F : Type u} [CommRing K] [CommRing F] [Algebra k K] [Algebra k F]
  {α : pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w) ⟶ .of k K}
  {β : pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w') ⟶ .of k F}

/-- Evaluation at a dg point from a map of the ring of the point under it. -/
abbrev evalAt (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (α : pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w) ⟶ .of k K) :
    zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K :=
  (α.hom.comp (dgPoints.pointRingEquiv w).toAlgHom).toRingHom

/-- It is carried along an edge if the maps of rings commute. -/
theorem carriesEvaluation_evalAt {δ : K →+* F} (h : ∀ r, δ (α.hom r) =
      β.hom ((pointMap (animatedAlgebras.piZero k) Y.proj (γ.map (dgPoints.point Y))).hom r)) :
    CarriesEvaluation γ δ (evalAt w α) (evalAt w' β) := carriesEvaluation_iff.2 fun ψ hψ x => by
  rw [toRingHom_comp_apply, toRingHom_comp_apply, h (dgPoints.pointRingEquiv w x),
    dgPoints.pointMap_pointRingEquiv γ hψ.symm x]

/-- A point with values in `F` over one with values in `K`. -/
abbrev pointAboveOfMap [Algebra K F] [IsScalarTower k K F]
    (h : α ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k K F) =
      pointMap (animatedAlgebras.piZero k) Y.proj (γ.map (dgPoints.point Y)) ≫ β) :
    PointAbove Y w (evalAt w α) :=
  ⟨.of K F, w', γ, evalAt w' β,
    carriesEvaluation_evalAt (δ := algebraMap K F) (algebraMap_apply_of_comp_eq h)⟩

end Evaluation

/-- **A point with values in `K` of a locus of algebras passes through a smooth affine `Spec S` over
`F`** if `S` maps to `F`. -/
theorem exists_pointAbove_algebraLocus {P : CommAlgCat.{u} k → Prop}
    {hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S} {S : CommAlgCat.{u} k}
    [Algebra.Smooth k S] (hS : P S) {K F : Type u} [CommRing K] [CommRing F] [Algebra k K]
    [Algebra K F] [Algebra k F] [IsScalarTower k K F] [IsDomain F] (hK : P (.of k K))
    (h : S ⟶ .of k F) :
    ∃ (w : (dgPoints (algebraLocus P hP) : SSet.{u + 1}) _⦋0⦌)
      (ev : zeroHomology (algebraOf ((dgPoints.algebra (algebraLocus P hP)).app _ w)).1 →+* K)
      (v : PointAbove (algebraLocus P hP) w ev),
        IsDomain v.value ∧ Nonempty (SmoothChartAt (algebraLocus P hP) v.point) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (algebraLocus P hP).points :=
    quasicategory_of_leftFibrations (algebraLocus P hP).2
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  let W (R : CommAlgCat.{u} k) (hR : P R) : DiscretePoint (algebraLocus P hP).proj :=
    ⟨⟨discreteVertex R, (vertex_mem_fullSubcomplex_iff _).2 (hP (discreteRingIso R).inv hR)⟩, R,
      rfl⟩
  obtain ⟨w, j, hj⟩ := exists_dgPoint_model hT (W _ hK).pt
  obtain ⟨j', -, -⟩ := exists_inverse_edge hj
  obtain ⟨z, hz, e, he⟩ := exists_edge_discretePoint (p := (algebraLocus P hP).proj)
    (algebraLocus P hP).2 (W _ hK).pt
      ((W _ hK).ringIso.hom ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k K F))
  obtain ⟨z', hz', d, -⟩ := exists_edge_discretePoint (p := (algebraLocus P hP).proj)
    (algebraLocus P hP).2 (W _ hS).pt ((W _ hS).ringIso.hom ≫ h)
  obtain rfl : z = z' := Subtype.ext (hz.trans hz'.symm)
  obtain ⟨v, i, hi⟩ := exists_dgPoint_model hT z
  obtain ⟨i', -, hi'⟩ := exists_inverse_edge hi
  obtain ⟨p, ⟨t⟩⟩ := InfinityCat.exists_compStruct j' e
  obtain ⟨q, ⟨s⟩⟩ := InfinityCat.exists_compStruct p i
  obtain ⟨γ, ⟨r⟩⟩ := (isEquivalence_dgPoints_fst hT (algebraLocus P hP)).exists_edge_lift q
    (Edge.id ((dgPoints.point (algebraLocus P hP)).app _ v))
  have key : (pointMap (animatedAlgebras.piZero k) (algebraLocus P hP).proj j' ≫
        (W _ hK).ringIso.hom) ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k K F) =
      pointMap (animatedAlgebras.piZero k) (algebraLocus P hP).proj
          (γ.map (dgPoints.point (algebraLocus P hP))) ≫
        pointMap (animatedAlgebras.piZero k) (algebraLocus P hP).proj i' ≫
          (DiscretePoint.ringIso (p := (algebraLocus P hP).proj) ⟨z, .of k F, hz⟩).hom := by
    rw [Category.assoc, ← he, ← Category.assoc,
      ← pointMap_comp_inverse (Y := algebraLocus P hP) t s r hi', Category.assoc]
  exact ⟨w, _, pointAboveOfMap key, inferInstanceAs (IsDomain F),
    LanglandsSpectral.nonempty_smoothChartAt hT (isSmoothPoint_algebraLocus (c := (W _ hS).pt) rfl)
      (edgeClass d ≫ edgeClass i)⟩

open Polynomial in
/-- **The origin of `rootLocus` passes through a smooth affine over `ℂ`.** -/
theorem exists_pointAbove_rootLocus : ∃ (w : (dgPoints rootLocus : SSet.{1}) _⦋0⦌)
    (ev : zeroHomology (algebraOf ((dgPoints.algebra rootLocus).app _ w)).1 →+* ℚ)
    (v : PointAbove rootLocus w ev), IsDomain v.value ∧
      Nonempty (SmoothChartAt rootLocus v.point) := by
  let _ : Algebra ℚ[X] ℚ := (aeval (0 : ℚ)).toRingHom.toAlgebra
  let _ : Algebra ℚ[X] ℂ := ((algebraMap ℚ ℂ).comp (algebraMap ℚ[X] ℚ)).toAlgebra
  have : IsScalarTower ℚ[X] ℚ ℂ := .of_algebraMap_eq fun _ => rfl
  exact exists_pointAbove_algebraLocus (S := .of ℚ[X] (gaussianPair ℚ[X]).Ring)
    (Or.inr isSquare_gaussian) (Or.inl (aeval_X (0 : ℚ)))
    (CommAlgCat.ofHom (gaussianLift Complex.I Complex.I_mul_I))

end DerivedGeometry.Prestack

end
