import Canon.AlgebraicGeometry.Prestack.CoaffineStack
import Canon.DerivedGeometry.Atlas
import Canon.Lemmas.DerivedGeometry.SmoothPoints.MapPoint
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Tests of coaffine stacks
-/

namespace ComplementaryLemmas.CoaffineStackSanity

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory Opposite

variable {k : Type u} [Field k]

section AffineSpace

variable {n : ℕ}

/-- Affine space with an action of the multiplicative group with even weights. -/
noncomputable abbrev affineSpace (k : Type u) [Field k] (w : Fin n → ℕ) (hw : ∀ i, Even (w i)) :
    WeightedAlgebra k where
  carrier := MvPolynomial (Fin n) k
  weight := MvPolynomial.weightedHomogeneousSubmodule k w
  gradedAlgebra := MvPolynomial.weightedGradedAlgebra k w
  odd_mul_odd {m _} hm _ x _ hx _ := by
    suffices x = 0 by rw [this, zero_mul]
    ext d
    by_contra h
    refine Nat.not_even_iff_odd.2 hm (hx h ▸ ?_)
    rw [Finsupp.weight_apply]
    exact Finset.even_sum _ fun i _ => (hw i).mul_left _

/-- The line with the squaring action. -/
noncomputable abbrev squaringLine (k : Type u) [Field k] : WeightedAlgebra k :=
  affineSpace k (fun _ : Fin 1 => 2) fun _ => even_two

/-- The functions on a point. -/
noncomputable abbrev point (k : Type u) [Field k] : WeightedAlgebra k :=
  affineSpace k (Fin.elim0 : Fin 0 → ℕ) fun i => i.elim0

/-- The origin of the line is fixed by the action. -/
noncomputable def origin : squaringLine k ⟶ point k :=
  ⟨MvPolynomial.aeval 0, fun m x hx => by
    rw [MvPolynomial.aeval_zero]
    by_cases h : MvPolynomial.constantCoeff x = 0
    · rw [h, map_zero]
      exact zero_mem _
    · obtain rfl : 0 = m := (map_zero _).symm.trans (hx h)
      exact MvPolynomial.isWeightedHomogeneous_C _ _⟩

/-- The coordinate of the line has weight two. -/
theorem weight_two_ne_bot : (squaringLine k).weight 2 ≠ ⊥ := fun h =>
  MvPolynomial.X_ne_zero (0 : Fin 1) ((Submodule.eq_bot_iff _).1 h _
    (MvPolynomial.isWeightedHomogeneous_X k _ 0))

end AffineSpace

variable (A : WeightedAlgebra k)

/-- Functions on a reduced scheme have even weights only. -/
theorem weight_eq_bot [IsReduced A.carrier] {n : ℕ} (hn : Odd n) : A.weight n = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x hx =>
    pow_eq_zero_iff two_ne_zero |>.1 ((sq x).trans (A.odd_mul_odd hn hn hx hx))

/-- The homology of the shear in degree `-n` is the part of weight `n`. -/
theorem homologyVanishes_iff (n : ℕ) :
    A.complex.toDGModule.HomologyVanishes (-(n : ℤ)) ↔ A.weight n = ⊥ := by
  refine ⟨fun h => (Submodule.eq_bot_iff _).2 fun x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨y, -, hy⟩ := h (x := A.toCoords x) ⟨A.toCoords_mem hx, A.complex_d _⟩
    rw [← A.ofCoords_toCoords x, ← hy, A.complex_d, map_zero]
  · rcases A.eq_zero_or_mem ⟨_, x, hx.1⟩ with h' | ⟨m, hm, h'⟩
    · exact (show x = 0 from h') ▸ zero_mem _
    · obtain rfl : n = m := by simpa [WeightedAlgebra.degree] using hm
      rw [h, Submodule.mem_bot] at h'
      rw [← A.toCoords_ofCoords x, h', map_zero]
      exact zero_mem _

variable [CharZero k]

/-- The shear of `A`, as a commutative algebra object of complexes. -/
noncomputable abbrev shearOf : (commutativeAlgebras (vectProj k) : SSet.{u + 1}) _⦋0⦌ :=
  (WeightedAlgebra.shear k).app _ (nerveEquiv.symm A)

/-- The underlying complex of the shear. -/
theorem forget_shearOf : ((commutativeAlgebraForget (vectProj k)).app _ (shearOf A)).1 =
    (WeightedAlgebra.family k).app _ (NFin.pt.{u + 1} 1, nerveEquiv.symm A) := by
  have h := Monadicity.homVertexEquiv_symm_curry_app (WeightedAlgebra.family k) (nerveEquiv.symm A)
  rw [Equiv.symm_apply_eq] at h
  show (evalVertex _ (NFin.pt.{u + 1} 1)).app _
    ((MonoidalClosed.curry (WeightedAlgebra.family k)).app (op ⦋0⦌) (nerveEquiv.symm A)) = _
  rw [h, evalVertex_homVertexEquiv]
  rfl

/-- The shear is connective exactly when all weights are zero. -/
theorem exists_connective_iff :
    (∃ B, (connectiveAlgebrasMap k).app _ B = shearOf A) ↔ ∀ n ≠ 0, A.weight n = ⊥ := by
  have hA : ((commutativeAlgebraForget (vectProj k)).app _ (shearOf A)).1 ∈ connectiveTuples k ↔
      ∀ n ≠ 0, A.weight n = ⊥ := by
    rw [forget_shearOf]
    refine ⟨fun h n hn => (homologyVanishes_iff A n).1 (h (0 : Fin 1) _ (by omega)),
      fun h a i hi => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨i.natAbs, by omega⟩
    exact (homologyVanishes_iff A n).2 (h n (by omega))
  rw [← hA]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨B, hB⟩
    have h := congrArg Subtype.val
      (algebrasMap_forget_app (isSymmetricMonoidalFunctor_connectiveVect_ι k) B)
    have h' := ((commutativeAlgebraForget (connectiveVectProj k)).app _ B).1.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h'
    rw [← hB]
    exact (congrArg (· ∈ connectiveTuples k) h).mpr h'
  · obtain ⟨g, hg⟩ := exists_lift_connectiveAlgebras k (SSet.const (shearOf A) : Δ[0] ⟶ _)
      fun v => by rwa [SSet.const_app]
    exact ⟨g.app _ (stdSimplex.obj₀Equiv.symm 0),
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) _).trans
        (SSet.const_app_vertex _ _)⟩

/-- The shear of the line with the squaring action is not connective. -/
theorem not_connective_squaringLine :
    ¬ ∃ B, (connectiveAlgebrasMap k).app _ B = shearOf (squaringLine k) := fun h =>
  weight_two_ne_bot ((exists_connective_iff _).1 h 2 two_ne_zero)

/-- The shear of the functions on a point is connective. -/
theorem connective_point : ∃ B, (connectiveAlgebrasMap k).app _ B = shearOf (point k) :=
  (exists_connective_iff _).2 fun m hm => (Submodule.eq_bot_iff _).2 fun x hx => by
    ext d
    by_contra h
    exact hm ((hx h).symm.trans ((congrArg _ (Subsingleton.elim d 0)).trans (map_zero _)))

/-- Maps out of an object of a full part are represented there. -/
theorem exists_isStronglyInitial_of_isFullInclusion {X Y : SSet.{u}} [Quasicategory Y]
    {f : X ⟶ Y} (hf : IsFullInclusion f) {x : X _⦋0⦌} {y : Y _⦋0⦌} (hy : f.app _ x = y) :
    ∃ c : (pointFibreProduct f y : SSet.{u}) _⦋0⦌, IsStronglyInitial c := by
  have := hf.mono
  refine ⟨⟨(x, altSlice.coconeVertexOf (SSet.const y) y (comp_const _ _) (comp_const _ _)),
    hy.trans (yonedaEquiv_const y).symm⟩, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := HomInitial.isStronglyInitial_identity y n
    (σ ≫ (pointFibreProduct f y).ι ≫ snd _ _) (congrArg (fun t => t.1.2) hσ)
  have hσf : σ ≫ (pointFibreProduct f y).ι ≫ fst _ _ ≫ f =
      ∂Δ[n + 1].ι ≫ τ ≫ altSlice.forget (SSet.const y) := by
    rw [← Category.assoc _ τ, hτ]
    ext d t
    exact (σ.app d t).2
  obtain ⟨g, hg⟩ := hf.exists_lift (τ ≫ altSlice.forget (SSet.const y)) fun v => by
    have hv : v ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      simp [boundary_obj_eq_univ]
    exact ⟨(σ.app _ ⟨v, hv⟩).1.1,
      ConcreteCategory.congr_hom (NatTrans.congr_app hσf (op ⦋0⦌)) ⟨v, hv⟩⟩
  refine ⟨Subcomplex.lift (lift g τ) ?_, ?_⟩
  · rintro d _ ⟨t, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hg d) t
  · refine (cancel_mono (pointFibreProduct f y).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← cancel_mono f, Category.assoc, hg, ← hσf]
      simp only [Category.assoc]
    · rw [Category.assoc, lift_snd, hτ, Category.assoc]

/-- The coaffine stack of an algebra of weight zero is an affine scheme. -/
theorem exists_isStronglyInitial (h : ∀ n ≠ 0, A.weight n = ⊥) :
    ∃ c : A.coaffineStack.obj.left _⦋0⦌, IsStronglyInitial c := by
  obtain ⟨B, hB⟩ := (exists_connective_iff A).2 h
  have : InnerFibration (vectProj k) :=
    let : Algebra ℚ k := DivisionRing.toRatAlgebra
    (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1
  have := quasicategory_commutativeAlgebras (q := vectProj k)
  exact exists_isStronglyInitial_of_isFullInclusion (isFullInclusion_connectiveAlgebrasMap k) hB

/-- The points over a connective algebra `B` are the maps from the shear to `B`. -/
theorem exists_point_iff (B : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌) :
    (∃ p, A.coaffineStack.obj.hom.app (op ⦋0⦌) p = B) ↔
      Nonempty (Edge (shearOf A) ((connectiveAlgebrasMap k).app _ B)) := by
  refine ⟨?_, fun ⟨e⟩ => ⟨⟨(B, slicePointOfEdge e), (SSet.yonedaEquiv_const _).symm⟩, rfl⟩⟩
  rintro ⟨p, rfl⟩
  exact ⟨(slicePointEdge p.1.2).ofEq rfl p.2.symm⟩

/-- A map `A ⟶ A'` that keeps weights gives a point over the shear of `A'` if that is connective. -/
theorem exists_point_of_hom {A' : WeightedAlgebra k} (f : A ⟶ A')
    {B : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌}
    (hB : (connectiveAlgebrasMap k).app _ B = shearOf A') :
    ∃ p, A.coaffineStack.obj.hom.app (op ⦋0⦌) p = B :=
  (exists_point_iff A B).2 ⟨((nerve.edgeMk f).map (WeightedAlgebra.shear k)).ofEq rfl hB.symm⟩

/-- The coaffine stack of the line with the squaring action has a point over the ground field. -/
theorem exists_point_squaringLine : ∃ p, (connectiveAlgebrasMap k).app _
    ((squaringLine k).coaffineStack.obj.hom.app (op ⦋0⦌) p) = shearOf (point k) :=
  let ⟨_, hB⟩ := connective_point (k := k)
  let ⟨p, hp⟩ := exists_point_of_hom (squaringLine k) origin hB
  ⟨p, hp ▸ hB⟩

end ComplementaryLemmas.CoaffineStackSanity
