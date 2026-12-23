import Canon.Lemmas.ComplementaryLemmas.FactorizationSheaf.ShiftedEdges
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# A factorization algebra on the point that is not connective

On the spectrum of a field two non-empty sets of points are disjoint only over the zero ring, over
which all modules are acyclic.  So factorization asks nothing of the family that gives each finite
set of points over `R` the free module `R[m]` on one generator of degree `m`.

## Main definitions and results

* `ComplementaryLemmas.pointShift k m`: the factorization algebra;
* `ComplementaryLemmas.pointShift_mem_connective_iff`: it is connective exactly for `m ≥ 0`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Koszul InfinityCat

noncomputable section

namespace ComplementaryLemmas

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- The unit of the dg algebra of a tuple over the zero ring is a boundary. -/
theorem subsingleton_zeroHomology_of_algebra (v : (disjointPoints X : SSet.{u + 1}) _⦋0⦌)
    [h : Subsingleton (ComposableArrows.obj' v.1.1 0).algebra] :
    Subsingleton (algebraOf v.1.2).1.zeroHomology := by
  have hv := congrArg (fun σ : ComposableArrows (CommAlgCat.{u} k) 0 => σ.obj 0) v.2
  have h' : Subsingleton (((animatedAlgebras.reducedPiZero k).app _
      ((toAnimated k).app _ v.1.2) : ComposableArrows (CommAlgCat.{u} k) 0).obj 0) :=
    (congrArg (fun A : CommAlgCat.{u} k => Subsingleton A) hv).mp h
  have h₂ := (reducedPiZeroEquiv v.1.2).toEquiv.subsingleton
  rw [Ideal.Quotient.subsingleton_iff, Ideal.eq_top_iff_one, mem_nilradical] at h₂
  exact not_nontrivial_iff_subsingleton.1 fun _ => not_isNilpotent_one h₂

end

variable (k : Type u) [Field k] [CharZero k]

/-- The spectrum of a field, over itself. -/
abbrev selfSpec : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 _)

variable {k}

omit [CharZero k] in
/-- Two sets of points of the point are disjoint only over the zero ring. -/
theorem subsingleton_algebra_of_ne {x : DisjointSubsets (selfSpec k)} {i j : Fin x.index.card}
    (h : i ≠ j) : Subsingleton x.algebra := by
  obtain ⟨a, ha⟩ := (x.subset i).2.2
  obtain ⟨b, hb⟩ := (x.subset j).2.2
  refine not_nontrivial_iff_subsingleton.1 fun _ => ?_
  obtain ⟨t⟩ := (inferInstance : Nonempty (PrimeSpectrum x.algebra))
  refine x.disjoint h ha hb t PUnit.unit ?_
  have e : a.left = b.left := (Over.w a).trans (Over.w b).symm
  rw [Category.id_comp, e]

variable (k) in
/-- The shifted tuples over the tuples of disjoint points of the point. -/
def pointShiftFamily (m : ℤ) : (disjointPoints (selfSpec k) : SSet.{u + 1}) ⟶ moduleFamily k :=
  (disjointPoints (selfSpec k)).ι ≫ Shifted.toModules m (selfSpec k)

/-- All their edges are coCartesian. -/
theorem isCoCartesianEdge_pointShiftFamily (m : ℤ)
    (e : (disjointPoints (selfSpec k) : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) ((pointShiftFamily k m).app _ e) := by
  obtain ⟨⟨σ, T⟩, h⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective σ
  refine Shifted.isCoCartesianEdge_toModules m (selfSpec k) f T ?_
  by_cases hf : ∀ j, (fibre f.onIndex j).card = 1
  · exact Or.inl hf
  push Not at hf
  obtain ⟨j, hj⟩ := hf
  obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.1 (lt_of_le_of_ne
    (Shifted.nonempty_fibre_toIndex (selfSpec k) f j).card_pos hj.symm)
  have hx := subsingleton_algebra_of_ne hne
  have hy : Subsingleton y.algebra := subsingleton_of_zero_eq_one
    ((map_zero f.onAlgebra.hom).symm.trans ((congrArg f.onAlgebra.hom (Subsingleton.elim 0 1)).trans
      (map_one f.onAlgebra.hom)))
  exact Or.inr (subsingleton_zeroHomology_of_algebra
    ((disjointPoints (selfSpec k) : SSet.{u + 1}).δ 0 ⟨(ComposableArrows.mk₁ f, T), h⟩) (h := hy))

/-- A family of modules over `g` with coCartesian edges is a vertex of the coCartesian sections. -/
theorem vertex_mem_coCartesianSections {E B K : SSet.{u}} {q : E ⟶ B} {g : K ⟶ B} {s : K ⟶ E}
    (h : s ≫ q = g) (hs : ∀ e, IsCoCartesianEdge q (s.app _ e)) (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ((homVertexEquiv K E s, t) : ((ihom K).obj E ⊗ Δ[0]) _⦋0⦌) ∈
      (coCartesianSections q (fst K Δ[0] ≫ g)).obj (op ⦋0⦌) := by
  have hfun : (MonoidalClosed.curry (fst K Δ[0] ≫ g)).app _ t = homVertexEquiv K B g := by
    apply (homVertexEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]
  refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 fun e => ?_⟩
  · change homVertexEquiv _ _ (s ≫ q) = (MonoidalClosed.curry (fst K Δ[0] ≫ g)).app _ t
    rw [hfun, h]
  · change IsCoCartesianEdge _ (((homVertexEquiv _ _).symm (homVertexEquiv _ _ s)).app _ e)
    rw [Equiv.symm_apply_apply]
    exact hs e

variable (k) in
/-- The factorization algebra on the point that gives each set of points over `R` the module
`R[m]`. -/
def pointShift (m : ℤ) : (factorizationAlgebras (selfSpec k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨_, vertex_mem_coCartesianSections (s := pointShiftFamily k m)
    ((Category.assoc _ _ _).trans (Shifted.toModules_comp_proj m (selfSpec k)))
    (isCoCartesianEdge_pointShiftFamily m) (yonedaEquiv (𝟙 Δ[0]))⟩

omit [CharZero k] in
/-- The point has a point over each dg algebra. -/
theorem exists_dgPoint_selfSpec (v : (DGAlgebra k) _⦋0⦌) :
    ∃ y : (Prestack.dgPoints (deRhamOfFunctor.obj (Prestack.algebraPoints (selfSpec k))) :
      SSet.{u + 1}) _⦋0⦌, (Prestack.dgPoints.algebra _).app _ y = v := by
  have key : ∀ C : ComposableArrows (CommAlgCat.{u} k) 0,
      ∃ σ, (ClassicalPrestack.ofFunctor (Prestack.algebraPoints (selfSpec k))).pointsProjection.app
        (op ⦋0⦌) σ = C := fun C =>
    ⟨ComposableArrows.mk₀ ⟨C.obj 0, Over.homMk (Over.hom _)⟩, ComposableArrows.ext₀ rfl⟩
  obtain ⟨σ, hσ⟩ := key ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ v))
  exact ⟨⟨(⟨(σ, (toAnimated k).app _ v), hσ⟩, v), rfl⟩, rfl⟩

/-- The value of the factorization algebra at a point. -/
theorem valueTuple_pointShift (m : ℤ) (y : (Prestack.dgPoints (deRhamOfFunctor.obj
      (Prestack.algebraPoints (selfSpec k))) : SSet.{u + 1}) _⦋0⦌) :
    Prestack.valueTuple _ ((factorizationAlgebras.toCurve (selfSpec k)).app _ (pointShift k m)) y =
      Shifted.tuple m (algebraOf ((Prestack.dgPoints.algebra _).app _ y)) 1 := by
  exact (congrArg tupleOf (Prestack.evaluation_eq_section _ y _)).trans rfl

variable (k) in
/-- The ground field, as a semifree algebra. -/
abbrev groundField : {A : CommDGAlgCat.{u} k // IsSemifree A} :=
  ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩

omit [CharZero k] in
/-- Over the ground field a free module on a generator of degree `m` has homology in that degree. -/
theorem not_homologyVanishes_tuple (m : ℤ) (j : Fin 1) :
    ¬ ((Shifted.tuple m (groundField k) 1).obj j).toDGModule.HomologyVanishes m := fun h => by
  let M := (Shifted.tuple m (groundField k) 1).obj j
  obtain ⟨u, -, hu⟩ := h (show (M.gen PUnit.unit).val ∈ M.toDGModule.cycles m from
    ⟨(M.gen PUnit.unit).mem, SemifreeModule.d_gen M _⟩)
  have key : ∀ x : PUnit.{u + 1} →₀ (groundAlgebra k).obj.carrier,
      SemifreeModule.extendD (groundAlgebra k).obj (fun _ => 0) x = 0 := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | single i c =>
      rw [SemifreeModule.extendD_single, smul_zero, add_zero]
      exact Finsupp.single_zero _
  exact zero_ne_one (α := k) ((DFunLike.congr_fun ((key u).symm.trans hu) PUnit.unit).trans
    Finsupp.single_eq_same)

/-- **The factorization algebra `R ↦ R[m]` on the point is connective** exactly for `m ≥ 0`. -/
theorem pointShift_mem_connective_iff {m : ℤ} :
    pointShift k m ∈ connectiveFactorizationAlgebras (selfSpec k) ↔ 0 ≤ m := by
  have key : ∀ y (n : ℤ), (∀ a, ((Prestack.valueTuple _ ((factorizationAlgebras.toCurve
      (selfSpec k)).app _ (pointShift k m)) y).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((Shifted.tuple m (algebraOf ((Prestack.dgPoints.algebra _).app _ y)) 1).obj
        a).toDGModule.HomologyVanishes n := fun y n =>
    iff_of_eq (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
      (valueTuple_pointShift m y))
  refine ⟨fun h => not_lt.1 fun hm => ?_, fun hm y a n hn => (key y n).2 (fun b z hz => ?_) a⟩
  · obtain ⟨y, hy⟩ := exists_dgPoint_selfSpec (algebraVertex (groundField k))
    have hv := (key y m).1 fun a => h y a m hm
    rw [hy] at hv
    exact not_homologyVanishes_tuple m 0 (hv 0)
  · have h₀ : z = 0 := Finsupp.ext fun i => (Submodule.mem_bot k).1
      ((IsSemifree.deg_eq_bot (algebraOf _).2 (n - m) (by omega)).le (hz.1 i))
    rw [h₀]
    exact zero_mem _

end ComplementaryLemmas
