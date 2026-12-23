import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitDecomposition
import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.GradedObject.Single

/-!
# The derived category of graded vector spaces

Let `C` be an abelian category equivalent to `ℤ`-graded `k`-vector spaces, for instance the
equivariant sheaves on a point with trivial action of the multiplicative group. An object of its
derived category with finite dimensional bigraded cohomology is the finite sum of copies of the
lines of pure weight placed in single degrees, it is determined up to isomorphism by the dimensions
of its bigraded pieces, and every finitely supported family of dimensions occurs.

## Main results

* `DerivedCategory.nonempty_iso_iff_finrank`
* `DerivedCategory.nonempty_biproduct_lines_iso`
* `DerivedCategory.exists_finrank_homology_eq`
-/

universe w v u u₁

open CategoryTheory Limits

namespace GradedVectorPoint

variable (k : Type u₁) [Field k]

/-- The graded vector space `k` in weight `j`. -/
noncomputable abbrev line (j : ℤ) : GradedObject ℤ (ModuleCat.{u₁} k) :=
  (GradedObject.single j).obj (ModuleCat.of k k)

/-- A component of a line outside its weight is zero. -/
theorem isZero_line_apply {j i : ℤ} (h : i ≠ j) : IsZero (line k j i) :=
  IsInitial.isZero (GradedObject.isInitialSingleObjApply j _ i h)

variable {k}

/-- A finite dimensional graded vector space is the coproduct of the lines on a basis. -/
theorem exists_isColimit_cofan (H : GradedObject ℤ (ModuleCat.{u₁} k)) (t : Finset ℤ)
    (hfin : ∀ j, Module.Finite k (H j)) (ht : ∀ j ∉ t, Module.finrank k (H j) = 0) :
    ∃ ι : ∀ p : (Σ j : t, Fin (Module.finrank k (H j.1))), line k p.1.1 ⟶ H,
      Nonempty (IsColimit (Cofan.mk H ι)) := by
  classical
  let b (j : ℤ) := Module.finBasis k (H j)
  let ι₀ (p : Σ j : t, Fin (Module.finrank k (H j.1))) : line k p.1.1 ⟶ H := fun i =>
    if h : i = p.1.1 then
      (GradedObject.singleObjApplyIsoOfEq _ _ i h).hom ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (b _ p.2)) ≫ eqToHom (congrArg H h).symm
    else 0
  have hι₀ (p : Σ j : t, Fin (Module.finrank k (H j.1))) :
      (GradedObject.singleObjApplyIso p.1.1 (ModuleCat.of k k)).inv ≫ ι₀ p p.1.1 =
        ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (b _ p.2)) := by
    simp [ι₀, GradedObject.singleObjApplyIso]
  refine ⟨ι₀, ⟨Cofan.IsColimit.mk _
    (fun s j => if hj : j ∈ t then
        ModuleCat.ofHom ((b j).constr ℕ fun r =>
          ((GradedObject.singleObjApplyIso j (ModuleCat.of k k)).inv ≫
            s.inj ⟨⟨j, hj⟩, r⟩ j) 1)
      else 0) ?_ ?_⟩⟩
  · intro s p
    funext i
    by_cases h : i = p.1.1
    · subst h
      apply (cancel_epi (GradedObject.singleObjApplyIso p.1.1 (ModuleCat.of k k)).inv).1
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [show (Cofan.mk H ι₀).inj p p.1.1 = ι₀ p p.1.1 from rfl, hι₀]
      beta_reduce
      rw [dif_pos p.1.2]
      ext
      simp
    · exact (isZero_line_apply k h).eq_of_src _ _
  · intro s m hm
    funext j
    by_cases hj : j ∈ t
    · rw [dif_pos hj]
      refine ModuleCat.hom_ext ((b j).ext fun r => ?_)
      have h := congrArg
        (fun φ => ((GradedObject.singleObjApplyIso j (ModuleCat.of k k)).inv ≫ φ j) 1)
        (hm ⟨⟨j, hj⟩, r⟩)
      rw [ModuleCat.hom_ofHom, Module.Basis.constr_basis]
      refine Eq.trans ?_ h
      change m j (b j r) =
        ((GradedObject.singleObjApplyIso j (ModuleCat.of k k)).inv ≫ ι₀ ⟨⟨j, hj⟩, r⟩ j ≫ m j) 1
      rw [← Category.assoc, hι₀ ⟨⟨j, hj⟩, r⟩]
      simp
    · have : Subsingleton (H j) := Module.finrank_zero_iff.1 (ht j hj)
      exact (ModuleCat.isZero_of_subsingleton (H j)).eq_of_src _ _

/-- Finite dimensional graded vector spaces are isomorphic exactly when the dimensions agree. -/
theorem nonempty_iso_iff_finrank {X Y : GradedObject ℤ (ModuleCat.{u₁} k)}
    (hX : ∀ j, Module.Finite k (X j)) (hY : ∀ j, Module.Finite k (Y j)) :
    Nonempty (X ≅ Y) ↔ ∀ j, Module.finrank k (X j) = Module.finrank k (Y j) := by
  refine ⟨fun ⟨e⟩ j => ((GradedObject.eval j).mapIso e).toLinearEquiv.finrank_eq, fun h => ?_⟩
  exact ⟨GradedObject.isoMk _ _ fun j =>
    (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (h j)).some.toModuleIso⟩

end GradedVectorPoint

namespace DerivedCategory

open GradedVectorPoint

variable {k : Type u₁} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [HasDerivedCategory.{w} C] (e : C ≌ GradedObject ℤ (ModuleCat.{u₁} k))

include e in
omit [Abelian C] [HasDerivedCategory.{w} C] in
/-- A category equivalent to graded vector spaces has split monomorphisms. -/
theorem splitMonoCategory_of_equivalence_graded : SplitMonoCategory C :=
  have := ModuleCat.splitMonoCategory.{u₁, u₁} k
  have := splitMonoCategory_gradedObject (C := ModuleCat.{u₁} k) ℤ
  Functor.splitMonoCategoryImpOfIsEquivalence e.inverse

/-- The weight `j` part of the degree `i` cohomology. -/
noncomputable abbrev weightPiece (X : DerivedCategory C) (i j : ℤ) : ModuleCat.{u₁} k :=
  e.functor.obj ((homologyFunctor C i).obj X) j

include e in
/-- Objects with finite dimensional bigraded cohomology are isomorphic exactly when the dimensions
of all bigraded pieces agree. -/
theorem nonempty_iso_iff_finrank {X Y : DerivedCategory C}
    (hX : ∀ i j, Module.Finite k (weightPiece e X i j))
    (hY : ∀ i j, Module.Finite k (weightPiece e Y i j)) :
    Nonempty (X ≅ Y) ↔ ∀ i j, Module.finrank k (weightPiece e X i j) =
      Module.finrank k (weightPiece e Y i j) := by
  have := splitMonoCategory_of_equivalence_graded e
  rw [nonempty_iso_iff_homology]
  refine forall_congr' fun i => ?_
  rw [← GradedVectorPoint.nonempty_iso_iff_finrank (hX i) (hY i)]
  exact ⟨fun ⟨f⟩ => ⟨e.functor.mapIso f⟩, fun ⟨f⟩ => ⟨e.functor.preimageIso f⟩⟩

attribute [local instance] Abelian.hasFiniteBiproducts in
include e in
/-- An object with finite dimensional, finitely supported bigraded cohomology is the sum, over
degrees `i` and weights `j`, of as many lines of weight `j` in degree `i` as the dimension of that
piece. -/
theorem nonempty_biproduct_lines_iso (X : DerivedCategory C) (s t : Finset ℤ)
    (hfin : ∀ i j, Module.Finite k (weightPiece e X i j))
    (hs : ∀ i ∉ s, IsZero ((homologyFunctor C i).obj X))
    (ht : ∀ i, ∀ j ∉ t, Module.finrank k (weightPiece e X i j) = 0) :
    Nonempty ((⨁ fun p : (Σ i : s, Σ j : t, Fin (Module.finrank k (weightPiece e X i.1 j.1))) =>
      (singleFunctor C p.1.1).obj (e.inverse.obj (line k p.2.1.1))) ≅ X) := by
  have := splitMonoCategory_of_equivalence_graded e
  obtain ⟨θ⟩ := nonempty_biproduct_single_homology_iso X s hs
  have hi (i : s) : Nonempty ((⨁ fun q : (Σ j : t,
      Fin (Module.finrank k (weightPiece e X i.1 j.1))) => e.inverse.obj (line k q.1.1)) ≅
        (homologyFunctor C i.1).obj X) := by
    obtain ⟨ι, ⟨hc⟩⟩ := exists_isColimit_cofan
      (e.functor.obj ((homologyFunctor C i.1).obj X)) t (hfin i.1) (ht i.1)
    exact ⟨(biproduct.isColimit _).coconePointUniqueUpToIso
      (isColimitCofanMkObjOfIsColimit e.inverse _ ι hc) ≪≫ (e.unitIso.app _).symm⟩
  exact ⟨(biproductBiproductIso
    (fun i : s => Σ j : t, Fin (Module.finrank k (weightPiece e X i.1 j.1)))
    (fun i q => (singleFunctor C i.1).obj (e.inverse.obj (line k q.1.1)))).symm ≪≫
      biproduct.mapIso (fun i : s =>
    ((singleFunctor C i.1).mapBiproduct _).symm ≪≫
      (singleFunctor C i.1).mapIso (hi i).some) ≪≫ θ⟩

include e in
/-- Every finitely supported family of dimensions is the bigraded cohomology of an object, whose
cohomology vanishes outside the finitely many degrees of the support. -/
theorem exists_finrank_homology_eq (d : ℤ × ℤ →₀ ℕ) :
    ∃ X : DerivedCategory C, (∀ i j, Module.Finite k (weightPiece e X i j)) ∧
      (∀ i j, Module.finrank k (weightPiece e X i j) = d (i, j)) ∧
      ∀ i ∉ d.support.image Prod.fst, IsZero ((homologyFunctor C i).obj X) := by
  let H : GradedObject ℤ C := fun i => e.inverse.obj fun j => ModuleCat.of k (Fin (d (i, j)) → k)
  refine ⟨(HomologicalComplex.ofGradedObject C (ComplexShape.up ℤ) ⋙ Q).obj H, ?_⟩
  let η (i : ℤ) := (GradedObject.eval i).mapIso ((ofGradedObjectCompGradedHomologyIso C).app H)
  let ε (i j : ℤ) := (GradedObject.eval j).mapIso
    (e.functor.mapIso (η i) ≪≫ e.counitIso.app _)
  refine ⟨fun i j =>
    Module.Finite.of_basis ((Pi.basisFun k (Fin (d (i, j)))).map (ε i j).toLinearEquiv.symm),
    fun i j => ?_, fun i hi => ?_⟩
  · exact (ε i j).toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun k)
  · refine IsZero.of_iso (IsZero.of_iso ?_ (η i)) (Iso.refl _)
    refine e.inverse.map_isZero ?_
    rw [IsZero.iff_id_eq_zero]
    funext j
    have h0 : d (i, j) = 0 := by
      by_contra h
      exact hi (Finset.mem_image.2 ⟨(i, j), Finsupp.mem_support_iff.2 h, rfl⟩)
    have : Subsingleton (Fin (d (i, j)) → k) := by rw [h0]; infer_instance
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _

end DerivedCategory
