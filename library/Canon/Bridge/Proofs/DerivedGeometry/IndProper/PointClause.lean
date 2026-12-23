import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointScalars
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.ClassicalLanglands.DeRham.Finiteness
import Canon.Lemmas.DerivedGeometry.DGModule.GroundDualHomotopy
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive

/-!
# The value at the point of a left adjoint of pullback

Let `L` be left adjoint to a functor `G` from D-modules on the point to a quasicategory with
additive homotopy category, and `one` an object. A map from `L one` into a shift of the field is at once a functional on the
homology of `L one` and a map from `one` into the image of the shift. So if the latter maps are
`Ext(O, O)` on a smooth proper scheme of dimension `d`, linearly up to an automorphism of the
field, and these spaces are symmetric about `d`, then `L one` has in degree `i` the de Rham cohomology in degree
`i + 2d`.

## Main results

* `DerivedGeometry.Prestack.hasPointCohomology_of_eq`: cohomology read off from a module.
* `DerivedGeometry.Prestack.exists_dual_semilinear`: the functionals on the homology of `L one`.
* `DerivedGeometry.Prestack.hasPointCohomology_leftAdjoint`: the point clause.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat
open AlgebraicGeometry (Smooth SmoothOfRelativeDimension IsProper Scheme)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- The cohomology of a D-module on the point is the homology of any module that is its value. -/
theorem hasPointCohomology_of_eq {x : (QCoh (deRham (point k)) : SSet.{u + 1}) _⦋0⦌}
    {M : SemifreeModule (groundAlgebra k).obj}
    (hM : (underlyingEvaluation (deRham (point k)) (groundDeRhamPoint k)).app _ x =
      moduleObject (GroundModules.ground k) M) {i : ℤ} {V : ModuleCat.{u} k}
    (e : M.toDGModule.homology (-i) ≃+ V)
    (he : ∀ (c : k) (h : M.toDGModule.homology (-i)),
      e (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • h) = c • e h) :
    HasPointCohomology x i V := by
  suffices ∀ T : (moduleCategory (GroundModules.ground k)) _⦋0⦌,
      T = moduleObject (GroundModules.ground k) M →
      ∀ a, ∃ e : ((tupleOf T.1.1).obj a).toDGModule.homology (-i) ≃+ V,
        ∀ (c : k) (h : ((tupleOf T.1.1).obj a).toDGModule.homology (-i)),
          e (algebraMap k (CommDGAlgCat.zeroHomology (tupleOf T.1.1).alg.1) c • h) = c • e h from
    this _ hM
  rintro _ rfl a
  exact ⟨e, he⟩

variable {C : QCat.{u + 1}} [Preadditive (hoFunctor.obj C.obj)]
  [HasFiniteBiproducts (hoFunctor.obj C.obj)]
  (hP : Quasicategory (QCoh (deRham (point k)) : SSet.{u + 1}))
  {L : C ⟶ ⟨QCoh (deRham (point k)), hP⟩} {G : ⟨QCoh (deRham (point k)), hP⟩ ⟶ C}

/-- **The functionals on the homology of `L one` are the maps from `one` into the images of the
shifts of the field**, semilinearly if the latter are. -/
theorem exists_dual_semilinear (adj : InfinityCat.Adjunction L G) (one : C.obj _⦋0⦌)
    {M : SemifreeModule (groundAlgebra k).obj}
    (hM : (underlyingEvaluation (deRham (point k)) (groundDeRhamPoint k)).app _
      (L.hom.app _ one) = moduleObject (GroundModules.ground k) M) {n : ℤ}
    [Module k (M.toDGModule.homology n)]
    (hsmul : ∀ (c : k) (z : M.toDGModule.homology n),
      c • z = algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • z)
    {u : hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1})} (hu : IsShiftedField n u)
    {W : Type*} [AddCommGroup W] [Module k W] (τ : k → k) :
    ∀ (β : ((hoObj one : hoFunctor.obj C.obj) ⟶ (hoFunctor.map G.hom).toFunctor.obj u) →+ W),
      Function.Bijective β →
      (∀ (c : k) (σ : u ⟶ u), (hoEvaluation k).map σ = hoScalar c _ →
        ∀ f, β (f ≫ (hoFunctor.map G.hom).toFunctor.map σ) = τ c • β f) →
      ∃ e : Module.Dual k (M.toDGModule.homology n) ≃+ W, ∀ c x, e (c • x) = τ c • e x := by
  intro β hβ hlin
  have hQ := isStableCategory_qcoh (deRham (point k))
  have hR := isStableCategory_moduleCategory (GroundModules.ground k)
  let := hoPreadditive hQ
  let := hoPreadditive hR
  have : HasFiniteBiproducts (hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1})) :=
    hasFiniteBiproducts_hoFunctor hQ
  have : HasFiniteBiproducts (hoFunctor.obj (moduleCategory (GroundModules.ground k))) :=
    hasFiniteBiproducts_hoFunctor hR
  have := hasBinaryBiproducts_of_finite_biproducts
    (hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1}))
  have := hasBinaryBiproducts_of_finite_biproducts
    (hoFunctor.obj (moduleCategory (GroundModules.ground k)))
  have := hasBinaryBiproducts_of_finite_biproducts (hoFunctor.obj C.obj)
  have : (hoEvaluation k).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingEvaluation_groundDeRhamPoint k)
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (hoEvaluation k)
  have : (hoEvaluation k).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let A : (hoFunctor.map L.hom).toFunctor ⊣ (hoFunctor.map G.hom).toFunctor :=
    adj.homotopyCategoryAdjunction
  have := A.rightAdjoint_preservesLimits
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (hoFunctor.map G.hom).toFunctor
  have : (hoFunctor.map G.hom).toFunctor.Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  have := A.left_adjoint_additive
  obtain ⟨e⟩ := hu
  obtain ⟨φ, hφ, hφs⟩ := GroundDual.exists_hom_bijective_dual M n e hsmul
  let X : hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1}) :=
    (hoFunctor.map L.hom).toFunctor.obj (hoObj one)
  have hX : (hoObj (moduleObject (GroundModules.ground k) M) :
      hoFunctor.obj (moduleCategory (GroundModules.ground k))) = (hoEvaluation k).obj X :=
    (congrArg hoObj hM).symm
  let ψ : (X ⟶ u) →+ Module.Dual k (M.toDGModule.homology n) :=
    φ.comp ((Preadditive.leftComp _ (eqToHom hX)).comp (hoEvaluation k).mapAddHom)
  have hψ : Function.Bijective ψ :=
    hφ.comp ((Iso.homFromEquiv (eqToIso hX.symm)).bijective.comp
      (Functor.FullyFaithful.ofFullyFaithful (hoEvaluation k)).homEquiv.bijective)
  let ξ : (X ⟶ u) →+ W := β.comp (A.homAddEquiv (hoObj one) u).toAddMonoidHom
  have hξ : Function.Bijective ξ := hβ.comp (A.homAddEquiv (hoObj one) u).bijective
  refine ⟨(AddEquiv.ofBijective ψ hψ).symm.trans (AddEquiv.ofBijective ξ hξ), fun c x => ?_⟩
  obtain ⟨f, rfl⟩ := hψ.2 x
  let σ := (hoEvaluation k).preimage (hoScalar c ((hoEvaluation k).obj u))
  have hσ : (hoEvaluation k).map σ = hoScalar c _ := (hoEvaluation k).map_preimage _
  have h₁ : ψ (f ≫ σ) = c • ψ f := by
    refine Eq.trans ?_ (hφs c (eqToHom hX ≫ (hoEvaluation k).map f))
    change φ (eqToHom hX ≫ (hoEvaluation k).map (f ≫ σ)) = _
    rw [Functor.map_comp, hσ, ← Category.assoc]
  have h₂ : ξ (f ≫ σ) = τ c • ξ f :=
    (congrArg β (A.homEquiv_naturality_right f σ)).trans (hlin c σ hσ _)
  change ξ ((AddEquiv.ofBijective ψ hψ).symm (c • ψ f)) =
    τ c • ξ ((AddEquiv.ofBijective ψ hψ).symm (ψ f))
  have hs (g : X ⟶ u) : (AddEquiv.ofBijective ψ hψ).symm (ψ g) = g :=
    (AddEquiv.ofBijective ψ hψ).symm_apply_apply g
  rw [← h₁, hs, hs, h₂]

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf

/-- **The point clause**: if the maps from `one` into the images of the shifts of the field are
`Ext(O, O)` on a smooth proper scheme of dimension `d`, linearly up to an automorphism of the
field, and these are symmetric about `d`, then `L one` has in degree `i` the de Rham cohomology in degree `i + 2d`, and nothing below
degree `-2d`. -/
theorem hasPointCohomology_leftAdjoint (adj : InfinityCat.Adjunction L G) (one : C.obj _⦋0⦌)
    (Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (d : ℕ)
    [SmoothOfRelativeDimension d Y₀.hom] [Smooth Y₀.hom] [IsProper Y₀.hom]
    (hExt : ∀ n : ℕ, ∃ u, IsShiftedField (k := k) n u ∧
        ∃ β : ((hoObj one : hoFunctor.obj C.obj) ⟶ (hoFunctor.map G.hom).toFunctor.obj u) →+
            CategoryTheory.Abelian.Ext (structureModule Y₀) (structureModule Y₀) n,
          Function.Bijective β ∧ ∃ τ : k ≃+* k, ∀ (c : k) (σ : u ⟶ u),
            (hoEvaluation k).map σ = hoScalar c _ →
              ∀ f, β (f ≫ (hoFunctor.map G.hom).toFunctor.map σ) = τ c • β f)
    (hNeg : ∀ n : ℤ, n < 0 → ∃ u, IsShiftedField (k := k) n u ∧
      Subsingleton ((hoObj one : hoFunctor.obj C.obj) ⟶ (hoFunctor.map G.hom).toFunctor.obj u))
    (hDual : ∀ i j, i + j = 2 * d →
      Module.finrank k (CategoryTheory.Abelian.Ext (structureModule Y₀) (structureModule Y₀) i) =
        Module.finrank k
          (CategoryTheory.Abelian.Ext (structureModule Y₀) (structureModule Y₀) j)) :
    (∀ (i : ℤ) (m : ℕ), (m : ℤ) = i + 2 * d →
      HasPointCohomology (L.hom.app _ one) i
        ((ClassicalLanglands.deRhamCohomology Y₀ m).obj (DModule.structureSheaf Y₀).obj)) ∧
      ∀ i : ℤ, i < -2 * (d : ℤ) →
        HasPointCohomology (L.hom.app _ one) i (ModuleCat.of k PUnit) := by
  obtain ⟨M, hM⟩ := exists_eq_moduleObject
    ((underlyingEvaluation (deRham (point k)) (groundDeRhamPoint k)).app _ (L.hom.app _ one))
  let : ∀ n, Module k (M.toDGModule.homology n) := fun n =>
    Module.compHom _ (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)))
  -- the homology in degree `n` is dual to `Ext^n`, and vanishes in negative degrees
  have hpos (n : ℕ) : Module.Finite k (M.toDGModule.homology n) ∧
      Module.finrank k (M.toDGModule.homology n) = Module.finrank k
        (CategoryTheory.Abelian.Ext (structureModule Y₀) (structureModule Y₀) n) := by
    obtain ⟨u, hu, β, hβ, τ, hlin⟩ := hExt n
    obtain ⟨e, he⟩ := exists_dual_semilinear hP adj one hM (fun _ _ => rfl) hu τ β hβ hlin
    have := ClassicalLanglands.finite_ext_structureModule (X := Y₀) d n
    have hr := rank_eq_of_equiv_equiv τ e τ.bijective he
    have hfin : Module.Finite k (Module.Dual k (M.toDGModule.homology n)) :=
      Module.rank_lt_aleph0_iff.1 (hr.trans_lt (Module.rank_lt_aleph0_iff.2 this))
    exact ⟨(Module.finite_dual_iff k).1 hfin,
      (Subspace.dual_finrank_eq).symm.trans (congrArg Cardinal.toNat hr)⟩
  have hneg (n : ℤ) (hn : n < 0) : Subsingleton (M.toDGModule.homology n) := by
    obtain ⟨u, hu, hs⟩ := hNeg n hn
    obtain ⟨e, -⟩ := exists_dual_semilinear hP adj one hM (fun _ _ => rfl) hu id
      (0 : _ →+ PUnit.{1}) ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, rfl⟩⟩
      fun _ _ _ _ => Subsingleton.elim _ _
    have := e.toEquiv.subsingleton
    exact (Module.eval_apply_injective k).subsingleton
  have key (i : ℤ) (V : ModuleCat.{u} k) (e : M.toDGModule.homology (-i) ≃ₗ[k] V) :
      HasPointCohomology (L.hom.app _ one) i V :=
    hasPointCohomology_of_eq hM e.toAddEquiv fun c h => e.map_smul c h
  refine ⟨fun i m hm => key i _ (Nonempty.some ?_), fun i hi => key i _ (Nonempty.some ?_)⟩
  · by_cases h : 0 < i
    · have := hneg (-i) (by omega)
      have : Subsingleton ((ClassicalLanglands.deRhamCohomology Y₀ m).obj
          (DModule.structureSheaf Y₀).obj) :=
        ClassicalLanglands.subsingleton_ext_structureModule_of_lt (X := Y₀) d (by omega)
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
      rw [hn]
      obtain ⟨_, hr⟩ := hpos n
      have : Module.Finite k ((ClassicalLanglands.deRhamCohomology Y₀ m).obj
          (DModule.structureSheaf Y₀).obj) :=
        ClassicalLanglands.finite_ext_structureModule (X := Y₀) d m
      exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
        (hr.trans (hDual n m (by omega)))
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    rw [hn]
    obtain ⟨_, hr⟩ := hpos n
    have := ClassicalLanglands.subsingleton_ext_structureModule_of_lt (X := Y₀) d
      (show 2 * d < n by omega)
    exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (hr.trans (Module.finrank_zero_of_subsingleton.trans Module.finrank_zero_of_subsingleton.symm))

end DerivedGeometry.Prestack

end
