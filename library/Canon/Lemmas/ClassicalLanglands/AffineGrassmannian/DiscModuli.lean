/-
Trivialised torsors on the disc as admissible lattices.
-/
import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.QuotientIso

/-!
# Torsors on the disc trivialised on the punctured disc

For an affine group with a normalised integral and a generating comatrix, the isomorphism classes
of torsors on `Spec R⟦t⟧` with a trivialisation on `Spec R((t))` are the admissible lattices in
`R((t))ⁿ`, naturally in the algebra `R`. A torsor with a section over the disc corresponds to the
translate of the standard lattice by the loop that moves the trivialisation to the section.

## Main definitions

* `HopfAlgebra.MatrixModel.discClassEquiv`: the bijection.
* `HopfAlgebra.MatrixModel.torsorGrassmannianIso`: the affine Grassmannian of torsors is the
  functor of admissible lattices.

## Main results

* `HopfAlgebra.MatrixModel.discClassEquiv_pullback`: naturality.
* `HopfAlgebra.MatrixModel.classLattice_eq_pointLattice`: torsors with a section.
* `HopfAlgebra.MatrixModel.discClassEquiv_trivial_lift`: the trivial torsor with a loop.
* `HopfAlgebra.MatrixModel.cosetToTorsorGrassmannian_comp_iso`: the coset `g L⁺G` goes to
  `g R⟦t⟧ⁿ`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv PowerSeries Matrix
  RightComodule AlgebraicGeometry AlgebraicGeometry.TrivialisedTorsor
open scoped MonObj TensorProduct

namespace HopfAlgebra

section Point

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {S K : Type*} [CommRing S]
  [Algebra k S] [CommRing K] [Algebra k K] [Algebra S K] [IsScalarTower k S K]
  {n : ℕ} {c : Fin n → Fin n → H}

/-- If a point of the group is integral on a torsor order, then the lattice of the order is that
of the point. -/
theorem IsTorsorOrder.latticeOf_eq_pointLattice {ν : H →ₗ[k] k} (hν : IsNormalizedIntegral ν)
    (hc : FDComod.IsComatrix (k := k) c) {T : Subalgebra S (K ⊗[k] H)} (hT : IsTorsorOrder T)
    (g : H →ₐ[k] K) (h : ∀ t ∈ T,
      Algebra.TensorProduct.productMap (AlgHom.id k K) g t ∈ (algebraMap S K).range) :
    latticeOf k c T = pointLattice S c g := by
  refine le_antisymm (fun v hv i ↦ ?_) fun w hw ↦ ?_
  · have := h _ (hv i)
    rwa [productMap_colCoord] at this
  · obtain ⟨-, m, v, φ, hv, hφ, hres⟩ := hT.isFrameLattice hν hc
    have hcomb : w = ∑ a, (φ a ⬝ᵥ w) • v a := by
      conv_lhs => rw [← one_mulVec w, ← hres, sum_mulVec]
      simp [vecMulVec_mulVec]
    rw [hcomb]
    refine sum_mem fun a _ ↦ ?_
    have hsplit : φ a ⬝ᵥ w = (φ a ᵥ* pointMatrix c g) ⬝ᵥ (pointMatrix c (inversePoint g) *ᵥ w) := by
      rw [← dotProduct_mulVec, mulVec_mulVec, pointMatrix_mul_inv hc, one_mulVec]
    obtain ⟨s, hs⟩ : φ a ⬝ᵥ w ∈ (algebraMap S K).range := by
      rw [hsplit]
      refine sum_mem fun j _ ↦ mul_mem ?_ (hw j)
      have := h _ (hφ a j)
      rwa [productMap_rowCoord] at this
    rw [← hs, algebraMap_smul]
    exact Submodule.smul_mem _ s fun i ↦ hv a i

end Point

namespace MatrixModel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  (M : MatrixModel k H)

section Section

variable {S K : Type u} [CommRing S] [Algebra k S] [CommRing K] [Algebra k K] [Algebra S K]
  [IsScalarTower k S K] [FaithfulSMul S K]

/-- If translating the trivialisation by a point `g` of the group gives the restriction of a
point over the base, then the lattice of the torsor is the translate of the standard lattice by `g`. -/
theorem classLattice_eq_pointLattice
    (a : TrivialisedTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (algHomEquivSpec (IsScalarTower.toAlgHom k S K)))
    (σ : (Spec (.of S)).asOver (Spec (.of k)) ⟶ a.torsor.tot) (g : H →ₐ[k] K)
    (h : lift a.triv (algHomEquivSpec g) ≫ a.torsor.act =
      algHomEquivSpec (IsScalarTower.toAlgHom k S K) ≫ σ) :
    M.classLattice a.toClass = pointLattice S M.c g := by
  rw [classLattice, Class.orderEquiv_toClass]
  refine a.isOrderOf_order.isTorsorOrder.latticeOf_eq_pointLattice M.isIntegral M.isComatrix g
    fun t ht ↦ ?_
  obtain ⟨A, _, _, _, _, ρ, hρ, e, hm, x, hx, hxs, hT⟩ := a.isOrderOf_order
  rw [← hT] at ht
  obtain ⟨b, rfl⟩ := (hρ.mem_pointOrder x hx hm.isTorsor.isInvariantOver).1 ht
  let q : A →ₐ[k] S := algHomEquivSpec.symm (σ ≫ e.hom)
  have hq : hρ.act x (toConv g) = (IsScalarTower.toAlgHom k S K).comp q := by
    refine SchemeTorsor.algHomEquivSpec_inv_injective (e := e) ?_
    rw [← hm.lift_act, hxs, algHomEquivSpec_comp, Category.assoc]
    refine h.trans (congrArg (_ ≫ ·) ?_)
    simp [q]
  refine ⟨q b, (DFunLike.congr_fun hq b).symm.trans ?_⟩
  rw [hρ.act_apply, hρ.pointEmbedding_apply]
  induction ρ.coact b using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => simp
  | add u v hu hv => simp only [map_add, hu, hv]

end Section

variable (R : CommAlgCat.{u} k)

/-- **Classes of torsors on the disc trivialised on the punctured disc are admissible lattices.**
-/
def discClassEquiv : Class ((Spec (.of H)).asOver (Spec (.of k))) (puncturedDiscInclusion k R) ≃
    M.latticeFunctor.obj R :=
  Equiv.ofBijective
    (fun cls ↦ ⟨M.classLattice (S := (R : Type u)⟦X⟧) (K := LaurentSeries R) cls,
      M.isFrameLattice_classLattice _, M.isAdmissible_classLattice _⟩)
    ⟨fun c _ hcd ↦ (M.existsUnique_classLattice_eq (M.isFrameLattice_classLattice c)
      (M.isAdmissible_classLattice c)).unique rfl (congrArg Subtype.val hcd).symm,
    fun Λ ↦ ((M.existsUnique_classLattice_eq Λ.2.1 Λ.2.2).exists).imp fun _ h ↦ Subtype.ext h⟩

variable {R}

/-- The lattice of a class. -/
theorem discClassEquiv_apply
    (cls : Class ((Spec (.of H)).asOver (Spec (.of k))) (puncturedDiscInclusion k R)) :
    (M.discClassEquiv R cls).1 =
      M.classLattice (S := (R : Type u)⟦X⟧) (K := LaurentSeries R) cls :=
  rfl

/-- **Naturality in the algebra**: inverse image along the map of discs is the image of the
lattice. -/
theorem discClassEquiv_pullback {R' : CommAlgCat.{u} k} (φ : R ⟶ R')
    (f : discOver k R' ⟶ discOver k R) (g : puncturedDiscOver k R' ⟶ puncturedDiscOver k R)
    (hf : f = algHomEquivSpec (PowerSeries.mapAlgHom φ.hom))
    (hg : g = algHomEquivSpec (LaurentSeries.mapCoeffAlgHom φ.hom))
    (w : g ≫ puncturedDiscInclusion k R = puncturedDiscInclusion k R' ≫ f)
    (cls : Class ((Spec (.of H)).asOver (Spec (.of k))) (puncturedDiscInclusion k R)) :
    M.discClassEquiv R' (cls.pullback f g w) = M.latticeFunctor.map φ (M.discClassEquiv R cls) := by
  subst hf hg
  exact Subtype.ext (M.classLattice_pullback (PowerSeries.mapAlgHom φ.hom)
    (LaurentSeries.mapCoeffAlgHom φ.hom) w cls)

/-- A torsor with a section over the disc has the lattice of the loop that moves the
trivialisation to the section. -/
theorem discClassEquiv_eq_pointLattice
    (a : TrivialisedTorsor ((Spec (.of H)).asOver (Spec (.of k))) (puncturedDiscInclusion k R))
    (σ : discOver k R ⟶ a.torsor.tot)
    (g : H →ₐ[k] LaurentSeries R)
    (h : lift a.triv (algHomEquivSpec g) ≫ a.torsor.act = puncturedDiscInclusion k R ≫ σ) :
    (M.discClassEquiv R a.toClass).1 = pointLattice (R : Type u)⟦X⟧ M.c g :=
  M.classLattice_eq_pointLattice a σ g h

/-- **The trivial torsor with a loop**: trivialised by the inverse of the loop `g`, it has the
lattice `g R⟦t⟧ⁿ`. -/
theorem discClassEquiv_trivial_lift [Flat ((Spec (.of H)).asOver (Spec (.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (.of k))).hom]
    (g : H →ₐ[k] LaurentSeries R) :
    (M.discClassEquiv R (TrivialisedTorsor.toClass
      { torsor := SchemeTorsor.trivial _ (discOver k R)
        triv := lift (puncturedDiscInclusion k R)
          (algHomEquivSpec g : puncturedDiscOver k R ⟶ _)⁻¹
        triv_proj := lift_fst _ _ })).1 = pointLattice (R : Type u)⟦X⟧ M.c g := by
  refine M.discClassEquiv_eq_pointLattice _ (lift (𝟙 _) 1) g ?_
  -- the action of the group on the trivial torsor, on points
  have act_eq : ∀ {C : Type (u + 1)} [Category.{u} C] [CartesianMonoidalCategory C] {G U Y : C}
      [GrpObj G] (j : U ⟶ Y) (a : U ⟶ G),
      lift (lift j a⁻¹) a ≫ lift (fst _ _ ≫ fst Y G) ((fst _ _ ≫ snd Y G) * snd _ _) =
        j ≫ lift (𝟙 Y) 1 :=
    fun j a ↦ CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [MonObj.comp_mul])
  exact act_eq (puncturedDiscInclusion k R) _

/-- **The affine Grassmannian of torsors is the functor of admissible lattices.** -/
def torsorGrassmannianIso :
    torsorGrassmannian ((Spec (.of H)).asOver (Spec (.of k))) ≅
      M.latticeFunctor ⋙ uliftFunctor.{u + 1} :=
  NatIso.ofComponents
    (fun R ↦ Equiv.toIso (X := (torsorGrassmannian ((Spec (.of H)).asOver (Spec (.of k)))).obj R)
      (Y := (M.latticeFunctor ⋙ uliftFunctor.{u + 1}).obj R)
      ((M.discClassEquiv R).trans Equiv.ulift.{u + 1, u}.symm))
    fun φ ↦ ConcreteCategory.hom_ext (C := Type (u + 1)) _ _ fun cls ↦ congrArg ULift.up
      (M.discClassEquiv_pullback φ _ _ rfl rfl (puncturedDiscOverMap_comp φ) cls)

/-- The lattice of a class, as the value of the isomorphism. -/
theorem torsorGrassmannianIso_hom_app (R : CommAlgCat.{u} k)
    (cls : (torsorGrassmannian ((Spec (.of H)).asOver (Spec (.of k)))).obj R) :
    M.torsorGrassmannianIso.hom.app R cls = ULift.up (M.discClassEquiv R cls) :=
  rfl

/-- **The map from cosets of loops is the lattice of a coset.** -/
theorem cosetToTorsorGrassmannian_comp_iso :
    cosetToTorsorGrassmannian k H ≫ M.torsorGrassmannianIso.hom =
      Functor.whiskerRight M.cosetToLattice uliftFunctor.{u + 1} := by
  refine NatTrans.ext (funext fun R ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
  obtain ⟨c⟩ := c
  induction c using Quotient.inductionOn' with
  | h g =>
    refine congrArg ULift.up (Subtype.ext ?_)
    refine Eq.trans ?_ (M.discClassEquiv_trivial_lift g.val.ofConv)
    show (M.discClassEquiv R (loopTorsorClass k H R g)).1 = _
    rw [loopTorsorClass, show loopSection k H R g⁻¹ = (loopSection k H R g)⁻¹ from
      eq_inv_of_mul_eq_one_left (by
        rw [← loopSection_mul, inv_mul_cancel]
        exact algHomEquivSpec_one)]
    rfl

end MatrixModel

end HopfAlgebra

end
