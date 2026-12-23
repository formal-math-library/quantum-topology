import Canon.Lemmas.Checks.ReductivePoints.Connected
import Canon.Lemmas.Checks.ReductivePoints.Representations
import Canon.Lemmas.Hopf.ReductivePoints.Reductive

/-!
# Reductive groups as functors of points and as groups of matrices

`AlgebraicGroup.IsReductive` is a property of an affine group over a perfect field, given as a
functor from commutative algebras to groups; `LinearAlgebraicGroup.IsReductive` is a property of a
group of complex matrices. An affine group over the complex numbers with a smooth algebra of
functions has a faithful representation, and it is reductive exactly when the group of the matrices
of its complex points is.

## Main results

* `Checks.ReductivePoints.isReductive_points_iff`
-/

open CategoryTheory TensorProduct WithConv HopfPoint AffineGroup LinearAlgebraicGroup

noncomputable section

namespace Checks.ReductivePoints

section Reduced

/-- A reduced algebra over the complex numbers is geometrically reduced. -/
theorem isGeometricallyReduced_of_isReduced {A : Type*} [CommRing A] [Algebra ℂ A] [IsReduced A] :
    Algebra.IsGeometricallyReduced ℂ A := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  let σ : AlgebraicClosure ℂ ≃ₐ[ℂ] ℂ := IsAlgClosure.equiv ℂ _ _
  let e : AlgebraicClosure ℂ ⊗[ℂ] A ≃ₐ[ℂ] A :=
    (Algebra.TensorProduct.congr σ AlgEquiv.refl).trans (Algebra.TensorProduct.lid ℂ A)
  exact isReduced_of_injective e e.injective

end Reduced

section Functor

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- The chosen coordinate ring of the functor of points of `H` is `H`. -/
theorem exists_coordinateEquiv (H : Type) [CommRing H] [HopfAlgebra ℂ H] :
    ∃ e : H ≃ₐ[ℂ] (points ℂ H ⋙ forget GrpCat).coreprX,
      ∀ {R : CommAlgCat.{0} ℂ} (g : (points ℂ H).obj R) (a : H),
        ((points ℂ H ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom (e a) =
          Points.hom (R := R) g a := by
  let r := (points ℂ H ⋙ forget GrpCat).corepresentableBy
  let j := (pointsCorepresentableBy ℂ H).isoCoreprX
  refine ⟨CommAlgCat.algEquivOfIso j, fun {R} g a => ?_⟩
  have key : (pointsCorepresentableBy ℂ H).homEquiv.symm g = j.hom ≫ r.homEquiv.symm g := by
    apply (pointsCorepresentableBy ℂ H).homEquiv.injective
    rw [Equiv.apply_symm_apply, Functor.CorepresentableBy.homEquiv_comp]
    have h : (pointsCorepresentableBy ℂ H).homEquiv j.hom = r.homEquiv (𝟙 _) :=
      (pointsCorepresentableBy ℂ H).homEquiv.apply_symm_apply _
    rw [h, ← Functor.CorepresentableBy.homEquiv_eq, Equiv.apply_symm_apply]
  exact (ConcreteCategory.congr_hom key a).symm

/-- Reductivity of the group of points of a smooth algebra `H`, read on `H`. -/
theorem isReductive_points_iff_forall [Algebra.Smooth ℂ H] :
    AlgebraicGroup.IsReductive (points ℂ H) ↔
      ∀ (I : Ideal H) (S : ∀ R : CommAlgCat.{0} ℂ, Subgroup ((points ℂ H).obj R)),
        (∀ (R : CommAlgCat.{0} ℂ) (g : (points ℂ H).obj R),
          g ∈ S R ↔ ∀ a ∈ I, Points.hom (R := R) g a = 0) →
        (∀ R, (S R).Normal) → ConnectedSpace (PrimeSpectrum (H ⧸ I)) → IsReduced (H ⧸ I) →
        (∀ h ∈ S (.of ℂ (AlgebraicClosure ℂ)), ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
          [FiniteDimensional ℂ V]
          (ρ : AlgebraicGeometry.AffineGroupScheme.Representation (points ℂ H) V),
            IsNilpotent (((ρ.app (.of ℂ (AlgebraicClosure ℂ))).hom h).1 - 1)) →
        S (.of ℂ (AlgebraicClosure ℂ)) = ⊥ := by
  obtain ⟨e, he⟩ := exists_coordinateEquiv H
  have hmem {I : Ideal (points ℂ H ⋙ forget GrpCat).coreprX} {R : CommAlgCat.{0} ℂ}
      (g : (points ℂ H).obj R) :
      I ≤ RingHom.ker ((points ℂ H ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom ↔
        ∀ a ∈ I.comap (e : H →+* _), Points.hom (R := R) g a = 0 := by
    constructor
    · intro h a ha
      exact (he g a).symm.trans (h ha)
    · intro h x hx
      obtain ⟨a, rfl⟩ := e.surjective x
      exact (he g a).trans (h a hx)
  let q (I : Ideal (points ℂ H ⋙ forget GrpCat).coreprX) :
      (H ⧸ I.comap (e : H →+* _)) ≃ₐ[ℂ] (points ℂ H ⋙ forget GrpCat).coreprX ⧸ I :=
    Ideal.quotientEquivAlg _ _ e (Ideal.map_comap_of_surjective _ e.surjective I).symm
  have hq (I : Ideal (points ℂ H ⋙ forget GrpCat).coreprX) :
      ConnectedSpace (PrimeSpectrum (H ⧸ I.comap (e : H →+* _))) ↔
        ConnectedSpace (PrimeSpectrum ((points ℂ H ⋙ forget GrpCat).coreprX ⧸ I)) := by
    let f := PrimeSpectrum.homeomorphOfRingEquiv (q I).toRingEquiv
    exact ⟨fun _ => f.surjective.connectedSpace f.continuous,
      fun _ => f.symm.surjective.connectedSpace f.symm.continuous⟩
  have hred : IsReduced H := isReduced_of_formallySmooth (K := ℂ)
  constructor
  · rintro ⟨-, -, h⟩ J S hS hN hconn hJ hU
    obtain ⟨I, rfl⟩ : ∃ I : Ideal (points ℂ H ⋙ forget GrpCat).coreprX,
        I.comap (e : H →+* _) = J :=
      ⟨J.comap (e.symm : _ →+* H), Ideal.ext fun a => by
        change e.symm (e a) ∈ J ↔ a ∈ J
        rw [e.symm_apply_apply]⟩
    have := isReduced_of_injective (q I).symm (q I).symm.injective
    exact h I S (fun R g => (hS R g).trans (hmem g).symm) hN ((hq I).1 hconn)
      isGeometricallyReduced_of_isReduced hU
  · intro h
    have := isGeometricallyReduced_of_isReduced (A := H)
    refine ⟨(inferInstance : Algebra.FiniteType ℂ H).equiv e,
      .of_injective e.symm.toAlgHom e.symm.injective, fun I S hS hN hconn hI hU => ?_⟩
    have := Algebra.isReduced_of_isGeometricallyReduced (k := ℂ)
      (A := (points ℂ H ⋙ forget GrpCat).coreprX ⧸ I)
    exact h _ S (fun R g => (hS R g).trans (hmem g)) hN ((hq I).2 hconn)
      (isReduced_of_injective (q I) (q I).injective) hU

end Functor

section Closure

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- Every point with values in an algebraic closure of the complex numbers is complex. -/
theorem exists_map_ofId_eq (h : Points ℂ H (AlgebraicClosure ℂ)) :
    ∃ g : Points ℂ H ℂ, Points.map (Algebra.ofId ℂ (AlgebraicClosure ℂ)) g = h := by
  let σ : ℂ ≃ₐ[ℂ] AlgebraicClosure ℂ := AlgEquiv.ofBijective (Algebra.ofId ℂ _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨Points.map σ.symm.toAlgHom h, Points.ext fun a => σ.apply_symm_apply (h.hom a)⟩

/-- A function vanishes at a complex point exactly when it does in an algebraic closure. -/
theorem map_ofId_apply_eq_zero_iff {g : Points ℂ H ℂ} {a : H} :
    (Points.map (Algebra.ofId ℂ (AlgebraicClosure ℂ)) g).hom a = 0 ↔ g.hom a = 0 :=
  map_eq_zero (algebraMap ℂ (AlgebraicClosure ℂ))

/-- A complex point that is trivial in an algebraic closure is trivial. -/
theorem eq_one_of_map_ofId_eq_one {g : Points ℂ H ℂ}
    (hg : Points.map (Algebra.ofId ℂ (AlgebraicClosure ℂ)) g = 1) : g = 1 :=
  Points.ext fun a => (algebraMap ℂ (AlgebraicClosure ℂ)).injective
    (congrArg (fun x : Points ℂ H (AlgebraicClosure ℂ) => x.hom a) hg)

end Closure

section Matrices

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.Smooth ℂ H] {n : ℕ}
  {c : Matrix (Fin n) (Fin n) H}

/-- A complex point whose action on columns over an algebraic closure is unipotent has a unipotent
matrix. -/
theorem isNilpotent_matrixHom_sub_one (hc : IsPointMatrix c) {g : Points ℂ H ℂ}
    (hg : IsNilpotent ((columnsHom hc (AlgebraicClosure ℂ)
      (Points.map (Algebra.ofId ℂ (AlgebraicClosure ℂ)) g)).1 - 1)) :
    IsNilpotent ((matrixHom hc g : Matrix (Fin n) (Fin n) ℂ) - 1) := by
  let φ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) (AlgebraicClosure ℂ) :=
    (algebraMap ℂ (AlgebraicClosure ℂ)).mapMatrix
  have h := isNilpotent_map_sub_one hc hg
  have e : φ ((matrixHom hc g : Matrix (Fin n) (Fin n) ℂ) - 1) =
      c.map (Points.map (Algebra.ofId ℂ (AlgebraicClosure ℂ)) g).hom - 1 := by
    rw [map_sub, map_one]
    rfl
  exact (IsNilpotent.map_iff (Matrix.map_injective (algebraMap ℂ (AlgebraicClosure ℂ)).injective :
    Function.Injective φ)).1 (e ▸ h)

/-- **Reductive groups of matrices.**  The functor of points of a smooth Hopf algebra over the
complex numbers is a reductive group exactly when its group of complex points, as a group of
matrices, is one. -/
theorem isReductive_points_iff (hc : IsPointMatrix c) :
    AlgebraicGroup.IsReductive (points ℂ H) ↔
      LinearAlgebraicGroup.IsReductive hc.pointGroup := by
  rw [isReductive_points_iff_forall]
  have hinj : Function.Injective (matrixHom hc) := hc.pointHom_injective
  constructor
  · intro h
    refine ⟨hc.isClosed_pointGroup, fun N hNle hNn hNc hNconn hNu => ?_⟩
    let P : Subgroup (Points ℂ H ℂ) := N.comap (matrixHom hc)
    have hNP : matrixHom hc '' (P : Set (Points ℂ H ℂ)) = N :=
      Set.image_preimage_eq_of_subset hNle
    let J : Ideal H :=
      { carrier := {a | ∀ p ∈ P, p.hom a = 0}
        add_mem' := fun ha hb p hp => by rw [map_add, ha p hp, hb p hp, add_zero]
        zero_mem' := fun p _ => map_zero _
        smul_mem' := fun r a ha p hp => by rw [smul_eq_mul, map_mul, ha p hp, mul_zero] }
    have hJ : {g : Points ℂ H ℂ | ∀ a ∈ J, g.hom a = 0} = P := by
      refine Set.Subset.antisymm (fun g hg => ?_) fun g hg a ha => ha g hg
      obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff (regularFunctions (Fin n) ℂ) _).1 hNc
      refine (hS.symm ▸ fun f hf => ?_ : matrixHom hc g ∈ (N : Set (GL (Fin n) ℂ)))
      obtain ⟨a, ha⟩ := exists_hom_apply_eq hc f.2
      refine (ha g).symm.trans (hg a fun p hp => (ha p).trans ?_)
      exact (hS ▸ hp : matrixHom hc p ∈ AlgebraicSet.zeroLocus (regularFunctions (Fin n) ℂ) S) f hf
    have hred : IsReduced (H ⧸ J) :=
      (Ideal.isRadical_iff_quotient_reduced J).1 fun a ⟨k, hk⟩ p hp =>
        IsReduced.eq_zero _ ⟨k, by rw [← map_pow, hk p hp]⟩
    have hPn : P.Normal := ⟨fun p hp g => by
      rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
      exact hNn _ (hc.pointHom_mem g) _ hp⟩
    have hbot := h J (fun R => closedSubgroup P R) (fun R g => Iff.rfl)
      (fun R => closedSubgroup_normal hPn R) ((connectedSpace_iff hc J).2 (by rwa [hJ, hNP])) hred
      fun h hh V _ _ _ ρ => by
        obtain ⟨g, rfl⟩ := exists_map_ofId_eq h
        have hg : g ∈ P := hJ.le fun a ha => map_ofId_apply_eq_zero_iff.1 (hh a ha)
        exact isNilpotent_apply_sub_one ρ (hc.exists_pow_translate_sub_one_eq_zero g (hNu _ hg))
    refine (Subgroup.eq_bot_iff_forall N).2 fun u hu => ?_
    obtain ⟨g, rfl⟩ := hNle hu
    have hg : Points.map (Algebra.ofId ℂ (AlgebraicClosure ℂ)) g ∈
        closedSubgroup P (AlgebraicClosure ℂ) :=
      fun a ha => map_ofId_apply_eq_zero_iff.2 (ha g hu)
    have hg1 : g = 1 := eq_one_of_map_ofId_eq_one (Subgroup.mem_bot.1 (hbot.le hg))
    exact (congrArg (matrixHom hc) hg1).trans (map_one _)
  · intro h I S hS hN hconn hI hU
    let P : Subgroup (Points ℂ H ℂ) := S (.of ℂ ℂ)
    have hP : {g : Points ℂ H ℂ | ∀ a ∈ I, g.hom a = 0} = P :=
      Set.ext fun g => (hS (.of ℂ ℂ) g).symm
    have hmem {g : Points ℂ H ℂ} (hg : g ∈ P) :
        Points.map (Algebra.ofId ℂ (AlgebraicClosure ℂ)) g ∈ S (.of ℂ (AlgebraicClosure ℂ)) :=
      (hS _ _).2 fun a ha => map_ofId_apply_eq_zero_iff.2 (hP.ge hg a ha)
    have hbot := h.2 (P.map (matrixHom hc)) ?_ ?_ ?_ ?_ ?_
    · refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
      obtain ⟨g, rfl⟩ := exists_map_ofId_eq x
      have hg : g ∈ P := hP.le fun a ha => map_ofId_apply_eq_zero_iff.1 ((hS _ _).1 hx a ha)
      have hg1 : g = 1 := hinj ((Subgroup.mem_bot.1 (hbot.le ⟨g, hg, rfl⟩)).trans (map_one _).symm)
      exact (congrArg (Points.map (Algebra.ofId ℂ (AlgebraicClosure ℂ))) hg1).trans (map_one _)
    · rintro _ ⟨g, -, rfl⟩
      exact ⟨g, rfl⟩
    · have hconj (g p : Points ℂ H ℂ) (hp : p ∈ P) :
          matrixHom hc g * matrixHom hc p * (matrixHom hc g)⁻¹ ∈ P.map (matrixHom hc) := by
        rw [← map_inv, ← map_mul, ← map_mul]
        exact Subgroup.mem_map_of_mem _ ((hN (.of ℂ ℂ)).conj_mem p hp g)
      rintro _ ⟨g, rfl⟩ _ ⟨p, hp, rfl⟩
      exact hconj g p hp
    · choose f hf hfa using hc.exists_regular
      have e : (P.map (matrixHom hc) : Set (GL (Fin n) ℂ)) =
          (hc.pointGroup : Set (GL (Fin n) ℂ)) ∩ {x | ∀ a : I, f a x = 0} := by
        rw [Subgroup.coe_map, ← hP]
        ext x
        constructor
        · rintro ⟨g, hg, rfl⟩
          exact ⟨⟨g, rfl⟩, fun a => (hfa a g).symm.trans (hg a a.2)⟩
        · rintro ⟨⟨g, rfl⟩, hg⟩
          exact ⟨g, fun a ha => (hfa a g).trans (hg ⟨a, ha⟩), rfl⟩
      rw [e]
      exact @IsClosed.inter _ _ _ (zariskiTopology (Fin n) ℂ) hc.isClosed_pointGroup
        (isClosed_zariski_setOf_forall_eq_zero _ fun a => hf a)
    · rw [Subgroup.coe_map, ← hP]
      exact (connectedSpace_iff hc I).1 hconn
    · rintro _ ⟨g, hg, rfl⟩
      exact isNilpotent_matrixHom_sub_one hc (hU _ (hmem hg) _ (columns hc))

end Matrices

end Checks.ReductivePoints
