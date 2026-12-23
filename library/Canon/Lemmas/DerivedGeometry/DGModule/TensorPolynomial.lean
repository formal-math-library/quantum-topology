import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeLocalizesAt
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangePolynomialAt
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.GroundAlgebra.Initial
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TensorHomology

/-!
# Tensor products with polynomial algebras and their localisations

Let `Q` be semifree.  If the homology in degree zero of a flat map `f : A → B` is a polynomial
ring on the class of a cycle `a`, or the localisation at that of `a`, so is that of
`f ⊗ Q : A ⊗ Q → B ⊗ Q` at `a ⊗ 1`; and `Q → A ⊗ Q` is flat when `A` is flat over the ground
ring.  So the products of the charts of a projective line with an affine prestack carry
polynomial and localisation base changes.

## Main results

* `DerivedGeometry.bijective_eval₂_zeroHomologyMap_tensor`,
  `DerivedGeometry.isLocalizationAway_zeroHomologyMap_tensor`: the two transfers.
* `DerivedGeometry.isFlatMap_tensorRight`, `DerivedGeometry.bijective_eval₂_tensorRight`: the
  second factor.
* `DerivedGeometry.exists_polynomialDGAlgebra_coordinate`: the line.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace LinearMap.IsSemilinearBaseChange

variable {R M S N R' S' : Type u} [CommRing R] [AddCommGroup M] [Module R M] [CommRing S]
  [AddCommGroup N] [Module S N] [CommRing R'] [CommRing S'] {φ : R →+* S} {g : M →ₛₗ[φ] N}
  {φ' : R' →+* S'} (eR : R →+* R') (eS : S →+* S') (eM : M →+ R') (eN : N →+ S')

/-- A ring square of a base change carries a polynomial presentation to one. -/
theorem bijective_eval₂_of_square (hg : g.IsSemilinearBaseChange) (hM : Function.Bijective eM)
    (hN : Function.Bijective eN) (hNs : ∀ (s : S) (x : N), eN (s • x) = eS s * eN x)
    (h : ∀ m, eN (g m) = φ' (eM m)) {a : S} (ha : Function.Bijective (Polynomial.eval₂ φ a)) :
    Function.Bijective (Polynomial.eval₂ φ' (eS a)) := by
  let e := AddEquiv.ofBijective eM hM
  let P : (ℕ →₀ M) ≃+ Polynomial R' :=
    ((Finsupp.mapRange.addEquiv e).trans AddMonoidAlgebra.coeffAddEquiv.symm).trans
      (Polynomial.toFinsuppIso R').symm.toAddEquiv
  have hP : ∀ (i : ℕ) (m : M), P (Finsupp.single i m) = Polynomial.monomial i (eM m) := fun i m => by
    simp [P, e, Polynomial.ofFinsupp_single]
  let p := Finsupp.liftAddHom fun i : ℕ => (smulAddHom S N (a ^ i)).comp g.toAddMonoidHom
  have hfac : ∀ x, Polynomial.eval₂ φ' (eS a) (P x) = eN (p x) := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single i m =>
      rw [hP, Polynomial.eval₂_monomial]
      refine Eq.trans ?_ (congrArg eN (Finsupp.liftAddHom_apply_single _ _ _)).symm
      refine Eq.trans ?_ (hNs _ _).symm
      rw [map_pow, mul_comm]
      exact congrArg (_ * ·) (h m).symm
  refine (Function.Bijective.of_comp_iff _ P.bijective).1 ?_
  rw [show Polynomial.eval₂ φ' (eS a) ∘ P = eN ∘ p from funext hfac]
  exact hN.comp (hg.bijective_powers ha)

/-- A ring square of a base change carries a localisation at one element to one. -/
theorem isLocalizationAway_of_square (hg : g.IsSemilinearBaseChange) (hM : Function.Bijective eM)
    (hN : Function.Bijective eN) (hφ : ∀ r, eS (φ r) = φ' (eR r))
    (hMs : ∀ r m, eM (r • m) = eR r * eM m) (hNs : ∀ (s : S) (x : N), eN (s • x) = eS s * eN x)
    (h : ∀ m, eN (g m) = φ' (eM m)) {a : R} (ha : letI := φ.toAlgebra; IsLocalization.Away a S) :
    letI := φ'.toAlgebra
    IsLocalization.Away (eR a) S' := by
  let := φ'.toAlgebra
  have hu : IsUnit (eS (φ a)) := by
    let := φ.toAlgebra
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) a).map eS
  refine IsLocalization.Away.mk (eR a) ?_ (fun z => ?_) fun x y hxy => ?_
  · show IsUnit (φ' (eR a))
    rwa [← hφ]
  · obtain ⟨n, rfl⟩ := hN.2 z
    obtain ⟨i, x, hx⟩ := hg.exists_pow_smul_eq ha n
    refine ⟨i, eM x, ?_⟩
    show eN n * φ' (eR a) ^ i = φ' (eM x)
    rw [← h, ← hx, hNs, map_pow, hφ, mul_comm]
  · obtain ⟨x, rfl⟩ := hM.2 x
    obtain ⟨y, rfl⟩ := hM.2 y
    have h0 : g (x - y) = 0 := hN.1 (by
      rw [map_sub, map_zero, map_sub, h, h]
      exact sub_eq_zero.2 hxy)
    obtain ⟨i, hi⟩ := hg.exists_pow_smul_eq_zero ha h0
    refine ⟨i, ?_⟩
    rw [← map_pow, ← hMs, ← hMs]
    exact congrArg eM (sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hi))

end LinearMap.IsSemilinearBaseChange

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B Q : CommDGAlgCat.{u} k}

open FreeGenerators in
/-- The square on homology in degree zero of a flat map tensored with a semifree algebra. -/
theorem exists_zeroHomology_square (f : A ⟶ B) (hQ : IsSemifree Q) :
    ∃ (M : SemifreeModule A.obj) (eM : M.toDGModule.homology 0 →+ (tensor A Q).zeroHomology)
      (eN : (M.baseChange f.hom).toDGModule.homology 0 →+ (tensor B Q).zeroHomology),
      Function.Bijective eM ∧ Function.Bijective eN ∧
      (∀ (r : A.zeroHomology) m, eM (r • m) = zeroHomologyMap (tensorLeft A Q) r * eM m) ∧
      (∀ (s : B.zeroHomology) x, eN (s • x) = zeroHomologyMap (tensorLeft B Q) s * eN x) ∧
      ∀ m, eN (SemifreeModule.baseChangeHomology f M 0 m) =
        zeroHomologyMap (tensorMap f (𝟙 Q)) (eM m) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hQ
  let cA := (zeroClassEquiv (tensor A Q)).symm
  let cB := (zeroClassEquiv (tensor B Q)).symm
  refine ⟨G.tensorModule A,
    cA.toAddEquiv.toAddMonoidHom.comp ((zeroDegreeClass (tensor A Q)).comp (G.tensorClass A 0)),
    cB.toAddEquiv.toAddMonoidHom.comp ((zeroDegreeClass (tensor B Q)).comp (G.baseChangeClass f 0)),
    cA.bijective.comp (zeroDegreeClass_bijective.comp (moduleClass_bijective _ _ _ 0)),
    cB.bijective.comp (zeroDegreeClass_bijective.comp (moduleClass_bijective _ _ _ 0)),
    fun r m => ?_, fun s x => ?_, fun m => ?_⟩
  · refine (congrArg (fun c => cA ((zeroDegreeClass (tensor A Q)) c)) (G.tensorClass_smul 0 r m)).trans
      ?_
    refine (congrArg cA (zeroDegreeClass_smul (A := tensor A Q) _ _)).trans ((map_mul cA _ _).trans ?_)
    refine congrArg (· * _) ((zeroClassEquiv (tensor A Q)).symm_apply_eq.2 ?_)
    exact (zeroClassEquiv_zeroHomologyMap (tensorLeft A Q) r).symm
  · refine (congrArg (fun c => cB ((zeroDegreeClass (tensor B Q)) c))
      (G.baseChangeClass_smul f 0 s x)).trans ?_
    refine (congrArg cB (zeroDegreeClass_smul (A := tensor B Q) _ _)).trans ((map_mul cB _ _).trans ?_)
    refine congrArg (· * _) ((zeroClassEquiv (tensor B Q)).symm_apply_eq.2 ?_)
    exact (zeroClassEquiv_zeroHomologyMap (tensorLeft B Q) s).symm
  · refine (congrArg (fun c => cB ((zeroDegreeClass (tensor B Q)) c))
      (G.baseChangeClass_baseChangeHomology f 0 m)).trans ?_
    refine (congrArg cB (zeroDegreeClass_homologyModuleMap _ _)).trans ?_
    refine (zeroClassEquiv (tensor B Q)).symm_apply_eq.2 ?_
    refine Eq.trans ?_ (zeroClassEquiv_zeroHomologyMap _ _).symm
    exact congrArg _ ((zeroClassEquiv (tensor A Q)).apply_symm_apply _).symm

/-- The square of tensor maps in degree zero. -/
theorem zeroHomologyMap_tensorMap_tensorLeft (f : A ⟶ B) (r : A.zeroHomology) :
    zeroHomologyMap (tensorLeft B Q) (zeroHomologyMap f r) =
      zeroHomologyMap (tensorMap f (𝟙 Q)) (zeroHomologyMap (tensorLeft A Q) r) := by
  refine (zeroClassEquiv _).injective ?_
  rw [zeroClassEquiv_zeroHomologyMap, zeroClassEquiv_zeroHomologyMap,
    zeroClassEquiv_zeroHomologyMap, zeroClassEquiv_zeroHomologyMap]
  rw [← RingHom.comp_apply, ← homologyZeroMap_comp,
    ← RingHom.comp_apply (homologyZeroMap (tensorMap f (𝟙 Q))), ← homologyZeroMap_comp,
    tensorLeft_tensorMap]

/-- **Polynomial maps tensor with a semifree algebra to polynomial maps.** -/
theorem bijective_eval₂_zeroHomologyMap_tensor (f : A ⟶ B) (hQ : IsSemifree Q) (hf : IsFlatMap f)
    (a : zeroCycles B) (ha : Function.Bijective
      (Polynomial.eval₂ (zeroHomologyMap f).toRingHom (CommDGAlgCat.toZeroHomology B a))) :
    Function.Bijective (Polynomial.eval₂ (zeroHomologyMap (tensorMap f (𝟙 Q))).toRingHom
      (CommDGAlgCat.toZeroHomology (tensor B Q) (zeroCyclesMap (tensorLeft B Q) a))) := by
  obtain ⟨M, eM, eN, hM, hN, -, hNs, h⟩ := exists_zeroHomology_square f hQ
  exact LinearMap.IsSemilinearBaseChange.bijective_eval₂_of_square
    (zeroHomologyMap (tensorLeft B Q)).toRingHom eM eN
    (SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf M 0) hM hN hNs h ha

/-- **Localisations tensor with a semifree algebra to localisations.** -/
theorem isLocalizationAway_zeroHomologyMap_tensor (f : A ⟶ B) (hQ : IsSemifree Q)
    (hf : IsFlatMap f) (a : zeroCycles A)
    (ha : letI := (zeroHomologyMap f).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology A a) B.zeroHomology) :
    letI := (zeroHomologyMap (tensorMap f (𝟙 Q))).toRingHom.toAlgebra
    IsLocalization.Away (CommDGAlgCat.toZeroHomology (tensor A Q) (zeroCyclesMap (tensorLeft A Q) a))
      (tensor B Q).zeroHomology := by
  obtain ⟨M, eM, eN, hM, hN, hMs, hNs, h⟩ := exists_zeroHomology_square f hQ
  refine LinearMap.IsSemilinearBaseChange.isLocalizationAway_of_square
    (R := A.zeroHomology) (S := B.zeroHomology) (R' := (tensor A Q).zeroHomology)
    (S' := (tensor B Q).zeroHomology) (φ := (zeroHomologyMap f).toRingHom)
    (φ' := (zeroHomologyMap (tensorMap f (𝟙 Q))).toRingHom)
    (a := CommDGAlgCat.toZeroHomology A a)
    (zeroHomologyMap (tensorLeft A Q)).toRingHom (zeroHomologyMap (tensorLeft B Q)).toRingHom eM eN
    (SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf M 0) hM hN
    (zeroHomologyMap_tensorMap_tensorLeft f) hMs hNs h ha

/-- Tensoring with an algebra of scalars changes nothing. -/
theorem isHomologyBijective_tensorRight_groundAlgebra (Q : CommDGAlgCat.{u} k) :
    IsHomologyBijective (tensorRight (groundAlgebra k) Q) := by
  have hG : Function.Bijective (algebraMap k (groundAlgebra k).obj.carrier) := Function.bijective_id
  refine isHomologyBijective_of_inverse (g := tensorDesc (groundMap _ Q hG) (𝟙 Q))
    (tensorRight_tensorDesc _ _) (tensor_hom_ext ?_ ?_)
  · exact eq_of_scalars hG _ _
  · rw [← Category.assoc, tensorRight_tensorDesc, Category.id_comp, Category.comp_id]

/-- The second factor of a tensor product is the tensor of the scalars. -/
theorem tensorRight_eq_comp (η : groundAlgebra k ⟶ A) :
    tensorRight A Q = tensorRight (groundAlgebra k) Q ≫ tensorMap η (𝟙 Q) :=
  ((tensorRight_tensorMap η (𝟙 Q)).trans (Category.id_comp _)).symm

/-- The second factor of a product with a flat algebra is flat. -/
theorem isFlatMap_tensorRight (η : groundAlgebra k ⟶ A) (hη : IsFlatMap η) (hQ : IsSemifree Q) :
    IsFlatMap (tensorRight A Q) := by
  rw [tensorRight_eq_comp η]
  exact (isFlatMap_of_isHomologyBijective (isHomologyBijective_tensorRight_groundAlgebra Q)).comp
    (isFlatMap_tensor η hQ hη)

/-- The second factor of a product with a polynomial algebra is polynomial. -/
theorem bijective_eval₂_tensorRight (η : groundAlgebra k ⟶ A) (hη : IsFlatMap η)
    (hQ : IsSemifree Q) (a : zeroCycles A) (ha : Function.Bijective
      (Polynomial.eval₂ (zeroHomologyMap η).toRingHom (CommDGAlgCat.toZeroHomology A a))) :
    Function.Bijective (Polynomial.eval₂ (zeroHomologyMap (tensorRight A Q)).toRingHom
      (CommDGAlgCat.toZeroHomology (tensor A Q) (zeroCyclesMap (tensorLeft A Q) a))) := by
  have h := bijective_eval₂_zeroHomologyMap_tensor η hQ hη a ha
  let e : Q.zeroHomology ≃+* (tensor (groundAlgebra k) Q).zeroHomology :=
    RingEquiv.ofBijective (zeroHomologyMap (tensorRight (groundAlgebra k) Q)).toRingHom (by
      refine (Function.Bijective.of_comp_iff' (zeroClassEquiv _).bijective _).1 ?_
      have he : ⇑(zeroClassEquiv (tensor (groundAlgebra k) Q)) ∘
          ⇑(zeroHomologyMap (tensorRight (groundAlgebra k) Q)).toRingHom =
          ⇑(homologyZeroMap (tensorRight (groundAlgebra k) Q)) ∘ ⇑(zeroClassEquiv Q) :=
        funext fun r => zeroClassEquiv_zeroHomologyMap _ r
      exact he ▸ (bijective_homologyZeroMap_of_isHomologyBijective
        (isHomologyBijective_tensorRight_groundAlgebra Q)).comp (zeroClassEquiv Q).bijective)
  have hmap : (zeroHomologyMap (tensorRight A Q)).toRingHom =
      (zeroHomologyMap (tensorMap η (𝟙 Q))).toRingHom.comp e.toRingHom := by
    refine RingHom.ext fun r => (zeroClassEquiv _).injective ?_
    refine (zeroClassEquiv_zeroHomologyMap (tensorRight A Q) r).trans (Eq.trans ?_
      ((congrArg (homologyZeroMap (tensorMap η (𝟙 Q)))
        (zeroClassEquiv_zeroHomologyMap (tensorRight (groundAlgebra k) Q) r).symm).trans
          (zeroClassEquiv_zeroHomologyMap (tensorMap η (𝟙 Q)) _).symm))
    exact (congrArg (fun φ : Q ⟶ tensor A Q => (homologyZeroMap φ) (zeroClassEquiv Q r)) (tensorRight_eq_comp η)).trans
      (DFunLike.congr_fun (homologyZeroMap_comp _ _) _)
  refine Function.Bijective.of_comp_iff _ (Polynomial.mapEquiv e.symm).bijective |>.1 ?_
  convert h using 1
  funext p
  rw [Function.comp_apply, Polynomial.mapEquiv_apply, Polynomial.eval₂_map, hmap, RingHom.comp_assoc]
  simp

/-- `H₀` of the scalars is the ground ring. -/
theorem bijective_algebraMap_zeroHomology_scalars :
    Function.Bijective (algebraMap k (groundAlgebra k).zeroHomology) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun t => ?_⟩
  · obtain ⟨y, -, hy⟩ := Ideal.Quotient.eq_zero_iff_mem.1
      (show CommDGAlgCat.toZeroHomology (groundAlgebra k) (algebraMap k _ c) = 0 from
        ((CommDGAlgCat.toZeroHomology (groundAlgebra k)).commutes c).trans hc)
    exact hy.symm
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨z.1, ((CommDGAlgCat.toZeroHomology (groundAlgebra k)).commutes z.1).symm.trans
      (congrArg (CommDGAlgCat.toZeroHomology (groundAlgebra k)) (Subtype.ext rfl))⟩

/-- An algebra in degree zero that is flat over the ground ring is flat over the scalars. -/
theorem isFlatMap_ofAlgebra_of_scalars {H : Type u} [CommRing H] [Algebra k H] [Module.Flat k H]
    (η : groundAlgebra k ⟶ ofAlgebra k H) : IsFlatMap η := by
  let eG : k ≃+* (groundAlgebra k).zeroHomology :=
    RingEquiv.ofBijective (algebraMap k (groundAlgebra k).zeroHomology)
      bijective_algebraMap_zeroHomology_scalars
  let eH := zeroHomologyOfAlgebraEquiv k H
  let d := zeroClassEquiv (groundAlgebra k)
  refine isFlatMap_of_subsingleton η ?_ (fun n hn => ?_)
    (fun n hn => subsingleton_homologyModule_ofAlgebra k H hn)
  · have hη : homologyZeroMap η = (((zeroClassEquiv (ofAlgebra k H)).toRingHom.comp
        eH.symm.toRingHom).comp (algebraMap k H)).comp (eG.symm.toRingHom.comp d.symm.toRingHom) := by
      refine RingHom.ext fun r => ?_
      obtain ⟨r, rfl⟩ := d.surjective r
      obtain ⟨c, rfl⟩ := eG.surjective r
      show _ = zeroClassEquiv (ofAlgebra k H) (eH.symm (algebraMap k H (eG.symm (d.symm (d (eG c))))))
      rw [d.symm_apply_apply, eG.symm_apply_apply, eH.symm.commutes]
      refine (zeroClassEquiv_zeroHomologyMap η _).symm.trans ?_
      exact congrArg (zeroClassEquiv (ofAlgebra k H)) ((zeroHomologyMap η).commutes c)
    rw [hη]
    exact ((RingHom.Flat.of_bijective d.symm.bijective).comp
      (RingHom.Flat.of_bijective eG.symm.bijective)).comp
        ((RingHom.flat_algebraMap_iff.2 inferInstance).comp
          ((RingHom.Flat.of_bijective eH.symm.bijective).comp
            (RingHom.Flat.of_bijective (zeroClassEquiv _).bijective)))
  · refine ⟨fun a b => Subtype.ext ?_⟩
    have : ∀ c : (groundAlgebra k).homologyModule n, c.1 = 0 := fun ⟨c, z, hz, e⟩ => by
      change c = 0
      rw [← e, show z = 0 from Subtype.ext (eq_zero_of_mem_groundDeg k hn hz), map_zero]
    rw [this a, this b]

/-- A coordinate of an algebra in degree zero presents it over the scalars. -/
theorem bijective_eval₂_ofAlgebra_of_scalars {H : Type u} [CommRing H] [Algebra k H]
    (η : groundAlgebra k ⟶ ofAlgebra k H) (x : H)
    (hx : Function.Bijective (Polynomial.aeval (R := k) x)) (a : zeroCycles (ofAlgebra k H))
    (ha : a.1 = x) :
    Function.Bijective (Polynomial.eval₂ (zeroHomologyMap η).toRingHom
      (CommDGAlgCat.toZeroHomology (ofAlgebra k H) a)) := by
  let eG : k ≃+* (groundAlgebra k).zeroHomology :=
    RingEquiv.ofBijective (algebraMap k (groundAlgebra k).zeroHomology)
      bijective_algebraMap_zeroHomology_scalars
  let eH := zeroHomologyOfAlgebraEquiv k H
  have he : eH (CommDGAlgCat.toZeroHomology (ofAlgebra k H) a) = x := ha
  refine (Function.Bijective.of_comp_iff _ (Polynomial.mapEquiv eG).bijective).1 ?_
  have hfac : Polynomial.eval₂ (zeroHomologyMap η).toRingHom
        (CommDGAlgCat.toZeroHomology (ofAlgebra k H) a) ∘ Polynomial.mapEquiv eG =
      eH.symm ∘ Polynomial.aeval (R := k) x := funext fun p => by
    rw [Function.comp_apply, Function.comp_apply, Polynomial.mapEquiv_apply, Polynomial.eval₂_map,
      ← he, Polynomial.aeval_algHom_apply, eH.symm_apply_apply]
    exact congrArg (fun φ => Polynomial.eval₂ φ _ p) (zeroHomologyMap η).comp_algebraMap
  rw [hfac]
  exact eH.symm.bijective.comp hx

/-- The coordinate of the polynomial line presents it over the scalars. -/
theorem exists_polynomialDGAlgebra_coordinate :
    ∃ (η : groundAlgebra k ⟶ (polynomialDGAlgebra k 1).1)
      (a : zeroCycles (polynomialDGAlgebra k 1).1),
      a.1 = MvPolynomial.X 0 ∧ IsFlatMap η ∧ Function.Bijective
        (Polynomial.eval₂ (zeroHomologyMap η).toRingHom (CommDGAlgCat.toZeroHomology _ a)) := by
  have hG : Function.Bijective (algebraMap k (groundAlgebra k).obj.carrier) := Function.bijective_id
  refine ⟨groundMap _ _ hG, ⟨MvPolynomial.X 0, mem_degreeZeroDeg_zero _, rfl⟩, rfl,
    isFlatMap_ofAlgebra_of_scalars _, bijective_eval₂_ofAlgebra_of_scalars _ _ ?_ _ rfl⟩
  rw [show ⇑(Polynomial.aeval (R := k) (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)) =
      ⇑(MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm from congrArg DFunLike.coe
        (Polynomial.algHom_ext (g := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toAlgHom)
          (by simp [MvPolynomial.uniqueAlgEquiv]))]
  exact (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.bijective

end DerivedGeometry

end
