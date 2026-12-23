/-
Points of finite order of abelian varieties over larger fields.
-/
import Canon.AlgebraicGeometry.AbelianVariety.Isogeny
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Divisible

/-!
# Points of finite order of abelian varieties over larger fields

Let `A` be an abelian variety over a field `K` of characteristic zero, and `τ : K → L` a field
homomorphism. Multiplication by `n ≠ 0` has finite fibres, so the points of finite order of `A` over
the algebraic closure of `L` are defined over that of `K`.

## Main results

* `ComplementaryLemmas.RationalHomology.exists_pointsBaseChange_eq`: the points of finite order.
* `ComplementaryLemmas.RationalHomology.bijective_rationalAdelicTateModule_baseChange`: the rational
  adelic Tate modules of `A` and of its base change are isomorphic.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  AlgebraicGeometry.Scheme

namespace ComplementaryLemmas.RationalHomology

/-- The points of a finite closed set in a Jacobson space are closed. -/
theorem isClosed_singleton_of_finite {X : Type*} [TopologicalSpace X] [JacobsonSpace X] {S : Set X}
    (hS : S.Finite) (hS' : IsClosed S) {z : X} (hz : z ∈ S) : IsClosed {z} := by
  have h : IsClosed (S ∩ closedPoints X) := by
    rw [← Set.biUnion_of_singleton (S ∩ closedPoints X)]
    exact (hS.inter_of_left _).isClosed_biUnion fun x hx => hx.2
  have := JacobsonSpace.closure_inter_closedPoints_eq_closure hS'.isLocallyClosed
  rw [h.closure_eq, hS'.closure_eq] at this
  exact (this.symm.subset hz).2

variable {k Ω : Type u} [Field k] [IsAlgClosed k] [Field Ω]

/-- A point with values in an extension field whose image is closed is a rational point. -/
theorem comp_pointOfClosedPoint {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (σ : k →+* Ω) (q : Spec (.of Ω) ⟶ X) (hq : q ≫ f = Spec.map (CommRingCat.ofHom σ))
    {x : X} (hx : IsClosed {x}) (z : Spec (.of Ω)) (hz : q z = x) :
    Spec.map (CommRingCat.ofHom σ) ≫ pointOfClosedPoint f _ hx = q := by
  obtain ⟨⟨y, a⟩, rfl⟩ := (SpecToEquivOfField Ω X).symm.surjective q
  have h : (SpecToEquivOfField Ω X).symm ⟨y, a⟩ = Spec.map a ≫ X.fromSpecResidueField y := rfl
  obtain rfl : y = x := by
    rw [← hz, h, Scheme.Hom.comp_apply, fromSpecResidueField_apply]
  rw [h, Category.assoc, ← SpecMap_residueFieldIsoBase_inv f y hx, ← Spec.map_comp,
    Spec.map_injective.eq_iff] at hq
  rw [h, pointOfClosedPoint, ← hq, ← Spec.map_comp_assoc, Iso.hom_inv_id_assoc]

variable [CharZero k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]
  [IsCommMonObj A]

/-- The points of finite order of an abelian variety over an algebraically closed field with values
in an extension field are rational points. -/
theorem exists_toUnit_comp_eq (σ : k →+* Ω) {n : ℕ} (hn : n ≠ 0)
    (q : Over.mk (Spec.map (CommRingCat.ofHom σ)) ⟶ A) (hq : q ^ n = 1) :
    ∃ p : 𝟙_ _ ⟶ A, toUnit _ ≫ p = q := by
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.hom
  have hpt : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let e₀ : (𝟙_ (Over (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  have he : IsClosed ({(η[A]).left e₀} : Set A.left) :=
    (pointEquivClosedPoint A.hom ⟨(η[A]).left, Over.w η[A]⟩).2
  let S : TopologicalSpace.Closeds A.left :=
    ⟨_, he.preimage (𝟙 A ^ n).left.continuous⟩
  have hS := WeilPairing.finite_preimage_pow A hn S fun x hx y hy =>
    (show _ = _ from hx).trans (show _ = _ from hy).symm
  let z : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  have hz : q.left z ∈ S := by
    change (𝟙 A ^ n).left (q.left z) = _
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, comp_pow, Category.comp_id, hq, Hom.one_def,
      Over.comp_left, Scheme.Hom.comp_apply]
    exact congrArg _ (Subsingleton.elim _ _)
  have hx := isClosed_singleton_of_finite hS S.isClosed hz
  refine ⟨Over.homMk (pointOfClosedPoint A.hom _ hx) (pointOfClosedPoint_comp _ _ _),
    Over.OverMorphism.ext ?_⟩
  exact comp_pointOfClosedPoint A.hom σ q.left (Over.w q) hx z rfl

section Points

variable {K L : Type u} [Field K] [Field L]

/-- The points of the base change of `A` along `τ` with values in `X` are the points of `A` with
values in `X`. -/
noncomputable def baseChangePoints (τ : K →+* L) (X : Over (Spec (.of L))) (A : Over (Spec (.of K)))
    [GrpObj A] : ((Over.map (Spec.map (CommRingCat.ofHom τ))).obj X ⟶ A) ≃*
      (X ⟶ baseChange τ A) where
  toEquiv := (Over.mapPullbackAdj _).homEquiv X A
  map_mul' a b := by
    have h (c) : (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom τ))).homEquiv X A c =
      (((yonedaMonObj (baseChange τ A)).map ((Over.mapPullbackAdj _).unit.app X).op).hom.comp
        (Functor.homMonoidHom (Over.pullback (Spec.map (CommRingCat.ofHom τ))))) c :=
      Adjunction.homEquiv_unit _ _ _ _
    exact (h _).trans ((map_mul _ a b).trans (congrArg₂ _ (h a) (h b)).symm)

variable {τ : K →+* L} {σ : AlgebraicClosure K →+* AlgebraicClosure L}
  (h : σ.comp (algebraMap K _) = (algebraMap L _).comp τ) (A : Over (Spec (.of K))) [GrpObj A]

/-- The base change of a point of `A` over the algebraic closure of `K`. -/
theorem pointsBaseChange_eq (p : geometricPointOver K ⟶ A) : pointsBaseChange τ σ h A p =
    baseChangePoints τ _ A (geometricPointOver.baseChangeHom τ σ h ≫ p) :=
  ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom τ))).homEquiv_unit (geometricPointOver L) A
    (geometricPointOver.baseChangeHom τ σ h ≫ p)).symm

/-- Different points stay different over a larger field. -/
theorem injective_pointsBaseChange : Function.Injective (pointsBaseChange τ σ h A) := by
  have : Flat (Spec.map (CommRingCat.ofHom σ)) := by
    rw [Flat.SpecMap_iff]
    let := σ.toAlgebra
    exact inferInstanceAs (Module.Flat (AlgebraicClosure K) (AlgebraicClosure L))
  have : Surjective (Spec.map (CommRingCat.ofHom σ)) :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint (AlgebraicClosure L),
      Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure K)) _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom σ))
  intro p p' hp
  rw [pointsBaseChange_eq, pointsBaseChange_eq, EmbeddingLike.apply_eq_iff_eq] at hp
  exact Over.OverMorphism.ext ((cancel_epi (Spec.map (CommRingCat.ofHom σ))).1
    (congrArg (·.left) hp))

/-- A proper and geometrically integral group scheme over a field is an abelian variety. -/
theorem isAbelianVariety_of_geometricallyIntegral [IsProper A.hom] [GeometricallyIntegral A.hom] :
    IsAbelianVariety A :=
  have : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  { connectedSpace := inferInstance }

variable [CharZero K] [IsCommMonObj A]

/-- The points of finite order of an abelian variety do not change under an extension of
algebraically closed fields. -/
theorem exists_pointsBaseChange_eq [IsProper A.hom] [GeometricallyIntegral A.hom] {n : ℕ}
    (hn : n ≠ 0) (q : geometricPointOver L ⟶ baseChange τ A) (hq : q ^ n = 1) :
    ∃ p, pointsBaseChange τ σ h A p = q := by
  let j := algebraMap K (AlgebraicClosure K)
  have : IsProper (baseChange j A).hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback A.hom (Spec.map (CommRingCat.ofHom j))) ‹IsProper A.hom›
  have : GeometricallyIntegral (baseChange j A).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd A.hom _))
  have := isAbelianVariety_of_geometricallyIntegral (baseChange j A)
  let q₁ := (baseChangePoints τ _ A).symm q
  have hq₁ : q₁ ^ n = 1 := by rw [← map_pow, hq, map_one]
  let X := Over.mk (Spec.map (CommRingCat.ofHom σ))
  let ε : (Over.map (Spec.map (CommRingCat.ofHom j))).obj X ⟶
      (Over.map (Spec.map (CommRingCat.ofHom τ))).obj (geometricPointOver L) :=
    Over.homMk (𝟙 (Spec (.of (AlgebraicClosure L))))
      ((Category.id_comp _).trans (Over.w (geometricPointOver.baseChangeHom τ σ h)).symm)
  obtain ⟨p, hp⟩ := exists_toUnit_comp_eq σ hn (baseChangePoints j X A (ε ≫ q₁)) (by
    rw [← map_pow, ← comp_pow, hq₁, comp_one, map_one])
  let p₁ := (baseChangePoints j _ A).symm p
  refine ⟨Over.homMk p₁.left ((Over.w p₁).trans (Category.id_comp _)), ?_⟩
  rw [pointsBaseChange_eq, ← MulEquiv.eq_symm_apply]
  have hp₁ := (baseChangePoints j X A).symm_apply_eq.2 hp
  have := (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom j))).homEquiv_naturality_left_symm
    (toUnit X) p
  have e : (toUnit X).left ≫ p₁.left = 𝟙 _ ≫ q₁.left :=
    congrArg (·.left) (this.symm.trans hp₁)
  rw [Over.toUnit_left, Category.id_comp] at e
  exact Over.OverMorphism.ext e

variable [IsProper A.hom] [GeometricallyIntegral A.hom]

/-- `T_f A = T_f(A_τ)` for an abelian variety `A`. -/
theorem bijective_adelicTateModule_baseChange :
    Function.Bijective (adelicTateModule.baseChange τ σ h A) := by
  refine ⟨fun x y hxy => Subtype.ext (funext fun m => injective_pointsBaseChange h A
    (congrFun (congrArg Subtype.val hxy) m)), fun y => ?_⟩
  have hy (m : ℕ+) : y.1 m ^ (m : ℕ) = 1 := by
    have := y.2.2 1 m
    rwa [_root_.one_mul, y.2.1] at this
  choose x hx using fun m : ℕ+ => exists_pointsBaseChange_eq h A m.ne_zero (y.1 m) (hy m)
  refine ⟨⟨x, injective_pointsBaseChange h A ?_, fun m n => injective_pointsBaseChange h A ?_⟩,
    Subtype.ext (funext hx)⟩
  · rw [hx, map_one, y.2.1]
  · rw [map_pow, hx, hx, y.2.2]

/-- `V_f A = V_f(A_τ)` for an abelian variety `A`. -/
theorem bijective_rationalAdelicTateModule_baseChange :
    Function.Bijective (rationalAdelicTateModule.baseChange τ σ h A) :=
  let e := MulEquiv.ofBijective _ (bijective_adelicTateModule_baseChange h A)
  (e.toAdditive.toIntLinearEquiv.baseChange ℤ ℚ _ _).bijective

end Points

end ComplementaryLemmas.RationalHomology
