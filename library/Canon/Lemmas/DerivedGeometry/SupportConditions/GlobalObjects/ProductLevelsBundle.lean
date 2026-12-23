import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.DualBundle
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FibreAdmissible
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ProductLevels

/-!
# The bundle of the levels of a product of charts

Along the maps out of one point the levels of a product of charts are flat and the kernels of the
retractions generate.  Hence their conormal bundle is cartesian and, at one point, finitely
generated projective, as for the datum, and the nerve of their classical fibres is admissible.

## Main results

* `DerivedGeometry.SupportConditions.ProductLevels.isCartesian_conormalBundle`.
* `DerivedGeometry.SupportConditions.ProductLevels.finite_projective_conormalBundle`.
* `DerivedGeometry.SupportConditions.ProductLevels.flat_fibreNerve_map`.
* `DerivedGeometry.SupportConditions.ProductLevels.exists_isAdmissible_fibreNerve`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open DerivedGeometry.tuplePower (SmallIndex singleton)

noncomputable section

/-- A bijective map of algebras carrying an ideal onto another preserves projectivity of the
conormal module. -/
theorem Ideal.projective_cotangent_of_algEquiv {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) {I : Ideal A} {J : Ideal B}
    (h : J = I.map (e : A →+* B)) [Module.Projective (A ⧸ I) I.Cotangent] :
    Module.Projective (B ⧸ J) J.Cotangent := by
  let σ : A ⧸ I ≃+* B ⧸ J := Ideal.quotientEquiv I J (e : A ≃+* B) h
  have hto : I ≤ J.comap (e : A →ₐ[k] B) := fun a ha ↦ h ▸ Ideal.mem_map_of_mem _ ha
  have hback : J ≤ I.comap (e.symm : B →ₐ[k] A) := by
    rw [h, Ideal.map_le_iff_le_comap]
    exact fun a ha ↦ by simpa using ha
  have l : ∀ x, Ideal.mapCotangent J I (e.symm : B →ₐ[k] A) hback
      (Ideal.mapCotangent I J (e : A →ₐ[k] B) hto x) = x := fun x ↦ by
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
    simp
  have r : ∀ x, Ideal.mapCotangent I J (e : A →ₐ[k] B) hto
      (Ideal.mapCotangent J I (e.symm : B →ₐ[k] A) hback x) = x := fun x ↦ by
    obtain ⟨x, rfl⟩ := J.toCotangent_surjective x
    simp
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv σ.symm
  let f : I.Cotangent ≃ₛₗ[(σ : A ⧸ I →+* B ⧸ J)] J.Cotangent :=
    { toFun := Ideal.mapCotangent I J (e : A →ₐ[k] B) hto
      invFun := Ideal.mapCotangent J I (e.symm : B →ₐ[k] A) hback
      left_inv := l
      right_inv := r
      map_add' := map_add _
      map_smul' := fun c x ↦ by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
        show Ideal.mapCotangent I J _ hto (I.toCotangent (c • x)) =
          Ideal.Quotient.mk J (e c) • J.toCotangent ⟨e x, hto x.2⟩
        rw [Ideal.mapCotangent_toCotangent]
        show _ = J.toCotangent (e c • (⟨e x, hto x.2⟩ : J))
        exact congrArg J.toCotangent (Subtype.ext (map_mul e c x)) }
  exact Module.Projective.of_equiv f

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k]

variable {Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}

namespace ProductLevels

variable {X V U : Prestack k} [Quasicategory X.points] [Quasicategory V.points]
  [Quasicategory U.points] {f : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V}
  {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Prestack.Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points} {m : ℕ} {K : Fin m → Prestack.KoszulChart f s g}
  {D : Prestack.ProductDatum h₀ h₁ K} (P : ProductLevels Φ' D)

include P in
/-- **The conormal bundle is cartesian.** -/
theorem isCartesian_conormalBundle :
    NerveModule.IsCartesian (conormalBundle P.eps P.gamma) :=
  SupportConditions.isCartesian_conormalBundle P.eps P.gamma (P.lV.flat_map D.smooth_v) P.ker_eps

include P in
/-- **The classical fibres map flatly** out of one point. -/
theorem flat_fibreNerve_map {a b : SmallIndex.{u}} (θ : a ⟶ b) (ha : a = singleton) :
    ((fibreNerve P.eps P.gamma).map (AsSmall.down.map θ).hom).hom.Flat := by
  subst ha
  exact SupportConditions.flat_fibreNerve_map P.eps P.gamma θ (P.lU.flat_map D.smooth_w θ)
    (P.ker_eps θ)

include P in
/-- **The conormal bundle is finitely generated projective at one point.** -/
theorem finite_projective_conormalBundle :
    Module.Finite ((fibreNerve P.eps P.gamma).obj FintypeCat.point)
        ((NerveModule.eval (fibreNerve P.eps P.gamma) FintypeCat.point).obj
          (conormalBundle P.eps P.gamma)) ∧
      Module.Projective ((fibreNerve P.eps P.gamma).obj FintypeCat.point)
        ((NerveModule.eval (fibreNerve P.eps P.gamma) FintypeCat.point).obj
          (conormalBundle P.eps P.gamma)) := by
  let iA := CommAlgCat.algEquivOfIso P.lX.iso
  let iB := CommAlgCat.algEquivOfIso P.lV.iso
  have hI : RingHom.ker (P.eps.app singleton).hom =
      (RingHom.ker D.eps.hom).map (iB.symm : D.B →+* P.lV.algebras.obj singleton) := by
    have hb : ∀ b, iA ((P.eps.app singleton).hom b) = D.eps.hom (iB b) := fun b ↦
      congrArg (fun q : P.lV.algebras.obj singleton ⟶ D.A ↦ q.hom b) P.eps_one
    refine le_antisymm (fun b hb' ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun b hb' ↦ ?_)
    · rw [← iB.symm_apply_apply b]
      exact Ideal.mem_map_of_mem _ (show D.eps.hom (iB b) = 0 by
        rw [← hb, show (P.eps.app singleton).hom b = 0 from hb', map_zero])
    · refine iA.injective (((hb _).trans ?_).trans (map_zero iA).symm)
      exact (congrArg D.eps.hom (iB.apply_symm_apply b)).trans hb'
  have := D.projective_conormal
  have := Ideal.projective_cotangent_of_algEquiv iB.symm hI
  refine finite_projective_conormalBundle_point P.eps P.gamma ?_
  rw [hI]
  exact D.ker_fg.map _

include P in
/-- **The classical fibres of the levels have an admissible nerve**, with smooth vertex map. -/
theorem exists_isAdmissible_fibreNerve :
    (∃ d, IsAdmissible (fibreNerve P.eps P.gamma) d) ∧
      ((fibreNerve P.eps P.gamma).map
        (FintypeCat.vertex (1 : FintypeCat.of (Fin 2)))).hom.Smooth := by
  have := D.smooth_C
  exact exists_isAdmissible_fibreNerve_of_levels P.eps P.lU.isLevel P.lU.tuple D.smooth_w
    ((inferInstance : Algebra.FiniteType k D.C).equiv
      (CommAlgCat.algEquivOfIso P.lU.iso).symm) P.gamma P.ker_eps

end ProductLevels

end DerivedGeometry.SupportConditions

end
