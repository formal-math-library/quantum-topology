/-
The `1 ⊠ 1` isomorphism does not depend on the choice of standard spaces.
-/
import Canon.Lemmas.AdditionalLemmas.ConformalNets.VacuumFusionSign
import Canon.Lemmas.FurtherNotions.ConformalNets.OperationChoices

/-!
# The `1 ⊠ 1` isomorphism does not depend on choices

The vacuum sector of a defect is a standard space of the algebra of the upper half circle, with its
positive cone. Between two standard spaces of an algebra there is one canonical unitary, and these
unitaries carry the `1 ⊠ 1` isomorphism for one choice of standard spaces, cones and fusions to that
for another choice.

## Main results

* `AdditionalLemmas.ConformalNets.hom_choices`: the statement.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets
open scoped InnerProductSpace

noncomputable section

namespace AdditionalLemmas.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O O' : Operations} {A B C : FiniteNet}

/-- The canonical unitary between two standard spaces of a defect is a morphism of its vacuum
sectors. -/
theorem exists_vacuumHom (D : Defect A B) {d : (O.standard D).space ≃ₗᵢ[ℂ] (O'.standard D).space}
    (hd : IsCanonicalUnitary (O.standard D) (O'.standard D) (NormalStarAlgHom.id _) d) :
    ∃ k : Sector.Hom (O.vacuum D).sector (O'.vacuum D).sector,
      ∀ v, k.toCLM (O.vacuumIso D v) = O'.vacuumIso D (d v) := by
  let W : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O'.vacuum D).sector.space :=
    (O.vacuumIso D).symm.trans (d.trans (O'.vacuumIso D))
  have hW : ∀ v, W (O.vacuumIso D v) = O'.vacuumIso D (d v) := fun v =>
    congrArg (fun w => O'.vacuumIso D (d w)) ((O.vacuumIso D).symm_apply_apply v)
  obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso D
  obtain ⟨hl', hr'⟩ := O'.isBimoduleUnitary_vacuumIso D
  obtain ⟨k, hk⟩ := Sector.exists_hom A.isConformal B.isConformal D.isDefect D.isDefect
    (H := (O.vacuum D).sector) (K := (O'.vacuum D).sector)
    { toCLM := (W.toContinuousLinearEquiv :
        (O.vacuum D).sector.space →L[ℂ] (O'.vacuum D).sector.space)
      comp_left := fun x => ContinuousLinearMap.ext fun v => by
        obtain ⟨v, rfl⟩ := (O.vacuumIso D).surjective v
        refine (congrArg W (hl x v).symm).trans ((hW _).trans ?_)
        refine (congrArg (O'.vacuumIso D) (hd.1 x v)).trans ((hl' x _).trans ?_)
        exact congrArg _ (hW v).symm
      comp_right := fun y => ContinuousLinearMap.ext fun v => by
        obtain ⟨v, rfl⟩ := (O.vacuumIso D).surjective v
        refine (congrArg W (hr y v).symm).trans ((hW _).trans ?_)
        refine (congrArg (O'.vacuumIso D) (hd.right y v)).trans ((hr' y _).trans ?_)
        exact congrArg _ (hW v).symm }
  exact ⟨k, fun v => (DFunLike.congr_fun hk _).trans (hW v)⟩

/-- **The `1 ⊠ 1` isomorphism does not depend on the choice of standard spaces, cones and
fusions**: the canonical unitaries between two choices carry the one to the other. -/
theorem hom_choices (Ω : VacuumFusion O) (Ω' : VacuumFusion O') (D : Defect A B) (E : Defect B C)
    {κ} (hκ : Operations.IsComparison O O' D E κ) {m d e t}
    (hm : IsCanonicalUnitary (O.middle B) (O'.middle B) (NormalStarAlgHom.id _) m)
    (hd : IsCanonicalUnitary (O.standard D) (O'.standard D) (NormalStarAlgHom.id _) d)
    (he : IsCanonicalUnitary (O.standard E) (O'.standard E) (NormalStarAlgHom.id _) e)
    (ht : IsCanonicalUnitary (O.standard (O.comp D E)) (O'.standard (O'.comp D E))
      (κ.hom BiInterval.standard) t)
    (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (ξ' : (O'.middle B).boundedVectors (O'.vacuum D).sector.firstBimodule)
    (hξ : ∀ v, ξ'.1 (m v) = O'.vacuumIso D (d ((O.vacuumIso D).symm (ξ.1 v))))
    (η : (O.standard E).space) :
    (O'.vacuumIso (O'.comp D E)).symm
        ((Ω'.hom D E).toCLM (vacuumProduct O' D E ξ' (O'.vacuumIso E (e η)))) =
      t ((O.vacuumIso (O.comp D E)).symm
        ((Ω.hom D E).toCLM (vacuumProduct O D E ξ (O.vacuumIso E η)))) := by
  obtain ⟨R, hR⟩ := exists_isQuarterRotation B.isConformal (O.middle B)
    (O.standard (Defect.identity B))
  obtain ⟨R', hR'⟩ := exists_isQuarterRotation B.isConformal (O'.middle B)
    (O'.standard (Defect.identity B))
  obtain ⟨i, hi⟩ := exists_isCanonicalUnitary (O.standard (Defect.identity B))
    (O'.standard (Defect.identity B)) (NormalStarAlgHom.id _) Function.bijective_id
  have hturn : ∀ v, R' (m v) = i (R v) := fun v =>
    (hR.natural B.isConformal hR' (α := NetIso.id B.net) hm hi v).symm
  obtain ⟨a, ha⟩ := exists_vacuumHom D hd
  obtain ⟨b, hb⟩ := exists_vacuumHom E he
  let f : SectorHom ⟨A, B, D, D, O.vacuum D⟩ ⟨A, B, D, D, O'.vacuum D⟩ :=
    ⟨NetIso.id _, NetIso.id _, DefectIsoOver.id _, DefectIsoOver.id _, a.toCLM, a.comm_white,
      a.comm_black, a.comm_upper, a.comm_lower⟩
  let g : SectorHom ⟨B, C, E, E, O.vacuum E⟩ ⟨B, C, E, E, O'.vacuum E⟩ :=
    ⟨NetIso.id _, NetIso.id _, DefectIsoOver.id _, DefectIsoOver.id _, b.toCLM, b.comm_white,
      b.comm_black, b.comm_upper, b.comm_lower⟩
  obtain ⟨k, -, -, hku, -, W₀, hk⟩ := exists_horizontalHom_over
    (O.horizontalFusion (O.vacuum D) (O.vacuum E)) (O'.horizontalFusion (O'.vacuum D) (O'.vacuum E))
    f g rfl κ κ (fun x => (hκ _).1 x) (fun y => (hκ _).2 y) (fun x => (hκ _).1 x)
    fun y => (hκ _).2 y
  obtain rfl : m = W₀ := hm.unique Function.bijective_id hk.isCanonicalUnitary
  let c := O.horizontalFusion (O.vacuum D) (O.vacuum E)
  let c' := O'.horizontalFusion (O'.vacuum D) (O'.vacuum E)
  let u := O.vacuumIso (O.comp D E)
  let u' := O'.vacuumIso (O'.comp D E)
  have hk' : ∀ ξ ξ' η, (∀ v, ξ'.1 (m v) = a.toCLM (ξ.1 v)) →
      k.toCLM (vacuumProduct O D E ξ η) = vacuumProduct O' D E ξ' (b.toCLM η) := fun ξ ξ' η h =>
    c'.iso.symm_apply_eq.1 (hk.map_tmul ξ ξ' η h)
  have hkn : ∀ w, ‖k.toCLM w‖ = ‖w‖ := fun w => by
    obtain ⟨w, rfl⟩ := c.iso.surjective w
    have ha' : ∀ x y, ⟪a.toCLM x, a.toCLM y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y => by
      obtain ⟨x, rfl⟩ := (O.vacuumIso D).surjective x
      obtain ⟨y, rfl⟩ := (O.vacuumIso D).surjective y
      rw [ha, ha, LinearIsometryEquiv.inner_map_map, d.inner_map_map,
        LinearIsometryEquiv.inner_map_map]
    have hb' : ∀ x y, ⟪b.toCLM x, b.toCLM y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y => by
      obtain ⟨x, rfl⟩ := (O.vacuumIso E).surjective x
      obtain ⟨y, rfl⟩ := (O.vacuumIso E).surjective y
      rw [hb, hb, LinearIsometryEquiv.inner_map_map, e.inner_map_map,
        LinearIsometryEquiv.inner_map_map]
    exact ((c'.iso.symm.norm_map _).symm.trans (hk.norm_apply ha' hb' w)).trans
      (c.iso.norm_map w).symm
  obtain ⟨W, hW⟩ := Ω.exists_unitary D E
  obtain ⟨W', hW'⟩ := Ω'.exists_unitary D E
  let z : (O.standard (O.comp D E)).space →ₗᵢ[ℂ] (O.standard (O.comp D E)).space :=
    { toLinearMap := (t.symm.toContinuousLinearEquiv :
          (O'.standard (O'.comp D E)).space →L[ℂ] (O.standard (O.comp D E)).space) ∘L
        (u'.symm.toContinuousLinearEquiv :
          (O'.vacuum (O'.comp D E)).sector.space →L[ℂ] (O'.standard (O'.comp D E)).space) ∘L
        (Ω'.hom D E).toCLM ∘L k.toCLM ∘L ((u.trans W.symm).toContinuousLinearEquiv :
          (O.standard (O.comp D E)).space →L[ℂ]
            (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space)
      norm_map' := fun v => by
        show ‖t.symm (u'.symm ((Ω'.hom D E).toCLM (k.toCLM (W.symm (u v)))))‖ = ‖v‖
        rw [t.symm.norm_map, u'.symm.norm_map, Ω'.norm_hom, hkn, W.symm.norm_map, u.norm_map] }
  have hz : ∀ v, z (u.symm ((Ω.hom D E).toCLM v)) =
      t.symm (u'.symm ((Ω'.hom D E).toCLM (k.toCLM v))) := fun v => by
    show t.symm (u'.symm ((Ω'.hom D E).toCLM (k.toCLM (W.symm (u (u.symm _)))))) = _
    rw [u.apply_symm_apply, hW, W.symm_apply_apply]
  obtain ⟨hu, -⟩ := Ω.hom_boundary D E
  obtain ⟨hu', -⟩ := Ω'.hom_boundary D E
  obtain ⟨hul, -⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D E)
  obtain ⟨hul', -⟩ := O'.isBimoduleUnitary_vacuumIso (O'.comp D E)
  have key : ∀ v, z v = v := by
    obtain ⟨-, -, -, hdense, -⟩ := Operations.exists_turnedPresentation D E hR c.product
    let j : c.product.toBimodule.space ≃ₗᵢ[ℂ] (O.standard (O.comp D E)).space :=
      c.iso.trans (W.trans u.symm)
    refine eq_self_of_commute_of_mem_cone (O.standard (O.comp D E)) z (fun x v => ?_)
      (P := j '' positiveTensors R (O.vacuumIso D) (O.vacuumIso E) c.product) ?_ ?_
    · obtain ⟨w, rfl⟩ := (W.trans u.symm).surjective v
      have hv : (W.trans u.symm) w = u.symm ((Ω.hom D E).toCLM w) := congrArg u.symm (hW w).symm
      have h₁ : (O.standard (O.comp D E)).rep x (u.symm ((Ω.hom D E).toCLM w)) =
          u.symm ((Ω.hom D E).toCLM ((O.horizontal (O.vacuum D) (O.vacuum E)).sector.upper _
            BiInterval.isUpper_standard x w)) := u.injective <| by
        refine (hul x _).trans ((congrArg _ (u.apply_symm_apply _)).trans
          ((DFunLike.congr_fun (comp_upper hu _ _ x) w).symm.trans (u.apply_symm_apply _).symm))
      rw [hv, h₁, hz, hz]
      refine t.injective ((t.apply_symm_apply _).trans (u'.injective ?_))
      refine (u'.apply_symm_apply _).trans ((congrArg (Ω'.hom D E).toCLM ((DFunLike.congr_fun
        (k.comm_upper _ _ x) w).trans (congrArg (fun y => (O'.horizontal (O'.vacuum D)
          (O'.vacuum E)).sector.upper _ BiInterval.isUpper_standard y (k.toCLM w))
            (hku _ x)))).trans ?_)
      refine (DFunLike.congr_fun (comp_upper hu' _ _ _) _).trans ?_
      refine Eq.trans ?_ ((congrArg u' (ht.1 x _)).trans (hul' _ _)).symm
      exact congrArg _ ((congrArg u' (t.apply_symm_apply _)).trans (u'.apply_symm_apply _)).symm
    · rintro _ ⟨_, ⟨ξ, η, h, h', rfl⟩, rfl⟩
      have hj : j (c.product.tmul ξ η) = u.symm ((Ω.hom D E).toCLM (vacuumProduct O D E ξ η)) :=
        congrArg u.symm (hW _).symm
      rw [hj, hz]
      refine ⟨(Ω.isPositiveUnitary D E).2.2 R ξ η hR h h', (ht.2 _).2 ?_⟩
      obtain ⟨ξ', hξ'⟩ := hk.exists_boundedVector ξ
      rw [t.apply_symm_apply, hk' ξ ξ' η hξ']
      refine (Ω'.isPositiveUnitary D E).2.2 R' ξ' _ hR' (IsPositiveVector.map
        Function.bijective_id Function.bijective_id hi hd hturn ha h hξ') ?_
      obtain ⟨η, rfl⟩ := (O.vacuumIso E).surjective η
      rw [hb, LinearIsometryEquiv.symm_apply_apply]
      exact (he.2 _).1 ((O.vacuumIso E).symm_apply_apply η ▸ h')
    · refine (j.surjective.denseRange.dense_image j.continuous hdense).mono ?_
      exact fun _ hw => (Submodule.map_span_le j.toLinearEquiv.toLinearMap _ _).2
        (fun x hx => Submodule.subset_span (Set.mem_image_of_mem j hx))
        (Set.mem_image _ _ _ |>.2 hw)
  have h := hk' ξ ξ' (O.vacuumIso E η) fun v => (hξ v).trans ((ha _).symm.trans
    (congrArg a.toCLM ((O.vacuumIso D).apply_symm_apply _)))
  rw [hb] at h
  rw [← h, ← key (u.symm _), hz]
  exact (t.apply_symm_apply _).symm

end AdditionalLemmas.ConformalNets

end
