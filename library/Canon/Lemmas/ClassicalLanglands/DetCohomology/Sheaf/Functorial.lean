import Canon.ClassicalLanglands.BunDeterminant.BaseChange
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.BaseChangeIdentity
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.TwistGenerators

/-!
# Base change of determinants of cohomology as a functor

On a smooth projective connected curve the base change maps of determinants of cohomology of vector
bundles are isomorphisms of line bundles that are natural and compatible with identities and
composites of maps of bases, which is what makes `D(E)` of a family of bundles a line bundle on a
stack.

## Main statements

* `AlgebraicGeometry.DetCohomology.isBundleFamily_curve`.
* `AlgebraicGeometry.DetCohomology.detBaseChangeData`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' S'' : Over (Spec (.of k))} {E : (Total f S).Modules}

variable (f) [IsSmoothProjectiveCurve f]

variable {f} in
/-- A vector bundle on `X × S` is a family of vector bundles on the curve `X`. -/
theorem isBundleFamily_curve [IsAlgClosed k] (hE : E.IsVectorBundle) : IsBundleFamily E :=
  .inl ⟨hE, .inl ⟨‹_›, ‹_›⟩⟩

variable {f} in
/-- One map sends the generators of the determinant of cohomology that belong to resolutions to those
of the pulled back resolutions. -/
theorem existsUnique_baseChange_curve (hE : E.IsVectorBundle) (φ : S' ⟶ S) :
    ∃! β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
        detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E),
      ∀ (V : S.left.affineOpens) (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
        (a : Resolution E V) (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V')
        (ω : Γ(detCohomology f S E, V.1)), b.toFrame = a.toFrame.pullback φ h →
        value ω V le_rfl a = 1 →
          value (β.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left _ h ω)) V' le_rfl b = 1 := by
  obtain ⟨β, hβ, -⟩ := existsUnique_isDetBaseChange_curve hE φ
  have hv {V : S.left.affineOpens} {V' : S'.left.affineOpens} (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
      {a : Resolution E V} {b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V'}
      {ω : Γ(detCohomology f S E, V.1)} (hb : b.toFrame = a.toFrame.pullback φ h)
      (hω : value ω V le_rfl a = 1) :
      value (β.hom.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left _ h ω)) V' le_rfl b = 1 := by
    rw [hβ.value_app h hb, hω, map_one]
  have := (isInvertible_detCohomology_curve (S := S) (f := f) hE).isQuasicoherent
  refine ⟨β.hom, fun _ _ h _ _ _ => hv h, fun β' hβ' => Scheme.Modules.hom_ext_of_generators
    (V := fun i : Σ (V : S.left.affineOpens) (V' : S'.left.affineOpens),
      PLift (V'.1 ≤ φ.left ⁻¹ᵁ V.1) × Resolution E V => i.2.1.1)
    (e := fun i => Scheme.Modules.pullbackSectionHom φ.left _ i.2.2.1.down (lineGen i.2.2.2))
    (top_unique fun x _ => ?_)
    (fun i => (isGenerator_lineGen i.2.2.2).pullbackSection_of_le φ.left inferInstance
      i.2.2.1.down) fun ⟨V, V', ⟨h⟩, a⟩ => ?_⟩
  · obtain ⟨V, hxV, ⟨a⟩⟩ := exists_resolution_curve hE (φ.left x)
    obtain ⟨V', hV', hxV', hle⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
      (show x ∈ φ.left ⁻¹ᵁ V.1 from hxV)
    exact Opens.mem_iSup.2 ⟨⟨V, ⟨V', hV'⟩, ⟨hle⟩, a⟩, hxV'⟩
  · let b := a.pullback φ (isQuasiIso_pullback_curve hE φ V a) V' h
    have hω : value (lineGen a) V le_rfl a = 1 := by
      have := generator_apply_self a le_rfl (W' := V) le_rfl
      rwa [Resolution.restrict_self] at this
    exact (eq_lineGen (a := b) (hβ' V V' h a b _ rfl hω)).trans
      (eq_lineGen (a := b) (hv h rfl hω)).symm

variable {f} in
/-- The base change map of the determinant of cohomology of a vector bundle on the curve. -/
def curveBaseChange (φ : S' ⟶ S) (hE : E.IsVectorBundle) :
    (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E) :=
  (existsUnique_baseChange_curve hE φ).choose

variable {f} in
/-- A base change map of a vector bundle on the curve is the chosen one. -/
theorem eq_curveBaseChange (φ : S' ⟶ S) (hE : E.IsVectorBundle)
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)}
    (hβ : IsDetBaseChange φ E β) : β = curveBaseChange φ hE :=
  (existsUnique_baseChange_curve hE φ).choose_spec.2 β fun _ _ h _ _ ω hb hω => by
    rw [hβ.value_app h hb, hω, map_one]

variable {f} in
theorem isDetBaseChange_curveBaseChange (φ : S' ⟶ S) (hE : E.IsVectorBundle) :
    IsDetBaseChange φ E (curveBaseChange φ hE) := by
  obtain ⟨β, hβ, -⟩ := existsUnique_isDetBaseChange_curve hE φ
  rwa [← eq_curveBaseChange φ hE hβ]

variable {f} in
/-- The base change map along an identity is the identification of the inverse image. -/
theorem detBaseChange_comp_totalIdIso (φ : S ⟶ S) (h : φ = 𝟙 S) (hE : E.IsVectorBundle) :
    curveBaseChange φ hE ≫ detCohomologyMap (totalIdIso f φ h E) =
      (Scheme.Modules.pullbackCongr (show φ.left = 𝟙 _ by rw [h]; rfl)).hom.app _ ≫
        (Scheme.Modules.pullbackId S.left).hom.app _ := by
  -- for all proofs, so that the kernel need not compare two proofs below `pullbackCongr`
  have key : ∀ (h' : φ = 𝟙 S) (w : φ.left = 𝟙 _),
      curveBaseChange φ hE ≫ detCohomologyMap (totalIdIso f φ h' E) =
        (Scheme.Modules.pullbackCongr w).hom.app _ ≫
          (Scheme.Modules.pullbackId S.left).hom.app _ := by
    subst h
    intro h' w
    rw [← eq_curveBaseChange _ hE (isDetBaseChange_id E)]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((detCohomologyMap_comp _ _).symm.trans (by
        rw [Iso.symm_self_id, detCohomologyMap_refl]))).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm))
  exact key h _

variable {f} in
/-- The base change map along a composite, from those along the two maps. -/
theorem detBaseChange_comp_totalCompIso (φ : S'' ⟶ S') (ψ : S' ⟶ S) (χ : S'' ⟶ S) (h : χ = φ ≫ ψ)
    (hE : E.IsVectorBundle) :
    curveBaseChange χ hE ≫ detCohomologyMap (totalCompIso f φ ψ χ h E) =
      (Scheme.Modules.pullbackCongr (show χ.left = φ.left ≫ ψ.left by rw [h]; rfl)).hom.app _ ≫
        (Scheme.Modules.pullbackComp φ.left ψ.left).inv.app _ ≫
          (Scheme.Modules.pullback φ.left).map (curveBaseChange ψ hE) ≫
            curveBaseChange φ (hE.pullback (totalMap f ψ)) := by
  have key : ∀ (h' : χ = φ ≫ ψ) (w : χ.left = φ.left ≫ ψ.left),
      curveBaseChange χ hE ≫ detCohomologyMap (totalCompIso f φ ψ χ h' E) =
        (Scheme.Modules.pullbackCongr w).hom.app _ ≫
          (Scheme.Modules.pullbackComp φ.left ψ.left).inv.app _ ≫
            (Scheme.Modules.pullback φ.left).map (curveBaseChange ψ hE) ≫
              curveBaseChange φ (hE.pullback (totalMap f ψ)) := by
    subst h
    intro h' w
    have key := isDetBaseChange_comp φ ψ (exists_resolution_curve hE)
      (isQuasiIso_pullback_curve hE ψ) (isQuasiIso_pullback_curve hE (φ ≫ ψ))
      (isDetBaseChange_curveBaseChange _ hE)
      (isDetBaseChange_curveBaseChange _ (hE.pullback (totalMap f ψ)))
      (isDetBaseChange_curveBaseChange _ hE)
    have e : detCohomologyMap (pullbackTotalIso E φ ψ) ≫
        detCohomologyMap (totalCompIso f φ ψ (φ ≫ ψ) rfl E) = 𝟙 _ := by
      rw [← detCohomologyMap_comp, pullbackTotalIso_trans_totalCompIso, detCohomologyMap_refl]
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine ((Iso.eq_inv_comp ((Scheme.Modules.pullbackComp φ.left ψ.left).app
      (detCohomology f S E))).2 ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans ?_)
    simp only [Category.assoc]
    rw [e, Category.comp_id]
  exact key h _

/-- The base change isomorphisms of determinants of cohomology of vector bundles on a smooth
projective connected curve, with their functoriality. -/
def detBaseChangeData : DetBaseChange f fun _ E => E.IsVectorBundle where
  prop_pullback φ _ hE := hE.pullback (totalMap f φ)
  isLocallyFree hE := isLocallyFreeOfRank_detCohomology (exists_resolution_curve hE)
  map {_ _} φ {_} hE := curveBaseChange φ hE
  isIso_map φ _ hE := isIso_of_isDetBaseChange (exists_resolution_curve hE) φ
    (isQuasiIso_pullback_curve hE φ) (isDetBaseChange_curveBaseChange φ hE)
  natural φ _ _ hE hE' e := isDetBaseChange_natural φ e (exists_resolution_curve hE)
    (isQuasiIso_pullback_curve hE φ) (exists_resolution_curve hE')
    (isQuasiIso_pullback_curve hE' φ) (isDetBaseChange_curveBaseChange _ _)
    (isDetBaseChange_curveBaseChange _ _)
  map_id φ h _ hE := detBaseChange_comp_totalIdIso φ h hE
  map_comp φ ψ χ h _ hE := detBaseChange_comp_totalCompIso φ ψ χ h hE

variable {f} in
/-- A base change map of a vector bundle on the curve is the one of `detBaseChangeData`. -/
theorem eq_detBaseChangeData_map (φ : S' ⟶ S) (hE : E.IsVectorBundle)
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)}
    (hβ : IsDetBaseChange φ E β) : β = (detBaseChangeData f).map φ hE :=
  eq_curveBaseChange φ hE hβ

end AlgebraicGeometry.DetCohomology
