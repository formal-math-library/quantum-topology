import Canon.ClassicalLanglands.DetCohomology
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.FiniteScheme
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.ZeroSections

/-!
# Base change of determinants of cohomology

For a family `E` of vector bundles on a curve, parametrised by `S`, and a map `φ : S' → S`, the
determinant of cohomology of the inverse image of `E` is the inverse image of that of `E`.

## Main definitions

* `AlgebraicGeometry.DetCohomology.IsBundleFamily`: families of vector bundles on a curve.
* `AlgebraicGeometry.detBaseChange`: the base change isomorphism of determinants of cohomology.
* `AlgebraicGeometry.detCohomologyHom`: the action of isomorphisms on determinants of cohomology.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E : (DetCohomology.Total f S).Modules}

/-- `X` is a smooth projective curve over the algebraically closed field `k`, or a point. -/
def DetCohomology.IsCurveOrPoint (f : X ⟶ Spec (.of k)) : Prop :=
  IsAlgClosed k ∧ IsSmoothProjectiveCurve f ∨ IsIso f

/-- `E` is a family of vector bundles on a curve, parametrised by `S`: a vector bundle on `X × S`,
where `X` is a smooth projective curve or a point. The zero module is a family for every `X`. -/
def DetCohomology.IsBundleFamily (E : (DetCohomology.Total f S).Modules) : Prop :=
  E.IsVectorBundle ∧ DetCohomology.IsCurveOrPoint f ∨ IsZero E

namespace DetCohomology.IsBundleFamily

/-- The direct image of a family of vector bundles is perfect: near every point of `S` it has a
resolution. -/
theorem exists_resolution (hE : IsBundleFamily E) (x : S.left) :
    ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V) := by
  obtain ⟨hE, ⟨_, _⟩ | _⟩ | hE := hE
  · exact exists_resolution_curve hE x
  · exact exists_resolution_of_isFinite hE x
  · exact exists_resolution_of_isZero hE x

/-- The direct image of a family of vector bundles commutes with base change: resolutions pull back
to resolutions. -/
theorem isQuasiIso_pullback (hE : IsBundleFamily E) (φ : S' ⟶ S) (V : S.left.affineOpens)
    (a : Resolution E V) (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) :
    (a.toFrame.pullback φ h).IsQuasiIso := by
  obtain ⟨hE, ⟨_, _⟩ | _⟩ | hE := hE
  · exact isQuasiIso_pullback_curve hE φ V a V' h
  · exact isQuasiIso_pullback_of_isFinite hE φ V a V' h
  · exact isQuasiIso_pullback_of_isZero hE φ V a V' h

end DetCohomology.IsBundleFamily

open _root_.AlgebraicGeometry.DetCohomology _root_.DetCohomology

/-- Base change maps send coordinates at resolutions to those at the pulled back resolutions. -/
theorem IsDetBaseChange.value_app {φ : S' ⟶ S}
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)}
    (hβ : IsDetBaseChange φ E β) {V : S.left.affineOpens} {V' : S'.left.affineOpens}
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) {a : Resolution E V}
    {b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V'}
    (hb : b.toFrame = a.toFrame.pullback φ h) (ω : Γ(detCohomology f S E, V.1)) :
    value (β.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left _ h ω)) V' le_rfl b =
      φ.left.appLE V.1 V'.1 h (value ω V le_rfl a) := by
  have nat := ConcreteCategory.congr_hom (β.mapPresheaf.naturality
    (homOfLE h).op) (((Scheme.Modules.pullbackPushforwardAdjunction φ.left).unit.app _).app V.1 ω)
  refine (congrArg (fun η => value η V' le_rfl b) nat).trans ?_
  refine (eq_transition_mul b.isQuasiIso_self b.isQuasiIso_self fun δ hd =>
    hβ V.1 ω V le_rfl V' h a b δ (hb ▸ hd)).trans ?_
  rw [transition_self, one_mul]

/-- One map sends the generators of resolutions to those of the pulled back resolutions. -/
theorem DetCohomology.IsBundleFamily.existsUnique_baseChange (hE : IsBundleFamily E) (φ : S' ⟶ S) :
    ∃! β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
        detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E),
      ∀ (V : S.left.affineOpens) (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
        (a : Resolution E V) (b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V')
        (ω : Γ(detCohomology f S E, V.1)), b.toFrame = a.toFrame.pullback φ h →
        value ω V le_rfl a = 1 →
          value (β.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left _ h ω)) V' le_rfl b = 1 := by
  obtain ⟨β, hβ, -⟩ := existsUnique_isDetBaseChange hE.exists_resolution φ
    (hE.isQuasiIso_pullback φ)
  have := isIso_of_isDetBaseChange hE.exists_resolution φ (hE.isQuasiIso_pullback φ) hβ
  refine ⟨β, fun V V' h a b ω hb hω => by rw [hβ.value_app h hb, hω, map_one], fun β' hβ' => ?_⟩
  let I := {p : S.left.affineOpens × S'.left.affineOpens //
    p.2.1 ≤ φ.left ⁻¹ᵁ p.1.1 ∧ Nonempty (Resolution E p.1)}
  let a (i : I) : Resolution E i.1.1 := i.2.2.some
  let ω (i : I) : Γ(detCohomology f S E, i.1.1.1) := generator (a i) le_rfl
  let b (i : I) := (a i).pullback φ (hE.isQuasiIso_pullback φ i.1.1 (a i)) i.1.2 i.2.1
  have hω (i : I) : value (ω i) i.1.1 le_rfl (a i) = 1 := by
    have := generator_apply_self (a i) le_rfl (W' := i.1.1) le_rfl
    rwa [Resolution.restrict_self] at this
  have hcov : ⨆ i : I, i.1.2.1 = ⊤ := top_le_iff.1 fun x _ => by
    obtain ⟨V, hxV, hV⟩ := hE.exists_resolution (φ.left x)
    obtain ⟨V', hV', hxV', hle⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
      (show x ∈ φ.left ⁻¹ᵁ V.1 from hxV)
    exact Opens.mem_iSup.2 ⟨⟨(V, ⟨V', hV'⟩), hle, hV⟩, hxV'⟩
  let e (i : I) : Γ(detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E), i.1.2.1) :=
    generator (b i) le_rfl
  have he (i : I) (s : Γ(detCohomology f S' _, i.1.2.1)) (hs : value s i.1.2 le_rfl (b i) = 1) :
      s = e i := by
    obtain ⟨r, rfl⟩ := (bijective_smul_generator (b i) le_rfl).2 s
    have h := generator_apply_self (b i) le_rfl (W' := i.1.2) le_rfl
    rw [Resolution.restrict_self] at h
    have hr : r = 1 := by
      refine Eq.trans ?_ ((congrArg (resFun le_rfl r * ·) h).symm.trans hs)
      exact (ConcreteCategory.congr_hom (S'.left.presheaf.map_id _) r).symm.trans (mul_one _).symm
    exact (congrArg (· • generator (b i) le_rfl) hr).trans (one_smul _ _)
  suffices inv β ≫ β' = 𝟙 _ by rw [← IsIso.hom_inv_id_assoc β β', this, Category.comp_id]
  refine Scheme.Modules.hom_ext_of_generators (V := fun i : I => i.1.2.1) hcov (e := e)
    (fun i V h => bijective_smul_generator (b i) h) fun i => ?_
  have e₁ := he i _ ((hβ.value_app i.2.1 rfl (ω i)).trans (by rw [hω, map_one]))
  have e₂ := he i _ (hβ' _ _ i.2.1 (a i) (b i) (ω i) rfl (hω i))
  rw [← e₁]
  exact (congrArg (fun ψ => ψ.app i.1.2.1 (Scheme.Modules.pullbackSectionHom φ.left _ i.2.1 (ω i)))
    (IsIso.hom_inv_id_assoc β β')).trans (e₂.trans e₁.symm)

/-- The base change isomorphism `φ^* D(E) → D((1 × φ)^*E)` of determinants of cohomology along
`φ : S' → S`, for a family `E` of vector bundles on a curve: the one map that sends the generator
of `D(E)` that belongs to a resolution of `Rp_*E`, pulled back along `φ`, to the generator that
belongs to the pulled back resolution. It exists because `Rp_*E` is perfect and commutes with base
change.

See more: glc-i-construction-functor p.11
See more: standard notion (Knudsen–Mumford, determinants of perfect complexes commute with base change) -/
def detBaseChange (φ : S' ⟶ S) {E : (DetCohomology.Total f S).Modules}
    (hE : DetCohomology.IsBundleFamily E) :
    (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E) :=
  (show ∃! β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶ _,
      ∀ (V : S.left.affineOpens) (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
        (a : Resolution E V) (b : Resolution _ V') (ω : Γ(detCohomology f S E, V.1)),
        b.toFrame = a.toFrame.pullback φ h → value ω V le_rfl a = 1 →
          value (β.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left _ h ω)) V' le_rfl b = 1 from
    hE.existsUnique_baseChange φ).choose

variable {φ : S' ⟶ S} (hE : DetCohomology.IsBundleFamily E)

theorem detBaseChange_eq
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)}
    (hβ : IsDetBaseChange φ E β) : detBaseChange φ hE = β :=
  ((hE.existsUnique_baseChange φ).choose_spec.2 β fun _ _ h _ _ ω hb hω => by
    rw [hβ.value_app h hb, hω, map_one]).symm

theorem isDetBaseChange_detBaseChange : IsDetBaseChange φ E (detBaseChange φ hE) := by
  obtain ⟨β, hβ, -⟩ := DetCohomology.existsUnique_isDetBaseChange hE.exists_resolution φ
    (hE.isQuasiIso_pullback φ)
  rwa [detBaseChange_eq hE hβ]

instance isIso_detBaseChange : IsIso (detBaseChange φ hE) :=
  DetCohomology.isIso_of_isDetBaseChange hE.exists_resolution φ (hE.isQuasiIso_pullback φ)
    (isDetBaseChange_detBaseChange hE)

open scoped Classical in
/-- The action on determinants of cohomology of a map of modules that is an isomorphism, and
zero for a map that is none. -/
def detCohomologyHom {E E' : (DetCohomology.Total f S).Modules} (ψ : E ⟶ E') :
    detCohomology f S E ⟶ detCohomology f S E' :=
  if _ : IsIso ψ then detCohomologyMap (asIso ψ) else 0

theorem detCohomologyHom_of_isIso {E E' : (DetCohomology.Total f S).Modules} (ψ : E ⟶ E')
    [IsIso ψ] : detCohomologyHom ψ = detCohomologyMap (asIso ψ) := by
  rw [detCohomologyHom, dif_pos]

end AlgebraicGeometry

end
