import Canon.AlgebraicGeometry.Variety.Birational
import Canon.AlgebraicGeometry.Variety.Rationality

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X S : Scheme.{u}}

/-- If `Y ⟶ S` is a monomorphism locally of finite type, an integral `S`-scheme has at most one
`S`-rational map to `Y`: both restrict to `S`-morphisms `Spec k(X) ⟶ Y`, equal after `Y ⟶ S`. -/
private theorem subsingleton_rationalMap_isOver_of_mono {Y : Scheme.{u}} [IsIntegral X] [X.Over S]
    [Y.Over S] [Mono (Y ↘ S)] [LocallyOfFiniteType (Y ↘ S)] :
    Subsingleton {φ : X ⤏ Y // φ.IsOver S} := by
  refine ⟨fun a b => ?_⟩
  let e := Scheme.RationalMap.equivFunctionFieldOver (X := X) (Y := Y) (S := S)
  exact e.symm.injective (Subtype.ext ((cancel_mono (Y ↘ S)).mp
    (((Scheme.Hom.isOver_iff S).mp (e.symm a).2).trans
      ((Scheme.Hom.isOver_iff S).mp (e.symm b).2).symm)))

/-- If the structure map `sX` is a monomorphism locally of finite type, `Bir X` over `S` is trivial. -/
private theorem subsingleton_birationalAut_of_mono [IsIntegral X] (sX : X ⟶ S) [Mono sX]
    (hX : LocallyOfFiniteType sX) : Subsingleton (Scheme.BirationalAut sX) := by
  let : X.Over S := ⟨sX⟩
  have : Mono (X ↘ S) := ‹Mono sX›
  have : LocallyOfFiniteType (X ↘ S) := hX
  have h := subsingleton_rationalMap_isOver_of_mono (X := X) (Y := X) (S := S)
  refine ⟨fun a b => Units.ext (Scheme.DominantRationalEnd.ext ?_)⟩
  exact congrArg Subtype.val
    (h.elim ⟨a.val.toRationalMap, a.val.isOver⟩ ⟨b.val.toRationalMap, b.val.isOver⟩)

/-- Composing the rational maps of two morphisms is the rational map of the composite. -/
private theorem toRationalMap_comp_toRationalMap [IsIntegral X] (f g : X ⟶ X)
    [f.toRationalMap.IsDominant] :
    f.toRationalMap.comp g.toRationalMap = (f ≫ g).toRationalMap := by
  rw [Scheme.RationalMap.comp_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
  rfl

/-- `𝔸⁰_X ⟶ X` is an isomorphism: `Spec ℤ[∅]` is terminal. -/
private theorem isIso_affineSpace_fin_zero (X : Scheme.{u}) :
    IsIso (𝔸(ULift.{u} (Fin 0); X) ↘ X) := by
  have hT : IsTerminal (Spec (.of (MvPolynomial (ULift.{u} (Fin 0)) (ULift.{u} ℤ)))) :=
    specULiftZIsTerminal.ofIso (Scheme.Spec.mapIso (MvPolynomial.isEmptyAlgEquiv (ULift.{u} ℤ)
      (ULift.{u} (Fin 0))).toRingEquiv.toCommRingCatIso.op)
  have : IsIso (terminal.from (Spec (.of (MvPolynomial (ULift.{u} (Fin 0)) (ULift.{u} ℤ))))) :=
    isIso_of_isTerminal hT terminalIsTerminal _
  show IsIso (pullback.fst _ _)
  infer_instance

/-- Degenerate case: the birational automorphism group of the point `Spec k` over `k` is trivial
(a `k`-rational self-map of `Spec k` is the identity, though `Aut(k)` need not be trivial).

Catalogue: nt-def-birational-automorphism-group. -/
theorem subsingleton_birationalAut_spec_field :
    Subsingleton (Scheme.BirationalAut (𝟙 (Spec (.of k)))) :=
  subsingleton_birationalAut_of_mono _ inferInstance

/-- Every `S`-automorphism `e` of an integral `S`-scheme `X` is a birational self-map: some element
of `Bir X` has underlying rational map `e`, with inverse `e⁻¹`.

Catalogue: nt-def-birational-automorphism-group. -/
theorem exists_birationalAut_toRationalMap_eq_of_iso [IsIntegral X] (sX : X ⟶ S) (e : X ≅ X)
    (he : e.hom ≫ sX = sX) :
    ∃ a : Scheme.BirationalAut sX, a.val.toRationalMap = e.hom.toRationalMap := by
  let : X.Over S := ⟨sX⟩
  have : e.hom.IsOver S := (Scheme.Hom.isOver_iff S).mpr he
  have : e.inv.IsOver S := (Scheme.Hom.isOver_iff S).mpr (by rw [Iso.inv_comp_eq]; exact he.symm)
  let φ : Scheme.DominantRationalEnd sX := ⟨e.hom.toRationalMap, inferInstance, inferInstance⟩
  let ψ : Scheme.DominantRationalEnd sX := ⟨e.inv.toRationalMap, inferInstance, inferInstance⟩
  refine ⟨⟨φ, ψ, ?_, ?_⟩, rfl⟩
  · ext1
    exact (toRationalMap_comp_toRationalMap e.inv e.hom).trans
      ((congrArg Scheme.Hom.toRationalMap e.inv_hom_id).trans rfl)
  · ext1
    exact (toRationalMap_comp_toRationalMap e.hom e.inv).trans
      ((congrArg Scheme.Hom.toRationalMap e.hom_inv_id).trans rfl)

/-- The product in `Bir X` is composition `b * a = b ∘ a` (first `a`, then `b`): on automorphisms
`e`, `e'` it is the automorphism `e ≫ e'` (first `e`, then `e'`).

Catalogue: nt-def-birational-automorphism-group. -/
theorem birationalAut_mul_toRationalMap_of_iso [IsIntegral X] (sX : X ⟶ S) (e e' : X ≅ X)
    (a b : Scheme.BirationalAut sX) (ha : a.val.toRationalMap = e.hom.toRationalMap)
    (hb : b.val.toRationalMap = e'.hom.toRationalMap) :
    (b * a).val.toRationalMap = (e.hom ≫ e'.hom).toRationalMap := by
  have key : ∀ (φ ψ : X ⤏ X) [φ.IsDominant], φ = e.hom.toRationalMap →
      ψ = e'.hom.toRationalMap → φ.comp ψ = (e.hom ≫ e'.hom).toRationalMap := by
    intro φ ψ _ hφ hψ
    subst hφ hψ
    exact toRationalMap_comp_toRationalMap e.hom e'.hom
  have := a.val.isDominant
  exact key _ _ ha hb

/-- The translation `x ↦ x + 1` of the affine line `𝔸¹_ℚ = Spec ℚ[x]` over `Spec ℚ`, as a dominant
`ℚ`-rational self-map of `𝔸¹_ℚ` (it is an automorphism, hence dominant; it is not the identity).
Original citation: Poonen, Rational Points on Varieties, Definition 3.6.8.
See more: Blanc and Furter, Topologies and structures of the Cremona groups, arXiv:1210.6960, §1 (an
element of `Bir 𝔸¹_ℚ`, the Cremona group in dimension `1`); Stacks Project, Tag 02Z7.

Catalogue: nt-def-birational-automorphism-group. -/
noncomputable def affineLineTranslationEnd :
    Scheme.DominantRationalEnd
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))) := by
  let σ := Polynomial.algEquivAevalXAddC (1 : ℚ)
  let f : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of (Polynomial ℚ)) :=
    Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
  have : IsIso (CommRingCat.ofHom σ.toRingEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr σ.toRingEquiv.bijective
  let : (Spec (.of (Polynomial ℚ))).Over (Spec (.of ℚ)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))⟩
  have : f.IsOver (Spec (.of ℚ)) := by
    refine (Scheme.Hom.isOver_iff _).mpr ?_
    change f ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => σ.commutes x)
  exact ⟨f.toRationalMap, inferInstance, inferInstance⟩

/-- Degenerate case: the Cremona group in dimension `0` (`Bir` of the point `𝔸⁰_k = Spec k`) is
trivial.

Catalogue: nt-def-cremona-group. -/
theorem subsingleton_cremonaGroup_zero : Subsingleton (CremonaGroup k 0) := by
  have hb : Function.Bijective (algebraMap k (MvPolynomial (Fin 0) k)) := by
    rw [MvPolynomial.algebraMap_eq]
    exact ⟨MvPolynomial.C_injective _ _, MvPolynomial.C_surjective _⟩
  have : IsIso (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 0) k))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  exact subsingleton_birationalAut_of_mono _ inferInstance

/-- Every `k`-algebra automorphism `σ` of `k[x₁, …, xₙ]` (a polynomial automorphism of `𝔸ⁿ_k`, such
as a translation) gives an element `Spec σ` of the Cremona group in dimension `n`.

Catalogue: nt-def-cremona-group. -/
theorem exists_cremonaGroup_toRationalMap_eq_spec_map {n : ℕ}
    (σ : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k) :
    ∃ a : CremonaGroup k n, a.val.toRationalMap =
      (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)).toRationalMap := by
  have : IsIso (CommRingCat.ofHom σ.toRingEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr σ.toRingEquiv.bijective
  refine exists_birationalAut_toRationalMap_eq_of_iso _
    (asIso (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom))) ?_
  rw [asIso_hom, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => σ.commutes x)

/-- Agreement with stable rationality: a scheme stably birational over `S` to the base `S` itself
is stably rational over `S`.

Catalogue: nt-def-stably-birational. -/
theorem isStablyRationalOver_of_stablyBirationalOver_id {sX : X ⟶ S}
    (h : Scheme.StablyBirationalOver sX (𝟙 S)) : Scheme.IsStablyRationalOver sX := by
  obtain ⟨m, n, h⟩ := h
  exact ⟨m, ⟨ULift.{u} (Fin n), by simpa using h⟩⟩

/-- The two exponents are independent: `X` is stably birational to `X × 𝔸¹` (take `m = 1` for
`X` and `n = 0` for `X × 𝔸¹`), although the two have different dimensions.

Catalogue: nt-def-stably-birational. -/
theorem stablyBirationalOver_affineSpace_one (sX : X ⟶ S) :
    Scheme.StablyBirationalOver sX (𝔸(ULift.{u} (Fin 1); X) ↘ X ≫ sX) := by
  have := isIso_affineSpace_fin_zero 𝔸(ULift.{u} (Fin 1); X)
  exact ⟨1, 0, (Scheme.Hom.birationalOver
    (𝔸(ULift.{u} (Fin 0); 𝔸(ULift.{u} (Fin 1); X)) ↘ 𝔸(ULift.{u} (Fin 1); X)) _ _ rfl).symm⟩

/-- Non-instance: an empty scheme is not stably birational to a nonempty one (a dense open of
`𝔸ⁿ_Y` is nonempty, `𝔸ᵐ_∅` is empty).

Catalogue: nt-def-stably-birational. -/
theorem not_stablyBirationalOver_of_isEmpty {Y : Scheme.{u}} [IsEmpty X] [Nonempty Y]
    (sX : X ⟶ S) (sY : Y ⟶ S) : ¬ Scheme.StablyBirationalOver sX sY := by
  rintro ⟨m, n, e, -⟩
  have : IsEmpty 𝔸(ULift.{u} (Fin m); X) :=
    ⟨fun x => isEmptyElim ((𝔸(ULift.{u} (Fin m); X) ↘ X) x)⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x, -⟩ := (𝔸(ULift.{u} (Fin n); Y) ↘ Y).surjective y
  have : Nonempty 𝔸(ULift.{u} (Fin n); Y) := ⟨x⟩
  obtain ⟨z, hz⟩ := e.dense_target.nonempty
  exact isEmptyElim ((e.iso.inv ≫ e.source.ι) (⟨z, hz⟩ : e.target))

end AlgebraicGeometry
