import Canon.AlgebraicGeometry.EtaleCohomology.CompactSupport
import Mathlib.NumberTheory.Padics.RingHoms

universe w u u' v'

open CategoryTheory Limits Opposite Abelian TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {U X S : Scheme.{u}}

/-- `j_!` of a zero sheaf is zero: maps `j_! F → j_! F` are maps out of the zero presheaf `F`. -/
lemma isZero_etaleExtensionByZero_obj (j : U ⟶ X) [IsOpenImmersion j]
    [∀ P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P]
    {F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}} (hF : IsZero F) :
    IsZero ((j.etaleExtensionByZero AddCommGrpCat.{u}).obj F) := by
  have hP : IsZero F.obj := (sheafToPresheaf _ _).map_isZero hF
  rw [IsZero.iff_id_eq_zero]
  apply (((sheafificationAdjunction _ _).homEquiv _ _).trans
    ((j.etaleCompose.op.lanAdjunction _).homEquiv _ _)).injective
  exact hP.eq_of_src _ _

section CompactSupport

variable {f : U ⟶ Spec (.of k)} (j : U ⟶ X) (g : X ⟶ Spec (.of k)) [IsOpenImmersion j]
  [IsCompletion j g] (hj : j ≫ g = f)
  [∀ P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P]

/-- Degree `0`: `H^0_c(U, F) = Γ(X, j_! F)`, naturally in `F`.
Catalogue: nt-def-tale-cohomology-with-compact-support. -/
theorem nonempty_etaleCohomologyCompactSupport_zero_iso :
    Nonempty (Hom.etaleCohomologyCompactSupport j g hj 0 ≅
      j.etaleExtensionByZero AddCommGrpCat.{u} ⋙ sheafToPresheaf _ _ ⋙
        (CategoryTheory.evaluation _ _).obj (op (Etale.mk (𝟙 X)))) := by
  unfold Hom.etaleCohomologyCompactSupport etaleCohomology
  exact ⟨Functor.isoWhiskerLeft _ (Functor.rightDerivedZeroIsoSelf _)⟩

/-- The zero sheaf has zero cohomology with compact support in every degree.
Catalogue: nt-def-tale-cohomology-with-compact-support. -/
theorem isZero_etaleCohomologyCompactSupport_obj {F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}}
    (hF : IsZero F) (r : ℕ) : IsZero ((Hom.etaleCohomologyCompactSupport j g hj r).obj F) := by
  unfold Hom.etaleCohomologyCompactSupport
  exact (X.etaleCohomology r).map_isZero (isZero_etaleExtensionByZero_obj j hF)

end CompactSupport

section ProperSupport

variable {π : U ⟶ S} (j : U ⟶ X) (p : X ⟶ S) [IsOpenImmersion j] [IsProper p] (hj : j ≫ p = π)
  (hd : DenseRange j) [∀ P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P]

/-- Degree `0`: `R^0 π_! F = p_*(j_! F)`, naturally in `F`.
Catalogue: nt-con-higher-direct-image-with-proper-support. -/
theorem nonempty_etaleHigherDirectImageProperSupport_zero_iso :
    Nonempty (Hom.etaleHigherDirectImageProperSupport j p hj hd 0 ≅
      j.etaleExtensionByZero AddCommGrpCat.{u} ⋙ sheafToPresheaf _ _ ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj p.etaleBaseChange.op ⋙
          presheafToSheaf _ _) := by
  unfold Hom.etaleHigherDirectImageProperSupport Hom.etaleHigherDirectImage
  exact ⟨Functor.isoWhiskerLeft _ (Functor.rightDerivedZeroIsoSelf _)⟩

/-- The zero sheaf has zero higher direct images with proper support.
Catalogue: nt-con-higher-direct-image-with-proper-support. -/
theorem isZero_etaleHigherDirectImageProperSupport_obj
    {F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}} (hF : IsZero F) (r : ℕ) :
    IsZero ((Hom.etaleHigherDirectImageProperSupport j p hj hd r).obj F) := by
  unfold Hom.etaleHigherDirectImageProperSupport Hom.etaleHigherDirectImage
  exact ((sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj
    p.etaleBaseChange.op ⋙ presheafToSheaf _ _).rightDerived r).map_isZero
      (isZero_etaleExtensionByZero_obj j hF)

end ProperSupport

set_option backward.isDefEq.respectTransparency.types false in
/-- Extension by zero along `𝟙 U` is the identity: `Over.map (𝟙 U)` is `𝟭`, so the left
Kan extension along it is `𝟭`, and sheafifying a sheaf gives it back. -/
noncomputable def etaleExtensionByZeroIdIso
    [∀ P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, (𝟙 U : U ⟶ U).etaleCompose.op.HasLeftKanExtension P] :
    (𝟙 U : U ⟶ U).etaleExtensionByZero AddCommGrpCat.{u} ≅ 𝟭 _ :=
  let e₁ : (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (Hom.etaleCompose (𝟙 U)).op ≅ 𝟭 _ :=
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).mapIso
      (NatIso.op (MorphismProperty.Over.mapId (P := @AlgebraicGeometry.Etale) ⊤ U)).symm
  let e₂ : (Hom.etaleCompose (𝟙 U)).op.lan ≅ 𝟭 (U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :=
    Adjunction.leftAdjointUniq
      (((Hom.etaleCompose (𝟙 U)).op.lanAdjunction AddCommGrpCat.{u}).ofNatIsoRight e₁)
      Adjunction.id
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight e₂ _) ≪≫
    asIso (sheafificationAdjunction _ _).counit

/-- For `π` proper, the trivial compactification `X = U`, `j = 𝟙 U` gives
`R^r π_! ≅ R^r π_*`, naturally in `F`.
Catalogue: nt-con-higher-direct-image-with-proper-support. -/
theorem nonempty_etaleHigherDirectImageProperSupport_id_iso {π : U ⟶ S} [IsProper π]
    (hd : DenseRange (𝟙 U : U ⟶ U))
    [∀ P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, (𝟙 U : U ⟶ U).etaleCompose.op.HasLeftKanExtension P]
    (r : ℕ) :
    Nonempty (Hom.etaleHigherDirectImageProperSupport (𝟙 U) π (Category.id_comp π) hd r ≅
      π.etaleHigherDirectImage r) :=
  ⟨Functor.isoWhiskerRight etaleExtensionByZeroIdIso _ ≪≫ Functor.leftUnitor _⟩

section Pairing

variable (j : U ⟶ X) [IsOpenImmersion j]
  [∀ P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P]
  [(j.etaleExtensionByZero AddCommGrpCat.{u}).Additive]
  [PreservesFiniteLimits (j.etaleExtensionByZero AddCommGrpCat.{u})]
  [PreservesFiniteColimits (j.etaleExtensionByZero AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
  {F G : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}} {r : ℕ}
  (a : Ext.{w} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ)))
    ((j.etaleExtensionByZero AddCommGrpCat.{u}).obj F) r)

/-- Pairing with the class of the identity `F → F` (an extension of length `0`) is the identity.
Catalogue: nt-con-the-pairing-h-r-x-j-f-ext-s-f-n-h-r-s-x-j-n-via-splicing. -/
theorem extensionByZeroPairing_mk₀_id : j.extensionByZeroPairing a (Ext.mk₀ (𝟙 F)) = a := by
  unfold Hom.extensionByZeroPairing
  rw [Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id]
  exact Ext.comp_mk₀_id a

/-- The pairing is additive in the extension class.
Catalogue: nt-con-the-pairing-h-r-x-j-f-ext-s-f-n-h-r-s-x-j-n-via-splicing. -/
theorem extensionByZeroPairing_add {s : ℕ} (e₁ e₂ : Ext.{w} F G s) :
    j.extensionByZeroPairing a (e₁ + e₂) =
      j.extensionByZeroPairing a e₁ + j.extensionByZeroPairing a e₂ := by
  simp only [Hom.extensionByZeroPairing, Ext.mapExactFunctor_add, Ext.comp_add]

/-- Length one: pairing with the class of `0 → G → E → F → 0` is the boundary map (Yoneda product
with the class) of the extension-by-zero sequence `0 → j_! G → j_! E → j_! F → 0`.
Catalogue: nt-con-the-pairing-h-r-x-j-f-ext-s-f-n-h-r-s-x-j-n-via-splicing. -/
theorem extensionByZeroPairing_extClass
    {T : ShortComplex (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})} (hT : T.ShortExact)
    (b : Ext.{w} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ)))
      ((j.etaleExtensionByZero AddCommGrpCat.{u}).obj T.X₃) r) :
    j.extensionByZeroPairing b hT.extClass =
      b.comp (hT.map_of_exact (j.etaleExtensionByZero AddCommGrpCat.{u})).extClass rfl := by
  unfold Hom.extensionByZeroPairing
  rw [Ext.mapExactFunctor_extClass]
  rfl

end Pairing

section Cospecialization

variable {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{u, u} A]

/-- For `x̄₁ = x̄₀` with the identity choice of lifts the cospecialization map is the identity.
Catalogue: nt-con-cospecialization-map. -/
theorem cospecializationMap_id (x : X.GeometricPoint) (P : X.Etaleᵒᵖ ⥤ A) :
    cospecializationMap (𝟙 (pointSmallEtale x.hom)) P = 𝟙 _ := by
  simp [cospecializationMap]

/-- The germ of `s ∈ F(V)` at `(V, v)` goes to the germ of `s` at `(V, σ(v))`.
Catalogue: nt-con-cospecialization-map. -/
theorem toPresheafFiber_cospecializationMap {x₀ x₁ : X.GeometricPoint}
    (σ : pointSmallEtale x₁.hom ⟶ pointSmallEtale x₀.hom) (P : X.Etaleᵒᵖ ⥤ A) (V : X.Etale)
    (v : (pointSmallEtale x₀.hom).fiber.obj V) :
    (pointSmallEtale x₀.hom).toPresheafFiber V v P ≫ cospecializationMap σ P =
      (pointSmallEtale x₁.hom).toPresheafFiber V (σ.hom.app V v) P := by
  simp [cospecializationMap]

/-- For `x₀ ⤳ x₁ ⤳ x₂` the composite of the chosen cospecialization maps is the cospecialization
map of the composite datum.
Catalogue: nt-con-cospecialization-map. -/
theorem cospecializationMap_comp {x₀ x₁ x₂ : X.GeometricPoint}
    (σ : pointSmallEtale x₁.hom ⟶ pointSmallEtale x₀.hom)
    (τ : pointSmallEtale x₂.hom ⟶ pointSmallEtale x₁.hom) (P : X.Etaleᵒᵖ ⥤ A) :
    cospecializationMap (τ ≫ σ) P = cospecializationMap σ P ≫ cospecializationMap τ P := by
  simp [cospecializationMap]

/-- For `F = 𝔾_a` (the presheaf of rings `V ↦ Γ(V, 𝒪_V)`) the cospecialization map is a
ring homomorphism `O_{X,x̄₀} → O_{X,x̄₁}` of strictly local rings, sending the germ at `(V, v)` of
`s ∈ Γ(V, 𝒪)` to its germ at `(V, σ(v))`.
Catalogue: nt-con-cospecialization-map. -/
theorem toPresheafFiber_cospecializationMap_strictlyLocalRing {x₀ x₁ : X.GeometricPoint}
    (σ : pointSmallEtale x₁.hom ⟶ pointSmallEtale x₀.hom) (V : X.Etale)
    (v : (pointSmallEtale x₀.hom).fiber.obj V) :
    ((pointSmallEtale x₀.hom).toPresheafFiber V v ((Etale.forget X ⋙ Over.forget X).op ⋙
        Scheme.Γ) ≫ (cospecializationMap σ ((Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ) :
          x₀.strictlyLocalRing ⟶ x₁.strictlyLocalRing)) =
      (pointSmallEtale x₁.hom).toPresheafFiber V (σ.hom.app V v)
        ((Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ) :=
  toPresheafFiber_cospecializationMap σ _ V v

end Cospecialization

section Lifting

variable {f : X ⟶ Spec (.of k)}

/-- A lifting to characteristic zero of a variety in characteristic `p > 0` is over a DVR of
mixed characteristic `(0, p)`: `p ≠ 0` in `R` and `p` lies in the maximal ideal.
Catalogue: nt-def-lifting-to-characteristic-zero. -/
theorem IsLiftableToCharZero.exists_mixedChar (p : ℕ) [CharP k p] (hp : p ≠ 0)
    (h : IsLiftableToCharZero f) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R),
      (p : R) ≠ 0 ∧ (p : R) ∈ IsLocalRing.maximalIdeal R := by
  obtain ⟨R, _, _, _, _, φ, -, -⟩ := h
  refine ⟨R, inferInstance, inferInstance, inferInstance, fun h0 ↦ ?_, ?_⟩
  · apply (Nat.cast_ne_zero (R := FractionRing R)).2 hp
    rw [← map_natCast (algebraMap R (FractionRing R)), h0, map_zero]
  · apply IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

/-- If `f` lifts to characteristic zero, then there is a discrete valuation ring `R` whose
residue field is isomorphic to `k`; i.e. the residue field of the ring of a lifting is `k`.
Catalogue: nt-def-lifting-to-characteristic-zero. -/
theorem IsLiftableToCharZero.exists_residueField_equiv (h : IsLiftableToCharZero f) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R),
      Nonempty (IsLocalRing.ResidueField R ≃+* k) := by
  obtain ⟨R, _, _, _, _, φ, hφ, -⟩ := h
  have hm : RingHom.ker φ = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hφ)
  exact ⟨R, inferInstance, inferInstance, inferInstance,
    ⟨(Ideal.quotEquivOfEq hm.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)⟩⟩

/-- Degenerate case: the empty `𝔽_p`-scheme lifts to characteristic zero, over `ℤ_p` (residue
map `ℤ_p → ℤ/p`) by the empty scheme.
Catalogue: nt-def-lifting-to-characteristic-zero. -/
theorem isLiftableToCharZero_of_isEmpty (p : ℕ) [Fact p.Prime] {Y : Scheme.{0}} [IsEmpty Y]
    (f : Y ⟶ Spec (.of (ZMod p))) : IsLiftableToCharZero f := by
  let π : (∅ : Scheme.{0}) ⟶ Spec (.of ℤ_[p]) := Scheme.emptyTo _
  have : IsEmpty ↥(pullback π (Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p))))) :=
    ⟨fun x ↦ isEmptyElim ((pullback.fst π _).base x)⟩
  exact ⟨ℤ_[p], inferInstance, inferInstance, inferInstance, inferInstance, PadicInt.toZMod,
    ZMod.ringHom_surjective _, ∅, π, inferInstance, inferInstance,
    isInitialOfIsEmpty.uniqueUpToIso isInitialOfIsEmpty, isInitialOfIsEmpty.hom_ext _ _⟩

end Lifting

end AlgebraicGeometry.Scheme
