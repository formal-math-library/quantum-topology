import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SymplecticVolume
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The determinant of `E ⊕ E^∨` is trivial, on a scheme

For sheaves of modules `E` and `P` and maps `Γ(P, U) → Γ(E, U) × Γ(E, U)^∨` compatible with
restriction, the volume form gives a map `⋀^(2r) P → O`. It is an isomorphism when locally `E` is
free of rank `r`, the maps are bijective and `r!` is invertible.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

/-- The sections of the structure presheaf, read through `forget₂`, form a commutative ring. -/
local instance {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} (U : Cᵒᵖ) :
    CommRing ((R ⋙ forget₂ _ RingCat).obj U) :=
  inferInstanceAs (CommRing (R.obj U))

variable {X : Scheme.{u}} (E P : X.Modules) (r : ℕ)
  (pair : ∀ U : X.Opens, Γ(P, U) →ₗ[Γ(X, U)] Γ(E, U) × Module.Dual Γ(X, U) Γ(E, U))
  (hpair : ∀ (U V : X.Opens) (i : V ⟶ U) (x y : Γ(P, U)),
    (pair V (P.presheaf.map i.op x)).2 (pair V (P.presheaf.map i.op y)).1 =
      X.presheaf.map i.op ((pair U x).2 (pair U y).1))

include hpair in
/-- The volume of the sections of `P` commutes with restriction. -/
theorem map_volume {U V : X.Opens} (i : V ⟶ U) (m : Fin (r + r) → Γ(P, U)) :
    ClassicalLanglands.SquareRoot.symplecticVolume Γ(X, V) Γ(E, V) r
        (fun j ↦ pair V (P.presheaf.map i.op (m j))) =
      X.presheaf.map i.op
        (ClassicalLanglands.SquareRoot.symplecticVolume Γ(X, U) Γ(E, U) r (fun j ↦ pair U (m j))) := by
  simp only [ClassicalLanglands.SquareRoot.symplecticVolume_apply, map_sum, Units.smul_def,
    map_zsmul, map_prod]
  exact Finset.sum_congr rfl fun σ _ ↦
    congrArg _ (Finset.prod_congr rfl fun l _ ↦ hpair U V i _ _)

/-- The presheaf map `⋀^(2r) P → O` of the volume form. -/
def volumeHom : PresheafOfModules.exteriorPower (R := X.presheaf) P.val (r + r) ⟶
    (SheafOfModules.unit X.ringCatSheaf).val :=
  PresheafOfModules.exteriorPowerDesc (R := X.presheaf) (M := P.val)
    (Q := (SheafOfModules.unit X.ringCatSheaf).val) (r + r)
    (fun U ↦ (ClassicalLanglands.SquareRoot.symplecticVolume Γ(X, U.unop) Γ(E, U.unop)
      r).compLinearMap (pair U.unop))
    fun _ _ f m ↦ map_volume E P r pair hpair f.unop m

/-- The map `⋀^(2r) P → O` of the volume form. -/
def exteriorPowerToUnit : P.exteriorPower (r + r) ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
    (F := SheafOfModules.unit X.ringCatSheaf)).symm (volumeHom E P r pair hpair)

/-- The map of the volume form is an isomorphism where `E` is locally free of rank `r`, the
pairing is locally perfect and `r!` is invertible. -/
theorem isIso_exteriorPowerToUnit
    (hloc : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∀ V ≤ U, Function.Bijective (pair V) ∧
      IsUnit (r.factorial : Γ(X, V)) ∧
        Nonempty (Module.Basis (Fin r) Γ(X, V) Γ(E, V))) :
    IsIso (exteriorPowerToUnit E P r pair hpair) := by
  set g := (PresheafOfModules.toPresheaf _).map (volumeHom E P r pair hpair)
  have happ : ∀ V : X.Opens, (∃ U : X.Opens, V ≤ U ∧ ∀ V ≤ U, Function.Bijective (pair V) ∧
      IsUnit (r.factorial : Γ(X, V)) ∧ Nonempty (Module.Basis (Fin r) Γ(X, V) Γ(E, V))) →
      Function.Bijective (g.app (op V)) := by
    rintro V ⟨U, hVU, hU⟩
    obtain ⟨hp, hr, ⟨b⟩⟩ := hU V hVU
    let e := LinearEquiv.ofBijective (pair V) hp
    have h : exteriorPower.alternatingMapLinearEquiv
        ((ClassicalLanglands.SquareRoot.symplecticVolume Γ(X, V) Γ(E, V) r).compLinearMap
          (pair V)) =
        exteriorPower.alternatingMapLinearEquiv
            (ClassicalLanglands.SquareRoot.symplecticVolume Γ(X, V) Γ(E, V) r) ∘ₗ
          exteriorPower.map (r + r) e.toLinearMap :=
      exteriorPower.linearMap_ext (AlternatingMap.ext fun m ↦ by simp [e, Function.comp_def])
    show Function.Bijective (exteriorPower.alternatingMapLinearEquiv
      ((ClassicalLanglands.SquareRoot.symplecticVolume Γ(X, V) Γ(E, V) r).compLinearMap (pair V)))
    rw [h, LinearMap.coe_comp]
    refine (ClassicalLanglands.SquareRoot.bijective_symplecticVolume b hr).comp ?_
    refine Function.bijective_iff_has_inverse.2
      ⟨exteriorPower.map (r + r) e.symm.toLinearMap, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    · rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
      simp
  have hcov : ∀ (W : X.Opens) (x : X), x ∈ W → ∃ V : X.Opens, V ≤ W ∧ x ∈ V ∧
      Function.Bijective (g.app (op V)) := fun W x hx ↦ by
    obtain ⟨U, hxU, hU⟩ := hloc x
    exact ⟨W ⊓ U, inf_le_left, ⟨hx, hxU⟩, happ _ ⟨U, inf_le_right, hU⟩⟩
  have hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) g := ⟨fun {W} s t h x hx ↦ by
    obtain ⟨V, hVW, hxV, hV⟩ := hcov W.unop x hx
    refine ⟨V, homOfLE hVW, hV.1 ?_, hxV⟩
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]⟩
  have hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) g := ⟨fun {W} s x hx ↦ by
    obtain ⟨V, hVW, hxV, hV⟩ := hcov W x hx
    exact ⟨V, homOfLE hVW, hV.2 _, hxV⟩⟩
  have hW : (Opens.grothendieckTopology X).W g :=
    GrothendieckTopology.W_of_isLocallyBijective (J := Opens.grothendieckTopology X) g
  have hT : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map
      ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
        (F := SheafOfModules.unit X.ringCatSheaf)).symm (volumeHom E P r pair hpair))) := by
    erw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm, Adjunction.homEquiv_counit]
    have := (GrothendieckTopology.W_iff (Opens.grothendieckTopology X) g).1 hW
    exact IsIso.comp_isIso' this inferInstance
  exact (isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf X.ringCatSheaf)).1 hT

end AlgebraicGeometry.Scheme.Modules
