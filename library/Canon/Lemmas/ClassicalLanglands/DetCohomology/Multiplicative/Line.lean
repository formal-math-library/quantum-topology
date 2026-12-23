import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Generator
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Natural

/-!
# Multiplicativity of the determinant of cohomology

For a sequence `E' → E → E''` on `X × S` whose Čech complexes over affine opens of `S` are short
exact, with resolutions for the outer terms near every point, the product of sections is an
isomorphism `D(E') ⊗ D(E'') ≅ D(E)`, natural in isomorphisms of sequences.

## Main statements

* `AlgebraicGeometry.DetCohomology.productHom`, `isIso_productHom`.
* `AlgebraicGeometry.DetCohomology.productHom_app_tmul`: its values.
* `AlgebraicGeometry.DetCohomology.productHom_natural`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory TensorProduct

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {Y : Scheme.{u}}

/-- A map from a presheaf of modules into a sheaf that is bijective on all small enough opens
extends to an isomorphism of the associated sheaf. -/
theorem isIso_sheafifyLift {P : Presheaves Y} {M : Y.Modules} (φ : P ⟶ M.val)
    (h : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ∀ V ≤ U, Function.Bijective (φ.app (op V))) :
    IsIso (sheafifyLift φ) := by
  set g := (_root_.PresheafOfModules.toPresheaf _).map φ
  have hcov : ∀ (W : Y.Opens) (x : Y), x ∈ W → ∃ V : Y.Opens, V ≤ W ∧ x ∈ V ∧
      Function.Bijective (g.app (op V)) := fun W x hx => by
    obtain ⟨U, hxU, hU⟩ := h x
    exact ⟨W ⊓ U, inf_le_left, ⟨hx, hxU⟩, hU _ inf_le_right⟩
  have hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) g :=
    ⟨fun {W} s t hst x hx => by
      obtain ⟨V, hVW, hxV, hV⟩ := hcov W.unop x hx
      refine ⟨V, homOfLE hVW, hV.1 ?_, hxV⟩
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hst]⟩
  have hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) g :=
    ⟨fun {W} s x hx => by
      obtain ⟨V, hVW, hxV, hV⟩ := hcov W x hx
      exact ⟨V, homOfLE hVW, hV.2 _, hxV⟩⟩
  have hW : (Opens.grothendieckTopology Y).W g :=
    GrothendieckTopology.W_of_isLocallyBijective (J := Opens.grothendieckTopology Y) g
  have hT : IsIso ((SheafOfModules.toSheaf Y.ringCatSheaf).map (sheafifyLift φ)) := by
    erw [_root_.PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm,
      Adjunction.homEquiv_counit]
    have := (GrothendieckTopology.W_iff (Opens.grothendieckTopology Y) g).1 hW
    exact IsIso.comp_isIso' this inferInstance
  exact (isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf Y.ringCatSheaf)).1 hT

/-- The extension of a map to a sheaf has the values of that map. -/
theorem sheafifyLift_app_toSheafify {P : Presheaves Y} {M : Y.Modules} (φ : P ⟶ M.val)
    (U : (Opens Y)ᵒᵖ) (x : P.obj U) :
    (sheafifyLift φ).app U.unop ((toSheafify P).app U x) = φ.app U x := by
  have h : toSheafify P ≫ (sheafifyLift φ).val = φ := by
    let adj := _root_.PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
    exact ((adj.homEquiv_naturality_right (𝟙 (sheafify P)) (sheafifyLift φ)).symm.trans
      (congrArg (adj.homEquiv P M) (Category.id_comp (sheafifyLift φ)))).trans
        ((_root_.PresheafOfModules.sheafificationHomEquiv
          (𝟙 Y.ringCatSheaf.obj)).apply_symm_apply φ)
  exact ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app U) h) x

end Scheme.Modules

namespace DetCohomology

open _root_.DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {T T' : ShortComplex (Total f S).Modules}
  (hT : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 T.f) (cechMap V.1 T.g))
  (h' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₁ V))
  (h'' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₃ V))

/-- The multiplicativity map `D(E') ⊗ D(E'') → D(E)`. -/
def productHom : Scheme.Modules.tensorObj (detCohomology f S T.X₁) (detCohomology f S T.X₃) ⟶
    detCohomology f S T.X₂ :=
  tensorDesc (fun U => productPairing hT U h' h'')
    fun _ _ h ω' ω'' => restrictSections_productPairing hT ω' ω'' h' h'' h

/-- The multiplicativity map on the tensor of two sections. -/
theorem productHom_app_tmul {U : S.left.Opens} (ω' : sections T.X₁ U) (ω'' : sections T.X₃ U) :
    (productHom hT h' h'').app U (tmul (M := detCohomology f S T.X₁)
        (N := detCohomology f S T.X₃) ω' ω'') = productPairing hT U h' h'' ω' ω'' :=
  sheafifyLift_app_toSheafify (P := MonoidalCategory.tensorObj (C := Presheaves S.left)
    (detCohomology f S T.X₁).val (detCohomology f S T.X₃).val) _ (op U)
    (ω' ⊗ₜ[Γ(S.left, U)] ω'')

/-- The multiplicativity map is an isomorphism. -/
theorem isIso_productHom : IsIso (productHom hT h' h'') := by
  refine isIso_sheafifyLift _ fun x => ?_
  obtain ⟨W, hxW, -, a', a'', ⟨A⟩⟩ :=
    exists_frameExtension_nhds hT h' h'' ⊤ (show x ∈ (⊤ : S.left.Opens) from trivial)
  refine ⟨W.1, hxW, fun V hV => ?_⟩
  exact bijective_lift_productPairing hT h' h'' A hV

variable (hT' : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 T'.f) (cechMap V.1 T'.g))
  (g' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T'.X₁ V))
  (g'' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T'.X₃ V))

/-- The pairing is natural in isomorphisms of sequences. -/
theorem productPairing_natural (e : T ≅ T') {U : S.left.Opens} (ω' : sections T.X₁ U)
    (ω'' : sections T.X₃ U) :
    mapSections (ShortComplex.π₂.mapIso e) U (productPairing hT U h' h'' ω' ω'') =
      productPairing hT' U g' g'' (mapSections (ShortComplex.π₁.mapIso e) U ω')
        (mapSections (ShortComplex.π₃.mapIso e) U ω'') :=
  ((isProductSection_productPairing hT ω' ω'' h' h'').map hT' e).eq_productPairing hT' _ _ g' g''

/-- The multiplicativity map is natural in isomorphisms of sequences. -/
theorem productHom_natural (e : T ≅ T') :
    tensorMap (detCohomologyMap (ShortComplex.π₁.mapIso e))
        (detCohomologyMap (ShortComplex.π₃.mapIso e)) ≫ productHom hT' g' g'' =
      productHom hT h' h'' ≫ detCohomologyMap (ShortComplex.π₂.mapIso e) := by
  let adj := _root_.PresheafOfModules.sheafificationAdjunction (𝟙 S.left.ringCatSheaf.obj)
  apply (adj.homEquiv _ _).injective
  refine ((adj.homEquiv_naturality_left _ _).trans ?_).trans
    (adj.homEquiv_naturality_right _ _).symm
  refine _root_.PresheafOfModules.hom_ext fun U => ?_
  refine ModuleCat.MonoidalCategory.tensor_ext (R := Γ(S.left, U.unop)) fun ω' ω'' => ?_
  have h₁ := productHom_app_tmul hT' g' g'' (mapSections (ShortComplex.π₁.mapIso e) U.unop ω')
    (mapSections (ShortComplex.π₃.mapIso e) U.unop ω'')
  refine h₁.trans (Eq.trans ?_ (congrArg ((detCohomologyMap _).app U.unop)
    (productHom_app_tmul hT h' h'' ω' ω'')).symm)
  exact (productPairing_natural hT h' h'' hT' g' g'' e ω' ω'').symm

end DetCohomology

end AlgebraicGeometry
