import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageIdentity
import Canon.Lemmas.LanglandsSatake.ExternalProduct.NaturalPairings
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Universal
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.Symmetry

/-!
# Tests of the pairing into the external product

For two functions the pairing is the product of their pullbacks, so on the diagonal of the affine
plane `x ⊠ x` is `x²`, and for any `M` the pairing of a section with a function is the pullback of
the function times that of the section. The pairing is universal, symmetric and natural in both
modules. It is the only natural pairing that takes `1` and `1` to `1`, as natural pairings differ by
locally constant functions. Over a product of affine opens it makes the sections of `M ⊠ N` the
tensor product of those of `M` and `N`, so that it takes nonzero sections to a nonzero one.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SatakeTheory

open scoped TensorProduct

namespace LanglandsSatake.ExternalPairingTests

attribute [local instance] sectionsAlgebra sectionsScalars smooth_prod

universe u

section Sections

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The functions on an open of `X`. -/
abbrev Functions (U : X.left.Opens) : Type u :=
  Γ(X.left, U)

/-- The open `U × V` of `X × Y`. -/
abbrev box (U : X.left.Opens) (V : Y.left.Opens) : (X ⨯ Y).left.Opens :=
  (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V

/-- The image of a section under a map of D-modules. -/
abbrev image {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ N) {U : X.left.Opens}
    (m : DSections M U) : DSections N U :=
  g.val.app (op U) m

end Sections

section Values

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {U : X.left.Opens} {V : Y.left.Opens}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- The section `m ⊠ n`. -/
abbrev product (m : DSections M U) (n : DSections N V) :
    DSections (((externalProduct X Y).obj M).obj N) (box U V) :=
  (externalPairing X Y M N).app U V m n

/-- The external product of two maps carries `m ⊠ n` to the `⊠` of the images. -/
theorem map_externalPairing (a : M ⟶ M') (b : N ⟶ N') (m : DSections M U) (n : DSections N V) :
    image (((externalProduct X Y).map a).app N ≫ ((externalProduct X Y).obj M').map b)
      (product m n) = product (image a m) (image b n) :=
  externalProduct_map_externalPairing a b U V m n

/-- The evaluation `O ⊠ O → O`, which is defined without the pairing, takes `a ⊠ b` to the product
of the pullbacks of `a` and `b`. -/
theorem productEvaluation_externalPairing (a : Functions U) (b : Functions V) :
    image (productEvaluation X Y) (product (M := structureModule X) (N := structureModule Y) a b) =
      pullbackSections (prod.fst : X ⨯ Y ⟶ X) inf_le_left a *
        pullbackSections (prod.snd : X ⨯ Y ⟶ Y) inf_le_right b :=
  productEvaluation_pairing X Y _ (externalPairing_heq _ _) U V a b

/-- Under `M ⊠ O ≅ p^*M` the section `m ⊠ b` is the pullback of `b` times the pullback of `m`. -/
theorem exists_externalPairing_structureModule_right
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ∃ e : ((externalProduct X Y).obj M).obj (structureModule Y) ≅
        transferPullback (prod.fst : X ⨯ Y ⟶ X) M,
      ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (b : Functions V),
        image e.hom (product (N := structureModule Y) m b) =
          functionSMul (transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
            (pullbackSections (prod.snd : X ⨯ Y ⟶ Y) inf_le_right b)
            (transferUnitOn (prod.fst : X ⨯ Y ⟶ X) M inf_le_left m) :=
  ⟨externalProductStructureIso X Y M, externalProductStructureIso_hom_externalPairing X Y M⟩

/-- The external product is symmetric: over the exchange of the factors `N ⊠ M` is `M ⊠ N`, by
`n ⊠ m ↦ m ⊠ n`. -/
theorem exists_externalPairing_swap (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ∃ θ : (modulePullback (prod.braiding X Y).hom).obj (((externalProduct Y X).obj N).obj M) ≅
        ((externalProduct X Y).obj M).obj N,
      ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries (prod.braiding X Y).hom θ.hom (product n m) (product m n) :=
  exists_externalProductSwap M N

/-- Over a product of affine opens the sections of an external product of quasi-coherent modules
are the tensor product over `k` of the sections of the factors, by `m ⊗ n ↦ m ⊠ n`. -/
theorem exists_addEquiv_externalPairing_affine (hM : isQuasicoherentDModule X M)
    (hN : isQuasicoherentDModule Y N) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ∃ e : DSections M U ⊗[k] DSections N V ≃+
        DSections (((externalProduct X Y).obj M).obj N) (box U V),
      ∀ m n, e (m ⊗ₜ n) = product m n :=
  exists_addEquiv_externalPairing X Y hM hN hU hV

/-- The pairing is universal: any pairing on `X × Y` factors through it by exactly one map of
D-modules. -/
theorem externalPairing_isExternalProduct : (externalPairing X Y M N).IsExternalProduct :=
  isExternalProduct_externalPairing X Y M N

/-- Exactly one map out of `M ⊠ N` takes each `m ⊠ n` to the value of a given pairing. -/
theorem existsUnique_hom_externalPairing
    {E : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))}
    (ψ : DModulePairing (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) M N E) :
    ∃! g : ((externalProduct X Y).obj M).obj N ⟶ E,
      ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
        image g (product m n) = ψ.app U V m n :=
  isExternalProduct_externalPairing X Y M N E ψ

/-- Over affine opens the product of nonzero sections of quasi-coherent modules is not zero. -/
theorem externalPairing_ne_zero (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule Y N)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) {m : DSections M U} {n : DSections N V} (hm : m ≠ 0)
    (hn : n ≠ 0) : product m n ≠ 0 := by
  obtain ⟨e, he⟩ := exists_addEquiv_externalPairing_affine hM hN hU hV
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k m).1 hm)
  rw [← he, Ne, map_eq_zero_iff e e.injective]
  intro h
  have := congrArg (TensorProduct.lid k _ ∘ LinearMap.rTensor _ f) h
  simp [hf, hn] at this

variable (X Y) in
/-- Pairings of all `M` and `N` into `M ⊠ N` that are natural in both. -/
structure NaturalPairing where
  /-- The pairing of `M` and `N`. -/
  pairing (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    DModulePairing (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) M N
      (((externalProduct X Y).obj M).obj N)
  /-- Maps of the modules carry values to values. -/
  image_pairing {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (a : M ⟶ M') (b : N ⟶ N')
    (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V) :
    image (((externalProduct X Y).map a).app N ≫ ((externalProduct X Y).obj M').map b)
      ((pairing M N).app U V m n) = (pairing M' N').app U V (image a m) (image b n)

/-- The pairing is the only natural one that takes `1` and `1` to `1`. -/
theorem eq_externalPairing_of_natural (ψ : NaturalPairing X Y)
    (h : ∀ (U : X.left.Opens) (V : Y.left.Opens), image (productEvaluation X Y)
      ((ψ.pairing (structureModule X) (structureModule Y)).app U V (1 : Functions U)
        (1 : Functions V)) = (1 : Functions (box U V))) :
    ψ.pairing = externalPairing X Y :=
  funext fun M => funext fun N =>
    LanglandsSatake.eq_externalPairing_of_natural ψ.pairing ψ.image_pairing h M N

/-- Over affine opens with coordinates a natural pairing is this one times a locally constant
function. -/
theorem exists_functionSMul_of_natural (ψ : NaturalPairing X Y) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) {r s : ℕ} (c : CoordinateSystem k (Functions U) (Fin r))
    (e : CoordinateSystem k (Functions V) (Fin s)) :
    ∃ f : Functions (box U V), KaehlerDifferential.D k _ f = 0 ∧
      ∀ M N m n, (ψ.pairing M N).app U V m n = functionSMul _ f (product m n) :=
  exists_functionSMul_externalPairing hU hV c e ψ.pairing fun a b => ψ.image_pairing a b U V

end Values

section Line

/-- The affine line over `ℚ`. -/
abbrev line : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))))

instance : Smooth line.hom :=
  have : Algebra.Smooth ℚ (Polynomial ℚ) := {}
  (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 this)

/-- The coordinate of the affine line. -/
abbrev coordinate : Functions (X := line) ⊤ :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X

/-- On the diagonal of the affine plane `x ⊠ x` is `x²`. -/
theorem diagonal_externalPairing_coordinate :
    pullbackSections (V := box ⊤ ⊤) (prod.lift (𝟙 line) (𝟙 line)) (fun _ _ => ⟨trivial, trivial⟩)
      (image (productEvaluation line line) (product (M := structureModule line)
        (N := structureModule line) coordinate coordinate)) = coordinate ^ 2 := by
  have h (p : line ⨯ line ⟶ line) (hp : prod.lift (𝟙 line) (𝟙 line) ≫ p = 𝟙 line)
      (h₁ : ⊤ ≤ (prod.lift (𝟙 line) (𝟙 line)).left ⁻¹ᵁ box ⊤ ⊤) (h₂ : box ⊤ ⊤ ≤ p.left ⁻¹ᵁ ⊤) :
      pullbackSections _ h₁ (pullbackSections p h₂ coordinate) = coordinate :=
    (pullbackSections_eq_comp hp.symm (U := ⊤) (S := ⊤) le_rfl h₁ h₂ _).symm.trans
      ((pullbackSections_id _ _ _).trans (restrictSections_self _ _ _))
  exact (congrArg _ (productEvaluation_externalPairing coordinate coordinate)).trans
    ((map_mul _ _ _).trans ((congrArg₂ (· * ·) (h _ (prod.lift_fst _ _) _ _)
      (h _ (prod.lift_snd _ _) _ _)).trans (sq _).symm))

end Line

end LanglandsSatake.ExternalPairingTests

end
