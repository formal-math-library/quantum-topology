import Canon.ClassicalLanglands.BunDeterminant.TwistedBundle
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TrivialRepresentation
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedFree
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunDualTwist
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPairing
import Canon.Lemmas.FurtherNotions.TwistedBundle
import Canon.Lemmas.FurtherNotions.TwistedBundle.Orthogonal
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.TwistClass
import Canon.Lemmas.SatakeTheory.TorusTorsors.ProjectiveLine

/-!
# Tests for twisted bundles of families of torsors

The bundle `V_P ⊗ L` is zero for a zero twist, the associated bundle without a twist, and a sum of
copies of `L` for a trivial representation; its rank is the product of the ranks. The comparison
maps along maps of families are isomorphisms, with the identity for an identity and the composite
for a composite.

The twisted bundle of a contragredient representation is the Serre dual one, that of an orthogonal
representation is orthogonal, that of a character of a torus is the associated line bundle, and for
`GL₂` the bundle `n_P ⊗ θ` at the torus bundle `ρ(ω)` is `ω ⊗ θ`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.TwistedBundleSanity

open _root_.AlgebraicGeometry.DetCohomology ClassicalLanglands

section Basic

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} {V : FDComod.{u, u} k H} {L : C.left.Modules}

/-- A zero twist gives the zero bundle. -/
theorem isZero_twistedBundle (hL : IsZero L)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    IsZero (Bun.twistedBundle V L P) :=
  Bun.isZero_twistedBundle P V hL

/-- Without a twist the twisted bundle is the associated bundle of the representation. -/
theorem nonempty_twistedBundle_structureModule
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Nonempty (Bun.twistedBundle V (Scheme.Modules.structureModule C.left) P ≅
      P.torsor.associatedBundle V) := by
  have := Scheme.Modules.isIso_unitPullback (pullback.fst C.hom P.base.hom)
  exact ⟨{
      hom := Scheme.Modules.tensorMap (𝟙 _) (Scheme.Modules.unitPullback _)
      inv := Scheme.Modules.tensorMap (𝟙 _) (inv (Scheme.Modules.unitPullback _))
      hom_inv_id := (Scheme.Modules.tensorMap_comp _ _ _ _).symm.trans
        ((congrArg₂ Scheme.Modules.tensorMap (Category.comp_id _) (IsIso.hom_inv_id _)).trans
          (Scheme.Modules.tensorMap_id _ _))
      inv_hom_id := (Scheme.Modules.tensorMap_comp _ _ _ _).symm.trans
        ((congrArg₂ Scheme.Modules.tensorMap (Category.comp_id _) (IsIso.inv_hom_id _)).trans
          (Scheme.Modules.tensorMap_id _ _)) } ≪≫
    Scheme.Modules.tensorSwap _ _ ≪≫ Scheme.Modules.tensorUnitIso _⟩

/-- For a trivial representation the twisted bundle is the sum of `dim V` copies of the twist. -/
def twistedBundleTrivialIso (htriv : ∀ v : V, V.coact v = TensorProduct.tmul k v (1 : H))
    (L : C.left.Modules) (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Scheme.Modules.tensorObj
        (SheafOfModules.free (ULift.{u} (Fin (Module.finrank k V))) :
          (Total C.hom a.base).Modules)
        ((Scheme.Modules.pullback (pullback.fst C.hom a.base.hom)).obj L) ≅
      Bun.twistedBundle V L a :=
  let e : SheafOfModules.free (ULift.{u} (Fin (Module.finrank k V))) ≅
      a.torsor.associatedBundle V :=
    SquareRoot.trivialFreeIso _ _ _ _ htriv (Module.finBasis k V)
      (Bun.isTorsorAction a).existsUnique_toTotal
  { hom := Scheme.Modules.tensorMap e.hom (𝟙 _)
    inv := Scheme.Modules.tensorMap e.inv (𝟙 _)
    hom_inv_id := (Scheme.Modules.tensorMap_comp _ _ _ _).symm.trans
      ((congrArg₂ Scheme.Modules.tensorMap e.hom_inv_id (Category.comp_id _)).trans
        (Scheme.Modules.tensorMap_id _ _))
    inv_hom_id := (Scheme.Modules.tensorMap_comp _ _ _ _).symm.trans
      ((congrArg₂ Scheme.Modules.tensorMap e.inv_hom_id (Category.comp_id _)).trans
        (Scheme.Modules.tensorMap_id _ _)) }

open CurveBridge Scheme.Modules in
/-- The rank of `V_P ⊗ L` is the dimension of `V` times the rank of `L`. -/
theorem isLocallyFreeOfRank_twistedBundle {r : ℕ} (hL : IsLocallyFreeOfRank r L)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    IsLocallyFreeOfRank (Module.finrank k V * r) (Bun.twistedBundle V L P) := by
  have := hL.isVectorBundle.isQuasicoherent
  refine isLocallyFreeOfRank_of_frames fun x => ?_
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin (Bun.isLocallyFreeOfRank_associatedBundle P V) x
  obtain ⟨U', hx', e', he'⟩ := exists_frame_fin hL (Limits.pullback.fst C.hom P.base.hom x)
  exact ⟨U ⊓ _, _, ⟨hx, hx'⟩, ((isFrame_res he inf_le_left).tmul (isFrame_res
    (IsFrame.pullback (Limits.pullback.fst C.hom P.base.hom) he') inf_le_right)).reindex
      finProdFinEquiv.symm⟩

variable {a b c : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- The comparison map along a map of families is an isomorphism. -/
theorem isIso_twistedBundleComparison (φ : a ⟶ b) : IsIso (Bun.twistedBundleComparison V L φ) :=
  inferInstance

/-- The comparison map along an identity is the identity. -/
theorem twistedBundleComparison_id : Bun.twistedBundleComparison V L (𝟙 a) =
    (totalIdIso C.hom (Bun.Hom.base (𝟙 a)) rfl (Bun.twistedBundle V L a)).hom :=
  Bun.twistedBundleComparison_id L V

/-- The comparison map along a composite is the composite. -/
theorem twistedBundleComparison_comp (φ : a ⟶ b) (ψ : b ⟶ c) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (Bun.twistedBundleComparison V L ψ) ≫
        Bun.twistedBundleComparison V L φ =
      (Scheme.Modules.pullbackCompCongrIso (Bun.totalMap_base_comp φ ψ)
          (Bun.twistedBundle V L c)).hom ≫ Bun.twistedBundleComparison V L (φ ≫ ψ) :=
  Bun.twistedBundleComparison_comp V L φ ψ

end Basic

open SplitTorus Scheme.Modules LanglandsStatement HopfAlgebra.GLTwoBorelTorus

section Dual

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} (V : FDComod.{u, u} k H)
  (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

/-- The bundle of the contragredient representation is the dual bundle: `(V^∨)_P ≅ (V_P)^∨`. -/
theorem nonempty_twistedBundle_dual :
    Nonempty (Bun.twistedBundle V.dual (structureModule C.left) P ≅
      dual (Bun.twistedBundle V (structureModule C.left) P)) := by
  obtain ⟨a⟩ := nonempty_twistedBundle_structureModule (V := V.dual) P
  obtain ⟨b⟩ := nonempty_twistedBundle_structureModule (V := V) P
  have := Bun.isIso_toDualMap _ V.pairTensor_dual V.bijective_dualEvalPairing P
  exact ⟨a ≪≫ asIso (Bun.toDualMap _ V.pairTensor_dual P) ≪≫ dualMapIso b⟩

/-- Twisted by a square root `θ` of `ω`, the bundles of a representation and of its contragredient
are Serre dual: `(V^∨)_P ⊗ θ ≅ (V_P ⊗ θ)^∨ ⊗ ω`. -/
theorem nonempty_twistedBundle_dual_squareRoot {θ ω : C.left.Modules}
    (hθ : IsLocallyFreeOfRank 1 θ) (e : tensorObj θ θ ≅ ω) :
    Nonempty (Bun.twistedBundle V.dual θ P ≅ tensorObj (dual (Bun.twistedBundle V θ P))
      ((Scheme.Modules.pullback (pullback.fst C.hom P.base.hom)).obj ω)) :=
  ⟨(Bun.dualTwistIso _ V.pairTensor_dual e hθ V.bijective_dualEvalPairing P).symm⟩

open FurtherNotions.TwistedBundle in
/-- A vector bundle `E` is `W`-orthogonal if a symmetric form `E ⊗ E → W` identifies it with
`E^∨ ⊗ W`. -/
def IsOrthogonal {X : Scheme.{u}} (E W : X.Modules) : Prop :=
  ∃ u : E ≅ tensorObj (dual E) W, (tensorSwap E E).hom ≫ twistedForm u.hom = twistedForm u.hom

variable {V} in
/-- **The bundles of the source.** Let `θ ⊗ θ ≅ ω`, and let `V` have a symmetric perfect invariant
form and determinant one, as the standard representation of `SO_n`. Then the bundle `V_P ⊗ θ` is
`ω`-orthogonal, and `V_P` has trivial determinant. -/
theorem isOrthogonal_twistedBundle {θ ω : C.left.Modules} (hθ : IsLocallyFreeOfRank 1 θ)
    (e : tensorObj θ θ ≅ ω) {B : V →ₗ[k] V →ₗ[k] k} (hs : ∀ v w, B v w = B w v)
    (hperf : Function.Bijective B)
    (hB : ∀ v w, SquareRoot.pairTensor B H (TensorProduct.comm k V H (V.coact v))
      (TensorProduct.comm k V H (V.coact w)) = algebraMap k H (B v w))
    {n : ℕ} (b : Module.Basis (Fin n) k V) (hV : (Matrix.of (FDComod.coeff V b)).det = 1) :
    IsOrthogonal (Bun.twistedBundle V θ P)
        ((Scheme.Modules.pullback (pullback.fst C.hom P.base.hom)).obj ω) ∧
      Nonempty (det (Bun.twistedBundle V (structureModule C.left) P) n ≅
        structureModule (Total C.hom P.base)) :=
  ⟨⟨(Bun.dualTwistIso B hB e hθ hperf P).symm,
    FurtherNotions.TwistedBundle.tensorSwap_dualTwistIso B hB e hθ hperf P hs⟩,
    ⟨Bun.detUnitIso b hV P⟩⟩

open FurtherNotions.TwistedBundle in
/-- **The case `n = 2` of the source.** The group `SO₂` is the multiplicative group, with the
hyperbolic plane `W` as its standard representation. For its bundles `P` the bundle `W_P ⊗ θ` is
`ω`-orthogonal, and `W_P` has trivial determinant. -/
theorem isOrthogonal_hyperbolicPlane {θ ω : C.left.Modules} (hθ : IsLocallyFreeOfRank 1 θ)
    (e : tensorObj θ θ ≅ ω)
    (P : Bun C ((Spec (CommRingCat.of (AddMonoidAlgebra k ℤ))).asOver (Spec (CommRingCat.of k)))) :
    IsOrthogonal (Bun.twistedBundle (hyperbolicPlane k) θ P)
        ((Scheme.Modules.pullback (pullback.fst C.hom P.base.hom)).obj ω) ∧
      Nonempty (det (Bun.twistedBundle (hyperbolicPlane k) (structureModule C.left) P) 2 ≅
        structureModule (Total C.hom P.base)) :=
  isOrthogonal_twistedBundle P hθ e (V := hyperbolicPlane k) (B := hyperbolicForm k)
    (hyperbolicForm_symm (k := k)) (bijective_hyperbolicForm k)
    (pairTensor_hyperbolicForm (k := k)) (Module.Basis.finTwoProd k) det_coeff_hyperbolicPlane

end Dual

/-- A system of generators of weight `χ` of a line bundle `N` along a torus bundle `F`: sections `σ`
of `F` give generators `φ σ` of `N`, compatible with restriction, with `φ (σ · τ) = χ τ • φ σ`. -/
structure WeightGenerators {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {Y : Over (Spec (CommRingCat.of k))} (F : SchemeTorsor (scheme k M) Y) (χ : M)
    (N : Y.left.Modules) where
  /-- The generator given by a section. -/
  gen {U : Y.left.Opens} (σ : openOver U ⟶ F.tot) : σ ≫ F.proj = openι U → Γ(N, U)
  isTrivializingSection {U : Y.left.Opens} (σ : openOver U ⟶ F.tot) (hσ : σ ≫ F.proj = openι U) :
    N.IsTrivializingSection (gen σ hσ)
  res {U U' : Y.left.Opens} (h : U' ≤ U) (σ : openOver U ⟶ F.tot) (hσ : σ ≫ F.proj = openι U)
    (hσ' : (openRes h ≫ σ) ≫ F.proj = openι U') :
    gen (openRes h ≫ σ) hσ' = sectionRes N h (gen σ hσ)
  act {U : Y.left.Opens} (σ σ' : openOver U ⟶ F.tot) (τ : openOver U ⟶ scheme k M)
    (hσ : σ ≫ F.proj = openι U) (hσ' : σ' ≫ F.proj = openι U) : lift σ τ ≫ F.act = σ' →
    gen σ' hσ' = charFun U τ (Multiplicative.ofAdd χ) • gen σ hσ

/-- **The line of a character.** If a line bundle `N` on a locally noetherian scheme has generators
of weight `χ` along a torus bundle `F`, then the twisted bundle of the character `χ` at `F` is
`N ⊗ L`. -/
theorem nonempty_twistedBundle_character {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] {C S : Over (Spec (CommRingCat.of k))} [IsLocallyNoetherian (C ⊗ S).left]
    {F : SchemeTorsor (scheme k M) (C ⊗ S)} {χ : M} {N : (C ⊗ S).left.Modules}
    (φ : WeightGenerators F χ N) (L : C.left.Modules) :
    Nonempty (Bun.twistedBundle (FDComod.character k χ) L ⟨S, F⟩ ≅
      tensorObj (X := Total C.hom S) N
        ((Scheme.Modules.pullback (pullback.fst C.hom S.hom)).obj L)) := by
  obtain ⟨e⟩ := FurtherNotions.TwistedBundle.nonempty_associatedBundle_character_iso F χ φ.gen
    φ.isTrivializingSection φ.res φ.act
  exact ⟨tensorMapIso e (Iso.refl _)⟩

/-- **The bundle `n_P ⊗ θ` of the source for `GL₂`.** For a square root `θ` of `ω` and the torus
bundle `ρ(ω)`, which exists, it is `ω ⊗ θ`. -/
theorem exists_twistedBundle_radical {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C S : Over (Spec (CommRingCat.of k))} {θ ω : C.left.Modules} (hθ : IsLocallyFreeOfRank 1 θ)
    (e : tensorObj θ θ ≅ ω) :
    ∃ F : SchemeTorsor (glTwo k).torusGroup (C ⊗ S),
      IsRhoTorsor (glTwo k) ((Scheme.Modules.pullback (pullback.fst C.hom S.hom)).obj θ) F ∧
      Nonempty (Bun.twistedBundle (glTwo k).radicalComodule θ ⟨S, F⟩ ≅
        (Scheme.Modules.pullback (pullback.fst C.hom S.hom)).obj (tensorObj ω θ)) := by
  obtain ⟨F, hF⟩ := exists_isRhoTorsor (glTwo k) (C := C ⊗ S)
    (isLocallyFreeOfRank_one_pullback (pullback.fst C.hom S.hom) hθ)
  exact ⟨F, hF, FurtherNotions.TwistedBundle.nonempty_twistedBundle_radical_iso hθ e hF⟩

/-- The twisted bundle of the weight `(1, 0)` of `GL₂` at the torus bundle `ρ(ω)` is `ω`, for a
square root `θ` of `ω` as the twist. -/
theorem exists_twistedBundle_weight {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C S : Over (Spec (CommRingCat.of k))} {θ ω : C.left.Modules} (hθ : IsLocallyFreeOfRank 1 θ)
    (e : tensorObj θ θ ≅ ω) :
    ∃ F : SchemeTorsor (glTwo k).torusGroup (C ⊗ S),
      IsRhoTorsor (glTwo k) ((Scheme.Modules.pullback (pullback.fst C.hom S.hom)).obj θ) F ∧
      Nonempty (Bun.twistedBundle (FDComod.character k ((1, 0) : ℤ × ℤ)) θ ⟨S, F⟩ ≅
        (Scheme.Modules.pullback (pullback.fst C.hom S.hom)).obj ω) := by
  obtain ⟨F, hF⟩ := exists_isRhoTorsor (glTwo k) (C := C ⊗ S)
    (isLocallyFreeOfRank_one_pullback (pullback.fst C.hom S.hom) hθ)
  obtain ⟨a⟩ := hF (1, 0)
  rw [show (∑ᶠ l ∈ (glTwo k).positiveCoroots, l (1, 0)) = ((1 : ℕ) : ℤ) by
    rw [positiveCoroots_eq, finsum_mem_singleton]; rfl] at a
  have := hθ.isVectorBundle.isIso_tensorPullback (pullback.fst C.hom S.hom) hθ.isVectorBundle
  exact ⟨F, hF, ⟨tensorMapIso (a ≪≫ tensorUnitIso _) (Iso.refl _) ≪≫
    (asIso (tensorPullback (pullback.fst C.hom S.hom) θ θ)).symm ≪≫
      (Scheme.Modules.pullback _).mapIso e⟩⟩

/-- On the projective line two torus bundles have different bundles `n_P ⊗ θ`, for a square root
`θ` of the canonical bundle. -/
theorem exists_isEmpty_twistedBundle_radical_iso (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (θ : (projectiveLine k).left.Modules)
      (F F' : SchemeTorsor (glTwo k).torusGroup (projectiveLine k ⊗ 𝟙_ _)),
      Nonempty (tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom) ∧
      IsEmpty (Bun.twistedBundle (glTwo k).radicalComodule θ ⟨𝟙_ _, F⟩ ≅
        Bun.twistedBundle (glTwo k).radicalComodule θ ⟨𝟙_ _, F'⟩) := by
  obtain ⟨θ, hθ, ⟨e⟩⟩ := projectiveLine.exists_squareRoot k
  obtain ⟨F, hF, -⟩ := exists_twistedBundle_radical (S := 𝟙_ _) hθ e
  exact ⟨θ, F, _, ⟨e⟩, FurtherNotions.TwistedBundle.isEmpty_twistedBundle_radical_iso hθ
    ⟨fun a => (projectiveLine.isEmpty_canonicalBundle_iso k).false (e.symm ≪≫ a)⟩
    (lift (𝟙 _) (toUnit _)) (lift_fst _ _) hF⟩

end AlgebraicGeometry.TwistedBundleSanity

end
