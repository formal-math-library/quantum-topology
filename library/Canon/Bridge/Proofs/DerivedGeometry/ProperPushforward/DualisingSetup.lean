import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalDetection
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualPushforward
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingInputs

/-!
# The dualising sheaf of a proper map to a point

Let `f : X ⟶ Y` have a classical source almost of finite type and a point as target, let `X` and
`Y` be perfect, let pushforward along `f` preserve coherence and let the pushforward of a unit
along the diagonal be dualisable.
Then all hypotheses of the construction of the dualising sheaf and its trace hold
(Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.exists_exactPairing_pushforward_unit`: the dual along a map.
* `DerivedGeometry.Prestack.exists_dualising_setup`: the dualising sheaf and its trace.
-/

universe u w w'

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open Functor.OplaxMonoidal (η)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- When the pushforward of a unit object along `g` is dualisable, so is the unit of colours under
the right adjoint of pullback. -/
theorem exists_exactPairing_pushforward_unit {S T : Prestack k} (g : S ⟶ T)
    {G : underlyingQCat (qcohMonoidal hq S) ⟶ underlyingQCat (qcohMonoidal hq T)}
    (adj : InfinityCat.Adjunction (qcatPullback hq g) G)
    {z : (QCoh S : SSet.{u + 1}) _⦋0⦌} (hz : (qcohMonoidal hq S).IsUnitObject z)
    (hd : InfinityCat.IsDualisable (qcohProj T) (G.hom.app _ z))
    {Γ} (adjC : colourPullback hq g ⊣ Γ) :
    ∃ D, Nonempty (ExactPairing (Γ.obj (𝟙_ _)) D) := by
  let D := qcohMonoidal hq S
  let C := qcohMonoidal hq T
  have : (underlyingToColours D).IsEquivalence := isEquivalence_underlyingToColours D
  have : (underlyingToColours C).IsEquivalence := isEquivalence_underlyingToColours C
  let LD := (underlyingToColours D).asEquivalence
  let LC := (underlyingToColours C).asEquivalence
  obtain ⟨i⟩ := nonempty_objColour_iso_unit (C := D) hz
  obtain ⟨v, ⟨p⟩⟩ := (isDualisable_iff_exactPairing (C := C)).1 hd
  let e := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback hq g)
  let a := ((LC.symm.toAdjunction.comp (Adjunction.homotopyCategoryAdjunction adj)).comp
    LD.toAdjunction).ofNatIsoLeft ((Functor.associator _ _ _) ≪≫
      ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight LC.counitIso.symm _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e).symm)
  let j : (underlyingToColours C).obj (Truncated.HomotopyCategory.mk (G.hom.app _ z)) ≅
      Γ.obj (𝟙_ _) :=
    LC.functor.mapIso ((HoCat.functor G).mapIso (LD.unitIso.app _ ≪≫ LD.inverse.mapIso i)) ≪≫
      (a.rightAdjointUniq adjC).app (𝟙_ _)
  exact ⟨v, ⟨@exactPairingCongrLeft _ _ _ _ _ _ p j.symm⟩⟩

/-- **The dualising sheaf and its trace for a map to a point**, from perfection,
coherence of pushforward and dualisability of the pushforward of the unit along the diagonal. -/
theorem exists_dualising_setup (hXs : IsSchemeAlmostFiniteType X)
    (hcl : X.IsClassical)
    (hpt : InfinityCat.IsEquivalence Y.proj) (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y)
    (hcoh : ∀ (G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)),
      Nonempty (InfinityCat.Adjunction (qcatPullback hq f) G) →
        ∀ x ∈ coherentObjects X, G.hom.app _ x ∈ coherentObjects Y)
    (hdiag : ∀ (G : underlyingQCat (qcohMonoidal hq X) ⟶
        underlyingQCat (qcohMonoidal hq (fibreProduct f f))),
      Nonempty (InfinityCat.Adjunction (qcatPullback hq (selfDiagonal f)) G) →
        ∀ z, (qcohMonoidal hq X).IsUnitObject z →
          InfinityCat.IsDualisable (qcohProj (fibreProduct f f)) (G.hom.app _ z)) :
    ∃ (Γ : _) (_ : colourPullback hq f ⊣ Γ) (Δ' : _)
      (adjC : colourPullback hq (selfDiagonal f) ⊣ Δ') (E : _) (ε : Γ.obj E ⟶ 𝟙_ _),
      (∀ c, Function.Bijective fun g : c ⟶ E => Γ.map g ≫ ε) ∧
      ∃ τ : Δ'.obj (𝟙_ _) ⟶ (colourPullback hq (fibreProduct.snd f f)).obj E,
        ∀ {M : Type w} [Category.{w'} M] [MonoidalCategory M]
          (F : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (fibreProduct f f))) ⥤ M)
          [F.Monoidal],
        ∃ Φ : ∀ c : M, (c ⊗ F.obj (Δ'.obj (𝟙_ _)) ⟶
            F.obj ((colourPullback hq (fibreProduct.snd f f)).obj E)) ≃
          (c ⟶ F.obj (Δ'.obj (𝟙_ _))),
        (∀ {c c' : M} (z : c' ⟶ c) (g : c ⊗ F.obj (Δ'.obj (𝟙_ _)) ⟶
            F.obj ((colourPullback hq (fibreProduct.snd f f)).obj E)),
          Φ c' (z ▷ _ ≫ g) = z ≫ Φ c g) ∧
        Φ (𝟙_ M) ((λ_ _).hom ≫ F.map τ) = Functor.LaxMonoidal.ε F ≫
          F.map (adjC.homEquiv _ _ (η (colourPullback hq (selfDiagonal f)))) := by
  have hT := fibreProduct.isPerfectArtinStack hq f f hX hX hY
  obtain ⟨G, adj, R, adjR, G₁, adj₁, G₂, adj₂, GΔ, adjΔ, G'', adj'', -, -, -, -, -, -, hl, hl₁,
    hlΔ⟩ := exists_dualising_inputs hq f hX hY hT
  let adjπ := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourPullback hq f)
  let adjp := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourPullback hq (fibreProduct.fst f f))
  let adjC := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourPullback hq (selfDiagonal f))
  obtain ⟨z, hz⟩ := exists_unitObject (qcohMonoidal hq X)
  obtain ⟨D', hD'⟩ := exists_exactPairing_pushforward_unit hq (selfDiagonal f) adjΔ hz
    (hdiag GΔ ⟨adjΔ⟩ z hz) adjC
  exact ⟨_, adjπ, _, adjC, exists_dualising_trace_of_perfect hq f hX hY hT
    (fun m n hm hn hmd hnd Z hZ => isZero_of_selfProduct_boxes hq f
      (fibreProduct.isZero_of_exterior_products_pathReplacement hq f f hX hY) m n hm hn hmd hnd Z hZ)
    adjπ (fun b b' h => exists_exactPairing_pushforward_of_coherent hq f hXs hcl hpt adj
      (hcoh G ⟨adj⟩) adjπ b b' h) adjp adjC hD'⟩

end DerivedGeometry.Prestack
