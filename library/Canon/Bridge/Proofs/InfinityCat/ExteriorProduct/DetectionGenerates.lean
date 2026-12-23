import Canon.Bridge.Proofs.InfinityCat.BarContraction.FreeSection
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.ValueGenerators
import Canon.InfinityCat.CompactlyGenerated
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Proofs.GeneratedConservative
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.OrthogonalDetects
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Detection makes the values of an exterior product generate

Let `bf : B ⟶ E` and `cf : C ⟶ E` be symmetric monoidal functors, `E` stable and compactly
generated with dualisable objects compact.  If for small families of dualisable objects `m` of `B`
and `n` of `C` the products `bf m ⊗ cf n` detect zero objects, the values of an exterior product
generate `E` under small colimits (Ben-Zvi, Francis and Nadler, proof of Theorem 4.7).

## Main results

* `InfinityCat.IsExteriorProduct.generatesUnderColimits_values_of_detection`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open SSet.Truncated (HomotopyCategory)
open scoped Cardinal

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {B C E : SymmetricMonoidalInfinityCategory.{u}}
  {f : A ⟶ associativeMonoidalTotal B.proj} {g : A ⟶ associativeMonoidalTotal C.proj}
  {P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
    (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj}
  {bf : B.total ⟶ E.total} {cf : C.total ⟶ E.total}

/-- **Values generate when products of dualisable objects detect zero objects.** -/
theorem IsExteriorProduct.generatesUnderColimits_values_of_detection (hp : IsDeltaMonoidal 1 p)
    (hP : IsExteriorProduct (associativeMonoidal B.proj) (associativeMonoidal C.proj)
      (associativeMonoidal E.proj) f g hB hC p P)
    (hBb : hB ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ cf)
    (hbf : IsSymmetricMonoidalFunctor B E bf) (hcf : IsSymmetricMonoidalFunctor C E cf)
    (hEg : IsCompactlyGenerated.{w} (underlying E.proj : SSet.{u}))
    (hEs : IsStableCategory (underlying E.proj : SSet.{u}))
    (hEd : ∀ x, IsDualisable E.proj x → SSet.IsCardinalCompact.{w} ℵ₀ x)
    {ι κ : Type w} (m : ι → Colours (isOperatorCategory_homotopyIndex B))
    (n : κ → Colours (isOperatorCategory_homotopyIndex C))
    (hm : ∀ i, ∃ d, Nonempty (ExactPairing (m i) d))
    (hn : ∀ j, ∃ d, Nonempty (ExactPairing (n j) d))
    (hdet : ∀ Z, (∀ i j, Subsingleton
      ((colourMap hbf).obj (m i) ⊗ (colourMap hcf).obj (n j) ⟶ Z)) → Limits.IsZero Z) :
    GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      {s | ∃ (v : (functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g) _⦋0⦌)
        (e : Edge (P.app _ v) s), IsInvertibleEdge e} := by
  have := B.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := E.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have := (isDeltaMonoidal_associativeMonoidal E.proj).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := hEg.1
  have := isIso_associativeUnderlying E.proj
  have hα := isEquivalence_of_isIso (associativeUnderlying E.proj)
  have hWg : IsCompactlyGenerated.{w}
      (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    ⟨hα.1, (hα.isPresentableRelativeTo_iff _).2 hEg.2⟩
  have hWs : IsStableCategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    isStableCategory_of_iso (asIso (associativeUnderlying E.proj)).symm hEs
  obtain ⟨-, hcol, hloc, -⟩ := id hWg
  let L := assocColours E
  have : L.IsEquivalence := functorBar.isEquivalence_assocColours E
  have := functorBar.isEquivalence_assocColours B
  have := functorBar.isEquivalence_assocColours C
  have hlift : ∀ (D : SymmetricMonoidalInfinityCategory.{u}) [(assocColours D).IsEquivalence]
      (Z : Colours (isOperatorCategory_homotopyIndex D)),
      ∃ s : (deltaUnderlying 1 (associativeMonoidal D.proj) : SSet.{u}) _⦋0⦌,
        Nonempty ((assocColours D).obj (HomotopyCategory.mk s) ≅ Z) := fun D _ Z => by
    obtain ⟨s, hs⟩ := Truncated.HomotopyCategory.mk_surjective ((assocColours D).objPreimage Z)
    exact ⟨s, ⟨(assocColours D).mapIso (eqToIso hs) ≪≫ (assocColours D).objObjPreimageIso Z⟩⟩
  choose b hb using fun i => hlift B (m i)
  choose c hc using fun j => hlift C (n j)
  choose r hr using fun x : ι × κ =>
    hlift E ((colourMap hbf).obj (m x.1) ⊗ (colourMap hcf).obj (n x.2))
  let S := Set.range r
  have : Small.{w} S := small_of_surjective (Set.rangeFactorization_surjective (f := r))
  have hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ s := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨d, ⟨_⟩⟩ := hm x.1
    obtain ⟨d', ⟨_⟩⟩ := hn x.2
    let _ := Functor.Monoidal.mapExactPairing (colourMap hbf) (m x.1) d
    let _ := Functor.Monoidal.mapExactPairing (colourMap hcf) (n x.2) d'
    exact (hα.isCardinalCompact_iff _ _).1 (hEd _ (isDualisable_iff_exactPairing.2
      ⟨(colourMap hcf).obj d' ⊗ (colourMap hbf).obj d, ⟨exactPairingCongrLeft (hr x).some⟩⟩))
  have hSdet : DetectsInvertible S := by
    refine detectsInvertible_of_orthogonal hWs S fun Z hZ => ?_
    have h0 : Limits.IsZero (L.obj (hoObj Z)) := hdet _ fun i j =>
      @Equiv.subsingleton _ _
        (((hr (i, j)).some.symm.homCongr (Iso.refl _)).trans
          (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.symm)
        (hZ _ ⟨(i, j), rfl⟩)
    obtain ⟨z₀, hz₀⟩ := hWs.exists_zero
    exact isZeroVertex_of_iso
      ((isZero_hoObj hz₀).iso (Limits.IsZero.of_full_of_faithful_of_isZero L _ h0)) hz₀
  refine (generatesUnderColimits_of_detecting hcol hloc Cardinal.isRegular_aleph0 S hS
    hSdet).mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨O⟩ := IsExteriorProduct.nonempty_operations (B := B) (C := C) (E := E) hP
    (bf := bf) (cf := cf) hBb hCc
  exact IsExteriorProduct.Operations.exists_isInvertibleEdge_value O hbf hcf hP.1 hP.2.1 hp
    ((hr x).some ≪≫
      ((colourMap hbf).mapIso (hb x.1).some.symm ⊗ᵢ (colourMap hcf).mapIso (hc x.2).some.symm))

end InfinityCat
