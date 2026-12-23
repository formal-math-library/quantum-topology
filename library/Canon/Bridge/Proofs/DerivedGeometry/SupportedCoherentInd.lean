import Canon.Bridge.Proofs.InfinityCat.IndCompletion.StableExtension
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Uniqueness
import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Proofs.IndCompletionGenerators
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall

/-!
# Ind-coherent sheaves with prescribed support and quasi-coherent sheaves

When the coherent sheaves with support in `N` form an essentially small stable subcategory of the
cocomplete stable category of quasi-coherent sheaves, they have an Ind-completion, and the
inclusion extends to a functor `Ψ` that preserves colimits. If moreover they contain compact
sheaves detecting zero sheaves, then the connective sheaves pull back along `Ψ` to a t-structure
and `Ψ` is an equivalence on the objects in degrees at least `n` (4.4 in the paper of Arinkin and
Gaitsgory on singular support).

## Main results

* `DerivedGeometry.Prestack.exists_small_model_supportedCoherent`
* `DerivedGeometry.Prestack.exists_isIndCompletion_supportedCoherent`
* `DerivedGeometry.Prestack.exists_isEquivalence_of_isIndCompletion_supportedCoherent`
* `DerivedGeometry.Prestack.exists_extension_supportedCoherent`
* `DerivedGeometry.Prestack.tStructure_extension_supportedCoherent`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat InfinityFoundations
open scoped Cardinal

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {N : SupportCondition Y}
  {ι : Type u} (g : ι → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)

section

variable (hg : ∀ s : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌,
    ∃ i, Nonempty (hoObj (g i).1 ≅ hoObj s.1))
  (hf : HasSmallFillers.{u} (QCoh Y : SSet.{u + 1}))

include hg hf

/-- The coherent sheaves with support in `N` are equivalent to a small infinity-category when
they have a small set of representatives. -/
theorem exists_small_model_supportedCoherent :
    ∃ (J : SSet.{u + 1}) (_ : ∀ n, Small.{u} (J.obj n))
      (φ : J ⟶ (supportedCoherent Y N : SSet.{u + 1})), InfinityCat.IsEquivalence φ := by
  have := quasicategory_qcoh Y
  have : Quasicategory (supportedCoherent Y N : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  refine exists_small_model (hf.fullSubcomplex _) (Set.range g) fun c => ?_
  obtain ⟨i, hi⟩ := hg c
  exact ⟨g i, ⟨i, rfl⟩, vertexIso_fullSubcomplex hi⟩

/-- **An Ind-completion of the coherent sheaves with support in `N` exists.** -/
theorem exists_isIndCompletion_supportedCoherent :
    ∃ (I : SSet.{u + 1}) (j : (supportedCoherent Y N : SSet.{u + 1}) ⟶ I),
      IsIndCompletion.{u} j := by
  obtain ⟨J, _, φ, hφ⟩ := exists_small_model_supportedCoherent g hg hf
  exact ⟨_, exists_isIndCompletion_indCategory_of_isEquivalence hφ⟩

/-- Two Ind-completions of the coherent sheaves with support in `N`, such as the abstract one and
the coCartesian sections over the affines smooth over `Y`, are equivalent compatibly. -/
theorem exists_isEquivalence_of_isIndCompletion_supportedCoherent {I L : SSet.{u + 1}}
    {j : (supportedCoherent Y N : SSet.{u + 1}) ⟶ I} (hj : IsIndCompletion.{u} j)
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶ L} (hΘ : IsIndCompletion.{u} Θ) :
    ∃ E : I ⟶ L, InfinityCat.IsEquivalence E ∧ SSet.NatEquiv (j ≫ E) Θ := by
  obtain ⟨J, _, φ, hφ⟩ := exists_small_model_supportedCoherent g hg hf
  exact hj.exists_isEquivalence hφ hΘ

variable (hs : IsStableCategory (supportedCoherent Y N : SSet.{u + 1}))
  (hr : SSet.IsRightExact (supportedCoherent Y N).ι)
  (hc : SSet.IsCocomplete.{u} (QCoh Y : SSet.{u + 1}))

include hs hr hc

/-- **The inclusion extends to the Ind-completion preserving colimits.** -/
theorem exists_extension_supportedCoherent {I : SSet.{u + 1}}
    {j : (supportedCoherent Y N : SSet.{u + 1}) ⟶ I} (hj : IsIndCompletion.{u} j) :
    ∃ Ψ : I ⟶ (QCoh Y : SSet.{u + 1}),
      SSet.PreservesSmallColimits.{u} Ψ ∧ SSet.NatEquiv (j ≫ Ψ) (supportedCoherent Y N).ι := by
  have := quasicategory_qcoh Y
  obtain ⟨J, _, φ, hφ⟩ := exists_small_model_supportedCoherent g hg hf
  exact hj.exists_preservesSmallColimits_extension hφ hs hc hf hr

omit hr in
/-- **The t-structure on ind-coherent sheaves with support in `N`**, and the equivalence with
quasi-coherent sheaves in degrees at least `n`, when some coherent sheaves with support in `N`
are compact and detect zero sheaves. -/
theorem tStructure_extension_supportedCoherent
    (hho : ∀ C : SSet.{u + 1}, IsStableCategory C →
      ∃ (_ : HasZeroObject (hoFunctor.obj C)) (_ : Preadditive (hoFunctor.obj C))
        (_ : HasShift (hoFunctor.obj C) ℤ)
        (_ : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive)
        (_ : Pretriangulated (hoFunctor.obj C))
        (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))),
          CategoryTheory.IsTriangulated (hoFunctor.obj C) ∧
            ∀ T : Triangle (hoFunctor.obj C),
              T ∈ distTriang (hoFunctor.obj C) ↔ IsCofiberTriangle φ T)
    (hQ : IsTStructure (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)
      (rightOrthogonal (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)))
    {I : SSet.{u + 1}} {j : (supportedCoherent Y N : SSet.{u + 1}) ⟶ I}
    (hj : IsIndCompletion.{u} j) {κ : Type*}
    (s : κ → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)
    (hsc : ∀ i, SSet.IsCardinalCompact.{u} ℵ₀ (s i).1)
    (hdet : ∀ F : (QCoh Y : SSet.{u + 1}) _⦋0⦌, (∀ (i : κ) (n : ℤ) (x : _),
      InfinityCat.IsShift (QCoh Y : SSet.{u + 1}) n (s i).1 x →
        Subsingleton (hoObj x ⟶ hoObj F)) → IsZeroVertex (QCoh Y : SSet.{u + 1}) F)
    {Ψ : I ⟶ (QCoh Y : SSet.{u + 1})} (hΨ : SSet.PreservesSmallColimits.{u} Ψ)
    (hψ : SSet.NatEquiv (j ≫ Ψ) (supportedCoherent Y N).ι) :
    let P := {x | Ψ.app (op ⦋0⦌) x ∈ connectiveSheaves Y}
    let Q := rightOrthogonal I P
    let Q' := rightOrthogonal (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)
    IsTStructure I P Q ∧ ∀ n : ℤ, IsEquivalenceBetween Ψ (coconnectiveUpTo I Q (-n))
      (coconnectiveUpTo (QCoh Y : SSet.{u + 1}) Q' (-n)) := by
  have := quasicategory_qcoh Y
  obtain ⟨J, _, φ, hφ⟩ := exists_small_model_supportedCoherent g hg hf
  obtain ⟨hIs, _, hIp⟩ := hj.isStableCategory_isPresentable hφ hs
  let C : SSet.QCat.{u + 1} := ⟨I, inferInstance⟩
  let D : SSet.QCat.{u + 1} := ⟨(QCoh Y : SSet.{u + 1}), inferInstance⟩
  let F : C ⟶ D := ObjectProperty.homMk Ψ
  obtain ⟨_, _, _, _, _, α, hαt, hαd⟩ := hho C.obj hIs
  obtain ⟨_, _, _, _, _, β, -, hβd⟩ := hho D.obj hQ.isStableCategory
  have : LocallySmall.{u} (hoFunctor.obj C.obj) := locallySmall_hoFunctor hIp.2.1
  have : LocallySmall.{u} (hoFunctor.obj D.obj) := locallySmall_hoFunctor hf.locallySmall
  have : HasCoproducts.{u} (hoFunctor.obj C.obj) :=
    DiscreteDiagram.hasCoproducts.{u} (C := C.obj) hIp.1
  have : HasCoproducts.{u} (hoFunctor.obj D.obj) :=
    DiscreteDiagram.hasCoproducts.{u} (C := D.obj) hc
  have := hαt
  obtain ⟨t, ht, -⟩ := IsTStructure.exists_homotopy_tStructure (φ := β) hβd hQ
  obtain ⟨z, -⟩ := hs.exists_zero
  exact indCompletion_tStructure_of_generators (C := C) (D := D) α hαd β hβd hIs
    hQ.isStableCategory hIp.1 hc hj F hΨ hψ
    ⟨_, (vertex_mem_fullSubcomplex_iff _).1 z.2⟩ g
    (fun x hx => hg ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩)
    (Set.ext fun y => (ht y).symm) (fun i => (s i).1)
    (fun i => (vertex_mem_fullSubcomplex_iff _).1 (s i).2) hsc fun G hG =>
      isZero_hoObj_of_isZeroVertex (hdet G.as.as fun i n x hx => by
        obtain ⟨e⟩ := (isShift_iff β hQ.isStableCategory n _ x).1 hx
        exact ⟨fun a b => (cancel_epi e.hom).1 ((hG i n (e.hom ≫ a)).trans
          (hG i n (e.hom ≫ b)).symm)⟩)

end

end DerivedGeometry.Prestack

end
