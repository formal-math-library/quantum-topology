import Canon.Topology.Covering.Classification
import Canon.Topology.Covering.Galois
import Mathlib.Topology.PartialHomeomorph.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs


open Topology Filter

variable (G X M : Type*) [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]

/-- A `(G, X)`-atlas on `M`, allowing boundary: charts from open subsets of `M` homeomorphically
onto subsets of `X` that lie in the closure of their interior, whose domains cover `M`, such that
near each common point of two domains the second chart is the first followed by one element of
`G`.  When the images of the charts are open these are the `(G, X)`-atlases of `GX.IsAtlas`, each
contained in one `GX.Structure`.

See more: thurston-gt3m-notes p.37; thurston-gt3m-notes p.37
Convention: a structure is given by an atlas, not assumed maximal; `X` and `M` are any spaces and the action any action, the source taking manifolds and an action by homeomorphisms; images of charts need not be open, so that boundary is allowed. -/
structure GXStructure where
  atlas : Set (PartialHomeomorph M X)
  isOpen_source : ∀ φ ∈ atlas, IsOpen φ.source
  target_subset_closure_interior : ∀ φ ∈ atlas, φ.target ⊆ closure (interior φ.target)
  exists_mem_source : ∀ x : M, ∃ φ ∈ atlas, x ∈ φ.source
  transition : ∀ φ ∈ atlas, ∀ ψ ∈ atlas, ∀ x ∈ φ.source ∩ ψ.source,
    ∃ g : G, ∀ᶠ y in 𝓝 x, ψ y = g • φ y

namespace GXStructure

variable {G X M} {E : Type*} [TopologicalSpace E]

def IsDevelopingMap (S : GXStructure G X M) (p : E → M) (D : E → X) : Prop :=
  ∀ e : E, ∀ φ ∈ S.atlas, p e ∈ φ.source → ∃ g : G, ∀ᶠ e' in 𝓝 e, D e' = g • φ (p e')

def IsHolonomy (S : GXStructure G X M) (p : E → M) (D : E → X)
    (ρ : deckTransformations p →* G) : Prop :=
  S.IsDevelopingMap p D ∧ ∀ (T : deckTransformations p) (e : E), D ((T : E ≃ₜ E) e) = ρ T • D e

def IsHolonomyRep (S : GXStructure G X M) {x : M} (D : UniversalCover M x → X)
    (H : FundamentalGroup.Concat M x →* G) : Prop :=
  S.IsDevelopingMap UniversalCover.proj D ∧
    ∀ (g : FundamentalGroup.Concat M x) (z : UniversalCover M x),
      D (UniversalCover.loopTrans g z) = H g • D z

end GXStructure

instance MulAut.normal_range_conj (H : Type*) [Group H] :
    (MulAut.conj : H →* MulAut H).range.Normal where
  conj_mem := by
    rintro _ ⟨h, rfl⟩ σ
    exact ⟨σ h, by
      ext x
      simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, map_mul,
        MulEquiv.apply_symm_apply, map_inv]⟩

abbrev OuterMulAut (H : Type*) [Group H] : Type _ :=
  MulAut H ⧸ (MulAut.conj : H →* MulAut H).range

open CategoryTheory in
noncomputable def Homeomorph.mulAutFundamentalGroup {M : Type*} [TopologicalSpace M]
    (f : M ≃ₜ M) {x : M} (γ : Path (f x) x) : MulAut (FundamentalGroup.Concat M x) :=
  let e : FundamentalGroupoid M ≌ FundamentalGroupoid M :=
    CategoryTheory.Equivalence.mk (FundamentalGroupoid.map (f : C(M, M)))
      (FundamentalGroupoid.map (f.symm : C(M, M)))
      (eqToIso (by
        rw [← FundamentalGroupoid.map_comp,
          show (f.symm : C(M, M)).comp f = ContinuousMap.id M from
            ContinuousMap.ext f.symm_apply_apply, FundamentalGroupoid.map_id]))
      (eqToIso (by
        rw [← FundamentalGroupoid.map_comp,
          show (f : C(M, M)).comp f.symm = ContinuousMap.id M from
            ContinuousMap.ext f.apply_symm_apply, FundamentalGroupoid.map_id]))
  (MulEquiv.op (Functor.FullyFaithful.mulEquivEnd
    (e.fullyFaithfulFunctor : (FundamentalGroupoid.map (f : C(M, M))).FullyFaithful)
    (FundamentalGroupoid.mk x))).trans
    (FundamentalGroup.Concat.basepointChange γ)

noncomputable def Homeomorph.toOuterMulAut {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    (x : M) (f : M ≃ₜ M) : OuterMulAut (FundamentalGroup.Concat M x) :=
  QuotientGroup.mk (f.mulAutFundamentalGroup (PathConnectedSpace.somePath (f x) x))

def MulAction.HasDiscreteOrbits : Prop :=
  ∀ x y : X, ¬ AccPt y (𝓟 (MulAction.orbit G x))
