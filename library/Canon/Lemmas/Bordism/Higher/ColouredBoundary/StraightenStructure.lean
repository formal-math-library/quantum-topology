/-
Structures on straightened manifolds with boundary.
-/
import Canon.CobordismProgram.StructuredFamily
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.Straighten

/-!
# Structures on straightened manifolds with boundary

A set of the graph space that is near every point the half of a family of structured manifolds gives
a structure on the straightened manifold with boundary.

## Main result

* `HigherBord.IsCollarMap.exists_str`: the structure.
-/

open Bundle Set Function Filter Topology
open CobordismProgram CobordismSingularities.Looping
open scoped ContDiff

noncomputable section

namespace HigherBord

section Point

variable {X F : Type} {E : X → Type} {r d l : ℕ}

/-- The vector `v` at the point `x` with the value `w`, as a point of the graph space. -/
def GraphInf.ofVector (x : Total r d l) (v : (Fin r → ℝ) × (Fin d → ℝ)) (w : TotalSpace F E) :
    GraphInf F E d l := ((x.toInf, (extendZero r v.1, v.2)), w)

/-- A point of the graph space comes from at most one vector. -/
theorem GraphInf.ofVector_inj {x x' : Total r d l} {v v' : (Fin r → ℝ) × (Fin d → ℝ)}
    {w w' : TotalSpace F E} (h : GraphInf.ofVector x v w = GraphInf.ofVector x' v' w') :
    (x, v) = (x', v') ∧ w = w' :=
  ⟨Prod.ext (Total.toInf_injective (congrArg (fun z => z.1.1) h))
    (Prod.ext (extendZero_injective r (congrArg (fun z => z.1.2.1) h))
      (congrArg (fun z => z.1.2.2) h)), congrArg Prod.snd h⟩

/-- The graph of a bundle map contains the values of its vertical vectors. -/
theorem GraphInf.exists_of_ofVector_mem {N : Set (Total r d l)}
    {f : verticalBundle N → TotalSpace F E} {x : Total r d l} {v : (Fin r → ℝ) × (Fin d → ℝ)}
    {w : TotalSpace F E} (h : GraphInf.ofVector x v w ∈ bundleGraph f) :
    ∃ hx : (x, v) ∈ verticalBundle N, f ⟨(x, v), hx⟩ = w := by
  obtain ⟨⟨q, hq⟩, h⟩ := h
  obtain rfl : q = (x, v) := (GraphInf.ofVector_inj h).1
  exact ⟨hq, congrArg Prod.snd h⟩

end Point

variable {r n d l m : ℕ} {D : CutDomain d l} {S : Fin m → Set (Total (r + 1) d l)}
  {Ψ : Ambient (r + 1) d l → Ambient (r + 1) d l} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]

/-- **The structure on the straightened manifold.** Let `G` be, near every point, the half of the
graph of a family of structured manifolds. Then `G` is the image of the graph of a structure on the
straightened manifold. -/
theorem IsCollarMap.exists_str (h : IsCollarMap D S Ψ) (hS : ∀ β, IsHalfFamily n D (S β))
    {β : Fin m} {G : Set (GraphInf F E d l)} (hGS : ∀ z ∈ G, ∃ y ∈ S β, z.1.1 = y.toInf)
    (hG : ∀ x ∈ S β, ∃ (N : Set (Total (r + 1) d l)) (f : verticalBundle N → TotalSpace F E),
      IsHalfAt n D (S β) N x ∧ IsBundleMap F N f ∧ ∀ᶠ y in 𝓝 x, y ∈ S β →
        ∀ z : GraphInf F E d l, z.1.1 = y.toInf → (z ∈ G ↔ z ∈ bundleGraph f)) :
    ∃ s : (h.straighten hS β).Str F E, G = range fun q : (h.straighten hS β).bundle =>
      GraphInf.ofVector (imagePoint Ψ q.1.1) (imageVec Ψ q.1.1 q.1.2) (s.total q) := by
  set σ := h.straighten hS β
  choose N f hN hf hGf using hG
  choose b L hL using fun x hx => (hf x hx).2
  have hV {x : Total (r + 1) d l} (hx : x ∈ σ.M) := h.mem_verticalSpace_iff hS hx (hN _ hx.2)
  have hinj {y : Total (r + 1) d l} (hy : y ∈ σ.M) : Injective (imageVec Ψ y) :=
    imageVec_injective h.contDiff h.simplex (h.injective_fderiv y (σ.subset_base y hy))
  let y (x : σ.M) : N _ x.2.2 := ⟨imagePoint Ψ x.1, (hN _ x.2.2).mem⟩
  let triv (x : σ.M) : verticalSpace σ.cylinder x ≃ₗ[ℝ] E (b _ x.2.2 (y x)) :=
    ((LinearEquiv.ofEq _ _ (Submodule.ext (hV x.2))).trans (LinearEquiv.ofSubmodule'
      (LinearEquiv.ofInjectiveEndo _ (hinj x.2)) _)).trans (L _ x.2.2 (y x))
  let tot (q : σ.bundle) : TotalSpace F E :=
    TotalSpace.mk' F (b _ q.2.1.2 (y ⟨q.1.1, q.2.1⟩)) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)
  have htot (q : σ.bundle) :
      GraphInf.ofVector (imagePoint Ψ q.1.1) (imageVec Ψ q.1.1 q.1.2) (tot q) ∈ G :=
    ((hGf _ q.2.1.2).self_of_nhds q.2.1.2 _ rfl).2 ⟨⟨(imagePoint Ψ q.1.1, imageVec Ψ q.1.1 q.1.2),
      (hN _ q.2.1.2).mem, (hV q.2.1 _).1 q.2.2⟩, Prod.ext rfl
        (hL _ q.2.1.2 (y ⟨q.1.1, q.2.1⟩) ⟨_, (hV q.2.1 _).1 q.2.2⟩)⟩
  have hc : Continuous tot := continuous_iff_continuousAt.2 fun q₀ => by
    -- near `q₀` these are the values of the family at this point
    obtain ⟨U, hUG, hU, hqU⟩ := _root_.eventually_nhds_iff.1 (hGf _ q₀.2.1.2)
    let V : Set σ.bundle := {q | imagePoint Ψ q.1.1 ∈ U}
    have hV : IsOpen V := hU.preimage ((continuous_imagePoint h.contDiff).comp
      continuous_subtype_val.fst)
    have h1 (q : V) := GraphInf.exists_of_ofVector_mem
      ((hUG _ q.2 q.1.2.1.2 _ rfl).1 (htot q.1))
    have h2 : Continuous fun q : V => f _ q₀.2.1.2 ⟨_, (h1 q).choose⟩ :=
      (hf _ q₀.2.1.2).1.comp (Continuous.subtype_mk
        (((continuous_imagePoint h.contDiff).comp continuous_subtype_val.subtype_val.fst).prodMk
          (((continuous_imageVec h.contDiff).comp continuous_subtype_val.subtype_val.fst).clm_apply
            continuous_subtype_val.subtype_val.snd)) _)
    have h3 : Continuous fun q : V => tot q.1 := h2.congr fun q => (h1 q).choose_spec
    exact (hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨q₀, hqU⟩)).1 h3.continuousAt
  have hb : Continuous fun x : σ.M => b _ x.2.2 (y x) := (FiberBundle.continuous_proj F E).comp
    (hc.comp (f := fun x : σ.M => (⟨(x.1, 0), x.2, Submodule.zero_mem _⟩ : σ.bundle))
      (by fun_prop))
  refine ⟨⟨_, hb, triv, hc⟩, Subset.antisymm (fun z hz => ?_) (range_subset_iff.2 htot)⟩
  obtain ⟨y, hy, hzy⟩ := hGS z hz
  obtain ⟨x, hx0, rfl⟩ := h.surj y ((hS β).subset_base _ hy) ((hS β).nonneg _ hy)
  obtain ⟨⟨⟨y, v⟩, hv⟩, rfl⟩ := ((hGf _ hy).self_of_nhds hy z hzy).1 hz
  obtain rfl : y = imagePoint Ψ x := Total.toInf_injective hzy
  have hx : x ∈ σ.M := ⟨hx0, hy⟩
  obtain ⟨a, rfl⟩ := LinearMap.surjective_of_injective (f := (imageVec Ψ x).toLinearMap) (hinj hx) v
  exact ⟨⟨(x, a), hx, (hV hx a).2 hv.2⟩, Prod.ext rfl (hL _ hy ⟨_, hv.1⟩ ⟨_, hv.2⟩).symm⟩

end HigherBord

end
