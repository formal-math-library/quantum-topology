import Canon.Bordism.Cylinder
import Canon.Bordism.DisjointUnion
import Canon.Bordism.Relabel
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.LinearAlgebra.SpanMap
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic
import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.OfBraided
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

section

/-
Colourings of bordisms: locally constant functions with values in a fixed set of colours, their
restrictions to the two ends, and the linear maps they define.
-/

/-!
# Colourings of bordisms

Fix a type `κ` of colours.  A *colouring* of a space is a locally constant function to `κ`, that
is a choice of colour for every connected component.  A bordism `W : M → N` gives a span
`Col M ← Col W → Col N` by restriction to the two ends, and, for finite `κ` and a commutative
semiring `k`, the linear map `BordismB.Colouring.colourMap k κ W : (Col M → k) → (Col N → k)` of
that span.  This file proves that

* `Col` of a closed manifold and of a bordism is finite when `κ` is;
* equivalent bordisms have the same map (`BordismB.Colouring.colourMap_eq_of_equiv`);
* the map of a gluing is the composite of the maps of the pieces
  (`BordismB.IsGluing.colourMap_comp`), since a colouring of a gluing is a pair of colourings
  of the pieces which agree on the seam;
* the map of a disjoint union is the tensor product of the maps
  (`BordismB.Colouring.colourMap_sum`);
* relabelling an end of a bordism along a diffeomorphism composes the map with the transport of
  functions along the induced bijection of colourings (`BordismB.Colouring.colourMap_relabelOut`,
  `BordismB.Colouring.colourMap_relabelIn`);
* the map of a cylinder is the identity and the map of a mapping cylinder is a pushforward
  (`BordismB.Colouring.colourMap_cylinder`, `BordismB.Colouring.colourMap_ofDiffeo`);
* a connected bordism has one colouring for every colour, which gives the values of its map
  (`BordismB.Colouring.colourMap_eq_spanMap_const`, `BordismB.Colouring.colourMap_apply_const`);
* the comparison maps `BordismB.Colouring.tensorMap` and the unit `BordismB.Colouring.unitMap` are
  compatible with the associativity, unit and commutativity diffeomorphisms of the disjoint
  union.

These are the facts which make `M ↦ (Col M → k)` a symmetric monoidal functor on the bordism
category, in every dimension.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set Function Manifold

noncomputable section

/-- On a compact locally connected space there are finitely many locally constant functions with
values in a finite type. -/
theorem LocallyConstant.finite_of_compact_of_locallyConnected (T κ : Type*) [TopologicalSpace T]
    [CompactSpace T] [LocallyConnectedSpace T] [Finite κ] : Finite (LocallyConstant T κ) := by
  refine Finite.of_injective
    (fun (c : LocallyConstant T κ) (x : ConnectedComponents T) => c (Quotient.out x)) ?_
  intro c c' h
  ext x
  have key : ∀ d : LocallyConstant T κ,
      d x = d (Quotient.out (ConnectedComponents.mk x)) := by
    intro d
    refine d.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent ?_
    have : ConnectedComponents.mk (Quotient.out (ConnectedComponents.mk x)) =
        ConnectedComponents.mk x := Quotient.out_eq _
    exact ConnectedComponents.coe_eq_coe'.1 this
  rw [key c, key c']
  exact congrFun h _

/-- A locally constant function on a disjoint union is a pair of locally constant functions on
the two summands. -/
def LocallyConstant.sumEquiv (T T' κ : Type*) [TopologicalSpace T] [TopologicalSpace T'] :
    LocallyConstant (T ⊕ T') κ ≃ LocallyConstant T κ × LocallyConstant T' κ where
  toFun c := (c.comap ⟨Sum.inl, continuous_inl⟩, c.comap ⟨Sum.inr, continuous_inr⟩)
  invFun p :=
    ⟨Sum.elim p.1 p.2, by
      let _ : TopologicalSpace κ := ⊥
      have _ : DiscreteTopology κ := ⟨rfl⟩
      exact (IsLocallyConstant.iff_continuous _).2 (p.1.continuous.sumElim p.2.continuous)⟩
  left_inv c := by
    ext (x | x) <;> rfl
  right_inv p := by
    ext x <;> rfl

namespace BordismB

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m} {κ : Type*}

instance ClosedOrientedManifold.locallyConnectedSpace (M : ClosedOrientedManifold m) :
    LocallyConnectedSpace M.carrier :=
  ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) M.carrier

instance locallyConnectedSpace (W : BordismB M N) : LocallyConnectedSpace W.carrier :=
  ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) W.carrier

instance ClosedOrientedManifold.finite_locallyConstant (M : ClosedOrientedManifold m)
    [Finite κ] : Finite (LocallyConstant M.carrier κ) :=
  LocallyConstant.finite_of_compact_of_locallyConnected _ _

instance finite_locallyConstant (W : BordismB M N) [Finite κ] :
    Finite (LocallyConstant W.carrier κ) :=
  LocallyConstant.finite_of_compact_of_locallyConnected _ _

namespace Colouring

/-- The inclusion of the incoming end `M` into a bordism, as a continuous map. -/
def inMap (W : BordismB M N) : C(M.carrier, W.carrier) :=
  ⟨fun x => W.inCollar (halfLineMk 0, x),
    W.continuous_inCollar.comp (continuous_const.prodMk continuous_id)⟩

/-- The inclusion of the outgoing end `N` into a bordism, as a continuous map. -/
def outMap (W : BordismB M N) : C(N.carrier, W.carrier) :=
  ⟨fun y => W.outCollar (halfLineMk 0, y),
    W.continuous_outCollar.comp (continuous_const.prodMk continuous_id)⟩

/-- The restriction of a colouring of a bordism to its incoming end. -/
def resIn (W : BordismB M N) (c : LocallyConstant W.carrier κ) : LocallyConstant M.carrier κ :=
  c.comap (inMap W)

/-- The restriction of a colouring of a bordism to its outgoing end. -/
def resOut (W : BordismB M N) (c : LocallyConstant W.carrier κ) : LocallyConstant N.carrier κ :=
  c.comap (outMap W)

@[simp]
theorem resIn_apply (W : BordismB M N) (c : LocallyConstant W.carrier κ) (x : M.carrier) :
    resIn W c x = c (W.inCollar (halfLineMk 0, x)) :=
  rfl

@[simp]
theorem resOut_apply (W : BordismB M N) (c : LocallyConstant W.carrier κ) (y : N.carrier) :
    resOut W c y = c (W.outCollar (halfLineMk 0, y)) :=
  rfl

/-- Equivalent bordisms have the same colourings, compatibly with the restrictions to the two
ends. -/
theorem exists_equiv_of_equiv {W W' : BordismB M N} (h : W.Equiv W') :
    ∃ e : LocallyConstant W.carrier κ ≃ LocallyConstant W'.carrier κ,
      (∀ c, resIn W' (e c) = resIn W c) ∧ ∀ c, resOut W' (e c) = resOut W c := by
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := h
  refine ⟨LocallyConstant.congrLeft ψ.toHomeomorph, fun c => ?_, fun c => ?_⟩
  · ext x
    have hx : ψ (W.inCollar (halfLineMk 0, x)) = W'.inCollar (halfLineMk 0, x) :=
      hin _ (by simpa [halfLineMk_val_zero] using hε)
    change c (ψ.toHomeomorph.symm (W'.inCollar (halfLineMk 0, x))) = _
    rw [← hx]
    exact congrArg c (ψ.toHomeomorph.symm_apply_apply _)
  · ext y
    have hy : ψ (W.outCollar (halfLineMk 0, y)) = W'.outCollar (halfLineMk 0, y) :=
      hout _ (by simpa [halfLineMk_val_zero] using hε')
    change c (ψ.toHomeomorph.symm (W'.outCollar (halfLineMk 0, y))) = _
    rw [← hy]
    exact congrArg c (ψ.toHomeomorph.symm_apply_apply _)

/-- The linear map attached to a bordism `W : M → N` by the colourings with values in a finite
type `κ`: a function `f` on the colourings of `M` goes to the function on the colourings of
`N` whose value at `ψ` is the sum of `f (c|M)` over the colourings `c` of `W` with `c|N = ψ`. -/
def colourMap (k : Type*) [CommSemiring k] (κ : Type*) [Finite κ] (W : BordismB M N) :
    (LocallyConstant M.carrier κ → k) →ₗ[k] (LocallyConstant N.carrier κ → k) :=
  LinearMap.spanMap k (resIn W) (resOut W)

/-- Equivalent bordisms have the same colouring map. -/
theorem colourMap_eq_of_equiv {k : Type*} [CommSemiring k] [Finite κ] {W W' : BordismB M N}
    (h : W.Equiv W') :
    colourMap k κ W = colourMap k κ W' := by
  obtain ⟨e, he₁, he₂⟩ := exists_equiv_of_equiv (κ := κ) h
  exact LinearMap.spanMap_congr e he₁ he₂

end Colouring

namespace IsGluing

open Colouring

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The restriction of a colouring of a gluing to its first piece. -/
def resLeft (h : IsGluing W₁ W₂ X j₁ j₂) (c : LocallyConstant X.carrier κ) :
    LocallyConstant W₁.carrier κ :=
  c.comap ⟨j₁, h.continuous_left⟩

/-- The restriction of a colouring of a gluing to its second piece. -/
def resRight (h : IsGluing W₁ W₂ X j₁ j₂) (c : LocallyConstant X.carrier κ) :
    LocallyConstant W₂.carrier κ :=
  c.comap ⟨j₂, h.continuous_right⟩

/-- On the incoming end, a colouring of a gluing restricts as its restriction to the first
piece does. -/
theorem resIn_resLeft (h : IsGluing W₁ W₂ X j₁ j₂) (c : LocallyConstant X.carrier κ) :
    resIn W₁ (h.resLeft c) = resIn X c := by
  ext x
  exact congrArg c (h.inCollar_zero x)

/-- On the outgoing end, a colouring of a gluing restricts as its restriction to the second
piece does. -/
theorem resOut_resRight (h : IsGluing W₁ W₂ X j₁ j₂) (c : LocallyConstant X.carrier κ) :
    resOut W₂ (h.resRight c) = resOut X c := by
  ext z
  exact congrArg c (h.outCollar_zero z)

/-- The restrictions of a colouring of a gluing to the two pieces agree on the seam. -/
theorem resOut_resLeft (h : IsGluing W₁ W₂ X j₁ j₂) (c : LocallyConstant X.carrier κ) :
    resOut W₁ (h.resLeft c) = resIn W₂ (h.resRight c) := by
  ext y
  exact congrArg c (h.seam y)

/-- A colouring of a gluing is determined by its restrictions to the two pieces. -/
theorem res_injective (h : IsGluing W₁ W₂ X j₁ j₂) {c c' : LocallyConstant X.carrier κ}
    (h₁ : h.resLeft c = h.resLeft c') (h₂ : h.resRight c = h.resRight c') : c = c' := by
  ext x
  have hx : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
  rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact LocallyConstant.congr_fun h₁ w
  · exact LocallyConstant.congr_fun h₂ w

/-- Two colourings of the pieces of a gluing which agree on the seam are the restrictions of a
colouring of the gluing. -/
theorem exists_res (h : IsGluing W₁ W₂ X j₁ j₂) (c₁ : LocallyConstant W₁.carrier κ)
    (c₂ : LocallyConstant W₂.carrier κ) (hc : resOut W₁ c₁ = resIn W₂ c₂) :
    ∃ c : LocallyConstant X.carrier κ, h.resLeft c = c₁ ∧ h.resRight c = c₂ := by
  have hf : ∀ y, c₁ (W₁.outCollar (halfLineMk 0, y)) = c₂ (W₂.inCollar (halfLineMk 0, y)) :=
    fun y => LocallyConstant.congr_fun hc y
  let _ : TopologicalSpace κ := ⊥
  have _ : DiscreteTopology κ := ⟨rfl⟩
  refine ⟨⟨h.desc c₁ c₂, (IsLocallyConstant.iff_continuous _).2
    (h.continuous_desc hf c₁.continuous c₂.continuous)⟩, ?_, ?_⟩
  · ext w
    exact h.desc_left c₁ c₂ w
  · ext w
    exact h.desc_right hf w

/-- The colouring map of a gluing is the composite of the colouring maps of the two pieces. -/
theorem colourMap_comp {k : Type*} [CommSemiring k] [Finite κ] (h : IsGluing W₁ W₂ X j₁ j₂) :
    colourMap k κ W₂ ∘ₗ colourMap k κ W₁ = colourMap k κ X := by
  unfold colourMap
  rw [LinearMap.spanMap_comp (resIn W₁) (resOut W₁) (resIn W₂) (resOut W₂) h.resLeft h.resRight
    h.resOut_resLeft (fun _ _ h₁ h₂ => h.res_injective h₁ h₂) h.exists_res]
  congr 1
  · funext c
    exact h.resIn_resLeft c
  · funext c
    exact h.resOut_resRight c

end IsGluing

namespace Colouring

/-- The colourings of a disjoint union of closed manifolds are the pairs of colourings of the
summands. -/
def sumEquiv (κ : Type*) (M M' : ClosedOrientedManifold m) :
    LocallyConstant (M.sum M').carrier κ ≃
      LocallyConstant M.carrier κ × LocallyConstant M'.carrier κ :=
  LocallyConstant.sumEquiv M.carrier M'.carrier κ

/-- The comparison map of the colouring theory for a disjoint union: a tensor `f ⊗ g` of
functions on the colourings of `M` and of `M'` goes to the function
`c ↦ f (c|M) * g (c|M')` on the colourings of `M ⊔ M'`. -/
def tensorMap (k : Type*) [CommSemiring k] (κ : Type*) (M M' : ClosedOrientedManifold m) :
    (LocallyConstant M.carrier κ → k) ⊗[k] (LocallyConstant M'.carrier κ → k) →ₗ[k]
      (LocallyConstant (M.sum M').carrier κ → k) :=
  LinearMap.funLeft k k (sumEquiv κ M M') ∘ₗ LinearMap.funTensor k _ _

variable {k : Type*} [CommSemiring k]

@[simp]
theorem tensorMap_tmul (f : LocallyConstant M.carrier κ → k)
    (g : LocallyConstant M'.carrier κ → k) (c : LocallyConstant (M.sum M').carrier κ) :
    tensorMap k κ M M' (f ⊗ₜ g) c = f (sumEquiv κ M M' c).1 * g (sumEquiv κ M M' c).2 :=
  rfl

/-- The comparison map of the colouring theory is a bijection, for a finite set of colours. -/
theorem tensorMap_bijective [Finite κ] : Function.Bijective (tensorMap k κ M M') := by
  have h : Function.Bijective (LinearMap.funLeft k k (sumEquiv κ M M')) :=
    (LinearEquiv.funCongrLeft k k (sumEquiv κ M M')).bijective
  exact h.comp LinearMap.funTensor_bijective

/-- Restriction to the incoming end of a disjoint union of bordisms, in terms of the
summands. -/
theorem sumEquiv_resIn_sum (W : BordismB M N) (W' : BordismB M' N')
    (c : LocallyConstant (W.sum W').carrier κ) :
    sumEquiv κ M M' (resIn (W.sum W') c) =
      Prod.map (resIn W) (resIn W') (LocallyConstant.sumEquiv W.carrier W'.carrier κ c) :=
  rfl

/-- Restriction to the outgoing end of a disjoint union of bordisms, in terms of the
summands. -/
theorem sumEquiv_resOut_sum (W : BordismB M N) (W' : BordismB M' N')
    (c : LocallyConstant (W.sum W').carrier κ) :
    sumEquiv κ N N' (resOut (W.sum W') c) =
      Prod.map (resOut W) (resOut W') (LocallyConstant.sumEquiv W.carrier W'.carrier κ c) :=
  rfl

/-- The colouring map of a disjoint union of bordisms is the tensor product of the colouring
maps, under the comparison maps for the two ends. -/
theorem colourMap_sum [Finite κ] (W : BordismB M N) (W' : BordismB M' N') :
    colourMap k κ (W.sum W') ∘ₗ tensorMap k κ M M' =
      tensorMap k κ N N' ∘ₗ TensorProduct.map (colourMap k κ W) (colourMap k κ W') := by
  have key : colourMap k κ (W.sum W') =
      LinearMap.funLeft k k (sumEquiv κ N N') ∘ₗ
        LinearMap.spanMap k (Prod.map (resIn W) (resIn W')) (Prod.map (resOut W) (resOut W')) ∘ₗ
          LinearMap.funLeft k k (sumEquiv κ M M').symm := by
    have h₁ : colourMap k κ (W.sum W') =
        LinearMap.spanMap k ((sumEquiv κ M M').symm ∘ Prod.map (resIn W) (resIn W'))
          ((sumEquiv κ N N').symm ∘ Prod.map (resOut W) (resOut W')) := by
      let e : LocallyConstant (W.sum W').carrier κ ≃
          LocallyConstant W.carrier κ × LocallyConstant W'.carrier κ :=
        LocallyConstant.sumEquiv W.carrier W'.carrier κ
      unfold colourMap
      refine LinearMap.spanMap_congr e (fun c => ?_) (fun c => ?_)
      · exact (Equiv.symm_apply_eq _).2 (sumEquiv_resIn_sum W W' c).symm
      · exact (Equiv.symm_apply_eq _).2 (sumEquiv_resOut_sum W W' c).symm
    rw [h₁, LinearMap.spanMap_comp_right, LinearMap.spanMap_comp_left]
  have hfun : LinearMap.funLeft k k (sumEquiv κ M M').symm ∘ₗ tensorMap k κ M M' =
      LinearMap.funTensor k _ _ := by
    ext t c
    simp [tensorMap, LinearMap.funLeft_apply]
  rw [key, LinearMap.comp_assoc, LinearMap.comp_assoc, hfun, tensorMap, LinearMap.comp_assoc]
  unfold colourMap
  rw [LinearMap.funTensor_comp_map_spanMap]

end Colouring

namespace Colouring

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {κ : Type*}

/-- The linear map from functions on the colourings of `M` to functions on the colourings of
`N` given by a continuous map `g : M → N`: the image of `f` takes the value `f (ψ ∘ g)` at a
colouring `ψ` of `N`. -/
def pushforward (k : Type*) [CommSemiring k] (κ : Type*) (g : C(M.carrier, N.carrier)) :
    (LocallyConstant M.carrier κ → k) →ₗ[k] (LocallyConstant N.carrier κ → k) :=
  LinearMap.funLeft k k (LocallyConstant.comap g)

variable {k : Type*} [CommSemiring k]

@[simp]
theorem pushforward_apply (g : C(M.carrier, N.carrier)) (f : LocallyConstant M.carrier κ → k)
    (ψ : LocallyConstant N.carrier κ) : pushforward k κ g f ψ = f (ψ.comap g) :=
  rfl

/-- The pushforward along the identity is the identity. -/
theorem pushforward_id : pushforward k κ (ContinuousMap.id M.carrier) = LinearMap.id :=
  rfl

/-- The pushforward along a composite is the composite of the pushforwards. -/
theorem pushforward_comp {P : ClosedOrientedManifold m} (g : C(M.carrier, N.carrier))
    (g' : C(N.carrier, P.carrier)) :
    pushforward k κ (g'.comp g) = pushforward k κ g' ∘ₗ pushforward k κ g :=
  rfl

/-- Relabelling the outgoing end of a bordism along a diffeomorphism `g` composes its colouring
map with the pushforward along `g`. -/
theorem colourMap_relabelOut [Finite κ] (W : BordismB M N)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) (hg : N.orientation.Preserves N'.orientation g) :
    colourMap k κ (W.relabelOut g hg) =
      pushforward k κ ⟨g, g.continuous⟩ ∘ₗ colourMap k κ W := by
  have h := LinearMap.spanMap_comp_right (k := k) (resIn (κ := κ) W) (resOut W)
    (LocallyConstant.congrLeft g.toHomeomorph).symm
  exact h

/-- Relabelling the incoming end of a bordism along a diffeomorphism `f` composes the
pushforward along `f` with its colouring map. -/
theorem colourMap_relabelIn [Finite κ] (W : BordismB M N)
    (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) (hf : M'.orientation.Preserves M.orientation f) :
    colourMap k κ (W.relabelIn f hf) =
      colourMap k κ W ∘ₗ pushforward k κ ⟨f, f.continuous⟩ := by
  have h := LinearMap.spanMap_comp_left (k := k) (resIn (κ := κ) W) (resOut W)
    (LocallyConstant.comap ⟨f, f.continuous⟩)
  exact h

/-- A bordism from `M` to `M` which is homeomorphic to a product `T × M` with `T` connected, in
such a way that the feet of both collars sit over the identity of `M`, has the identity as
colouring map. -/
theorem colourMap_eq_id_of_homeomorph [Finite κ] {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (C : BordismB M M) (e : C.carrier ≃ₜ T × M.carrier)
    (hin : ∀ x, (e (C.inCollar (halfLineMk 0, x))).2 = x)
    (hout : ∀ x, (e (C.outCollar (halfLineMk 0, x))).2 = x) :
    colourMap k κ C = LinearMap.id := by
  have hconst : ∀ (c : LocallyConstant C.carrier κ) (w w' : C.carrier),
      (e w).2 = (e w').2 → c w = c w' := by
    intro c w w' hw
    have h1 : ∀ t t' : T, ∀ x : M.carrier, c (e.symm (t, x)) = c (e.symm (t', x)) := by
      intro t t' x
      have hlc : IsLocallyConstant fun s : T => c (e.symm (s, x)) :=
        c.isLocallyConstant.comp_continuous
          (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
      exact hlc.apply_eq_of_preconnectedSpace t t'
    have h2 := h1 (e w).1 (e w').1 (e w).2
    rw [Prod.mk.eta, e.symm_apply_apply] at h2
    rw [h2, hw, Prod.mk.eta, e.symm_apply_apply]
  have hio : ∀ c : LocallyConstant C.carrier κ, resIn C c = resOut C c := by
    intro c
    ext x
    exact hconst c _ _ ((hin x).trans (hout x).symm)
  have hbij : Function.Bijective (resOut (κ := κ) C) := by
    constructor
    · intro c c' h
      ext w
      have hw : ∀ d : LocallyConstant C.carrier κ,
          d w = d (C.outCollar (halfLineMk 0, (e w).2)) :=
        fun d => hconst d _ _ (hout _).symm
      rw [hw c, hw c']
      exact LocallyConstant.congr_fun h _
    · intro ψ
      refine ⟨ψ.comap ⟨fun w => (e w).2, continuous_snd.comp e.continuous⟩, ?_⟩
      ext x
      exact congrArg ψ (hout x)
  unfold colourMap
  rw [LinearMap.spanMap_eq_funLeft id hbij fun c => (hio c).symm]
  rfl

/-- A connected bordism has exactly one colouring for every colour. -/
def constEquiv (κ : Type*) (W : BordismB M N) [ConnectedSpace W.carrier] :
    κ ≃ LocallyConstant W.carrier κ where
  toFun a := LocallyConstant.const W.carrier a
  invFun c := c (Classical.arbitrary W.carrier)
  left_inv _ := rfl
  right_inv c := (c.eq_const _).symm

/-- The colouring map of a connected bordism is the map of the span of constant colourings:
the value at `ψ` of the image of `f` is the sum of the values of `f` at the constant
colourings of `M` of the colours `a` for which `ψ` is constant of colour `a`. -/
theorem colourMap_eq_spanMap_const [Finite κ] (W : BordismB M N) [ConnectedSpace W.carrier] :
    colourMap k κ W =
      LinearMap.spanMap k (fun a : κ => LocallyConstant.const M.carrier a)
        (fun a : κ => LocallyConstant.const N.carrier a) :=
  (LinearMap.spanMap_congr (constEquiv κ W) (fun _ => rfl) (fun _ => rfl)).symm

end Colouring

namespace Colouring

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {κ : Type*} {k : Type*} [CommSemiring k]

/-- Constant colourings of a nonempty manifold with distinct colours are distinct. -/
theorem const_injective (N : ClosedOrientedManifold m) [Nonempty N.carrier] :
    Function.Injective fun a : κ => LocallyConstant.const N.carrier a := by
  intro a b h
  exact LocallyConstant.congr_fun h (Classical.arbitrary N.carrier)

/-- The colouring map of a connected bordism with nonempty outgoing end, at a constant
colouring: the value of the image of `f` at the constant colouring of colour `a` is the value of
`f` at the constant colouring of colour `a`. -/
theorem colourMap_apply_const [Finite κ] (W : BordismB M N) [ConnectedSpace W.carrier]
    [Nonempty N.carrier] (f : LocallyConstant M.carrier κ → k) (a : κ) :
    colourMap k κ W f (LocallyConstant.const N.carrier a) =
      f (LocallyConstant.const M.carrier a) := by
  classical
  let _ := Fintype.ofFinite κ
  rw [colourMap_eq_spanMap_const, LinearMap.spanMap_apply, Finset.sum_eq_single a]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg fun h => hb (const_injective N h)]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The colouring map of a connected bordism with empty outgoing end: the value of the image of
`f` is the sum of the values of `f` at the constant colourings. -/
theorem colourMap_apply_of_isEmpty [Fintype κ] (W : BordismB M N) [ConnectedSpace W.carrier]
    [IsEmpty N.carrier] (f : LocallyConstant M.carrier κ → k)
    (ψ : LocallyConstant N.carrier κ) :
    colourMap k κ W f ψ = ∑ a : κ, f (LocallyConstant.const M.carrier a) := by
  classical
  rw [colourMap_eq_spanMap_const, LinearMap.spanMap_apply]
  refine Finset.sum_congr rfl fun a _ => if_pos ?_
  ext x
  exact isEmptyElim x

/-- The colouring map of a connected bordism with nonempty incoming end sends the indicator
function of the constant colouring of colour `a` to the indicator function of the constant
colouring of colour `a`. -/
theorem colourMap_single_const [Finite κ] [DecidableEq (LocallyConstant M.carrier κ)]
    [DecidableEq (LocallyConstant N.carrier κ)] (W : BordismB M N) [ConnectedSpace W.carrier]
    [Nonempty M.carrier] (a : κ) :
    colourMap k κ W (Pi.single (LocallyConstant.const M.carrier a) 1) =
      Pi.single (LocallyConstant.const N.carrier a) 1 := by
  classical
  let _ := Fintype.ofFinite κ
  funext ψ
  rw [colourMap_eq_spanMap_const, LinearMap.spanMap_apply, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne fun h => hb (const_injective M h), ite_self]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The comparison map of the colouring theory sends the tensor of two indicator functions to
the indicator function of the colouring of the disjoint union with the given restrictions. -/
theorem tensorMap_single [DecidableEq (LocallyConstant M.carrier κ)]
    [DecidableEq (LocallyConstant M'.carrier κ)]
    [DecidableEq (LocallyConstant (M.sum M').carrier κ)] (c : LocallyConstant M.carrier κ)
    (c' : LocallyConstant M'.carrier κ) :
    tensorMap k κ M M' ((Pi.single c 1 : LocallyConstant M.carrier κ → k) ⊗ₜ
        (Pi.single c' 1 : LocallyConstant M'.carrier κ → k)) =
      Pi.single ((sumEquiv κ M M').symm (c, c')) 1 := by
  funext Ψ
  rw [tensorMap_tmul, Pi.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : Ψ = (sumEquiv κ M M').symm (c, c')
  · subst h
    rw [Equiv.apply_symm_apply, if_pos rfl, if_pos rfl, if_pos rfl, mul_one]
  · rw [if_neg h]
    by_cases h1 : (sumEquiv κ M M' Ψ).1 = c
    · have h2 : ¬ (sumEquiv κ M M' Ψ).2 = c' := by
        intro h2
        apply h
        rw [Equiv.eq_symm_apply]
        exact Prod.ext h1 h2
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The colouring of a disjoint union whose restrictions are constant of the same colour is
constant. -/
theorem sumEquiv_symm_const (M M' : ClosedOrientedManifold m) (a : κ) :
    (sumEquiv κ M M').symm
        (LocallyConstant.const M.carrier a, LocallyConstant.const M'.carrier a) =
      LocallyConstant.const (M.sum M').carrier a := by
  rw [Equiv.symm_apply_eq]
  rfl

end Colouring

namespace Colouring

variable {m : ℕ} (M M' M'' : ClosedOrientedManifold m) {κ : Type*}

/-- The empty manifold has exactly one colouring. -/
theorem exists_forall_eq_empty (m : ℕ) (κ : Type*) :
    ∃ c : LocallyConstant (ClosedOrientedManifold.empty m).carrier κ, ∀ c', c' = c := by
  refine ⟨⟨fun x => isEmptyElim x, fun _ => ?_⟩, fun c' => ?_⟩
  · convert isOpen_univ
    exact Set.eq_univ_of_forall fun x => isEmptyElim x
  · ext x
    exact isEmptyElim x

/-- The unit of the colouring theory: a scalar `r` goes to the function with value `r` on the
unique colouring of the empty manifold. -/
def unitMap (k : Type*) [CommSemiring k] (κ : Type*) (m : ℕ) :
    k →ₗ[k] (LocallyConstant (ClosedOrientedManifold.empty m).carrier κ → k) where
  toFun r := fun _ => r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k : Type*} [CommSemiring k]

@[simp]
theorem unitMap_apply (r : k)
    (c : LocallyConstant (ClosedOrientedManifold.empty m).carrier κ) :
    unitMap k κ m r c = r :=
  rfl

/-- The unit of the colouring theory is a bijection. -/
theorem unitMap_bijective : Function.Bijective (unitMap k κ m) := by
  obtain ⟨c₀, hc₀⟩ := exists_forall_eq_empty m κ
  refine ⟨fun r s h => congrFun h c₀, fun f => ⟨f c₀, ?_⟩⟩
  funext c
  rw [hc₀ c]
  rfl

/-- The comparison maps of the colouring theory are compatible with the associativity
diffeomorphism `(M ⊔ M') ⊔ M'' ≃ M ⊔ (M' ⊔ M'')`. -/
theorem pushforward_sumAssoc_comp_tensorMap :
    pushforward k κ ⟨ClosedOrientedManifold.sumAssoc M M' M'',
        (ClosedOrientedManifold.sumAssoc M M' M'').continuous⟩ ∘ₗ
      tensorMap k κ (M.sum M') M'' ∘ₗ (tensorMap k κ M M').rTensor _ =
    tensorMap k κ M (M'.sum M'') ∘ₗ (tensorMap k κ M' M'').lTensor _ ∘ₗ
      (TensorProduct.assoc k _ _ _).toLinearMap := by
  refine TensorProduct.ext_threefold fun f g h => ?_
  funext c
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, pushforward_apply, tensorMap_tmul, mul_assoc]
  rfl

/-- The comparison maps of the colouring theory are compatible with the commutativity
diffeomorphism `M ⊔ M' ≃ M' ⊔ M`. -/
theorem pushforward_sumComm_comp_tensorMap :
    pushforward k κ ⟨ClosedOrientedManifold.sumComm M M',
        (ClosedOrientedManifold.sumComm M M').continuous⟩ ∘ₗ tensorMap k κ M M' =
      tensorMap k κ M' M ∘ₗ (TensorProduct.comm k _ _).toLinearMap := by
  refine TensorProduct.ext' fun f g => ?_
  funext c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    pushforward_apply, tensorMap_tmul]
  rw [mul_comm]
  rfl

/-- The comparison and unit maps of the colouring theory are compatible with the left unit
diffeomorphism `∅ ⊔ M ≃ M`. -/
theorem pushforward_emptySum_comp_tensorMap :
    pushforward k κ ⟨ClosedOrientedManifold.emptySum M,
        (ClosedOrientedManifold.emptySum M).continuous⟩ ∘ₗ
      tensorMap k κ (ClosedOrientedManifold.empty m) M ∘ₗ (unitMap k κ m).rTensor _ =
    (TensorProduct.lid k (LocallyConstant M.carrier κ → k)).toLinearMap := by
  refine TensorProduct.ext' fun r f => ?_
  funext c
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, pushforward_apply, tensorMap_tmul, unitMap_apply, Pi.smul_apply,
    smul_eq_mul]
  rfl

/-- The comparison and unit maps of the colouring theory are compatible with the right unit
diffeomorphism `M ⊔ ∅ ≃ M`. -/
theorem pushforward_sumEmpty_comp_tensorMap :
    pushforward k κ ⟨ClosedOrientedManifold.sumEmpty M,
        (ClosedOrientedManifold.sumEmpty M).continuous⟩ ∘ₗ
      tensorMap k κ M (ClosedOrientedManifold.empty m) ∘ₗ (unitMap k κ m).lTensor _ =
    (TensorProduct.rid k (LocallyConstant M.carrier κ → k)).toLinearMap := by
  refine TensorProduct.ext' fun f r => ?_
  funext c
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, pushforward_apply, tensorMap_tmul, unitMap_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [mul_comm]
  rfl

end Colouring

namespace Colouring

variable {m : ℕ} {M N : ClosedOrientedManifold m} {κ : Type*} [Finite κ] {k : Type*}
  [CommSemiring k]

/-- The colouring map of a cylinder is the identity. -/
theorem colourMap_cylinder (M : ClosedOrientedManifold m) :
    colourMap k κ (cylinder M) = LinearMap.id :=
  colourMap_eq_id_of_homeomorph (cylinder M) (cylinderDiffeomorph M).toHomeomorph
    (fun _ => rfl) (fun _ => rfl)

/-- The colouring map of the mapping cylinder of a diffeomorphism `g` is the pushforward
along `g`. -/
theorem colourMap_ofDiffeo (g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hg : M.orientation.Preserves N.orientation g) :
    colourMap k κ (ofDiffeo g hg) = pushforward k κ ⟨g, g.continuous⟩ := by
  unfold ofDiffeo
  rw [colourMap_relabelOut, colourMap_cylinder, LinearMap.comp_id]

end Colouring

end BordismB

end

end

section

/-
The colouring theory: a topological quantum field theory in every dimension.
-/

/-!
# The colouring theory

Fix a finite set `κ` of colours and a commutative ring `k`.  A colouring of a manifold is a
locally constant function to `κ`, that is a choice of colour for every connected component.
The colouring theory `BordismB.colouringTQFT k κ m` is the topological quantum field theory on
bordisms between closed oriented `m`-manifolds with

* `Z(M)` the module of `k`-valued functions on the colourings of `M`, free of rank
  `|κ| ^ (number of components of M)`;
* `Z(W)`, for a bordism `W : M → N`, the map which sends a function `f` to the function whose
  value at a colouring `ψ` of `N` is the sum of `f (c|M)` over the colourings `c` of `W` which
  restrict to `ψ` on `N`.

It is not the trivial theory: a closed connected bordism acts on `Z(∅) = k` as multiplication
by the number of colours.  In dimension two `Z(S¹)` is the algebra of functions on `κ`.

## Main definitions

* `BordismB.Colouring.functor k κ m`: the functor.
* `BordismB.colouringTQFT k κ m`: the functor with its symmetric monoidal structure.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

namespace Colouring

variable (k : Type u) [CommRing k] (κ : Type) [Finite κ]

/-- The functor of the colouring theory: a closed manifold goes to the module of functions on
its colourings, and the class of a bordism to its colouring map. -/
def functor (m : ℕ) : ClosedOrientedManifold m ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k (LocallyConstant M.carrier κ → k)
  map {M N} f := Quotient.lift (fun W : BordismB M N => ModuleCat.ofHom (colourMap k κ W))
    (fun _ _ h => congrArg ModuleCat.ofHom (colourMap_eq_of_equiv h)) f
  map_id M := by
    change ModuleCat.ofHom (colourMap k κ (cylinder M)) = _
    rw [colourMap_cylinder]
    rfl
  map_comp {M N P} f g := by
    obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
    obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
    obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W₁ W₂
    have hX : ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P) : M ⟶ P) = (Hom.mk X : M ⟶ P) :=
      Hom.mk_comp_mk_eq_of_isGluing h
    rw [hX]
    change ModuleCat.ofHom (colourMap k κ X) =
      ModuleCat.ofHom (colourMap k κ W₁) ≫ ModuleCat.ofHom (colourMap k κ W₂)
    rw [← h.colourMap_comp]
    rfl

/-- The functor of the colouring theory sends the class of a bordism to its colouring map. -/
theorem functor_map_mk (W : BordismB M N) :
    (functor k κ m).map (Hom.mk W) = ModuleCat.ofHom (colourMap k κ W) :=
  rfl

/-- The unit comparison of the colouring theory: scalars are the functions on the one
colouring of the empty manifold. -/
def εIso (m : ℕ) : 𝟙_ (ModuleCat.{u} k) ≅ (functor k κ m).obj (𝟙_ (ClosedOrientedManifold m)) :=
  (LinearEquiv.ofBijective (unitMap k κ m) unitMap_bijective).toModuleIso

/-- The tensor comparison of the colouring theory: a tensor `f ⊗ g` of functions on the
colourings of `M` and of `N` is the function `c ↦ f (c|M) * g (c|N)` on the colourings of the
disjoint union. -/
def μIso (M N : ClosedOrientedManifold m) :
    (functor k κ m).obj M ⊗ (functor k κ m).obj N ≅ (functor k κ m).obj (M ⊗ N) :=
  (LinearEquiv.ofBijective (tensorMap k κ M N) tensorMap_bijective).toModuleIso

/-- The unit comparison of the colouring theory is the map `unitMap`. -/
theorem εIso_hom (m : ℕ) : (εIso k κ m).hom = ModuleCat.ofHom (unitMap k κ m) :=
  rfl

/-- The tensor comparison of the colouring theory is the map `tensorMap`. -/
theorem μIso_hom (M N : ClosedOrientedManifold m) :
    (μIso k κ M N).hom = ModuleCat.ofHom (tensorMap k κ M N) :=
  rfl

/-- The monoidal structure of the colouring theory. -/
def core (m : ℕ) : (functor k κ m).CoreMonoidal where
  εIso := εIso k κ m
  μIso M N := μIso k κ M N
  μIso_hom_natural_left {M N} f X := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    change (functor k κ m).map (Hom.mk W) ▷ _ ≫ _ =
      _ ≫ (functor k κ m).map (Hom.mk (W.sum (cylinder X)))
    rw [functor_map_mk, functor_map_mk, μIso_hom, μIso_hom]
    refine ModuleCat.hom_ext ?_
    have h := colourMap_sum (k := k) (κ := κ) W (cylinder X)
    rw [colourMap_cylinder] at h
    exact h.symm
  μIso_hom_natural_right {M N} X f := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    change _ ◁ (functor k κ m).map (Hom.mk W) ≫ _ =
      _ ≫ (functor k κ m).map (Hom.mk ((cylinder X).sum W))
    rw [functor_map_mk, functor_map_mk, μIso_hom, μIso_hom]
    refine ModuleCat.hom_ext ?_
    have h := colourMap_sum (k := k) (κ := κ) (cylinder X) W
    rw [colourMap_cylinder] at h
    exact h.symm
  associativity M N P := by
    change _ ≫ _ ≫ (functor k κ m).map (Hom.mk (ofDiffeo (ClosedOrientedManifold.sumAssoc M N P)
      (ClosedOrientedManifold.preserves_sumAssoc M N P))) = _
    rw [functor_map_mk, colourMap_ofDiffeo, μIso_hom, μIso_hom, μIso_hom, μIso_hom]
    refine ModuleCat.hom_ext ?_
    exact pushforward_sumAssoc_comp_tensorMap M N P
  left_unitality M := by
    change _ = _ ≫ _ ≫ (functor k κ m).map (Hom.mk (ofDiffeo (ClosedOrientedManifold.emptySum M)
      (ClosedOrientedManifold.preserves_emptySum M)))
    rw [functor_map_mk, colourMap_ofDiffeo, μIso_hom, εIso_hom]
    refine ModuleCat.hom_ext ?_
    exact (pushforward_emptySum_comp_tensorMap M).symm
  right_unitality M := by
    change _ = _ ≫ _ ≫ (functor k κ m).map (Hom.mk (ofDiffeo (ClosedOrientedManifold.sumEmpty M)
      (ClosedOrientedManifold.preserves_sumEmpty M)))
    rw [functor_map_mk, colourMap_ofDiffeo, μIso_hom, εIso_hom]
    refine ModuleCat.hom_ext ?_
    exact (pushforward_sumEmpty_comp_tensorMap M).symm

end Colouring

open Colouring in
/-- The colouring theory with colours `κ` over `k`, a topological quantum field theory on
bordisms between closed oriented `m`-manifolds: a manifold goes to the functions on its
colourings, a bordism `W : M → N` to the map `f ↦ (ψ ↦ ∑ f (c|M))`, the sum over the
colourings `c` of `W` which restrict to `ψ` on `N`; functions on the colourings of a disjoint
union are tensors of functions on the colourings of the pieces. -/
def colouringTQFT (k : Type u) [CommRing k] (κ : Type) [Finite κ] (m : ℕ) :
    TQFT m (ModuleCat.{u} k) :=
  .ofBraided (functor k κ m)
    { (core k κ m).toMonoidal with
      braided := fun M N => by
        change (μIso k κ M N).hom ≫ (functor k κ m).map (Hom.mk (ofDiffeo
          (ClosedOrientedManifold.sumComm M N) (ClosedOrientedManifold.preserves_sumComm M N))) = _ ≫ (μIso k κ N M).hom
        rw [functor_map_mk, colourMap_ofDiffeo, μIso_hom, μIso_hom]
        refine ModuleCat.hom_ext ?_
        exact pushforward_sumComm_comp_tensorMap M N }

open Colouring in
/-- The comparison of the colouring theory from its value on the empty manifold to the ground
ring is the inverse of its unit isomorphism. -/
theorem η_colouringTQFT (k : Type u) [CommRing k] (κ : Type) [Finite κ] (m : ℕ) :
    Functor.OplaxMonoidal.η (colouringTQFT k κ m).toFunctor = (εIso k κ m).inv :=
  TQFT.η_ofBraided _ _

open Colouring in
/-- The comparison of the colouring theory from its value on a disjoint union to the tensor
product of its values is the inverse of its tensor isomorphism. -/
theorem δ_colouringTQFT (k : Type u) [CommRing k] (κ : Type) [Finite κ]
    (M N : ClosedOrientedManifold m) :
    Functor.OplaxMonoidal.δ (colouringTQFT k κ m).toFunctor M N = (μIso k κ M N).inv :=
  TQFT.δ_ofBraided _ _ _ _

end BordismB

end

end
