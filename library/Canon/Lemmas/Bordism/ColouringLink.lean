/-
The colouring theory with framed links: a link restricts the colours of the components of the
bordism that it meets.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.Colouring
import Canon.Skein.Framing

/-!
# Colourings with a constraint along a subset

Fix a type `κ` of colours and a set `A` of allowed colours.  For a bordism `W : M → N` and a
subset `T` of `W`, the colourings of `W` whose colours at the points of `T` lie in `A` form a
span `Col M ← Col_A (W, T) → Col N`, and `BordismB.Colouring.constrainedMap k κ A W T` is the
linear map of this span.  For the empty subset it is the colouring map of `W`.  These maps are
compatible with homeomorphisms, with gluings and with disjoint unions, so that the colouring
theory on extended surfaces becomes a theory with framed links
(`BordismB.Colouring.linkTQFT κ A`), in which a framed link allows only the colours of `A` on the
components of the bordism that it meets.

* For `A = Set.univ` the links are not seen; for `A = ∅` every non-empty link gives the zero
  map.
* On a connected bordism with a non-empty subset `T` the constrained colourings are the constant
  colourings with a colour of `A` (`BordismB.Colouring.constrainedConstEquiv`).
* Two framings of one link give the same map
  (`BordismB.Colouring.constrainedMap_eq_of_isFramingOf`): the theory does not see the framing.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set Function Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m} {κ : Type*}

namespace Colouring

/-- The colourings of the bordism `W` whose colours at the points of `T` lie in `A`. -/
abbrev Constrained (A : Set κ) (W : BordismB M N) (T : Set W.carrier) : Type _ :=
  {c : LocallyConstant W.carrier κ // ∀ x ∈ T, c x ∈ A}

/-- The linear map attached to a bordism `W : M → N` with a subset `T` by the colourings whose
colours on `T` lie in `A`: a function `f` on the colourings of `M` goes to the function on the
colourings of `N` whose value at `ψ` is the sum of `f (c|M)` over the colourings `c` of `W` with
`c|N = ψ` and with colours in `A` at the points of `T`. -/
def constrainedMap (k : Type*) [CommSemiring k] (κ : Type*) [Finite κ] (A : Set κ)
    (W : BordismB M N) (T : Set W.carrier) :
    (LocallyConstant M.carrier κ → k) →ₗ[k] (LocallyConstant N.carrier κ → k) :=
  LinearMap.spanMap k (fun c : Constrained A W T => resIn W c.1)
    (fun c : Constrained A W T => resOut W c.1)

variable {k : Type*} [CommSemiring k] [Finite κ] (A : Set κ)

/-- Without a constraint the map is the colouring map of the bordism. -/
theorem constrainedMap_empty (W : BordismB M N) :
    constrainedMap k κ A W ∅ = colourMap k κ W :=
  LinearMap.spanMap_congr
    (Equiv.subtypeUnivEquiv fun (_ : LocallyConstant W.carrier κ) x hx =>
      absurd hx (Set.notMem_empty x))
    (fun _ => rfl) (fun _ => rfl)

/-- Subsets that constrain the same colourings give the same map. -/
theorem constrainedMap_congr_set (W : BordismB M N) {T T' : Set W.carrier}
    (h : ∀ c : LocallyConstant W.carrier κ, (∀ x ∈ T, c x ∈ A) ↔ ∀ x ∈ T', c x ∈ A) :
    constrainedMap k κ A W T = constrainedMap k κ A W T' :=
  LinearMap.spanMap_congr (Equiv.subtypeEquivRight h) (fun _ => rfl) (fun _ => rfl)

/-- A homeomorphism of bordisms which is the identity on the two ends and carries the subset
`T` onto `T'` does not change the map. -/
theorem constrainedMap_eq_of_homeomorph {W W' : BordismB M N} (ψ : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x : M.carrier, ψ (W.inCollar (halfLineMk 0, x)) = W'.inCollar (halfLineMk 0, x))
    (hout : ∀ y : N.carrier, ψ (W.outCollar (halfLineMk 0, y)) = W'.outCollar (halfLineMk 0, y))
    {T : Set W.carrier} {T' : Set W'.carrier} (hT : T' = ψ '' T) :
    constrainedMap k κ A W T = constrainedMap k κ A W' T' := by
  subst hT
  have hA : ∀ c : LocallyConstant W.carrier κ,
      (∀ x ∈ T, c x ∈ A) ↔ ∀ x' ∈ ψ '' T, LocallyConstant.congrLeft ψ c x' ∈ A := by
    intro c
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      change c (ψ.symm (ψ x)) ∈ A
      rw [ψ.symm_apply_apply]
      exact h x hx
    · intro h x hx
      have h' : c (ψ.symm (ψ x)) ∈ A := h (ψ x) ⟨x, hx, rfl⟩
      rwa [ψ.symm_apply_apply] at h'
  refine LinearMap.spanMap_congr ((LocallyConstant.congrLeft ψ).subtypeEquiv hA)
    (fun c => ?_) (fun c => ?_)
  · ext x
    change c.1 (ψ.symm (W'.inCollar (halfLineMk 0, x))) = _
    rw [← hin x]
    exact congrArg c.1 (ψ.symm_apply_apply _)
  · ext y
    change c.1 (ψ.symm (W'.outCollar (halfLineMk 0, y))) = _
    rw [← hout y]
    exact congrArg c.1 (ψ.symm_apply_apply _)

/-- The map of a disjoint union of two bordisms with subsets is the tensor product of the two
maps, under the comparison maps for the two ends. -/
theorem constrainedMap_sum (W : BordismB M N) (W' : BordismB M' N') (T : Set W.carrier)
    (T' : Set W'.carrier) :
    constrainedMap k κ A (W.sum W') (Sum.inl '' T ∪ Sum.inr '' T') ∘ₗ tensorMap k κ M M' =
      tensorMap k κ N N' ∘ₗ
        TensorProduct.map (constrainedMap k κ A W T) (constrainedMap k κ A W' T') := by
  let e : Constrained A (W.sum W') (Sum.inl '' T ∪ Sum.inr '' T') ≃
      Constrained A W T × Constrained A W' T' :=
    { toFun := fun c =>
        (⟨(LocallyConstant.sumEquiv W.carrier W'.carrier κ c.1).1,
            fun x hx => c.2 (Sum.inl x) (Or.inl ⟨x, hx, rfl⟩)⟩,
          ⟨(LocallyConstant.sumEquiv W.carrier W'.carrier κ c.1).2,
            fun x hx => c.2 (Sum.inr x) (Or.inr ⟨x, hx, rfl⟩)⟩)
      invFun := fun p =>
        ⟨(LocallyConstant.sumEquiv W.carrier W'.carrier κ).symm (p.1.1, p.2.1), by
          rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
          · exact p.1.2 x hx
          · exact p.2.2 x hx⟩
      left_inv := fun c => Subtype.ext ((LocallyConstant.sumEquiv _ _ κ).symm_apply_apply c.1)
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact congrArg Prod.fst
            ((LocallyConstant.sumEquiv W.carrier W'.carrier κ).apply_symm_apply (p.1.1, p.2.1))
        · exact congrArg Prod.snd
            ((LocallyConstant.sumEquiv W.carrier W'.carrier κ).apply_symm_apply (p.1.1, p.2.1)) }
  have key : constrainedMap k κ A (W.sum W') (Sum.inl '' T ∪ Sum.inr '' T') =
      LinearMap.funLeft k k (sumEquiv κ N N') ∘ₗ
        LinearMap.spanMap k
          (Prod.map (fun c : Constrained A W T => resIn W c.1)
            (fun c : Constrained A W' T' => resIn W' c.1))
          (Prod.map (fun c : Constrained A W T => resOut W c.1)
            (fun c : Constrained A W' T' => resOut W' c.1)) ∘ₗ
          LinearMap.funLeft k k (sumEquiv κ M M').symm := by
    have h₁ : constrainedMap k κ A (W.sum W') (Sum.inl '' T ∪ Sum.inr '' T') =
        LinearMap.spanMap k
          ((sumEquiv κ M M').symm ∘ Prod.map (fun c : Constrained A W T => resIn W c.1)
            (fun c : Constrained A W' T' => resIn W' c.1))
          ((sumEquiv κ N N').symm ∘ Prod.map (fun c : Constrained A W T => resOut W c.1)
            (fun c : Constrained A W' T' => resOut W' c.1)) := by
      unfold constrainedMap
      refine LinearMap.spanMap_congr e (fun c => ?_) (fun c => ?_)
      · exact (Equiv.symm_apply_eq _).2 (sumEquiv_resIn_sum W W' c.1).symm
      · exact (Equiv.symm_apply_eq _).2 (sumEquiv_resOut_sum W W' c.1).symm
    rw [h₁, LinearMap.spanMap_comp_right, LinearMap.spanMap_comp_left]
  have hfun : LinearMap.funLeft k k (sumEquiv κ M M').symm ∘ₗ tensorMap k κ M M' =
      LinearMap.funTensor k _ _ := by
    ext t c
    simp [tensorMap, LinearMap.funLeft_apply]
  rw [key, LinearMap.comp_assoc, LinearMap.comp_assoc, hfun, tensorMap, LinearMap.comp_assoc]
  unfold constrainedMap
  rw [LinearMap.funTensor_comp_map_spanMap]

/-- On a connected bordism with a non-empty subset `T`, the colourings with colours in `A` on
`T` are the constant colourings with a colour of `A`. -/
def constrainedConstEquiv (W : BordismB M N) [ConnectedSpace W.carrier] {T : Set W.carrier}
    (hT : T.Nonempty) : A ≃ Constrained A W T where
  toFun a := ⟨LocallyConstant.const W.carrier a, fun _ _ => a.2⟩
  invFun c := ⟨c.1 hT.some, c.2 _ hT.some_mem⟩
  left_inv _ := rfl
  right_inv c := Subtype.ext (c.1.eq_const _).symm

/-- The map of a connected bordism with a non-empty subset is the map of the span of the
constant colourings with a colour of `A`. -/
theorem constrainedMap_eq_spanMap_const (W : BordismB M N) [ConnectedSpace W.carrier]
    {T : Set W.carrier} (hT : T.Nonempty) :
    constrainedMap k κ A W T =
      LinearMap.spanMap k (fun a : A => LocallyConstant.const M.carrier (a : κ))
        (fun a : A => LocallyConstant.const N.carrier (a : κ)) :=
  (LinearMap.spanMap_congr (constrainedConstEquiv A W hT) (fun _ => rfl) (fun _ => rfl)).symm

/-- The map of a connected bordism with empty outgoing end and a non-empty subset: the value of
the image of `f` is the sum of the values of `f` at the constant colourings with a colour of
`A`. -/
theorem constrainedMap_apply_of_isEmpty [Fintype A] (W : BordismB M N)
    [ConnectedSpace W.carrier] [IsEmpty N.carrier] {T : Set W.carrier} (hT : T.Nonempty)
    (f : LocallyConstant M.carrier κ → k) (ψ : LocallyConstant N.carrier κ) :
    constrainedMap k κ A W T f ψ = ∑ a : A, f (LocallyConstant.const M.carrier (a : κ)) := by
  classical
  rw [constrainedMap_eq_spanMap_const A W hT, LinearMap.spanMap_apply]
  refine Finset.sum_congr rfl fun a _ => if_pos ?_
  ext x
  exact isEmptyElim x

/-- Two framings of one link constrain the same colourings, so they give the same map: a
colouring is constant on every band, and every band contains its core. -/
theorem constrainedMap_eq_of_isFramingOf (W : BordismB M N)
    {L L' : Skein.FramedLink (𝓡∂ (m + 1)) W.carrier} {K : Set W.carrier}
    (h : L.IsFramingOf K) (h' : L'.IsFramingOf K) :
    constrainedMap k κ A W (L : Set W.carrier) = constrainedMap k κ A W (L' : Set W.carrier) := by
  have key : ∀ {Λ : Skein.FramedLink (𝓡∂ (m + 1)) W.carrier}, Λ.IsFramingOf K →
      ∀ c : LocallyConstant W.carrier κ,
        (∀ x ∈ (Λ : Set W.carrier), c x ∈ A) ↔ ∀ x ∈ K, c x ∈ A := by
    rintro Λ ⟨-, -, n, b, hb, hΛ, rfl⟩ c
    constructor
    · rintro hc _ ⟨i, s, rfl⟩
      refine hc _ ?_
      rw [hΛ]
      exact ⟨i, s, 0, by simp, rfl⟩
    · intro hc x hx
      rw [hΛ] at hx
      obtain ⟨i, s, t, -, rfl⟩ := hx
      have hcont : Continuous fun τ : ℝ => b i (s, τ) :=
        (hb.1 i).continuous.comp (continuous_const.prodMk continuous_id)
      have hpre : IsPreconnected (Set.range fun τ : ℝ => b i (s, τ)) :=
        isPreconnected_range hcont
      rw [c.apply_eq_of_isPreconnected hpre ⟨t, rfl⟩ ⟨0, rfl⟩]
      exact hc _ ⟨i, s, rfl⟩
  exact constrainedMap_congr_set A W fun c => (key h c).trans (key h' c).symm

end Colouring

namespace IsGluing

open Colouring

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The map of a gluing with the union of the subsets of the two pieces is the composite of the
maps of the pieces: a colouring of the gluing obeys the constraint exactly when its restrictions
to the two pieces do. -/
theorem constrainedMap_comp {k : Type*} [CommSemiring k] [Finite κ] (A : Set κ)
    (h : IsGluing W₁ W₂ X j₁ j₂) {T₁ : Set W₁.carrier} {T₂ : Set W₂.carrier} {T : Set X.carrier}
    (hT : T = j₁ '' T₁ ∪ j₂ '' T₂) :
    constrainedMap k κ A W₂ T₂ ∘ₗ constrainedMap k κ A W₁ T₁ = constrainedMap k κ A X T := by
  subst hT
  unfold constrainedMap
  rw [LinearMap.spanMap_comp (fun c : Constrained A W₁ T₁ => resIn W₁ c.1)
    (fun c : Constrained A W₁ T₁ => resOut W₁ c.1)
    (fun c : Constrained A W₂ T₂ => resIn W₂ c.1) (fun c : Constrained A W₂ T₂ => resOut W₂ c.1)
    (fun c : Constrained A X (j₁ '' T₁ ∪ j₂ '' T₂) =>
      (⟨h.resLeft c.1, fun x hx => c.2 (j₁ x) (Or.inl ⟨x, hx, rfl⟩)⟩ : Constrained A W₁ T₁))
    (fun c : Constrained A X (j₁ '' T₁ ∪ j₂ '' T₂) =>
      (⟨h.resRight c.1, fun x hx => c.2 (j₂ x) (Or.inr ⟨x, hx, rfl⟩)⟩ : Constrained A W₂ T₂))
    (fun c => h.resOut_resLeft c.1)
    (fun c c' h₁ h₂ => Subtype.ext
      (h.res_injective (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)))
    (fun c₁ c₂ hc => by
      obtain ⟨c, hc₁, hc₂⟩ := h.exists_res c₁.1 c₂.1 hc
      refine ⟨⟨c, ?_⟩, Subtype.ext hc₁, Subtype.ext hc₂⟩
      rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hw' := c₁.2 w hw
        rw [← hc₁] at hw'
        exact hw'
      · have hw' := c₂.2 w hw
        rw [← hc₂] at hw'
        exact hw')]
  congr 1
  · funext c
    exact h.resIn_resLeft c.1
  · funext c
    exact h.resOut_resRight c.1

end IsGluing

namespace Colouring

variable (κ : Type) [Finite κ] (A : Set κ)

/-- The colouring theory with framed links, for a set `A` of allowed colours: the colouring
theory on extended surfaces, in which an extended bordism with a framed link has the map of the
colourings whose colours at the points of the link lie in `A`.  A framed link thus allows only
the colours of `A` on the components of the bordism that it meets. -/
def linkTQFT : ExtendedLinkTQFT fun S => LocallyConstant S.surface.carrier κ → ℂ where
  toExtendedTQFTB := extendedTQFT κ
  linkMap W L := constrainedMap ℂ κ A W.toBordismB (L : Set W.toBordismB.carrier)
  linkMap_empty W := by
    rw [Skein.FramedLink.coe_empty]
    exact constrainedMap_empty A W.toBordismB
  linkMap_congr W W' L L' ψ _ hin hout _ hL := by
    obtain ⟨ε, hε, hin⟩ := hin
    obtain ⟨ε', hε', hout⟩ := hout
    exact constrainedMap_eq_of_homeomorph A ψ.toHomeomorph
      (fun x => hin _ (by simpa [halfLineMk_val_zero] using hε))
      (fun y => hout _ (by simpa [halfLineMk_val_zero] using hε')) hL
  linkMap_gluing _ _ _ _ _ _ _ _ h hL := (h.1.constrainedMap_comp A hL).symm
  linkMap_sum W L W' L' L'' hL'' x y := by
    rw [hL'']
    exact LinearMap.congr_fun
      (constrainedMap_sum A W.toBordismB W'.toBordismB (L : Set W.toBordismB.carrier)
        (L' : Set W'.toBordismB.carrier)) (x ⊗ₜ[ℂ] y)

/-- The colouring theory with framed links restricts to the colouring theory. -/
theorem linkTQFT_toExtendedTQFTB : (linkTQFT κ A).toExtendedTQFTB = extendedTQFT κ :=
  rfl

/-- The map of an extended bordism with a framed link in the colouring theory with framed
links. -/
theorem linkTQFT_linkMap {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    (linkTQFT κ A).linkMap W L =
      constrainedMap ℂ κ A W.toBordismB (L : Set W.toBordismB.carrier) :=
  rfl

end Colouring

end BordismB
