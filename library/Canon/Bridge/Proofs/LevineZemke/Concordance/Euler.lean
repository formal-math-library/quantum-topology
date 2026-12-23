/-
The Euler characteristic of a concordance composed with tracks.
-/
import Canon.Bridge.Proofs.LevineZemke.Concordance
import Canon.Lemmas.Combinatorics.SaddleGraphPullback
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity

/-!
# The Euler characteristic of concordances between tracks

A concordance is made of annuli, so its Euler characteristic is zero, and stacking tracks on it
does not change this; a graph that labels it then pulls `1` back to `1`.

## Main results

* `Knot.LinkCobordism.IsConcordance.eulerCharacteristic_tracks`;
* `Knot.LinkCobordism.IsConcordance.pullback_one_tracks`.
-/

noncomputable section

open scoped Manifold Topology ContDiff ContinuousMap unitInterval
open Set Function

namespace Knot.LinkCobordism

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- A union of finitely many disjoint open sets of Euler characteristic zero has Euler
characteristic zero. -/
private theorem hasEulerChar_biUnion_zero {X : Type} [TopologicalSpace X] {ι : Type}
    {A : ι → Set X} (hA : ∀ i, IsOpen (A i)) (hd : Pairwise (Disjoint on A))
    (ha : ∀ i, Canon.HasEulerChar (A i) 0) (s : Finset ι) :
    Canon.HasEulerChar ↥(⋃ i ∈ s, A i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), A i) := (isEmpty_subtype _).2 (by simp)
    exact Canon.hasEulerChar_of_isEmpty
  | insert j s hj ih =>
    have h : ∀ T ⊆ ⋃ i ∈ insert j s, A i, Canon.HasEulerChar T 0 →
        Canon.HasEulerChar ↥((Subtype.val : ↥(⋃ i ∈ insert j s, A i) → X) ⁻¹' T) 0 :=
      fun T hT hχ => hχ.of_homeomorph ((Homeomorph.setCongr
        ((Subtype.image_preimage_val _ T).trans (inter_eq_right.2 hT)).symm).trans
          (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm)
    rw [← add_zero (0 : ℤ)]
    refine Canon.HasEulerChar.of_disjoint ((hA j).preimage continuous_subtype_val)
      ((isOpen_biUnion (s := (s : Set ι)) fun i _ => hA i).preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => ?_) (Disjoint.preimage _ ?_)
      (h _ (fun x hx => mem_iUnion₂.2 ⟨j, Finset.mem_insert_self j s, hx⟩) (ha j)) (h _ ?_ ih)
    · simpa using x.2
    · exact disjoint_iUnion₂_right.2 fun i hi => hd fun e => hj (e ▸ hi)
    · exact iUnion₂_subset fun i hi x hx => mem_iUnion₂.2 ⟨i, Finset.mem_insert_of_mem hi, hx⟩

/-- A concordance has Euler characteristic zero. -/
theorem IsConcordance.hasEulerChar {S : LinkCobordism L₀ L₁} (h : S.IsConcordance) :
    Canon.HasEulerChar S.surface 0 := by
  have hfin : Finite (ConnectedComponents S.surface) := by
    refine Finite.of_surjective (fun i => ConnectedComponents.mk
      (⟨_, S.bottom_mem_surface i 0⟩ : S.surface))
      (Surjective.forall ConnectedComponents.surjective_coe |>.2 fun p => ?_)
    obtain ⟨q, hq, h0⟩ := h.meetsBottom p
    obtain ⟨i, θ, hi⟩ := S.exists_eq_of_snd_eq_zero q.2 h0
    refine ⟨i, ConnectedComponents.coe_eq_coe.2
      ((connectedComponent_eq ?_).trans (connectedComponent_eq hq).symm)⟩
    have hc : Continuous fun θ => (⟨_, S.bottom_mem_surface i θ⟩ : S.surface) :=
      ((L₀.contDiff i).continuous.prodMk continuous_const).subtype_mk _
    exact (isPreconnected_range hc).subset_connectedComponent ⟨0, rfl⟩ ⟨θ, Subtype.ext hi.symm⟩
  have : T1Space (ConnectedComponents S.surface) := ⟨fun c => by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [← ConnectedComponents.isQuotientMap_coe.isClosed_preimage,
      connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent⟩
  have hI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have := Fintype.ofFinite (ConnectedComponents S.surface)
  refine (hasEulerChar_biUnion_zero
    (A := fun c : ConnectedComponents S.surface => ConnectedComponents.mk ⁻¹' {c})
    (fun c => (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe)
    (fun c d hcd => (disjoint_singleton.2 hcd).preimage _) ?_ Finset.univ).of_homeomorph
    ((Homeomorph.setCongr (by ext; simp)).trans (Homeomorph.Set.univ S.surface))
  refine Surjective.forall ConnectedComponents.surjective_coe |>.2 fun p => ?_
  obtain ⟨e⟩ := (h p p.2).1
  refine (Canon.hasEulerChar_circle.prod_contractible (Y := I)).of_homeomorph
    (e.symm.trans ((Homeomorph.setCongr (connectedComponentIn_eq_image p.2)).trans
      ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
        (Homeomorph.setCongr connectedComponents_preimage_singleton.symm))))

variable {m₀ m₁ : ℕ}
  {K₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
  {K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}
  {C : LinkCobordism L₀ L₁} {T₀ : LinkCobordism L₀ K₀} {T₁ : LinkCobordism L₁ K₁}
  {L₀' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {f₀ : Link.Isotopy L₀ L₀'} {f₁ : Link.Isotopy L₁ L₁'}

/-- **A concordance between tracks has Euler characteristic zero.** -/
theorem IsConcordance.eulerCharacteristic_tracks (hC : C.IsConcordance) (h₀ : T₀.IsTrackOf f₀)
    (h₁ : T₁.IsTrackOf f₁) :
    AlgebraicTopology.eulerCharacteristic (T₀.reverse.stack (C.stack T₁)).surface = 0 := by
  obtain ⟨e₁⟩ := C.nonempty_homotopyEquiv_stack_levels f₁.toFun f₁.contDiff_apply
    (fun t _ x => h₁.2 t x)
  -- seen backwards, the track below is on top
  obtain ⟨e₂⟩ := (C.stack T₁).reverse.nonempty_homotopyEquiv_stack_levels (S' := T₀) f₀.toFun
    f₀.contDiff_apply (fun t _ x => h₀.2 t x)
  have hrev : (T₀.reverse.stack (C.stack T₁)).reverse.IsotopicB
      ((C.stack T₁).reverse.stack T₀) := by
    simpa only [reverse_reverse] using isotopic_reverse_stack T₀.reverse (C.stack T₁)
  obtain ⟨e₃⟩ := hrev.nonempty_homeomorph_surface
  obtain ⟨e₄⟩ := (C.stack T₁).nonempty_homeomorph_reverse_surface
  obtain ⟨e₅⟩ := (T₀.reverse.stack (C.stack T₁)).nonempty_homeomorph_reverse_surface
  rw [AlgebraicTopology.eulerCharacteristic_eq_other]
  exact ((((hC.hasEulerChar.of_homotopyEquiv e₁).of_homeomorph e₄).of_homotopyEquiv
    e₂).of_homeomorph
    (e₅.trans e₃).symm).eulerCharacteristic_eq

/-- **A graph that labels a concordance between tracks, and has its Euler characteristic, pulls
`1` back to `1`.** -/
theorem IsConcordance.pullback_one_tracks (hC : C.IsConcordance) (h₀ : T₀.IsTrackOf f₀)
    (h₁ : T₁.IsTrackOf f₁) {g : SaddleGraph (Fin m₀) (Fin m₁)}
    (hg : (T₀.reverse.stack (C.stack T₁)).IsLabelledBy g)
    (he : AlgebraicTopology.eulerCharacteristic (T₀.reverse.stack (C.stack T₁)).surface =
      g.euler) : g.pullback 1 = 1 :=
  g.pullback_one_of_isRooted (hg.isRooted (hC.meetsBottom_tracks h₀ h₁))
    (he.symm.trans (hC.eulerCharacteristic_tracks h₀ h₁))

end Knot.LinkCobordism

end
