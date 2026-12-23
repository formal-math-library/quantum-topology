/-
Oriented bordisms between bordisms which are diffeomorphic compatibly with the identifications of
their four faces are equivalent.
-/
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoCornerCollarUnique
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Uniqueness of collars, for oriented bordisms with corners

The relation `BordismB.TwoBordism.Equiv` asks an orientation-preserving diffeomorphism of
bordisms between bordisms to respect the four collars near the boundary.  It holds as soon as some
orientation-preserving diffeomorphism is compatible with the identifications of the four faces,
whatever it does to the collars: it is the oriented diffeomorphism relative to the boundary, and
the choice of collars plays no part.

Without orientations this is `Unoriented.BordismB.TwoBordism.equiv_of_faces`.  The diffeomorphism
found there agrees with the given one on the boundary.  It preserves orientation on the components
which meet the boundary, because the collars of the source and of the target do, and every
component which meets a side meets the source too.  On the other components the given
diffeomorphism is kept.

## Main results

* `Manifold.exists_diffeomorph_eq_on_isClopen`: two diffeomorphisms which carry an open and closed
  set to the same set, glued along it.
* `BordismB.TwoBordism.equiv_of_faces`: equivalence from agreement on the faces.
* `BordismB.TwoBordism.equiv_iff_exists_faces`: `Equiv` is orientation-preserving diffeomorphism
  compatible with the identifications of the four faces.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]

/-- Two diffeomorphisms which carry an open and closed set to the same set are glued along it:
some diffeomorphism is the first one on the set and the second one outside it. -/
theorem exists_diffeomorph_eq_on_isClopen (ψ φ : X ≃ₘ^∞⟮I, I⟯ Y) {C : Set X} (hC : IsClopen C)
    (h : ∀ x, φ.symm (ψ x) ∈ C ↔ x ∈ C) :
    ∃ θ : X ≃ₘ^∞⟮I, I⟯ Y, (∀ x ∈ C, θ x = ψ x) ∧ ∀ x ∉ C, θ x = φ x := by
  classical
  have hD : IsClopen (φ.symm ⁻¹' C) := hC.preimage φ.symm.continuous
  have hψ : ∀ y, ψ.symm y ∈ C ↔ φ.symm y ∈ C := fun y => by
    rw [← h, ψ.apply_symm_apply]
  have hmem : ∀ x, φ.symm (if x ∈ C then ψ x else φ x) ∈ C ↔ x ∈ C := fun x => by
    split_ifs with hx
    · exact h x
    · rw [φ.symm_apply_apply]
  have hmem' : ∀ y, (if φ.symm y ∈ C then ψ.symm y else φ.symm y) ∈ C ↔ φ.symm y ∈ C := fun y => by
    split_ifs with hy
    · exact hψ y
    · exact Iff.rfl
  refine ⟨{ toFun := fun x => if x ∈ C then ψ x else φ x
            invFun := fun y => if φ.symm y ∈ C then ψ.symm y else φ.symm y
            left_inv := fun x => ?_
            right_inv := fun y => ?_
            contMDiff_toFun := fun x => ?_
            contMDiff_invFun := fun y => ?_ }, fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  · dsimp only
    by_cases hx : x ∈ C
    · rw [if_pos ((hmem x).2 hx), if_pos hx, ψ.symm_apply_apply]
    · rw [if_neg (fun h' => hx ((hmem x).1 h')), if_neg hx, φ.symm_apply_apply]
  · dsimp only
    by_cases hy : φ.symm y ∈ C
    · rw [if_pos ((hmem' y).2 hy), if_pos hy, ψ.apply_symm_apply]
    · rw [if_neg (fun h' => hy ((hmem' y).1 h')), if_neg hy, φ.apply_symm_apply]
  · by_cases hx : x ∈ C
    · exact (ψ.contMDiff x).congr_of_eventuallyEq (by
        filter_upwards [hC.isOpen.mem_nhds hx] with z hz using if_pos hz)
    · exact (φ.contMDiff x).congr_of_eventuallyEq (by
        filter_upwards [hC.compl.isOpen.mem_nhds hx] with z hz using if_neg hz)
  · by_cases hy : φ.symm y ∈ C
    · exact (ψ.symm.contMDiff y).congr_of_eventuallyEq (by
        filter_upwards [hD.isOpen.mem_nhds hy] with z hz using if_pos hz)
    · exact (φ.symm.contMDiff y).congr_of_eventuallyEq (by
        filter_upwards [hD.compl.isOpen.mem_nhds hy] with z hz using if_neg hz)

end Manifold

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- Every connected component of a cylinder meets the incoming end. -/
theorem exists_inCollar_mem_connectedComponent (c : (cylinder M).carrier) :
    ∃ x : M.carrier, (cylinder M).inCollar (Manifold.halfLineMk 0, x) ∈ connectedComponent c := by
  refine ⟨(cylinderDiffeomorph M c).2, ?_⟩
  rw [connectedComponent_eq_cylinderTube]
  have h : (cylinderDiffeomorph M ((cylinder M).inCollar
      (Manifold.halfLineMk 0, (cylinderDiffeomorph M c).2))).2 = (cylinderDiffeomorph M c).2 := rfl
  exact congrArg ConnectedComponents.mk h

namespace TwoBordism

/-- A bordism between bordisms is locally connected. -/
instance locallyConnectedSpace (W : TwoBordism S T) : LocallyConnectedSpace W.carrier :=
  have : LocallyConnectedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanHalfSpace 1 × EuclideanHalfSpace (m + 1)))
  ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W.carrier

/-- A line of a collar lies in one connected component. -/
theorem connectedComponent_collar_eq {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {c : EuclideanHalfSpace 1 × A → X} (hc : Continuous c) (t : EuclideanHalfSpace 1) (a : A) :
    connectedComponent (c (t, a)) = connectedComponent (c (Manifold.halfLineMk 0, a)) := by
  have h : IsPreconnected (range fun t => c (t, a)) :=
    isPreconnected_range (hc.comp (continuous_id.prodMk continuous_const))
  exact (connectedComponent_eq (h.subset_connectedComponent ⟨t, rfl⟩ ⟨_, rfl⟩))

/-- **Oriented bordisms between bordisms are equivalent as soon as some orientation-preserving
diffeomorphism between them is compatible with the identifications of the four faces**, corners or
not: the choice of collars plays no part. -/
theorem equiv_of_faces {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (hs : ∀ p : S.carrier, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
      W'.sourceCollar (Manifold.halfLineMk 0, p))
    (ht : ∀ q : T.carrier, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
      W'.targetCollar (Manifold.halfLineMk 0, q))
    (hi : ∀ c : (cylinder M).carrier, ψ (W.inCollar (Manifold.halfLineMk 0, c)) =
      W'.inCollar (Manifold.halfLineMk 0, c))
    (ho : ∀ c : (cylinder N).carrier, ψ (W.outCollar (Manifold.halfLineMk 0, c)) =
      W'.outCollar (Manifold.halfLineMk 0, c)) : W.Equiv W' := by
  obtain ⟨φ, ε, hε, hs', ht', hi', ho'⟩ :=
    Unoriented.BordismB.TwoBordism.equiv_of_faces (W := W.forget) (W' := W'.forget) ψ hs ht hi ho
  change W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier at φ
  change ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
    φ (W.sourceCollar p) = W'.sourceCollar p at hs'
  change ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
    φ (W.targetCollar p) = W'.targetCollar p at ht'
  change ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
    φ (W.inCollar p) = W'.inCollar p at hi'
  change ∀ p : EuclideanHalfSpace 1 × (cylinder N).carrier, p.1.1 0 < ε →
    φ (W.outCollar p) = W'.outCollar p at ho'
  have hzero : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hlt : (Manifold.halfLineMk 0).1 0 < ε := hzero.trans_lt hε
  -- the two diffeomorphisms agree on the source and on the target
  set F : Set W.carrier := range (fun p => W.sourceCollar (Manifold.halfLineMk 0, p)) ∪
    range (fun q => W.targetCollar (Manifold.halfLineMk 0, q)) with hF
  have hfix : ∀ w ∈ F, φ w = ψ w := by
    rintro _ (⟨p, rfl⟩ | ⟨q, rfl⟩)
    · exact (hs' _ hlt).trans (hs p).symm
    · exact (ht' _ hlt).trans (ht q).symm
  -- the new one preserves orientation there
  have hnear : ∀ w ∈ F, W.orientation.PreservesAt W'.orientation φ w := by
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hev : ∀ {A : Type} [TopologicalSpace A] (a : A),
        ∀ᶠ p : EuclideanHalfSpace 1 × A in 𝓝 (Manifold.halfLineMk 0, a), p.1.1 0 < ε :=
      fun a => (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds hlt
    rintro _ (⟨p, rfl⟩ | ⟨q, rfl⟩)
    · refine Manifold.Orientation.PreservesAt.of_comp_right (W.preserves_sourceCollar _)
        ((W'.preserves_sourceCollar _).congr_of_eventuallyEq ?_)
        (φ.contMDiff.mdifferentiable hn _)
        (W.isLocalDiffeomorph_sourceCollar.contMDiff.mdifferentiable hn _)
      filter_upwards [hev p] with z hz using (hs' z hz).symm
    · refine Manifold.Orientation.PreservesAt.of_comp_right
        (Manifold.Orientation.neg_preserves_iff.2 W.reverses_targetCollar _)
        ((Manifold.Orientation.neg_preserves_iff.2
          W'.reverses_targetCollar _).congr_of_eventuallyEq ?_)
        (φ.contMDiff.mdifferentiable hn _)
        (W.isLocalDiffeomorph_targetCollar.contMDiff.mdifferentiable hn _)
      filter_upwards [hev q] with z hz using (ht' z hz).symm
  -- the components which meet the source or the target
  set C : Set W.carrier := {x | ∃ w ∈ F, connectedComponent x = connectedComponent w} with hCdef
  have hcomp : ∀ {x z : W.carrier}, z ∈ connectedComponent x → (z ∈ C ↔ x ∈ C) := fun {x z} h => by
    rw [hCdef, mem_ofPred_eq, mem_ofPred_eq, connectedComponent_eq h]
  have hCo : IsClopen C := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
      isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · exact Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        fun z hz hz' => hx ((hcomp hz).1 hz')
    · exact Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        fun z hz => (hcomp hz).2 hx
  have hinv : ∀ x, ψ.symm (φ x) ∈ C ↔ x ∈ C := by
    have key : ∀ (e : W.carrier → W.carrier), Continuous e → (∀ w ∈ F, e w = w) →
        ∀ x ∈ C, e x ∈ C := by
      rintro e he hw x ⟨w, hwF, hxw⟩
      have hx : x ∈ connectedComponent w := hxw ▸ mem_connectedComponent
      have h := he.image_connectedComponent_subset w (mem_image_of_mem e hx)
      rw [hw w hwF] at h
      exact (hcomp h).2 ⟨w, hwF, rfl⟩
    refine fun x => ⟨fun h => ?_, key _ (ψ.symm.continuous.comp φ.continuous)
      (fun w hw => by rw [comp_apply, hfix w hw, ψ.symm_apply_apply]) x⟩
    have h2 := key _ (φ.symm.continuous.comp ψ.continuous)
      (fun w hw => by rw [comp_apply, ← hfix w hw, φ.symm_apply_apply]) _ h
    rwa [comp_apply, ψ.apply_symm_apply, φ.symm_apply_apply] at h2
  obtain ⟨θ, hθC, hθ⟩ := Manifold.exists_diffeomorph_eq_on_isClopen φ ψ hCo hinv
  -- the four collars lie in these components
  have hsC : ∀ p, W.sourceCollar p ∈ C := fun p => ⟨_, Or.inl ⟨p.2, rfl⟩,
    connectedComponent_collar_eq W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous p.1 p.2⟩
  have htC : ∀ p, W.targetCollar p ∈ C := fun p => ⟨_, Or.inr ⟨p.2, rfl⟩,
    connectedComponent_collar_eq W.isLocalDiffeomorph_targetCollar.contMDiff.continuous p.1 p.2⟩
  have hside : ∀ {K : ClosedOrientedManifold m} {c : EuclideanHalfSpace 1 × (cylinder K).carrier →
      W.carrier} (_ : Continuous c) (_ : ∀ x : K.carrier,
        c (Manifold.halfLineMk 0, (cylinder K).inCollar (Manifold.halfLineMk 0, x)) ∈ C)
      (p), c p ∈ C := by
    intro K c hc hcC p
    obtain ⟨x, hx⟩ := exists_inCollar_mem_connectedComponent p.2
    have hcc : Continuous fun a => c (Manifold.halfLineMk 0, a) :=
      hc.comp (continuous_const.prodMk continuous_id)
    refine (hcomp ?_).1 (hcC x)
    rw [connectedComponent_collar_eq hc p.1 p.2]
    exact hcc.image_connectedComponent_subset _ (mem_image_of_mem _ hx)
  have hiC : ∀ p, W.inCollar p ∈ C := by
    obtain ⟨δ, hδ, h⟩ := W.exists_sourceCollar_inCollar
    refine hside W.isLocalDiffeomorph_inCollar.contMDiff.continuous fun x => ?_
    rw [← h _ _ x (hzero.trans_lt hδ) (hzero.trans_lt hδ)]
    exact hsC _
  have hoC : ∀ p, W.outCollar p ∈ C := by
    obtain ⟨δ, hδ, h⟩ := W.exists_sourceCollar_outCollar
    refine hside W.isLocalDiffeomorph_outCollar.contMDiff.continuous fun x => ?_
    rw [← h _ _ x (hzero.trans_lt hδ) (hzero.trans_lt hδ)]
    exact hsC _
  refine ⟨θ, fun x => ?_, ε, hε, fun p hp => (hθC _ (hsC p)).trans (hs' p hp),
    fun p hp => (hθC _ (htC p)).trans (ht' p hp), fun p hp => (hθC _ (hiC p)).trans (hi' p hp),
    fun p hp => (hθC _ (hoC p)).trans (ho' p hp)⟩
  by_cases hx : x ∈ C
  · obtain ⟨w, hw, hxw⟩ := hx
    refine (Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (isPreconnected_connectedComponent (x := w)) (fun y _ => φ.isLocalDiffeomorph y)
      mem_connectedComponent (hnear w hw) (hxw ▸ mem_connectedComponent)).congr_of_eventuallyEq ?_
    filter_upwards [hCo.isOpen.mem_nhds ⟨w, hw, hxw⟩] with z hz using (hθC z hz).symm
  · refine (hψ x).congr_of_eventuallyEq ?_
    filter_upwards [hCo.compl.isOpen.mem_nhds hx] with z hz using (hθ z hz).symm

/-- Two oriented bordisms between bordisms are equivalent exactly when some orientation-preserving
diffeomorphism between them is compatible with the identifications of the four faces: the collars
play no part. -/
theorem equiv_iff_exists_faces {W W' : TwoBordism S T} :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
        (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧
      (∀ p : S.carrier, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
        W'.sourceCollar (Manifold.halfLineMk 0, p)) ∧
      (∀ q : T.carrier, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
        W'.targetCollar (Manifold.halfLineMk 0, q)) ∧
      (∀ c : (cylinder M).carrier, ψ (W.inCollar (Manifold.halfLineMk 0, c)) =
        W'.inCollar (Manifold.halfLineMk 0, c)) ∧
      ∀ c : (cylinder N).carrier, ψ (W.outCollar (Manifold.halfLineMk 0, c)) =
        W'.outCollar (Manifold.halfLineMk 0, c) := by
  constructor
  · rintro ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩
    have h0 : (Manifold.halfLineMk 0).1 0 < ε :=
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε
    exact ⟨ψ, hψ, fun p => hs _ h0, fun q => ht _ h0, fun c => hi _ h0, fun c => ho _ h0⟩
  · rintro ⟨ψ, hψ, hs, ht, hi, ho⟩
    exact equiv_of_faces ψ hψ hs ht hi ho

end TwoBordism

end BordismB

end
