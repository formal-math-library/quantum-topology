/-
Components of preimages in simply connected coverings.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Mathlib.Topology.Homotopy.Lifting

/-!
# Components of preimages in a simply connected covering

Let `p : E → X` be a simply connected covering, `A` a path connected subset and `B ⊆ A` a path
connected subset whose group goes onto that of `A` and injects into that of `X`. Then each
component of `p ⁻¹' A` meets `p ⁻¹' B` in a simply connected set, which is homeomorphic to every
simply connected covering space of `B`.

## Main results

* `IsCoveringMap.simplyConnectedSpace_component_inter_preimage`
* `IsCoveringMap.nonempty_homeomorph_component_inter_preimage`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [SimplyConnectedSpace E]
  {p : E → X} (hp : IsCoveringMap p) {A B : Set X} [PathConnectedSpace A]
  [LocallyPathConnectedSpace A] [PathConnectedSpace B] (hBA : B ⊆ A)
  (hsur : ∀ b : B, Surjective (FundamentalGroup.map
    (⟨inclusion hBA, continuous_inclusion hBA⟩ : C(B, A)) b))
  (hinj : ∀ b : B, Injective (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) b))

include hp hsur hinj in
/-- **A component of a preimage meets the preimage of a subset carrying the group in a simply
connected set.** -/
theorem simplyConnectedSpace_component_inter_preimage {e : E} (he : p e ∈ A) :
    SimplyConnectedSpace ↥(connectedComponentIn (p ⁻¹' A) e ∩ p ⁻¹' B) := by
  set K := connectedComponentIn (p ⁻¹' A) e
  have hqA : IsCoveringMap (A.restrictPreimage p) := hp.restrictPreimage A
  have hqB : IsCoveringMap (B.restrictPreimage p) := hp.restrictPreimage B
  have := hqA.isLocalHomeomorph.locallyPathConnectedSpace
  have hKA : K ⊆ p ⁻¹' A := connectedComponentIn_subset _ _
  have hKpc : IsPathConnected K := by
    rw [show K = Subtype.val '' connectedComponent (⟨e, he⟩ : p ⁻¹' A) from
      connectedComponentIn_eq_image (show e ∈ p ⁻¹' A from he)]
    rw [← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent.image continuous_subtype_val
  -- a path in the preimage of `A` that starts in the component stays there
  have hstay : ∀ w : C(I, E), (∀ t, p (w t) ∈ A) → w 0 ∈ K → ∀ t, w t ∈ K := fun w hw h0 t => by
    show w t ∈ connectedComponentIn (p ⁻¹' A) e
    rw [connectedComponentIn_eq h0]
    exact (isPreconnected_range w.continuous).subset_connectedComponentIn ⟨0, rfl⟩
      (range_subset_iff.2 hw) ⟨t, rfl⟩
  let ι : C(B, A) := ⟨inclusion hBA, continuous_inclusion hBA⟩
  -- lifting paths of `B` from points of the component
  have hlift : ∀ {u : E} (_ : u ∈ K) (hu : p u ∈ B) {b : B} (η : Path (⟨p u, hu⟩ : B) b),
      ∃ (u' : E) (_ : u' ∈ K ∩ p ⁻¹' B) (L : Path u u'), (∀ t, L t ∈ K ∩ p ⁻¹' B) ∧
        ∀ t, p (L t) = η t := fun {u} huK hu {b} η => by
    let L := hqB.liftPath η ⟨u, hu⟩ (η.source.trans (Subtype.ext rfl))
    have hmem : ∀ t, p (L t) = η t := fun t =>
      congrArg Subtype.val (congrFun (hqB.liftPath_lifts η ⟨u, hu⟩ _) t)
    have hK : ∀ t, (L t).1 ∈ K := hstay ⟨fun t => (L t).1, by fun_prop⟩
      (fun t => by show p (L t) ∈ A; rw [hmem]; exact hBA (η t).2)
      (by show (L 0).1 ∈ K; rw [show L 0 = _ from hqB.liftPath_zero ..]; exact huK)
    exact ⟨(L 1).1, ⟨hK 1, (L 1).2⟩,
      ⟨⟨fun t => (L t).1, by fun_prop⟩, congrArg Subtype.val (hqB.liftPath_zero ..), rfl⟩,
      fun t => ⟨hK t, (L t).2⟩, hmem⟩
  -- a point of the component over `B`
  obtain ⟨b⟩ : Nonempty B := inferInstance
  let δ : Path (⟨p e, he⟩ : A) (ι b) := PathConnectedSpace.somePath _ _
  let D := hqA.liftPath δ ⟨e, he⟩ δ.source
  have hDB : p (D 1) ∈ B := by
    have h : p (D 1).1 = ((δ 1 : A) : X) :=
      congrArg Subtype.val (congrFun (hqA.liftPath_lifts δ ⟨e, he⟩ δ.source) 1)
    rw [h]
    rw [δ.target]
    exact b.2
  have hDK : (D 1).1 ∈ K := hstay ⟨fun t => (D t).1, by fun_prop⟩ (fun t => (D t).2)
    (by show (D 0).1 ∈ K
        rw [show D 0 = _ from hqA.liftPath_zero ..]
        exact mem_connectedComponentIn he) 1
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨⟨⟨⟨_, hDK, hDB⟩⟩, fun u u' => ?_⟩,
    fun u ℓ => ?_⟩
  · -- a path of the component, pushed into `B`
    obtain ⟨Γ, hΓ⟩ := hKpc.joinedIn u.1 u.2.1 u'.1 u'.2.1
    let Γ' : Path (⟨u.1, hKA u.2.1⟩ : p ⁻¹' A) ⟨u'.1, hKA u'.2.1⟩ :=
      ⟨⟨fun t => ⟨Γ t, hKA (hΓ t)⟩, by fun_prop⟩, Subtype.ext Γ.source, Subtype.ext Γ.target⟩
    let a : B := ⟨p u.1, u.2.2⟩
    let a' : B := ⟨p u'.1, u'.2.2⟩
    let γ : Path a a' := PathConnectedSpace.somePath a a'
    let d : Path (ι a) (ι a') :=
      (Γ'.map hqA.continuous).cast (Subtype.ext rfl) (Subtype.ext rfl)
    obtain ⟨g, hg⟩ := hsur a
      ((Path.Homotopic.Quotient.mk d).trans (Path.Homotopic.Quotient.mk (γ.map ι.continuous)).symm)
    induction g using Path.Homotopic.Quotient.ind with | mk g =>
    have hη : ((g.trans γ).map ι.continuous).Homotopic d := by
      refine Path.Homotopic.Quotient.eq.1 ?_
      rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans,
        show Path.Homotopic.Quotient.mk (g.map ι.continuous) = _ from hg,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    obtain ⟨w, hw, L, hL, hLp⟩ := hlift u.2.1 u.2.2 (g.trans γ)
    -- the two lifts of homotopic paths end together
    have hLf : Continuous fun t => (⟨L t, hKA (hL t).1⟩ : p ⁻¹' A) := by fun_prop
    have h₁ := (hqA.eq_liftPath_iff (γ := ((g.trans γ).map ι.continuous : C(I, A)))
      (e := ⟨u.1, hKA u.2.1⟩) (Path.source _)).2
      ⟨hLf, funext fun t => Subtype.ext (hLp t), Subtype.ext L.source⟩
    have h₂ := (hqA.eq_liftPath_iff (γ := (d : C(I, A))) (e := ⟨u.1, hKA u.2.1⟩)
      (Path.source _)).2
      ⟨Γ'.continuous, funext fun t => rfl, Γ'.source⟩
    have hend : w = u'.1 := congrArg Subtype.val
      ((Subtype.ext L.target.symm).trans (((congrFun h₁ 1).trans
        (hqA.liftPath_apply_one_eq_of_homotopicRel hη _ _ _)).trans
        ((congrFun h₂ 1).symm.trans Γ'.target)) : (⟨w, hKA hw.1⟩ : p ⁻¹' A) = ⟨u'.1, hKA u'.2.1⟩)
    exact ⟨⟨⟨fun t => ⟨L t, hL t⟩, by fun_prop⟩, Subtype.ext L.source,
      Subtype.ext (L.target.trans hend)⟩⟩
  · -- a loop goes to a null class of `B`
    let ℓE : Path u.1 u.1 := ℓ.map continuous_subtype_val
    let ℓB : Path (⟨p u.1, u.2.2⟩ : B) ⟨p u.1, u.2.2⟩ :=
      ⟨⟨fun t => ⟨p (ℓ t), (ℓ t).2.2⟩, by have := hp.continuous; fun_prop⟩,
        Subtype.ext (congrArg (fun v => p v.1) ℓ.source),
        Subtype.ext (congrArg (fun v => p v.1) ℓ.target)⟩
    have hX : Path.Homotopic.Quotient.mk (ℓB.map continuous_subtype_val) =
        Path.Homotopic.Quotient.mk ((Path.refl (⟨p u.1, u.2.2⟩ : B)).map continuous_subtype_val) :=
      Path.Homotopic.Quotient.eq.2
        ((SimplyConnectedSpace.paths_homotopic ℓE (Path.refl u.1)).map ⟨p, hp.continuous⟩)
    have hℓ : ℓB.Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1 (hinj _ hX)
    let v : p ⁻¹' B := ⟨u.1, u.2.2⟩
    let ℓc : C(I, p ⁻¹' B) := ⟨fun t => ⟨(ℓ t).1, (ℓ t).2.2⟩, by fun_prop⟩
    have hc0 : ℓc 0 = v := Subtype.ext (congrArg (fun w => w.1) ℓ.source)
    have hc1 : ℓc 1 = v := Subtype.ext (congrArg (fun w => w.1) ℓ.target)
    let ℓv : Path v v := ⟨ℓc, hc0, hc1⟩
    obtain ⟨H⟩ : ℓv.Homotopic (Path.refl v) := (hqB.homotopicRel_iff_comp
      (f₀ := ℓv.toContinuousMap) (f₁ := (Path.refl v).toContinuousMap)
      ⟨0, Set.mem_insert _ _, by simp⟩).2 hℓ
    -- the homotopy stays in the component
    have hH : ∀ z, (H z).1 ∈ K := fun z => by
      have h0 : (H (0, 0)).1 = u.1 := by
        rw [show H (0, 0) = ℓv 0 from H.apply_zero 0, ℓv.source]
      show (H z).1 ∈ connectedComponentIn (p ⁻¹' A) e
      rw [connectedComponentIn_eq (show (H (0, 0)).1 ∈ K from h0 ▸ u.2.1)]
      exact (isPreconnected_range (f := fun z => (H z).1) (by fun_prop)).subset_connectedComponentIn
        ⟨(0, 0), rfl⟩ (range_subset_iff.2 fun z => hBA (H z).2) ⟨z, rfl⟩
    exact ⟨{ toFun := fun z => ⟨(H z).1, hH z, (H z).2⟩
             continuous_toFun := by fun_prop
             map_zero_left := fun t => Subtype.ext
               (show (H (0, t)).1 = (ℓ t).1 from congrArg Subtype.val (H.apply_zero t))
             map_one_left := fun t => Subtype.ext
               (show (H (1, t)).1 = u.1 from congrArg Subtype.val (H.apply_one t))
             prop' := fun s t ht => Subtype.ext
               (show (H (s, t)).1 = (ℓ t).1 from congrArg Subtype.val (H.eq_fst s ht)) }⟩

include hp hsur hinj in
/-- **It is every simply connected covering space of the subset.** -/
theorem nonempty_homeomorph_component_inter_preimage {e : E} (he : p e ∈ A) {W : Type*}
    [TopologicalSpace W] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {θ : W → B}
    (hθ : IsCoveringMap θ) (hθs : Surjective θ) :
    Nonempty (↥(connectedComponentIn (p ⁻¹' A) e ∩ p ⁻¹' B) ≃ₜ W) := by
  set K := connectedComponentIn (p ⁻¹' A) e
  have := hp.simplyConnectedSpace_component_inter_preimage hBA hsur hinj he
  have hqA : IsCoveringMap (A.restrictPreimage p) := hp.restrictPreimage A
  have hqB : IsCoveringMap (B.restrictPreimage p) := hp.restrictPreimage B
  have := hqA.isLocalHomeomorph.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace B := (hθ.isQuotientMap hθs).locallyPathConnectedSpace
  have := hqB.isLocalHomeomorph.locallyPathConnectedSpace
  have hopen : IsOpen ({u : p ⁻¹' B | u.1 ∈ K}) := by
    have h : IsOpen (connectedComponent (⟨e, he⟩ : p ⁻¹' A)) := isOpen_connectedComponent
    have hK : {u : p ⁻¹' B | u.1 ∈ K} = (fun u : p ⁻¹' B => (⟨u.1, hBA u.2⟩ : p ⁻¹' A)) ⁻¹'
        connectedComponent (⟨e, he⟩ : p ⁻¹' A) := by
      ext u
      show u.1 ∈ K ↔ _
      rw [show K = Subtype.val '' connectedComponent (⟨e, he⟩ : p ⁻¹' A) from
        connectedComponentIn_eq_image (show e ∈ p ⁻¹' A from he), mem_image]
      exact ⟨fun ⟨v, hv, hvu⟩ => by
          rwa [mem_preimage, show (⟨u.1, hBA u.2⟩ : p ⁻¹' A) = v from Subtype.ext hvu.symm],
        fun h => ⟨_, h, rfl⟩⟩
    rw [hK]
    exact h.preimage (by fun_prop)
  let j : ↥(K ∩ p ⁻¹' B) → p ⁻¹' B := fun u => ⟨u.1, u.2.2⟩
  have hj : IsOpenEmbedding j := ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      IsEmbedding.subtypeVal, by
    rw [show range j = {u : p ⁻¹' B | u.1 ∈ K} from Subset.antisymm
      (range_subset_iff.2 fun u => u.2.1) fun u hu => ⟨⟨u.1, hu, u.2⟩, rfl⟩]
    exact hopen⟩
  have : LocallyPathConnectedSpace ↥(K ∩ p ⁻¹' B) := hj.locallyPathConnectedSpace
  obtain ⟨u₀⟩ : Nonempty ↥(K ∩ p ⁻¹' B) := inferInstance
  let φ : C(↥(K ∩ p ⁻¹' B), B) := ⟨fun u => ⟨p u.1, u.2.2⟩, by have := hp.continuous; fun_prop⟩
  obtain ⟨w₀, hw₀⟩ := hθs (φ u₀)
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hθ.existsUnique_continuousMap_lifts φ u₀ w₀ hw₀
  obtain ⟨G, ⟨hG₀, hG⟩, -⟩ := hqB.existsUnique_continuousMap_lifts ⟨θ, hθ.continuous⟩ w₀
    ⟨u₀.1, u₀.2.2⟩ (by rw [ContinuousMap.coe_mk, hw₀]; rfl)
  have hGK : ∀ w, (G w).1 ∈ K := fun w => by
    have h0 : (G w₀).1 ∈ K := by rw [hG₀]; exact u₀.2.1
    show (G w).1 ∈ connectedComponentIn (p ⁻¹' A) e
    rw [connectedComponentIn_eq h0]
    exact (isPreconnected_range (f := fun w => (G w).1) (by fun_prop)).subset_connectedComponentIn
      ⟨w₀, rfl⟩ (range_subset_iff.2 fun w => hBA (G w).2) ⟨w, rfl⟩
  let G' : C(W, ↥(K ∩ p ⁻¹' B)) := ⟨fun w => ⟨(G w).1, hGK w, (G w).2⟩, by fun_prop⟩
  have hG' : ∀ w, φ (G' w) = θ w := fun w => congrFun hG w
  have hFG : ∀ w, F (G' w) = w := congrFun <| hθ.eq_of_comp_eq (F.comp G').continuous continuous_id
    (funext fun w => (congrFun hF (G' w)).trans (hG' w)) w₀
    (by show F (G' w₀) = w₀; rw [show G' w₀ = u₀ from
          Subtype.ext (show (G w₀).1 = u₀.1 from congrArg Subtype.val hG₀), hF₀])
  have hGF : ∀ u, G (F u) = j u := congrFun <| hqB.eq_of_comp_eq (G.comp F).continuous
    hj.continuous (funext fun u => (congrFun hG (F u)).trans (congrFun hF u)) u₀
    (by show G (F u₀) = j u₀; rw [hF₀, hG₀])
  exact ⟨{ toFun := F, invFun := G', left_inv := fun u => Subtype.ext
             (congrArg Subtype.val (hGF u) :), right_inv := hFG }⟩

end IsCoveringMap

end
