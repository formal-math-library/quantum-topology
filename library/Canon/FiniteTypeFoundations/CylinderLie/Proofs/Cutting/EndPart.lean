/-
The part of a cut clasper at an end node gives the manifold back.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.EqOff
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TreeSurgery

/-!
# The part at an end node, with the map the identity outside a compact set

When an edge between an end node and the rest of a clasper is cut, the component of the end node
has the link of a piece with a disk-leaf, which is tame.  So surgery on it gives the manifold back
by a map which is the identity outside a compact set.

## Main results

* `FiniteTypeFoundations.Cutting.exists_endPart_gluing`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cutting

open Canon Canon.Clasper Canon.GraphClasper
open Canon.UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- **At an end node, cut off, surgery gives the manifold back** by a map which is the identity
outside a compact set. -/
theorem exists_endPart_gluing {G : Canon.GraphClasper o} {K : Bool → V → V} (hK : IsEdgeCut K)
    (ha : G.IsAllowable) {v : Fin G.numConstituents} (hv : G.kind v = .node) {j₀ : Fin 3}
    (hcut : G.IsCutEnd (G.nodeEnd hv j₀))
    (hfar : (G.attach (G.farEnd (G.nodeEnd hv j₀))).1 ≠ v)
    (hother : ∀ j, j ≠ j₀ → ¬ G.IsCutEnd (G.nodeEnd hv j)) :
    ∃ (A : Set (Fin (G.cutEdge (G.nodeEnd hv j₀).1 hK).numConstituents))
      (hA : (G.cutEdge (G.nodeEnd hv j₀).1 hK).IsUnionOfComponents A),
      G.cutConstituent (.inl v) ∈ A ∧
      (∀ x ∈ A, (G.cutEdge (G.nodeEnd hv j₀).1 hK).kind x = .node →
        x = G.cutConstituent (.inl v)) ∧
      ∀ τ, ((G.cutEdge (G.nodeEnd hv j₀).1 hK).restrict hA).IsSurgeryLink τ →
        ∃ σ ψ, IsFramedSurgeryGluing o o τ σ ψ ∧ ψ =ᶠ[cocompact M] id := by
  classical
  set e := (G.nodeEnd hv j₀).1 with he
  set C := G.cutEdge e hK
  have hloop : ∀ i j, (G.nodeEnd hv i).1 = (G.nodeEnd hv j).1 → i = j := fun i j h => by
    rcases eq_or_eq_farEnd (i := G.nodeEnd hv j) (k := G.nodeEnd hv i) h with h' | h'
    · exact nodeEnd_injective hv h'
    · by_contra hne
      have hj : (G.attach (G.farEnd (G.nodeEnd hv j))).1 = v := by rw [← h', attach_nodeEnd]
      by_cases hj₀ : j = j₀
      · exact hfar (hj₀ ▸ hj)
      · refine hother j hj₀ ?_
        rw [IsCutEnd, hj]
        exact hv
  have hne : ∀ j, j ≠ j₀ → (G.nodeEnd hv j).1 ≠ e := fun j hj h => hj (hloop j j₀ (h.trans he))
  let k : Fin 3 → Constituent := fun j => if j = j₀ then .diskLeaf else .leaf
  have hk : G.IsPieceKind hv k := fun j => by
    by_cases hj : j = j₀
    · subst hj
      exact ⟨⟨by simp [k], fun h => absurd hcut h⟩,
        fun j' hj' h => absurd (hloop _ _ h) hj'⟩
    · rw [show k j = .leaf from if_neg hj]
      exact ⟨((ha.isPieceKind_leaf hv) j).1, fun _ _ _ => rfl⟩
  set Q := G.splitPiece hK hv k hk
  -- the ends of the piece among those of the cut clasper
  let c : Fin 3 → Fin C.numEdges × Bool := fun j => G.cutEnd e (G.nodeEnd hv j)
  let Φ : Fin 3 × Bool → Fin C.numEdges × Bool := fun x => ((c x.1).1, x.2)
  have hc₀ : c j₀ = (G.cutPiece e (G.nodeEnd hv j₀).2, (G.nodeEnd hv j₀).2) :=
    cutEnd_self (e := e) _
  have hc₁ : ∀ j, j ≠ j₀ → c j = ((G.nodeEnd hv j).1.castSucc, (G.nodeEnd hv j).2) :=
    fun j hj => cutEnd_of_ne (hne j hj)
  have hinj : Injective Φ := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    refine Prod.ext ?_ rfl
    by_contra hij
    by_cases hi : i = j₀ <;> by_cases hj : j = j₀
    · exact hij (hi.trans hj.symm)
    · rw [hi, hc₀, hc₁ j hj] at h1
      exact cutPiece_ne_castSucc (hne j hj) _ h1
    · rw [hc₁ i hi, hj, hc₀] at h1
      exact cutPiece_ne_castSucc (hne i hi) _ h1.symm
    · rw [hc₁ i hi, hc₁ j hj] at h1
      exact hij (hloop i j (Fin.castSucc_inj.1 h1))
  have hnode : ∀ j, (C.attach (Φ (j, (G.nodeEnd hv j).2))).1 = G.cutConstituent (.inl v) :=
    fun j => (congrArg Sigma.fst (G.attach_cutEdge_old e hK (G.nodeEnd hv j))).trans
      (by rw [attach_nodeEnd])
  have houter : ∀ j, j ≠ j₀ →
      Φ (j, !(G.nodeEnd hv j).2) = G.cutEnd e (G.farEnd (G.nodeEnd hv j)) := fun j hj => by
    rw [cutEnd_of_ne (show (G.farEnd (G.nodeEnd hv j)).1 ≠ e from hne j hj)]
    exact Prod.ext (congrArg Prod.fst (hc₁ j hj) :) rfl
  have houter₀ :
      Φ (j₀, !(G.nodeEnd hv j₀).2) = (G.cutPiece e (G.nodeEnd hv j₀).2, !(G.nodeEnd hv j₀).2) :=
    Prod.ext (congrArg Prod.fst hc₀ :) rfl
  have himage : ∀ x S, Q.halfEdgeImage x S = C.halfEdgeImage (Φ x) S := by
    rintro ⟨(j : Fin 3), b⟩ S
    rcases Bool.eq_or_eq_not b (G.nodeEnd hv j).2 with rfl | rfl
    · refine (halfEdgeImage_splitPiece hK hv hk j S).1.trans
        (Eq.trans ?_ (G.halfEdgeImage_cutEdge_old e hK (G.nodeEnd hv j) S).symm)
      rw [attach_nodeEnd, turn_node j _ rfl]
      by_cases hj : j = j₀
      · subst hj
        rw [show G.cutEnd e (G.nodeEnd hv j) = _ from hc₀]
        simp only [cutEdge, cutEdgeChart_piece, pieceEdge, if_pos hcut, e]
      · rw [show G.cutEnd e (G.nodeEnd hv j) = _ from hc₁ j hj]
        simp only [cutEdge, G.cutEdgeChart_of_ne e K (hne j hj), pieceEdge, if_neg (hother j hj)]
    · refine (halfEdgeImage_splitPiece hK hv hk j S).2.trans ?_
      by_cases hj : j = j₀
      · subst hj
        rw [houter₀]
        refine Eq.trans ?_ (G.halfEdgeImage_cutEdge_new e hK (G.nodeEnd hv j).2 S).symm
        simp only [pieceLeaf, pieceEdge, if_pos hcut, image_union, image_image, comp_apply, e]
      · rw [houter j hj]
        refine Eq.trans ?_ (G.halfEdgeImage_cutEdge_old e hK _ S).symm
        rw [cutEnd_of_ne (show (G.farEnd (G.nodeEnd hv j)).1 ≠ e from hne j hj)]
        simp only [cutEdge, G.cutEdgeChart_of_ne e K
          (show (G.farEnd (G.nodeEnd hv j)).1 ≠ e from hne j hj), pieceEdge, pieceLeaf,
          if_neg (hother j hj), ClasperModels.turn_eq_self (hother j hj), image_id']
        rfl
  -- the constituents at these ends make a component
  let A : Set (Fin C.numConstituents) := range fun x => (C.attach (Φ x)).1
  have hAnode : ∀ x ∈ A, C.kind x = .node → x = G.cutConstituent (.inl v) := by
    rintro _ ⟨⟨j, b⟩, rfl⟩ hx
    rcases Bool.eq_or_eq_not b (G.nodeEnd hv j).2 with rfl | rfl
    · exact hnode j
    exfalso
    by_cases hj : j = j₀
    · subst hj
      have h0 : (C.attach (Φ (j, !(G.nodeEnd hv j).2))).1 = _ := (congrArg (fun i => (C.attach i).1)
        houter₀).trans (congrArg Sigma.fst (G.attach_cutEdge_new e hK (G.nodeEnd hv j).2))
      exact absurd ((G.cutKind_apply _).symm.trans ((congrArg C.kind h0).symm.trans hx)) (by simp)
    · have h0 : (C.attach (Φ (j, !(G.nodeEnd hv j).2))).1 = _ := (congrArg (fun i => (C.attach i).1)
        (houter j hj)).trans (congrArg Sigma.fst (G.attach_cutEdge_old e hK _))
      exact hother j hj ((G.cutKind_apply _).symm.trans ((congrArg C.kind h0).symm.trans hx))
  have hends : ∀ x : Σ u, Fin (C.kind u).numEnds, x.1 ∈ A → ∃ y, Φ y = C.endEquiv x := by
    rintro ⟨u, a⟩ ⟨y, hy⟩
    change (C.attach (Φ y)).1 = u at hy
    by_cases hu : C.kind u = .node
    · obtain rfl := hAnode u ⟨y, hy⟩ hu
      let j : Fin 3 :=
        Fin.cast (congrArg Constituent.numEnds ((G.cutKind_apply (.inl v)).trans hv)) a
      exact ⟨(j, (G.nodeEnd hv j).2), (G.cutEnds_old e v a).symm⟩
    · refine ⟨y, attach_inj_of_ne_node (G := C) ?_ ?_⟩
      · rw [hy, attach_endEquiv]
      · rwa [attach_endEquiv]
  have hA : C.IsUnionOfComponents A := by
    suffices key : ∀ u w, C.Adjacent u w → u ∈ A → w ∈ A from
      fun u w h => ⟨key u w h, key w u (let ⟨i, j, hij⟩ := h; ⟨j, i, hij.symm⟩)⟩
    rintro u w ⟨i, l, hil⟩ hu
    obtain ⟨⟨j, b⟩, hy⟩ := hends ⟨u, i⟩ hu
    refine ⟨(j, (C.endEquiv ⟨w, l⟩).2), ?_⟩
    have h' : Φ (j, (C.endEquiv ⟨w, l⟩).2) = C.endEquiv ⟨w, l⟩ :=
      Prod.ext ((congrArg Prod.fst hy :).trans hil) rfl
    show (C.attach (Φ (j, (C.endEquiv ⟨w, l⟩).2))).1 = w
    rw [h', attach_endEquiv]
  refine ⟨A, hA, ⟨(j₀, (G.nodeEnd hv j₀).2), hnode j₀⟩, hAnode, fun τ hτ => ?_⟩
  -- its tubes are tubes of the tame piece
  have hex : ∀ x, ∃ y, Φ y = C.restrictEnd A x := fun x => by
    obtain ⟨y, hy⟩ := hends (C.attach (C.restrictEnd A x)) (attach_restrictEnd_mem hA x)
    exact ⟨y, hy.trans endEquiv_attach⟩
  choose q hq using hex
  have hqb : Bijective q := by
    refine ⟨fun a b h => restrictEnd_injective (by rw [← hq a, ← hq b, h]), fun y => ?_⟩
    obtain ⟨x, hx⟩ := exists_restrictEnd_eq hA (i := Φ y) ⟨y, rfl⟩
    exact ⟨x, hinj ((hq x).trans hx)⟩
  let ε : Fin 3 × Bool ≃ Fin (C.restrict hA).numEdges × Bool := (Equiv.ofBijective q hqb).symm
  have hhalf : ∀ y S, Q.halfEdgeImage y S = (C.restrict hA).halfEdgeImage (ε y) S := fun y S => by
    refine (himage y S).trans (Eq.trans ?_ (halfEdgeImage_restrict hA (ε y) S).symm)
    refine congrArg (fun i => C.halfEdgeImage i S) ?_
    rw [← hq (ε y)]
    exact congrArg Φ ((Equiv.ofBijective q hqb).apply_symm_apply y).symm
  obtain ⟨ψ, τQ, σQ, hτQ, hgl, hfix⟩ := exists_isTamingMap_of_isAdmissible
    (G := Q) (splitPiece_isTree hK hv hk)
    (splitPiece_isAdmissible hK hv hk (j := j₀) (by simp [k]))
  obtain ⟨σ', ψ', g', hψ'⟩ := exists_gluing_eventuallyEq hgl (fun y => (hτQ.2 y).2.1)
    (eventually_plane hτQ)
    (τ' := τ ∘ ε) ⟨fun y => hτ.1.tube _, fun a b hab => hτ.1.disjoint (ε.injective.ne hab),
      inferInstanceAs (Finite (Fin 3 × Bool))⟩
    (fun y => (hτ.2 (ε y)).2.1.trans (hhalf y hairpin).symm)
    fun y z => (eventually_plane hτ (ε y) z).mono fun t ht => (hhalf y framingPlane).symm ▸ ht
  refine ⟨σ' ∘ ε.symm, ψ', ?_, hψ'.trans ?_⟩
  · have e' : (τ ∘ ε) ∘ ε.symm = τ := funext fun i => congrArg τ (ε.apply_symm_apply i)
    exact e' ▸ g'.reindex ε.symm
  · exact eventuallyEq_of_mem Q.isCompact_region.compl_mem_cocompact fun x hx => hfix x hx

end FiniteTypeFoundations.Cutting

end
