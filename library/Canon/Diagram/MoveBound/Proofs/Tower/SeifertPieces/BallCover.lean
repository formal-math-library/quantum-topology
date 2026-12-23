/-
A ball around a manifold in space covered by the interior and the complement of a core.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Lemmas.FundamentalGroup.InteriorPush

/-!
# The cover of a ball around a manifold in space

A compact manifold in space lies in a closed ball.  The interior and the complement of a core
cover the ball and meet in an open collar of the boundary, and the interior is homotopy equivalent
to the manifold by the inclusion.  Nothing is assumed of the outside of the manifold.

## Main results

* `LowDimensionalTopology.Tower.exists_ball_cover`: the cover.

This file contains auxiliary lemmas only.
-/

open Set Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The heights of the open collar in the closed one. -/
def collarHeight (s : Ioo (0 : ℝ) (1 / 2)) : unitInterval :=
  ⟨s, s.2.1.le, s.2.2.le.trans (by norm_num)⟩

/-- The heights of the open collar are embedded. -/
theorem isEmbedding_collarHeight : IsEmbedding collarHeight :=
  IsEmbedding.inclusion (s := Ioo (0 : ℝ) (1 / 2)) (t := Icc 0 1)
    fun _ hs => ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩

variable {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- **The cover.**  A compact manifold in space lies in a closed ball which its interior and the
complement of a core cover, and they meet in the open collar of the boundary.  The complement of
the core retracts to the outside of the interior by the collar. -/
theorem exists_ball_cover (hc : IsCompact P) (hman : IsTopologicalManifold 3 P) :
    ∃ (R : ℝ) (_ : 0 ≤ R) (U V : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
      (k : C(boundary 3 P × unitInterval, P))
      (Θ : boundary 3 P × Ioo (0 : ℝ) (1 / 2) ≃ₜ ↥(U ∩ V))
      (e : ContinuousMap.HomotopyEquiv U P),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ (∀ y, k (y, 0) = y) ∧
        (∀ u : U, (e u : EuclideanSpace ℝ (Fin 3)) = u.1.1) ∧
        (∀ y s, e ⟨(Θ (y, s)).1, (Θ (y, s)).2.1⟩ = k (y, collarHeight s)) ∧
        ∃ r : C(V, ↥(closure Pᶜ)), ∀ y s,
          (r ⟨(Θ (y, s)).1, (Θ (y, s)).2.2⟩ : EuclideanSpace ℝ (Fin 3)) = (y : P) := by
  have hT2 : T2Space P := inferInstance
  have : CompactSpace P := isCompact_iff_compactSpace.1 hc
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hman
  let := cs
  obtain ⟨R, hR, hPR⟩ := hc.isBounded.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨k, hk, hk0, hkb, hkop⟩ := exists_boundaryCollar hman
  have hfr : ∀ x : P, x ∉ boundary 3 P ↔ x.1 ∈ interior P := fun x => by
    rw [mem_boundary_iff_mem_frontier hc.isClosed hman, hc.isClosed.frontier_eq, mem_sdiff,
      not_and_not_right]
    exact ⟨fun h => h x.2, fun h _ => h⟩
  set X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
  set U : Set X := Subtype.val ⁻¹' interior P
  -- the half-open half collar is open, its complement a core
  set W := k '' {p | (p.2 : ℝ) < 1 / 2}
  have hW : IsOpen W := by
    have he : W = k '' {p | (p.2 : ℝ) < 1} \ k '' {p | (1 / 2 : ℝ) ≤ p.2} := by
      rw [← image_sdiff hk.injective]
      refine congrArg (image k) (Set.ext fun p => ?_)
      show (p.2 : ℝ) < 1 / 2 ↔ (p.2 : ℝ) < 1 ∧ ¬(1 / 2 : ℝ) ≤ p.2
      rw [not_le]
      exact ⟨fun h => ⟨h.trans (by norm_num), h⟩, fun h => h.2⟩
    rw [he]
    exact hkop.sdiff (hk.isClosedMap _ (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd)))
  set C : Set (EuclideanSpace ℝ (Fin 3)) := Subtype.val '' Wᶜ
  have hC : IsClosed C :=
    (hW.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  set V : Set X := (Subtype.val ⁻¹' C)ᶜ
  have hCU : C ⊆ interior P := by
    rintro _ ⟨x, hx, rfl⟩
    refine (hfr x).1 fun hb => hx ⟨(⟨x, hb⟩, 0), by norm_num, hk0 _⟩
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x =>
    (em (x.1 ∈ interior P)).imp id fun h hx => h (hCU hx)
  -- the collar coordinates of the overlap
  have hin : ∀ p : boundary 3 P × Ioo (0 : ℝ) (1 / 2),
      (⟨(k (p.1, collarHeight p.2)).1, hPR (k (p.1, collarHeight p.2)).2⟩ : X) ∈ U ∩ V :=
    fun p => by
    refine ⟨(hfr _).1 fun hb => p.2.2.1.ne' (congrArg Subtype.val (hkb _ _ hb)), ?_⟩
    rintro ⟨x, hx, he⟩
    exact hx ⟨_, p.2.2.2, (Subtype.ext he).symm⟩
  let lc : C(boundary 3 P × Ioo (0 : ℝ) (1 / 2), ↥(U ∩ V)) :=
    ⟨fun p => ⟨_, hin p⟩, ((continuous_subtype_val.comp (k.continuous.comp
      (continuous_fst.prodMk (isEmbedding_collarHeight.continuous.comp continuous_snd))
        )).subtype_mk _).subtype_mk _⟩
  have hlc : IsEmbedding lc := by
    refine (IsEmbedding.of_comp_iff (g := fun y : ↥(U ∩ V) => y.1.1)
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).1 ?_
    show IsEmbedding (Subtype.val ∘ k ∘ Prod.map id collarHeight)
    exact IsEmbedding.subtypeVal.comp (hk.isEmbedding.comp
      (IsEmbedding.id.prodMap isEmbedding_collarHeight))
  have hlcs : Function.Surjective lc := fun y => by
    obtain ⟨y, hyU, hyV⟩ := y
    have hyW : (⟨y.1, interior_subset hyU⟩ : P) ∈ W :=
      by_contra fun h => hyV ⟨_, h, rfl⟩
    obtain ⟨⟨b, t⟩, ht, he⟩ := hyW
    have ht0 : (0 : ℝ) < t := t.2.1.lt_of_ne' fun h0 => by
      refine (hfr ⟨y.1, interior_subset hyU⟩).2 hyU ?_
      rw [← he, show t = 0 from Subtype.ext h0, hk0]
      exact b.2
    refine ⟨(b, ⟨t, ht0, ht⟩), Subtype.ext (Subtype.ext ?_)⟩
    show (k (b, _)).1 = y.1
    exact congrArg Subtype.val he
  have hUopen : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have hVopen : IsOpen V := (hC.preimage continuous_subtype_val).isOpen_compl
  obtain ⟨e₀, he₀, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 3) (F := P)
  have hint : ∀ x : P, x ∈ (𝓡∂ 3).interior P ↔ x.1 ∈ interior P := fun x => by
    rw [← hfr x, boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior, notMem_compl_iff]
  let j : U ≃ₜ (𝓡∂ 3).interior P :=
    { toFun := fun u => ⟨⟨u.1.1, interior_subset u.2⟩, (hint _).2 u.2⟩
      invFun := fun x => ⟨⟨x.1.1, hPR x.1.2⟩, (hint _).1 x.2⟩
      left_inv := fun u => rfl
      right_inv := fun x => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _ }
  -- the retraction along the collar
  have hout : ∀ b : boundary 3 P, b.1.1 ∈ closure Pᶜ := fun b => by
    rw [closure_compl]
    exact fun h => (hfr _).2 h b.2
  let A : Set V := {v | v.1.1 ∈ closure Pᶜ}
  let B : Set V := {v | v.1.1 ∈ P}
  have hBW : ∀ v : B, (⟨v.1.1.1, v.2⟩ : P) ∈ range k := fun v => by
    obtain ⟨q, -, hq⟩ : (⟨v.1.1.1, v.2⟩ : P) ∈ W := by_contra fun h => v.1.2 ⟨_, h, rfl⟩
    exact ⟨q, hq⟩
  let η := hk.isEmbedding.toHomeomorph
  let ret : C(B, ↥(closure Pᶜ)) := ⟨fun v => ⟨(η.symm ⟨_, hBW v⟩).1.1.1, hout _⟩,
    (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_fst.comp
      (η.symm.continuous.comp
        ((Continuous.subtype_mk (by fun_prop) _).subtype_mk hBW))))).subtype_mk _⟩
  have hsame : ∀ v : B, v.1 ∈ A → (ret v : EuclideanSpace ℝ (Fin 3)) = v.1.1.1 := fun v hv => by
    have hb : (⟨v.1.1.1, v.2⟩ : P) ∈ boundary 3 P := by_contra fun h => by
      have h' := hv
      simp only [A, mem_ofPred_eq, closure_compl] at h'
      exact h' ((hfr _).1 h)
    have he : η.symm ⟨_, hBW v⟩ = (⟨_, hb⟩, 0) :=
      (η.symm_apply_eq).2 (Subtype.ext (hk0 ⟨_, hb⟩).symm)
    show ((η.symm ⟨_, hBW v⟩).1.1.1 : EuclideanSpace ℝ (Fin 3)) = _
    rw [he]
  classical
  let r₀ : V → ↥(closure Pᶜ) := fun v => if h : v ∈ A then ⟨v.1.1, h⟩ else
    ret ⟨v, by_contra fun h' => h (subset_closure h')⟩
  have hrB : ∀ v : B, r₀ v.1 = ret v := fun v => by
    by_cases h : v.1 ∈ A
    · exact (dif_pos h).trans (Subtype.ext (hsame v h).symm)
    · exact dif_neg h
  have hr : Continuous r₀ := by
    refine continuousOn_univ.1 ((continuousOn_iff_continuous_domRestrict.2 ?_).union_of_isClosed
      (continuousOn_iff_continuous_domRestrict.2 ?_)
      (isClosed_closure.preimage (by fun_prop : Continuous fun v : V => v.1.1))
      (hc.isClosed.preimage (by fun_prop : Continuous fun v : V => v.1.1)) |>.mono fun v _ =>
        (em (v.1.1 ∈ P)).elim Or.inr fun h => Or.inl (subset_closure h : v.1.1 ∈ closure Pᶜ))
    · exact (show Continuous fun v : A => (⟨v.1.1.1, v.2⟩ : ↥(closure Pᶜ)) from
        Continuous.subtype_mk (by fun_prop) _).congr fun v => (dif_pos v.2).symm
    · exact ret.continuous.congr fun v => (hrB v).symm
  refine ⟨R, hR.le, U, V, k, hlc.toHomeomorphOfSurjective hlcs, j.toHomotopyEquiv.trans e₀,
    hUopen, hVopen, hUV, hk0, fun u => congrArg Subtype.val (he₀ (j u)),
    fun y s => he₀ (j _), ⟨r₀, hr⟩, fun y s => ?_⟩
  have hy := (hin (y, s)).1
  refine (congrArg Subtype.val (hrB ⟨⟨_, (hin (y, s)).2⟩, (k (y, collarHeight s)).2⟩)).trans ?_
  show ((η.symm ⟨_, _⟩).1.1.1 : EuclideanSpace ℝ (Fin 3)) = y.1.1
  rw [show η.symm ⟨_, hBW ⟨⟨_, (hin (y, s)).2⟩, (k (y, collarHeight s)).2⟩⟩ = (y, collarHeight s)
    from (η.symm_apply_eq).2 (Subtype.ext (Subtype.ext rfl))]

end LowDimensionalTopology.Tower
