/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.JoinOriented
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Join

/-!
# Systems on the pieces of a disjoint union

When a space is made of two open and closed pieces and a glued system has a part on each, its
state sum with a functional that is a product over the pieces is the product of the two sums, with
no condition on the functionals.  The system is oriented exactly if its parts are.

## Main results

* `FurtherProofs.HQFTComparison.systemSumWith_mul`: the sum on two pieces.
* `FurtherProofs.HQFTComparison.isOriented_union`: the union of oriented parts is oriented.
* `FurtherProofs.HQFTComparison.isOriented_part`: the parts of an oriented system are oriented.
* `FurtherProofs.HQFTComparison.isGlued_part`: the parts of a glued system are glued.
-/

open Set Function Topology AlgebraicTopology HQFT DefectTQFT DefectTQFT.TetraSystem
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem _root_.StateSum
open Relation (EqvGen)
open scoped Manifold ContDiff Classical

universe w' v'

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- Taking values elsewhere from a map that agrees there changes nothing. -/
theorem piecewise_eq_left {Z V : Type*} {A : Finset Z} {f g : Z → V}
    (h : ∀ x ∉ A, f x = g x) : A.piecewise f g = f :=
  funext fun x => by
    by_cases hx : x ∈ A
    · exact Finset.piecewise_eq_of_mem _ _ _ hx
    · exact (Finset.piecewise_eq_of_notMem _ _ _ hx).trans (h x hx).symm

section Sum

variable {W W₁ W₂ : Type} [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {B : Set W} {B₁ : Set W₁} {B₂ : Set W₂} {T₁ : TetraSystem W₁ B₁} {T₂ : TetraSystem W₂ B₂}
  {U : TetraSystem W B} {i₁ : C(W₁, W)} {i₂ : C(W₂, W)} {ι₁ : Fin T₁.card → Fin U.card}
  {ι₂ : Fin T₂.card → Fin U.card} {G : Type w'} [Group G] {ρ : PathDegree W G}
  {ρ₁ : PathDegree W₁ G} {ρ₂ : PathDegree W₂ G} {k : Type*} [Field k] {J I₀ : Type*}
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k)
  (c : k) [Nonempty J] [Nonempty I₀]

/-- **The sum on two pieces is the product**, for any functionals of the labels and states. -/
theorem systemSumWith_mul (e : Fin T₁.card ⊕ Fin T₂.card ≃ Fin U.card)
    (he₁ : ∀ t, e (Sum.inl t) = ι₁ t) (he₂ : ∀ t, e (Sum.inr t) = ι₂ t)
    (h₁ : IsPart T₁ U i₁ ι₁) (h₂ : IsPart T₂ U i₂ ι₂) (hU : U.IsGlued)
    (hρ₁ : ∀ {x y : W₁} (p : Path x y), ρ₁.deg p = ρ.deg (p.map i₁.continuous))
    (hρ₂ : ∀ {x y : W₂} (p : Path x y), ρ₂.deg p = ρ.deg (p.map i₂.continuous))
    (hc : c ≠ 0) (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0) (hdisj : Disjoint (range i₁) (range i₂))
    (Φ₁ : (W₁ → J) → (W₁ → I₀) → k) (Φ₂ : (W₂ → J) → (W₂ → I₀) → k) :
    systemSumWith ρ U gp gn col st d c
        (fun χ s => Φ₁ (χ ∘ i₁) (s ∘ i₁) * Φ₂ (χ ∘ i₂) (s ∘ i₂)) =
      systemSumWith ρ₁ T₁ gp gn col st d c Φ₁ * systemSumWith ρ₂ T₂ gp gn col st d c Φ₂ := by
  set b : ∀ {Z : Type}, Z → J := fun _ => Classical.arbitrary J
  set b' : ∀ {Z : Type}, Z → I₀ := fun _ => Classical.arbitrary I₀
  let Ψ₁ : (W₁ → J) → (W₁ → I₀) → k := fun χ s =>
    Φ₁ (T₁.edgeCentres.piecewise χ b) (T₁.faceCentres.piecewise s b')
  let Ψ₂ : (W₂ → J) → (W₂ → I₀) → k := fun χ s =>
    Φ₂ (T₂.edgeCentres.piecewise χ b) (T₂.faceCentres.piecewise s b')
  have hone : ∀ {Z : Type} [TopologicalSpace Z] {A : Set Z} (T : TetraSystem Z A)
      (σ : PathDegree Z G) (Φ : (Z → J) → (Z → I₀) → k),
      systemSumWith σ T gp gn col st d c (fun χ s =>
          Φ (T.edgeCentres.piecewise χ b) (T.faceCentres.piecewise s b')) =
        systemSumWith σ T gp gn col st d c Φ := fun T σ Φ => by
    unfold systemSumWith
    refine congrArg _ (assignSum_congr fun χ _ hχ => ?_)
    refine congrArg _ (assignSum_congr fun s _ hs => ?_)
    dsimp only
    rw [piecewise_eq_left hχ, piecewise_eq_left hs]
  obtain ⟨hE, hF, -⟩ := image_union_eq e he₁ he₂ h₁ h₂
  have hout₁ : ∀ (A : Finset W₁) (A' : Finset W₂) x, x ∉ A → i₁ x ∉ A.image i₁ ∪ A'.image i₂ := by
    intro A A' x hx hm
    rcases Finset.mem_union.1 hm with h | h
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      exact hx (h₁.injective e ▸ hy)
    · obtain ⟨y, -, e⟩ := Finset.mem_image.1 h
      exact disjoint_left.1 hdisj (mem_range_self x) ⟨y, e⟩
  have hout₂ : ∀ (A : Finset W₁) (A' : Finset W₂) x, x ∉ A' → i₂ x ∉ A.image i₁ ∪ A'.image i₂ := by
    intro A A' x hx hm
    rcases Finset.mem_union.1 hm with h | h
    · obtain ⟨y, -, e⟩ := Finset.mem_image.1 h
      exact disjoint_right.1 hdisj (mem_range_self x) ⟨y, e⟩
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      exact hx (h₂.injective e ▸ hy)
  have key := systemSumWith_union_disjoint gp gn col st d c e he₁ he₂ h₁ h₂ hU hρ₁ hρ₂ hc hd
    hdisj (Φ₁ := Ψ₁) (Φ₂ := Ψ₂)
    (fun χ χ' s s' hχ hs => congrArg₂ Φ₁ (Finset.piecewise_congr _ hχ fun _ _ => rfl)
      (Finset.piecewise_congr _ hs fun _ _ => rfl))
    (fun χ χ' s s' hχ hs => congrArg₂ Φ₂ (Finset.piecewise_congr _ hχ fun _ _ => rfl)
      (Finset.piecewise_congr _ hs fun _ _ => rfl))
  refine Eq.trans ?_ (key.trans (congrArg₂ (· * ·) (hone T₁ ρ₁ Φ₁) (hone T₂ ρ₂ Φ₂)))
  unfold systemSumWith
  refine congrArg _ (assignSum_congr fun χ _ hχ => ?_)
  refine congrArg _ (assignSum_congr fun s _ hs => ?_)
  simp only [Ψ₁, Ψ₂]
  rw [piecewise_eq_left (f := χ ∘ i₁) (g := b) fun x hx => hχ _ (hE ▸ hout₁ _ _ x hx),
    piecewise_eq_left (f := χ ∘ i₂) (g := b) fun x hx => hχ _ (hE ▸ hout₂ _ _ x hx),
    piecewise_eq_left (f := s ∘ i₁) (g := b') fun x hx => hs _ (hF ▸ hout₁ _ _ x hx),
    piecewise_eq_left (f := s ∘ i₂) (g := b') fun x hx => hs _ (hF ▸ hout₂ _ _ x hx)]

end Sum

section Glued

variable {W W₁ : Type} [TopologicalSpace W] [TopologicalSpace W₁] {B : Set W} {B₁ : Set W₁}
  {T : TetraSystem W B} {T₁ : TetraSystem W₁ B₁} {i : C(W₁, W)} {ι : Fin T₁.card → Fin T.card}

/-- In an open and closed part, the faces glued in the whole system are glued in the part. -/
theorem mate_part (h : IsPart T₁ T i ι) {a c : Fin T₁.card × Fin 4}
    (hac : T.mate (ι a.1, a.2) = some (ι c.1, c.2)) : T₁.mate a = some c := by
  have hcell : T₁.cell a.1 (stdSimplex.map a.2.succAbove stdSimplex.barycenter) =
      T₁.cell c.1 (stdSimplex.map c.2.succAbove stdSimplex.barycenter) := h.injective <| by
    rw [← h.cell_eq, ← h.cell_eq]
    exact T.cell_face _ _ hac _
  have only : ∀ {j l : Fin 4},
      stdSimplex.map j.succAbove (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) l = 0 → l = j :=
    fun h => (faceMiddle_eq_zero_iff _ _).1 h
  rcases T₁.cell_injective _ _ _ _ (card_zero_face_barycenter a.2) hcell with
    ⟨e₁, e₂⟩ | ⟨j, j', hm, hj, hj', -⟩
  · have e : a.2 = c.2 := only (e₂ ▸ stdSimplex.map_succAbove_apply_self a.2 _)
    exact absurd (show T.mate (ι c.1, c.2) = some (ι c.1, c.2) by rwa [e₁, e] at hac)
      (T.mate_ne _)
  · rwa [only hj, only hj'] at hm

/-- A part free at a face is free there in the whole system and conversely. -/
theorem mate_part_eq_none_iff (h : IsPart T₁ T i ι) (hB : ∀ x, i x ∈ B ↔ x ∈ B₁)
    (a : Fin T₁.card × Fin 4) : T.mate (ι a.1, a.2) = none ↔ T₁.mate a = none := by
  set y := stdSimplex.map a.2.succAbove (stdSimplex.barycenter : stdSimplex ℝ (Fin 3))
  have hy : (Finset.univ.filter fun l => y l = 0).card ≤ 1 := card_zero_face_barycenter a.2
  have key : ∀ (P : Fin 4 → Prop), (∃ j, y j = 0 ∧ P j) ↔ P a.2 := fun P =>
    ⟨fun ⟨j, hj, hP⟩ => (faceMiddle_eq_zero_iff a.2 j).1 hj ▸ hP,
      fun hP => ⟨a.2, stdSimplex.map_succAbove_apply_self a.2 _, hP⟩⟩
  have e := (h.cell_eq a.1 y).symm ▸ hB (T₁.cell a.1 y)
  rw [T.mem_boundary _ y hy, T₁.mem_boundary _ y hy, key (fun j => T.mate (ι a.1, j) = none),
    key (fun j => T₁.mate (a.1, j) = none)] at e
  exact e

/-- **A part of a glued system that no other tetrahedron meets is glued.** -/
theorem isGlued_part (h : IsPart T₁ T i ι) (hι : Injective ι) (hT : T.IsGlued)
    (hsat : ∀ t, (∃ y, T.cell t y ∈ range i) → t ∈ range ι) : T₁.IsGlued := by
  intro x x' hx
  let R : Fin T.card × stdSimplex ℝ (Fin 4) → Fin T.card × stdSimplex ℝ (Fin 4) → Prop :=
    fun u v => (∀ a, ι a = u.1 → ∃ c, ι c = v.1 ∧ EqvGen T₁.Glue (a, u.2) (c, v.2)) ∧
      ∀ a, ι a = v.1 → ∃ c, ι c = u.1 ∧ EqvGen T₁.Glue (a, v.2) (c, u.2)
  have step : ∀ {u v : Fin T.card × stdSimplex ℝ (Fin 4)} {j j' : Fin 4}
      {q : stdSimplex ℝ (Fin 3)}, T.mate (u.1, j) = some (v.1, j') →
      u.2 = stdSimplex.map j.succAbove q → v.2 = stdSimplex.map j'.succAbove q →
      ∀ a, ι a = u.1 → ∃ c, ι c = v.1 ∧ EqvGen T₁.Glue (a, u.2) (c, v.2) := by
    intro u v j j' q hm hu hv a ha
    obtain ⟨c, hc⟩ := hsat v.1 ⟨stdSimplex.map j'.succAbove q, by
      rw [← T.cell_face _ _ hm q, ← ha, h.cell_eq]
      exact mem_range_self _⟩
    exact ⟨c, hc, EqvGen.rel _ _ ⟨j, j', q, mate_part h (a := (a, j)) (c := (c, j'))
      (by rw [ha, hc]; exact hm), hu, hv⟩⟩
  have hR : ∀ {u v}, EqvGen T.Glue u v → R u v := fun {u v} huv => by
    induction huv with
    | rel u v huv =>
      obtain ⟨j, j', q, hm, hu, hv⟩ := huv
      exact ⟨step hm hu hv, step (T.mate_symm _ _ hm) hv hu⟩
    | refl u => exact ⟨fun a ha => ⟨a, ha, EqvGen.refl _⟩, fun a ha => ⟨a, ha, EqvGen.refl _⟩⟩
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' =>
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · obtain ⟨c, hc, hac⟩ := ih.1 a ha
        obtain ⟨c', hc', hcc⟩ := ih'.1 c hc
        exact ⟨c', hc', hac.trans _ _ _ hcc⟩
      · obtain ⟨c, hc, hac⟩ := ih'.2 a ha
        obtain ⟨c', hc', hcc⟩ := ih.2 c hc
        exact ⟨c', hc', hac.trans _ _ _ hcc⟩
  obtain ⟨c, hc, hxc⟩ := (hR (hT (ι x.1, x.2) (ι x'.1, x'.2) (by
    rw [h.cell_eq, h.cell_eq, hx]))).1 x.1 rfl
  rwa [hι hc] at hxc

end Glued

section Oriented

variable {X : Type v'} [TopologicalSpace X] {x : X} {E E' E'' : XCobordism.{0} X x 2}
  (U : E.DisjointUnion E' E'')

/-- The first piece in a disjoint union of X-cobordisms. -/
def unionMapLeft : C(E.W, E''.W) :=
  ⟨U.i, U.isLocalDiffeomorph_i.contMDiff.continuous⟩

/-- The second piece in a disjoint union of X-cobordisms. -/
def unionMapRight : C(E'.W, E''.W) :=
  ⟨U.j, U.isLocalDiffeomorph_j.contMDiff.continuous⟩

/-- A local cycle of a piece, with a chain off the point, is one of the whole. -/
theorem isLocalCycleAt_push_add {a : C(E.W, E''.W)}
    (hal : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a) (hai : Injective a)
    (hap : E.orientation.IsPreserving E''.orientation a) {w : E.W}
    (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w) {z : singularChain E.W 3}
    (hz : Manifold.IsLocalCycleAt E.orientation.toOrientation z w) {u : singularChain E''.W 3}
    (hu : u ∈ singularChainsIn E''.W {a w}ᶜ 3) :
    Manifold.IsLocalCycleAt E''.orientation.toOrientation (singularChainPush 3 a z + u) (a w) :=
  (Manifold.IsLocalCycleAt.push finrank_euclideanSpace_fin a hw
    (((hal w).isInteriorPoint_iff (by simp)).1 hw) ((hal w).mdifferentiableAt (by simp))
    ((E.orientation.preservesAt_toOrientation_iff E''.orientation w).2 (hap w))
    (fun _ h => hai h) hz).of_homologousRel ⟨0, u, hu, by rw [map_zero]; abel⟩

variable {T : TetraSystem E.W ((𝓡∂ (2 + 1)).boundary E.W)}
  {T'' : TetraSystem E''.W ((𝓡∂ (2 + 1)).boundary E''.W)}

/-- The chain of a system with two parts is the sum of their chains. -/
theorem chain_eq_add {W₂ : Type} [TopologicalSpace W₂]
    {B₂ : Set W₂} {T₂ : TetraSystem W₂ B₂} {a : C(E.W, E''.W)}
    {b : C(W₂, E''.W)} (e : Fin T.card ⊕ Fin T₂.card ≃ Fin T''.card)
    (h₁ : IsPart T T'' a (e ∘ Sum.inl)) (h₂ : IsPart T₂ T'' b (e ∘ Sum.inr)) :
    T''.chain = singularChainPush 3 a T.chain + singularChainPush 3 b T₂.chain := by
  simp only [TetraSystem.chain, map_sum, singularChainPush_single_ofMap]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => ?_) (Finset.sum_congr rfl fun t _ => ?_)
  · rw [show T''.cell (e (Sum.inl t)) = a.comp (T.cell t) from ContinuousMap.ext (h₁.cell_eq t),
      show T''.positive (e (Sum.inl t)) = T.positive t from h₁.positive_eq t]
  · rw [show T''.cell (e (Sum.inr t)) = b.comp (T₂.cell t) from ContinuousMap.ext (h₂.cell_eq t),
      show T''.positive (e (Sum.inr t)) = T₂.positive t from h₂.positive_eq t]

/-- **The union of oriented systems on two pieces is oriented.** -/
theorem isOriented_union {T' : TetraSystem E'.W ((𝓡∂ (2 + 1)).boundary E'.W)}
    (e : Fin T.card ⊕ Fin T'.card ≃ Fin T''.card)
    (h₁ : IsPart T T'' (unionMapLeft U) (e ∘ Sum.inl))
    (h₂ : IsPart T' T'' (unionMapRight U) (e ∘ Sum.inr))
    (hT : T.IsOriented E.orientation.toOrientation)
    (hT' : T'.IsOriented E'.orientation.toOrientation) :
    T''.IsOriented E''.orientation.toOrientation := by
  refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin,
    T''.boundary_chain_mem ((𝓡∂ 3).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)), fun z hz => ?_⟩
  rw [chain_eq_add e h₁ h₂]
  rcases (codisjoint_iff.1 U.isCompl_range.codisjoint).ge (mem_univ z) with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · have hw := ((U.isLocalDiffeomorph_i w).isInteriorPoint_iff (by simp)).2 hz
    exact isLocalCycleAt_push_add (a := unionMapLeft U) U.isLocalDiffeomorph_i U.injective_i
      U.isPreserving_i hw ((Manifold.isFundamentalCycle_iff.1 hT).2.2 w hw)
      (singularChainPush_mem_singularChainsIn_of_forall _ (unionMapRight U) (T := {U.i w}ᶜ)
        (fun q (hq : U.j q = U.i w) =>
          disjoint_right.1 U.isCompl_range.disjoint (mem_range_self q) ⟨w, hq.symm⟩) _)
  · have hw := ((U.isLocalDiffeomorph_j w).isInteriorPoint_iff (by simp)).2 hz
    rw [add_comm (singularChainPush 3 (unionMapLeft U) T.chain)]
    exact isLocalCycleAt_push_add (a := unionMapRight U) U.isLocalDiffeomorph_j U.injective_j
      U.isPreserving_j hw ((Manifold.isFundamentalCycle_iff.1 hT').2.2 w hw)
      (singularChainPush_mem_singularChainsIn_of_forall _ (unionMapLeft U) (T := {U.j w}ᶜ)
        (fun q (hq : U.i q = U.j w) =>
          disjoint_left.1 U.isCompl_range.disjoint (mem_range_self q) ⟨w, hq.symm⟩) _)

/-- **A part of an oriented system on an open and closed piece is oriented.** -/
theorem isOriented_part {a : C(E.W, E''.W)}
    (hal : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a) (hai : Injective a)
    (hap : E.orientation.IsPreserving E''.orientation a) {W₂ : Type} [TopologicalSpace W₂]
    {B₂ : Set W₂}
    {T₂ : TetraSystem W₂ B₂} {b : C(W₂, E''.W)} (hb : IsOpenEmbedding b)
    (hc : IsCompl (range a) (range b)) (e : Fin T.card ⊕ Fin T₂.card ≃ Fin T''.card)
    (h₁ : IsPart T T'' a (e ∘ Sum.inl)) (h₂ : IsPart T₂ T'' b (e ∘ Sum.inr))
    (hT : T''.IsOriented E''.orientation.toOrientation) :
    T.IsOriented E.orientation.toOrientation := by
  refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin,
    T.boundary_chain_mem ((𝓡∂ 3).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)), fun w hw => ?_⟩
  obtain ⟨t, -, -⟩ := T.cell_surjective w
  have hne : T.cell t TetraSystem.centre ≠ T.cell t (stdSimplex.vertex 0) := by
    intro heq
    have h4 : ∀ i, (TetraSystem.centre : stdSimplex ℝ (Fin 4)) i ≠ 0 := fun i => by
      show (1 / 4 : ℝ) ≠ 0
      norm_num
    rcases T.cell_injective t t _ _
        (Finset.card_le_one.2 fun i hi => absurd (Finset.mem_filter.1 hi).2 (h4 i)) heq with
      ⟨-, h⟩ | ⟨j, -, -, hj, -, -⟩
    · exact h4 1 ((DFunLike.congr_fun h 1).trans (by simp [stdSimplex.vertex_coe]))
    · exact h4 j hj
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ≠ w := by
    by_cases h : T.cell t TetraSystem.centre = w
    exacts [⟨_, fun h' => hne (h.trans h'.symm)⟩, ⟨_, h⟩]
  have ha := isOpenEmbedding_of_isLocalDiffeomorph hal hai
  let r : C(E''.W, E.W) := glueMap ha hb hc (ContinuousMap.id _) (ContinuousMap.const _ x₀)
  have hra : ∀ p, r (a p) = p := glueMap_left ha hb hc _ _
  have hrb : ∀ q, r (b q) = x₀ := glueMap_right ha hb hc _ _
  have hcomp : (⇑r ∘ a) = id := funext hra
  have hrd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) r (a w) :=
    ((hal w).contMDiffAt_comp_iff.1 (hcomp.symm ▸ contMDiffAt_id)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hloc := (Manifold.isFundamentalCycle_iff.1 hT).2.2 (a w)
    (((hal w).isInteriorPoint_iff (by simp)).1 hw)
  rw [chain_eq_add e h₁ h₂] at hloc
  have hpush := Manifold.IsLocalCycleAt.push (o' := E.orientation.toOrientation)
    finrank_euclideanSpace_fin r (x := a w) (((hal w).isInteriorPoint_iff (by simp)).1 hw)
    (by rw [hra]; exact hw) hrd
    (Manifold.Orientation.PreservesAt.of_comp_right
      ((E.orientation.preservesAt_toOrientation_iff E''.orientation w).2 (hap w))
      (by rw [hcomp]; exact Manifold.Orientation.preservesAt_id _ w) hrd
      ((hal w).mdifferentiableAt (by simp)))
    (fun y hy => by
      rcases (codisjoint_iff.1 hc.codisjoint).ge (mem_univ y) with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · rw [hra, hra] at hy
        rw [hy]
      · rw [hrb, hra] at hy
        exact absurd hy hx₀) hloc
  have he : ∀ {V : Type} [TopologicalSpace V] (f : C(V, E''.W)) {A : Set V}
      (S : TetraSystem V A) (g : C(V, E.W)), (∀ v, r (f v) = g v) →
      ∀ t : Fin S.card, r.comp (f.comp (S.cell t)) = g.comp (S.cell t) :=
    fun f _ S g hg t => ContinuousMap.ext fun y => hg _
  have hchain : singularChainPush 3 r
      (singularChainPush 3 a T.chain + singularChainPush 3 b T₂.chain) =
      T.chain + singularChainPush 3 (ContinuousMap.const _ x₀ : C(W₂, E.W)) T₂.chain := by
    simp only [TetraSystem.chain, map_add, map_sum, singularChainPush_single_ofMap,
      he a T (ContinuousMap.id _) hra, he b T₂ (ContinuousMap.const _ x₀) hrb,
      ContinuousMap.id_comp]
  rw [hchain, hra] at hpush
  refine hpush.of_homologousRel
    ⟨0, -singularChainPush 3 (ContinuousMap.const _ x₀ : C(W₂, E.W)) T₂.chain,
      Submodule.neg_mem _ (singularChainPush_mem_singularChainsIn_of_forall _ _ (T := {w}ᶜ)
        (fun _ h => hx₀ h) _), by rw [map_zero]; abel⟩

end Oriented

end FurtherProofs.HQFTComparison

end
