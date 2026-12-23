/-
Negligible storeys of every height exist.
-/
import Canon.Lemmas.DiscEmbedding.Grope.DiscUnion
import Canon.Lemmas.DiscEmbedding.Grope.GoodStage
import Canon.Lemmas.DiscEmbedding.Grope.SocketOrientation
import Canon.Lemmas.DiscEmbedding.Grope.StageStep
import Canon.Lemmas.DiscEmbedding.Grope.StoreyChildren
import Canon.Lemmas.DiscEmbedding.Grope.StoreyNegligible
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.Balance
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.Sockets
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.RetorusSockets
import Canon.Lemmas.DiscEmbedding.Tower.NullCaps

/-!
# Storeys exist

Oriented negligible discs with dual tori, crossing only themselves, become stages, negligible and
with null-homotopic lines on their tori. A disc leaving one socket of such stages may need the
socket turned. So the discs on the sockets of one kind are built one after another, each made
negligible before the next, and their tori are turned to match them; together they again are
negligible discs with dual tori, of the other orientation, and the construction repeats. What is
built on the sockets of one kind is not disturbed by turning the others. At the top the discs are
the caps. Every storey so built is negligible and has a connected complement.

## Main definitions and results

* `DiscEmbedding.TubedDiscs.IsSocketPhase`: phases which turn one kind of socket only.
* `DiscEmbedding.TubedDiscs.IsGoodStage.exists_storeys`: negligible storeys on the sockets of a
  good stage.
* `DiscEmbedding.DualTori.exists_isStorey`: negligible storeys on discs with dual tori.
-/

open Set Metric Function Filter Complex Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M]
  {o : Manifold.Orientation J M}

/-- A phase which turns the socket `s` of a torus and leaves the other socket: it is `1` near
the line of that one. -/
structure TubedDiscs.IsSocketPhase {ι : Type*} (T : TubedDiscs J M ι) (s : Bool) (e : ℂ → ℂ) :
    Prop extends T.IsTorusPhase e where
  /-- It is `1` near the other line. -/
  eq_one_line : ∀ x t : ℝ, |t| ≤ 1 / 8 →
    e ((1 + I) / 2 + (if !s then 1 else I) * (x + t * I)) = 1

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M]

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M] in
/-- Outside three sets in one go or one after another. -/
theorem interior_diff_union₃ (X P Q : Set M) :
    J.interior M \ (X ∪ P ∪ Q) = ((J.interior M \ X) \ P) \ Q := by
  simp only [Set.sdiff_sdiff, union_assoc]

omit [IsManifold J 1 M] in
/-- A single disc leaving a socket turned leaves, after a move, the socket of tubed discs with
turned tori. -/
theorem TubedDiscs.exists_straight_disc {ι : Type*} [Finite ι] (T : TubedDiscs J M ι)
    {X A : Set M} (hXc : IsClosed X) (s : Bool) (a : {pq // pq ∈ T.pairs})
    (hoff : Disjoint (T.tube a.1 ∪ T.punctured a.1) X)
    (hA : ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → T.socket s a (z, w) ∈ A →
      w = 0 ∨ ∃ m : ℤ, z.re = m)
    {j : ℤ} {D : PlumbedDiscs J M Unit} (hX : D.AttachedTo ((X ∪ ⋃ i, T.stage i) ∪ A))
    (hC : D.HasCollar () (turnCircle j (T.socket s a))) :
    ∃ (e : ℂ → ℂ) (he : T.IsSocketPhase s e) (D' : PlumbedDiscs J M Unit),
      D'.AttachedTo ((X ∪ ⋃ i, T.stage i) ∪ A) ∧
      D'.HasCollar () ((T.turn (fun _ => e) fun _ => he.toIsTorusPhase).socket s a) := by
  obtain ⟨D', Φ, hfix, -, hD', -, -, -, hC'⟩ :=
    T.exists_collarRephase_socket hXc (hoff.mono_left subset_union_right) hA D hC
  obtain ⟨e, he⟩ : ∃ e, e = if s then windingPhase j 0 else windingPhase 0 j := ⟨_, rfl⟩
  have h0 : ∀ t, bandPhase 0 t = 1 := fun t => by simp [bandPhase]
  obtain ⟨j₁, j₂, hj⟩ : ∃ j₁ j₂, e = windingPhase j₁ j₂ := by
    cases s <;> exact ⟨_, _, he⟩
  have hphase : T.IsSocketPhase s e := by
    refine ⟨⟨hj ▸ contDiff_windingPhase _ _, fun z => ?_,
      fun z l hl => hj ▸ windingPhase_add _ _ z hl,
      fun b hb => hj ▸ windingPhase_eq_one _ _ (by linarith [T.tubeRadius_pos.2.2])⟩,
      fun x t ht => ?_⟩
    · rw [hj, ← norm_pos_iff, norm_windingPhase]
      exact one_pos
    · cases s <;>
        simp [he, windingPhase, h0] <;>
        first
          | simpa using bandPhase_middle j ht
          | simpa [sub_eq_add_neg] using bandPhase_middle j (show |-t| ≤ 1 / 8 by rwa [abs_neg])
  refine ⟨e, hphase, D', fun i x hx => ?_, hC'.congr one_pos fun z w _ _ => ?_⟩
  · rw [hD']
    refine ⟨fun h => (hX i x hx).1 ?_, fun h => ?_⟩
    · rwa [← Φ.injective (hfix _ h)]
    · have hm := (hX i x hx).2 h
      rw [hfix _ hm]
      exact hm
  · cases s <;> simp [he, TubedDiscs.socket, gridCircle, TubedDiscs.turn,
      windingPhase, h0]

variable (o) in
/-- Good stages carry, on the sockets of each kind, turned suitably, and off what lies on the
others, negligible storeys of height `n` with connected complement. -/
private def HasFamilies (n : ℕ) : Prop :=
  ∀ {ι : Type u} [Finite ι] (T : TubedDiscs J M ι) {X A : Set M}
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} (s : Bool),
    T.IsGoodStage X ν o → IsCompact A → A ⊆ J.interior M →
    IsNegligible ((J.interior M \ X) \ ⋃ i, T.stage i) A →
    IsPathConnected (((J.interior M \ X) \ ⋃ i, T.stage i) \ A) →
    A ∩ (X ∪ ⋃ i, T.stage i) ⊆
      (⋃ pq : {pq // pq ∈ T.pairs}, range fun x : ℝ => T.socket (!s) pq ((x : ℂ), 0)) →
    (∀ pq, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → T.socket s pq (z, w) ∈ A →
      w.re ≤ 0 ∧ ∃ m : ℤ, z.re = m) →
    ∃ (e : (ι × ℂ) × (ι × ℂ) → ℂ → ℂ) (he : ∀ pq, T.IsSocketPhase s (e pq)),
      ∃ Q B, IsStorey J ((X ∪ ⋃ i, T.stage i) ∪ A)
          ((T.turn e fun pq => (he pq).toIsTorusPhase).socket s) n Q B ∧
        IsNegligible (((J.interior M \ X) \ ⋃ i, T.stage i) \ A) B ∧
        IsPathConnected ((((J.interior M \ X) \ ⋃ i, T.stage i) \ A) \ B)

variable [LocallyPathConnectedSpace M]

omit [LocallyPathConnectedSpace M] in
/-- Both families of storeys on the sockets of a good stage, turned suitably. -/
private theorem exists_storeys_of_hasFamilies {n : ℕ} (ih : HasFamilies.{u} o n)
    {ι : Type u} [Finite ι] (T : TubedDiscs J M ι) {X : Set M}
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} (hT : T.IsGoodStage X ν o)
    (hcS : IsPathConnected ((J.interior M \ X) \ ⋃ i, T.stage i)) :
    ∃ T' : TubedDiscs J M ι, T'.toPlumbedDiscs = T.toPlumbedDiscs ∧
      (∀ i, T'.stage i = T.stage i) ∧ (T'.kept = T.kept ∧
        T'.tube = T.tube ∧ T'.punctured = T.punctured) ∧ T'.IsGoodStage X ν o ∧
      ∃ PA A PB B, IsStorey J (X ∪ ⋃ i, T'.stage i) (T'.socket true) n PA A ∧
        IsStorey J ((X ∪ ⋃ i, T'.stage i) ∪ A) (T'.socket false) n PB B ∧
        IsNegligible ((J.interior M \ X) \ ⋃ i, T'.stage i) (A ∪ B) ∧
        IsPathConnected (((J.interior M \ X) \ ⋃ i, T'.stage i) \ (A ∪ B)) := by
  obtain ⟨e₁, he₁, PA, A, hA, hAneg, hAc⟩ :=
    ih T true hT isCompact_empty (empty_subset _) (isNegligible_empty _)
    (by simpa using hcS) (by simp) (fun pq => ⟨1, one_pos, by simp⟩)
  have hT₁ := hT.turn e₁ fun pq => (he₁ pq).toIsTorusPhase
  set T₁ := T.turn e₁ fun pq => (he₁ pq).toIsTorusPhase with hT₁def
  have hP : ⋃ i, T₁.stage i = ⋃ i, T.stage i := iUnion_congr fun i => T.stage_turn _ _ i
  rw [union_empty, ← hP] at hA
  rw [sdiff_empty, ← hP] at hAneg hAc
  obtain ⟨e₂, he₂, PB, B, hB, hBneg, hBc⟩ := ih T₁ false hT₁ hA.isCompact hA.subset_interior
    hAneg hAc hA.inter_eq_cores.subset hA.exists_socket_side
  have hT₂ := hT₁.turn e₂ fun pq => (he₂ pq).toIsTorusPhase
  set T₂ := T₁.turn e₂ fun pq => (he₂ pq).toIsTorusPhase with hT₂def
  have hP₂ : ⋃ i, T₂.stage i = ⋃ i, T₁.stage i := iUnion_congr fun i => T₁.stage_turn _ _ i
  have hA₂ : IsStorey J (X ∪ ⋃ i, T₁.stage i) (T₂.socket true) n PA A := hA.congr fun pq => by
    obtain ⟨δ, hδ, h⟩ := T₁.exists_socket_turn_eq e₂ (fun pq => (he₂ pq).toIsTorusPhase) true pq
      fun x t ht => by simpa using (he₂ _).eq_one_line x t ht
    exact ⟨δ, hδ, fun z w hz _ => h z w hz⟩
  rw [← hP₂] at hA₂ hB hBneg hBc hAneg
  exact ⟨T₂, rfl, fun i => (T₁.stage_turn _ _ i).trans (T.stage_turn _ _ i), ⟨rfl, rfl,
    funext fun pq => (T₁.punctured_turn _ _ pq).trans (T.punctured_turn _ _ pq)⟩, hT₂, PA, A, PB, B,
    hA₂, hB, hAneg.union hBneg, by rwa [← Set.sdiff_sdiff]⟩

/-- Negligible discs crossing only themselves, with dual tori, carry storeys one higher. -/
private theorem exists_isStorey_succ {n : ℕ} (ih : HasFamilies.{u} o n)
    {κ : Type u} [Finite κ] {X : Set M} {D : PlumbedDiscs J M κ}
    {C : κ → ℂ × ℂ → M} {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    (DT : DualTori J X D) (hD : D.PreservesOrientation ν o) (hXc : IsClosed X)
    (hX : D.AttachedTo X) (hc : IsPathConnected (J.interior M \ X))
    (hself : ∀ pq ∈ D.pairs, pq.1.1 = pq.2.1) (hneg : IsNegligible (J.interior M \ X) D.support)
    (hC : ∀ k, D.HasCollar k (C k)) :
    ∃ P S, IsStorey J X C (n + 1) P S ∧ IsNegligible (J.interior M \ X) S ∧
      IsPathConnected ((J.interior M \ X) \ S) := by
  obtain ⟨T, hTD, htori, -, hTneg⟩ :=
    PlumbedDiscs.exists_tubedDiscs_isNegligible hXc hX DT hneg isCompact_empty (empty_subset _)
  subst hTD
  have hT : T.IsGoodStage X ν o := .of_tori hXc hc hD hX DT htori hTneg
  -- the stages do not separate
  have hcS : IsPathConnected ((J.interior M \ X) \ ⋃ i, T.stage i) := by
    refine isPathConnected_diff_of_isFlatAt ((J.isOpen_interior (n := ∞) (by simp)).sdiff hXc) hc
      ((isClosed_iUnion_of_finite fun i => T.isClosed_stage i).preimage continuous_subtype_val)
      fun y ⟨hy, hyS⟩ => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hyS
    exact T.isFlatAt_stage hi fun hr =>
      hy.2 (T.stage_inter_eq_rim hX.stages (fun pq h => (htori pq h).1) i ▸ hr).2
  obtain ⟨T', hT'D, -, -, hT', PA, A, PB, B, hA, hB, hABneg, hABc⟩ :=
    exists_storeys_of_hasFamilies ih T hT hcS
  refine ⟨_, _, IsStorey.stage T'
    (show T'.toPlumbedDiscs.AttachedTo X by rw [hT'D]; exact hX).stages
    (fun k => show T'.toPlumbedDiscs.HasCollar k (C k) by rw [hT'D]; exact hC k) hT'.disjoint
    (show ∀ pq ∈ T'.toPlumbedDiscs.pairs, pq.1.1 = pq.2.1 by rw [hT'D]; exact hself) hA hB,
    ?_, ?_⟩
  · rw [union_assoc]
    exact hT'.negligible.union hABneg
  · rw [union_assoc, ← Set.sdiff_sdiff]
    exact hABc

variable [SecondCountableTopology M] (hdim : finrank ℝ EM = 4)

include hdim

/-- Discs on the sockets of one kind, one after another, each negligible before the next. -/
private theorem exists_children {ι : Type u} [Finite ι] (T : TubedDiscs J M ι) {X A : Set M}
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} (s : Bool)
    (hT : T.IsGoodStage X ν o) (hAc : IsCompact A) (hAint : A ⊆ J.interior M)
    (hAneg : IsNegligible ((J.interior M \ X) \ ⋃ i, T.stage i) A)
    (hcA : IsPathConnected (((J.interior M \ X) \ ⋃ i, T.stage i) \ A))
    (hA : A ∩ (X ∪ ⋃ i, T.stage i) ⊆
      (⋃ pq : {pq // pq ∈ T.pairs}, range fun x : ℝ => T.socket (!s) pq ((x : ℂ), 0)))
    (hside : ∀ pq, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → T.socket s pq (z, w) ∈ A →
      w.re ≤ 0 ∧ ∃ m : ℤ, z.re = m) :
    ∃ (e : (ι × ℂ) × (ι × ℂ) → ℂ → ℂ) (he : ∀ pq, T.IsSocketPhase s (e pq))
      (E : PlumbedDiscs J M {pq // pq ∈ T.pairs}),
      E.AttachedTo ((X ∪ ⋃ i, T.stage i) ∪ A) ∧
      (∀ pq, E.HasCollar pq ((T.turn e fun pq => (he pq).toIsTorusPhase).socket s pq)) ∧
      E.IsBalancedSelf ∧ IsNegligible (((J.interior M \ X) \ ⋃ i, T.stage i) \ A) E.support ∧
      IsPathConnected ((((J.interior M \ X) \ ⋃ i, T.stage i) \ A) \ E.support) := by
  classical
  set P := ⋃ i, T.stage i with hP
  set Z := ((J.interior M \ X) \ P) \ A with hZdef
  have hPc : IsClosed P := isClosed_iUnion_of_finite fun i => T.isClosed_stage i
  have hline : ∀ {pq : {pq // pq ∈ T.pairs}} {y : M},
      y ∈ (range fun x : ℝ => T.socket s pq ((x : ℂ), 0)) → y ∈ T.punctured pq.1 ∧ y ∈ P :=
    fun {pq y} hy => ⟨(T.core_socket_subset s pq hy).1, mem_iUnion.2 ⟨_, T.mem_stage_iff.2
      (Or.inr ⟨_, pq.2, rfl, Or.inr (T.core_socket_subset s pq hy).1⟩)⟩⟩
  suffices key : ∀ F : Finset {pq // pq ∈ T.pairs}, ∃ (e : (ι × ℂ) × (ι × ℂ) → ℂ → ℂ)
      (he : ∀ pq, T.IsSocketPhase s (e pq)) (D : F → PlumbedDiscs J M Unit),
      (∀ k, (D k).AttachedTo ((X ∪ P) ∪ A) ∧
        (D k).HasCollar () ((T.turn e fun pq => (he pq).toIsTorusPhase).socket s k.1) ∧
        (D k).IsBalancedSelf) ∧
      (Pairwise fun k l => Disjoint (D k).support (D l).support) ∧
      IsNegligible Z (⋃ k, (D k).support) ∧ IsPathConnected (Z \ ⋃ k, (D k).support) by
    have := Fintype.ofFinite {pq // pq ∈ T.pairs}
    obtain ⟨e, he, D, hD, hd, hneg, hpc⟩ := key Finset.univ
    have hd' : Pairwise fun k l : {pq // pq ∈ T.pairs} =>
        Disjoint (D ⟨k, Finset.mem_univ k⟩).support (D ⟨l, Finset.mem_univ l⟩).support :=
      fun k l hkl => hd fun h => hkl (congrArg Subtype.val h)
    obtain ⟨E, hE, -, hEs, hEb⟩ := PlumbedDiscs.exists_iUnion
      (fun k : {pq // pq ∈ T.pairs} => D ⟨k, Finset.mem_univ k⟩) hd'
    have hs : E.support = ⋃ k, (D k).support := hEs.trans <| subset_antisymm
      (iUnion_subset fun k => subset_iUnion (fun k => (D k).support) _)
      (iUnion_subset fun k => subset_iUnion_of_subset k.1 subset_rfl)
    refine ⟨e, he, E, fun k x hx => ?_, fun k => ?_, hEb fun k => (hD _).2.2, hs ▸ hneg, hs ▸ hpc⟩
    · rw [hE]
      exact (hD _).1 () x hx
    · obtain ⟨δ, hδ, h⟩ := (hD ⟨k, Finset.mem_univ k⟩).2.1
      exact ⟨δ, hδ, fun a b v h1 h2 => by rw [hE]; exact h a b v h1 h2⟩
  intro F
  induction F using Finset.induction with
  | empty =>
    exact ⟨fun _ _ => 1, fun _ => ⟨T.isTorusPhase_one, fun _ _ _ => rfl⟩, isEmptyElim,
      fun k => isEmptyElim k, fun k => isEmptyElim k,
      by simpa using isNegligible_empty Z, by simpa using hcA⟩
  | insert a F ha ih =>
    obtain ⟨e, he, D, hD, hd, hneg, hpc⟩ := ih
    set B := ⋃ k, (D k).support with hB
    have hrim : ∀ k, (D k).support ∩ ((X ∪ P) ∪ A) ⊆
        range fun x : ℝ => T.socket s k.1 ((x : ℂ), 0) := by
      rintro k y ⟨hy, hy'⟩
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      have := (hD k).2.1.rim_eq.subset
        ⟨x, mem_sphere_zero_iff_norm.2 (((hD k).1 i x hx).1 hy'), rfl⟩
      simpa only [T.socket_turn_core] using this
    have hmem : ∀ (k : F) (x : ℂ), x ∈ closedBall (0 : ℂ) 1 →
        (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball 0 (D k).radius := fun k x hx =>
      ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self (D k).radius_pos⟩
    have hBc : IsCompact B := isCompact_iUnion fun k => isCompact_iUnion fun i =>
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (((D k).contMDiffOn i).continuousOn.comp (by fun_prop) fun x hx => hmem k x hx)
    have hBint : B ⊆ J.interior M := iUnion_subset fun k => iUnion_subset fun i =>
      image_subset_iff.2 fun x hx => (D k).mem_interior i _ (hmem k x hx)
    have hABc : IsClosed (A ∪ B) := hAc.isClosed.union hBc.isClosed
    have hne : ∀ k : F, ∀ {y : M}, y ∈ (range fun x : ℝ => T.socket s k.1 ((x : ℂ), 0)) →
        y ∈ (range fun x : ℝ => T.socket s a ((x : ℂ), 0)) → False := fun k y h h' =>
      ha ((Subtype.ext (T.eq_of_mem_tube_or_punctured k.1.2 a.2 (Or.inr (hline h).1)
        (Or.inr (hline h').1)) : k.1 = a) ▸ k.2)
    have hset : ((J.interior M \ X) \ P) \ (A ∪ B) = Z \ B := Set.sdiff_sdiff.symm
    have hABneg : IsNegligible ((J.interior M \ X) \ P) (A ∪ B) := hAneg.union hneg
    have hAB : (A ∪ B) ∩ (X ∪ P) ⊆
        (⋃ pq : {pq // pq ∈ T.pairs}, range fun x : ℝ => T.socket (!s) pq ((x : ℂ), 0)) ∪
          ⋃ pq ∈ ({a} : Set {pq // pq ∈ T.pairs})ᶜ,
            range fun x : ℝ => T.socket s pq ((x : ℂ), 0) := by
      rintro y ⟨hy | hy, hy'⟩
      · exact Or.inl (hA ⟨hy, hy'⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion₂.2 ⟨k.1, fun h => ha ((mem_singleton_iff.1 h) ▸ k.2),
          hrim k ⟨hk, Or.inl hy'⟩⟩)
    obtain ⟨δ, hδ, hout⟩ := (T.isTube_socket s a).exists_circle_mem hBc.isClosed.isOpen_compl
      fun x hx => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        exact hne k (hrim k ⟨hk, Or.inl (Or.inr (hline ⟨x, rfl⟩).2)⟩) ⟨x, rfl⟩
    obtain ⟨r, hr, hsideA⟩ := hside a
    have hside' : ∀ z w : ℂ, |z.im| < min r δ → ‖w‖ < min r δ → T.socket s a (z, w) ∈ A ∪ B →
        w.re ≤ 0 ∧ ∃ m : ℤ, z.re = m := fun z w hz hw hm => hm.elim
      (hsideA z w (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)))
      fun hmB => absurd hmB
        (hout z w (hz.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)))
    obtain ⟨j, E₀, hE₀X, hE₀C⟩ := hT.exists_discs_socket hdim s a (hAc.union hBc)
      (union_subset hAint hBint) hABneg hAB ⟨min r δ, lt_min hr hδ, hside'⟩
    obtain ⟨ea, hea, E₁, hE₁X, hE₁C⟩ := T.exists_straight_disc hT.isClosed s a
      (hT.disjoint _ a.2) ⟨min r δ, lt_min hr hδ, fun z w hz hw h => Or.inr (hside' z w hz hw h).2⟩
      hE₀X hE₀C
    -- turned at its torus, the stage has dual tori for the new disc
    set Ta := T.turn (fun _ => ea) fun _ => hea.toIsTorusPhase with hTadef
    have hTa : Ta.IsGoodStage X ν o := hT.turn _ _
    have hPa : ⋃ i, Ta.stage i = P := iUnion_congr fun i => T.stage_turn _ _ i
    have hlines : ∀ (b : Bool) (pq : {pq // pq ∈ T.pairs}) (x : ℝ),
        Ta.socket b pq ((x : ℂ), 0) = T.socket b pq ((x : ℂ), 0) := fun b pq x =>
      T.socket_turn_core _ _ b pq x
    obtain ⟨DT₁⟩ := Ta.exists_dualTori_socket_of_parallel hT.isClosed s
      (f := fun _ : Unit => (a : {pq // pq ∈ Ta.pairs})) (fun _ => hTa.null_parallel s a)
      hTa.negligible hABc (by rwa [hPa])
      (injective_of_subsingleton _)
      (by
        rw [hPa]
        intro y hy
        obtain h | h := hAB hy
        · obtain ⟨pq, x, rfl⟩ := mem_iUnion.1 h
          exact Or.inl (mem_iUnion.2 ⟨pq, x, hlines (!s) pq x⟩)
        · obtain ⟨pq, hpq, x, rfl⟩ := mem_iUnion₂.1 h
          exact Or.inr (mem_iUnion₂.2 ⟨pq, fun ⟨_, he⟩ => hpq he.symm, x,
            hlines s pq x⟩))
      (fun j x hx h => (hE₁X j x (mem_closedBall_zero_iff.2 hx)).1
        (Or.inl (Or.inr (by rwa [hPa] at h))))
      (fun _ => hE₁C)
    rw [hPa] at DT₁
    have hbase : IsPathConnected (J.interior M \ ((X ∪ P) ∪ (A ∪ B))) := by
      rwa [interior_diff_union₃, hset]
    -- balanced by its dual tori, the collar kept
    obtain ⟨E, hEX, hEC', -, hEb, ⟨DT⟩⟩ := DT₁.exists_balancedDisc hdim
      (Ta.preservesOrientation_of_socket hTa.preservesOrientation fun _ => hE₁C)
      ((hT.isClosed.union hPc).union hABc) hE₁X hbase
    have hEC := hEC' _ hE₁C
    obtain ⟨E', K, -, -, hmove, hE'X, -, -, hE'b, hE'neg⟩ := DT.exists_isNegligible_moved hdim
      (Ta.preservesOrientation_of_socket hTa.preservesOrientation fun _ => hEC)
      ((hT.isClosed.union hPc).union hABc) hEX hbase
    have hE'C := hmove.hasCollar hEC
    have hE'rim : ∀ {y : M}, y ∈ E'.rim () →
        y ∈ range fun t : ℝ => T.socket s a ((t : ℂ), 0) := fun {y} hy => by
      obtain ⟨x, rfl⟩ := hE'C.rim_eq.subset hy
      exact ⟨x, (hlines s a x).symm⟩
    have hE'A : E'.AttachedTo ((X ∪ P) ∪ A) := fun i x hx =>
      ⟨fun h => (hE'X i x hx).1 (h.imp id Or.inl), fun h => Or.inl (Or.inr (hline (pq := a)
        (hE'rim ⟨x, mem_sphere_zero_iff_norm.2 h, rfl⟩)).2)⟩
    have hdisj : ∀ k, Disjoint E'.support (D k).support := fun k =>
      disjoint_left.2 fun y hy hy' => by
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
        have h1 := (hE'X i x hx).1 (Or.inr (Or.inr (mem_iUnion.2 ⟨k, hy'⟩)))
        have h2 := hE'rim ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩
        exact hne k (hrim k ⟨hy', Or.inl (Or.inr (hline h2).2)⟩) h2
    let e' : (ι × ℂ) × (ι × ℂ) → ℂ → ℂ := fun pq => if pq = a.1 then ea else e pq
    have he' : ∀ pq, T.IsSocketPhase s (e' pq) := fun pq => by
      simp only [e']
      split
      exacts [hea, he pq]
    let D' : ↥(insert a F) → PlumbedDiscs J M Unit := fun k =>
      if h : k.1 = a then E' else D ⟨k.1, Finset.mem_of_mem_insert_of_ne k.2 h⟩
    have hsupp : (⋃ k, (D' k).support) = B ∪ E'.support := by
      refine subset_antisymm (iUnion_subset fun k => ?_)
        (union_subset (iUnion_subset fun k => ?_) ?_)
      · by_cases h : k.1 = a
        · simp [D', h]
        · simp only [D', dif_neg h]
          exact subset_union_of_subset_left (subset_iUnion (fun k => (D k).support) _) _
      · refine subset_iUnion_of_subset ⟨k.1, Finset.mem_insert_of_mem k.2⟩ ?_
        simp [D', show k.1 ≠ a from fun h => ha (h ▸ k.2)]
      · refine subset_iUnion_of_subset ⟨a, Finset.mem_insert_self a F⟩ ?_
        simp [D']
    refine ⟨e', he', D', fun k => ?_, fun k l hkl => ?_, ?_, ?_⟩
    · by_cases h : k.1 = a
      · simp only [D', dif_pos h]
        refine ⟨hE'A, ?_, hE'b inferInstance hEb⟩
        rw [h, T.socket_turn_congr e' _ (e' := fun _ => ea) (fun _ => hea.toIsTorusPhase) s a
          (if_pos rfl)]
        exact hE'C
      · simp only [D', dif_neg h]
        have := hD ⟨k.1, Finset.mem_of_mem_insert_of_ne k.2 h⟩
        rw [T.socket_turn_congr e' _ (e' := e) (fun pq => (he pq).toIsTorusPhase) s k.1
          (if_neg fun h' => h (Subtype.ext h'))]
        exact this
    · by_cases h : k.1 = a <;> by_cases h' : l.1 = a <;> simp only [D', h, h', ↓reduceDIte]
      · exact absurd (Subtype.ext (h.trans h'.symm)) hkl
      · exact hdisj _
      · exact (hdisj _).symm
      · exact hd fun e => hkl (Subtype.ext (congrArg (fun q : ↥F => q.1) e))
    · rw [hsupp]
      exact hneg.union (by rwa [interior_diff_union₃, hset] at hE'neg)
    · rw [hsupp, ← Set.sdiff_sdiff, ← hset, ← interior_diff_union₃]
      exact E'.isPathConnected_diff_support_of_isOpen
        ((J.isOpen_interior (n := ∞) (by simp)).sdiff
          ((hT.isClosed.union hPc).union hABc))
        hE'X.rim_notMem hbase

/-- All heights. -/
private theorem hasFamilies (n : ℕ) : HasFamilies.{u} o n := by
  induction n with
  | zero =>
    intro ι _ T X A ν s hT hAc hAint hAneg hcA hA hside
    obtain ⟨e, he, E, hEX, hEC, hEb, hEneg, hEc⟩ :=
      exists_children hdim T s hT hAc hAint hAneg hcA hA hside
    exact ⟨e, he, _, E.support, IsStorey.caps E hEX hEC hEb, hEneg, hEc⟩
  | succ n ih =>
    intro ι _ T X A ν s hT hAc hAint hAneg hcA hA hside
    obtain ⟨e, he, E, hEX, hEC, hEb, hEneg, -⟩ :=
      exists_children hdim T s hT hAc hAint hAneg hcA hA hside
    have hT₁ := hT.turn e fun pq => (he pq).toIsTorusPhase
    set T₁ := T.turn e fun pq => (he pq).toIsTorusPhase
    have hP : ⋃ i, T₁.stage i = ⋃ i, T.stage i := iUnion_congr fun i => T.stage_turn _ _ i
    have hA' : A ∩ (X ∪ ⋃ i, T₁.stage i) ⊆
        (⋃ pq : {pq // pq ∈ T₁.pairs}, range fun x : ℝ => T₁.socket (!s) pq ((x : ℂ), 0)) ∪
          ⋃ pq ∈ (range (id : {pq // pq ∈ T₁.pairs} → _))ᶜ,
            range fun x : ℝ => T₁.socket s pq ((x : ℂ), 0) := by
      rw [hP]
      refine hA.trans (subset_union_of_subset_left (iUnion_mono fun pq => ?_) _)
      rintro _ ⟨x, rfl⟩
      exact ⟨x, T.socket_turn_core _ _ _ pq x⟩
    rw [← hP] at hEX hEneg hAneg hcA ⊢
    obtain ⟨DT⟩ := T₁.exists_dualTori_socket_of_parallel hT.isClosed s
      (fun pq => hT₁.null_parallel s pq) hT₁.negligible hAc.isClosed hAneg injective_id hA'
      (fun j x hx h => (hEX j x (mem_closedBall_zero_iff.2 hx)).1 (Or.inl (Or.inr h))) hEC
    obtain ⟨Q, S, hS, hSneg, hSc⟩ := exists_isStorey_succ ih DT
      (T₁.preservesOrientation_of_socket hT₁.preservesOrientation hEC)
      ((hT.isClosed.union (isClosed_iUnion_of_finite fun i => T₁.isClosed_stage i)).union
        hAc.isClosed) hEX
      (by rwa [interior_diff_union₃]) hEb.1 (by rwa [interior_diff_union₃]) (C := T₁.socket s) hEC
    rw [interior_diff_union₃] at hSneg hSc
    exact ⟨e, he, Q, S, hS, hSneg, hSc⟩

/-- **Storeys on the sockets of a good stage.** After its tori are turned, its discs, tubes and
punctured tori kept, a good stage whose complement is connected carries storeys of every height on
both families of its sockets. -/
theorem TubedDiscs.IsGoodStage.exists_storeys {ι : Type u} [Finite ι] {T : TubedDiscs J M ι}
    {X : Set M} {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    (hT : T.IsGoodStage X ν o)
    (hcS : IsPathConnected ((J.interior M \ X) \ ⋃ i, T.stage i)) (n : ℕ) :
    ∃ T' : TubedDiscs J M ι, T'.toPlumbedDiscs = T.toPlumbedDiscs ∧
      (∀ i, T'.stage i = T.stage i) ∧ (T'.kept = T.kept ∧
        T'.tube = T.tube ∧ T'.punctured = T.punctured) ∧ T'.IsGoodStage X ν o ∧
      ∃ PA A PB B, IsStorey J (X ∪ ⋃ i, T'.stage i) (T'.socket true) n PA A ∧
        IsStorey J ((X ∪ ⋃ i, T'.stage i) ∪ A) (T'.socket false) n PB B ∧
        IsNegligible ((J.interior M \ X) \ ⋃ i, T'.stage i) (A ∪ B) ∧
        IsPathConnected (((J.interior M \ X) \ ⋃ i, T'.stage i) \ (A ∪ B)) :=
  exists_storeys_of_hasFamilies (hasFamilies hdim n) T hT hcS

/-- **Storeys exist.** Negligible oriented discs crossing only themselves, with dual tori,
attached to a closed set `X` not separating the interior, give storeys of every positive height on
their circles, negligible off `X` and with connected complement there. -/
theorem DualTori.exists_isStorey {κ : Type u} [Finite κ] {X : Set M} {D : PlumbedDiscs J M κ}
    {C : κ → ℂ × ℂ → M} {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    (DT : DualTori J X D) (hD : D.PreservesOrientation ν o) (hXc : IsClosed X)
    (hX : D.AttachedTo X) (hc : IsPathConnected (J.interior M \ X))
    (hself : ∀ pq ∈ D.pairs, pq.1.1 = pq.2.1) (hneg : IsNegligible (J.interior M \ X) D.support)
    (hC : ∀ k, D.HasCollar k (C k)) (n : ℕ) :
    ∃ P S, IsStorey J X C (n + 1) P S ∧ IsNegligible (J.interior M \ X) S ∧
      IsPathConnected ((J.interior M \ X) \ S) :=
  exists_isStorey_succ (hasFamilies hdim n) DT hD hXc hX hc hself hneg hC

end DiscEmbedding
