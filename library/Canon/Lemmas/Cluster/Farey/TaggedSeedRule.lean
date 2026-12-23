/-
Tagged flips mutate the seeds of tagged triangulations.
-/
import Canon.Lemmas.Cluster.Farey.TaggedCoefficient
import Canon.Lemmas.Cluster.Farey.TaggedExchange

/-!
# Mutations of the seeds of tagged triangulations

A seed of a tagged triangulation is sent by mutation to a seed of the tagged triangulation with
one tagged arc flipped, and renumbered tagged triangulations have renumbered seeds.

* `Cluster.Farey.CuspModel.IsTaggedSeed.mutate`, `IsTaggedSeed.relabel`.
-/

open Set FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra

namespace Cluster.Farey.CuspModel

variable {D L : Type*} [Field L] {H : Chart D L} {G C κ₀ : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [IsFareyAction G C] {label : Sym2 C → Option κ₀} {π : C × C × C → D}
  {M : CuspModel H G label π} [Finite D] {P F : Type*} [CoefficientSemifield P] [Field F]
  {E : H.Evaluation P F}
  {S X ι : Type*} [TopologicalSpace S] [TopologicalSpace X] [MulAction G X]
  [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}
  {T V V' : FareySet.IdealTriangulation G p cusp ι} {hι : T.HasEnoughEdges}
  {κ : Type*} {Y : κ → ArcOrbit C G} {e : κ ↪ ι} {σ : Set (CuspOrbit C G)}

omit [Finite D] [IsFareyAction G C] in
/-- The coefficient at an arc from the two faces at one of its lifts. -/
theorem IsArcCoefficient.eq_of_corners (hV : V.ArcsAt Y e) {i : κ} {y : P}
    (hy : M.IsArcCoefficient E σ Y i y) {a b c d : C}
    (h₁ : IdealTriangulation.IsCorner V.label a b c)
    (h₂ : IdealTriangulation.IsCorner V.label c d a) (hi : Quotient.mk _ s(a, c) = (Y i).1) :
    y = M.coefficient E (mark σ a) (mark σ b) (mark σ c) (mark σ d) :=
  hy a b c d h₁.1 h₂.1 hi ((isSideOf_iff hV (IsEdge.ne (T := V) h₁.2.1)).2 h₁.2.1)
    ((isSideOf_iff hV (IsEdge.ne (T := V) h₁.2.2.1)).2 h₁.2.2.1)
    ((isSideOf_iff hV (IsEdge.ne (T := V) h₂.2.1)).2 h₂.2.1)
    ((isSideOf_iff hV (IsEdge.ne (T := V) h₂.2.2.1)).2 h₂.2.2.1)

omit [IsFareyAction G C] in
/-- Every arc of a triangulation has a face on each side of one of its lifts. -/
theorem exists_corners_at (hV : V.ArcsAt Y e) (i : κ) :
    ∃ a b c d : C, IdealTriangulation.IsCorner V.label a b c ∧
      IdealTriangulation.IsCorner V.label c d a ∧ Quotient.mk _ s(a, c) = (Y i).1 := by
  obtain ⟨t, hti, hts, hYi⟩ := (Y i).exists_mk
  have ht : Quotient.mk _ t = (Y i).1 := by rw [← hYi]; rfl
  induction t using Sym2.ind with
  | _ a c =>
  have hac : V.IsEdge s(a, c) := V.isEdge_of_label_eq_some (hV.label_eq_iff.2 ht)
  obtain ⟨u, hu⟩ := hti a c rfl
  obtain ⟨w, hw⟩ := hti c a Sym2.eq_swap
  obtain ⟨b, hb, e1, e2⟩ := V.exists_face hac hu
  obtain ⟨d, hd, e3, e4⟩ := V.exists_face (V.isEdge_comm.1 hac) hw
  exact ⟨a, b, c, d, ⟨hb, e1, e2, V.isEdge_comm.1 hac⟩, ⟨hd, e3, e4, hac⟩, ht⟩

variable [DecidableEq ι] [DecidableEq κ] [Fintype κ]

omit [DecidableEq ι] [Fintype κ] in
/-- When a loop is exchanged, the coefficient at the arc it encloses, with the tag changed at the
puncture, is that at this arc after the exchange. -/
theorem isArcCoefficient_loop_iff (hR : M.ExchangeRules E) {k : κ} {x' : ArcOrbit C G}
    (hY : (T.arcSystem hι).IsTriangulation (range Y))
    (hV : V.ArcsAt Y e) (hV' : V'.ArcsAt (Function.update Y k x') e) (hf : V.IsFlip V' (e k))
    {i : κ} (hik : i ≠ k) {o : CuspOrbit C G} (hl : IsLoopAround (Y k) (Y i) o) (y : P) :
    M.IsArcCoefficient E (symmDiff {o} σ) (Y ∘ Equiv.swap i k) i y ↔
      M.IsArcCoefficient E σ (Function.update Y k x') i y := by
  obtain ⟨b, u, g, rfl, hg, horb, ha, hlk⟩ := id hl
  have hlabi : V.label s(b, u) = some (e i) := hV.label_eq_iff.2 ha.symm
  have hlabk : V.label s(u, g • u) = some (e k) := hV.label_eq_iff.2 hlk.symm
  have hbu := V.isEdge_of_label_eq_some hlabi
  have hug := V.isEdge_of_label_eq_some hlabk
  have hfold := isCorner_of_turnsOnce hg hbu hug
  obtain ⟨hil, -⟩ := ArcOrbit.isSimplePair_of_mk_eq hlk.symm
  obtain ⟨w, hw⟩ := hil u (g • u) rfl
  obtain ⟨t, ht, et1, et2⟩ := V.exists_face hug hw
  have hsq : V.IsLiftedSquare b u t (g • u) := by
    obtain ⟨L', hbot, hL⟩ := exists_linearOrder_sbtw b
    have := hbot u
    have := hbot t
    have := hbot (g • u)
    have hbug := hg.sbtw
    refine ⟨?_, ?_, hbu, et1, et2, hfold.2.2.2, hug⟩ <;> simp only [hL] at * <;> grind
  have hsq' := hf.isLiftedSquare hsq hlabk
  obtain ⟨F1, -, F2, -⟩ := hsq'.corners
  have c1 : IdealTriangulation.IsCorner V'.label b (g⁻¹ • t) u := by
    have h := (isCorner_smul_iff (fun g x y => V'.label_smul_mk g x y) g⁻¹).2 F1
    rw [inv_smul_smul, show g⁻¹ • b = b from inv_smul_eq_iff.2 hg.smul_eq.symm] at h
    exact IsCorner.rotate (IsCorner.rotate h)
  have c2 : IdealTriangulation.IsCorner V'.label u t b := IsCorner.rotate F2
  obtain ⟨C1, -, C2, -⟩ := hsq.corners
  let e' : κ ↪ ι := (Equiv.swap i k).toEmbedding.trans e
  have hVswap : V.ArcsAt (Y ∘ Equiv.swap i k) e' := ⟨fun m s hs => hV.1 _ s hs, fun j hj => by
    obtain ⟨m, rfl⟩ := hV.2 j hj
    exact ⟨Equiv.swap i k m, by simp [e']⟩⟩
  have hdiag : Quotient.mk _ s(u, g • u) = ((Y ∘ Equiv.swap i k) i).1 := by
    rw [Function.comp_apply, Equiv.swap_apply_left]
    exact hlk.symm
  have hdiag' : Quotient.mk _ s(b, u) = (Function.update Y k x' i).1 := by
    rw [Function.update_of_ne hik]
    exact ha.symm
  have hbu' : CuspOrbit.mk u ≠ (CuspOrbit.mk b : CuspOrbit C G) := fun h => by
    obtain ⟨m, hm⟩ := CuspOrbit.mk_eq_mk_iff.1 h
    exact horb m hm
  have hbt : IsPunctureCusp G t → CuspOrbit.mk t ≠ (CuspOrbit.mk b : CuspOrbit C G) := by
    intro hp h
    have key : ∀ {z : C}, V.IsEdge s(t, z) → V.label s(t, z) = some (e i) := fun {z} hz => by
      obtain ⟨j, hj⟩ := ((hV.isEdge_iff (IsEdge.ne (T := V) hz)).1 hz).resolve_left
        (not_not_intro (hp.isInnerPair (IsEdge.ne (T := V) hz)))
      refine hV.label_eq_iff.2 ?_
      rw [hj, (hY.enclosed (S := T.arcSystem hι) hl (mem_range_self k)).2 _ (mem_range_self j) ?_]
      obtain ⟨hia, hsa⟩ := ArcOrbit.isSimplePair_of_mk_eq hj
      change CuspOrbit.mk b ∈ (Y j).ends
      rw [show Y j = ArcOrbit.mk _ hia hsa from Subtype.ext hj.symm, ArcOrbit.ends_mk, h]
      exact mem_insert _ _
    have k1 : V.label s(u, t) = some (e i) := by
      rw [Sym2.eq_swap]
      exact key (V.isEdge_comm.1 et1)
    have k2 : V.label s(g • u, b) = some (e i) := by
      rw [← hlabi, Sym2.eq_swap (a := b)]
      simpa [hg.smul_eq] using V.label_smul_mk g u b
    exact (hf.square_corners hsq hlabk).2 0 1 2 (by decide) (by decide) (by decide)
      (k1.trans (key et2).symm) ((key et2).trans k2.symm)
  have hms : mark (symmDiff {CuspOrbit.mk b} σ) b = (b, !(mark σ b).2) := by
    rw [symmDiff_comm, mark_symmDiff_singleton σ hg.isPunctureCusp]
  have hmu : ∀ {c : C}, (IsPunctureCusp G c → CuspOrbit.mk c ≠ (CuspOrbit.mk b : CuspOrbit C G)) →
      mark (symmDiff {CuspOrbit.mk b} σ) c = mark σ c := fun h => mark_congr fun hp => by
    simp [Set.mem_symmDiff, h hp]
  have heq : M.coefficient E (mark (symmDiff {CuspOrbit.mk b} σ) u)
      (mark (symmDiff {CuspOrbit.mk b} σ) t) (mark (symmDiff {CuspOrbit.mk b} σ) (g • u))
      (mark (symmDiff {CuspOrbit.mk b} σ) b) =
      M.coefficient E (mark σ b) (mark σ (g⁻¹ • t)) (mark σ u) (mark σ t) := by
    rw [mark_smul (symmDiff _ σ) g u, mark_smul σ g⁻¹ t, hms, hmu fun _ => hbu', hmu hbt]
    exact hR.coefficient_loop hg ht hfold.1.cyclic_left.cyclic_left _ _ _
  constructor <;> intro h
  · exact .of_square hV' c1 c2 hdiag' ((h.eq_of_corners hVswap C1 C2 hdiag).trans heq)
  · exact .of_square hVswap C1 C2 hdiag ((h.eq_of_corners hV' c1 c2 hdiag').trans heq.symm)

variable [Algebra (MonoidAlgebra ℤ P) F] {lab : κ → (T.arcSystem hι).Tagged}
  {U : SemifieldSeed P F κ}

/-- **A tagged flip mutates the seed.** -/
theorem IsTaggedSeed.mutate (hR : M.ExchangeRules E) (hco : E.coeff = SemifieldSeed.coeff)
    (h : M.IsTaggedSeed E lab U) {k : κ} {γ : (T.arcSystem hι).Tagged} (hne : γ ≠ lab k)
    (hmax : (T.arcSystem hι).IsTaggedTriangulation (range (Function.update lab k γ))) :
    M.IsTaggedSeed E (Function.update lab k γ) (U.mutate k) := by
  obtain ⟨σ, Y, x', hinj, hY, htag, hin, hne₀, hinj', hY', -, -, htag', huniq⟩ :=
    (T.hasFlips_arcSystem hι).exists_flip_presentation h.isLabelling.1 h.isLabelling.2 k
  obtain rfl := huniq γ hne hmax
  obtain ⟨V, V', e, s₁, p₁, q₁, r₁, hV, hV', hf, hq, hk, hq', hk'⟩ :=
    T.exists_flip_square hι hinj hY hin hne₀ hY'
  obtain ⟨C1, -, C2, -⟩ := hq.corners
  have hU := h.isArcMatrix hinj hY htag
  have hK := (h.isArcCoefficient hinj hY htag (i := k) hin).eq_of_corners hV C1 C2
    (hV.label_eq_iff.1 hk)
  have hx : ∀ i, U.x i = M.taggedVar E (((T.arcSystem hι).tag (Y i)).toggle σ) := fun i => by
    simp only [h.cluster_eq, htag i]
  obtain ⟨B', hB'⟩ := T.exists_isArcMatrix hι hinj' hY'
  obtain rfl := T.isArcMatrix_flip hι hinj hY hin hne₀ hY' hU hB'
  -- the coefficient at an arc enclosed by the exchanged loop, before or after, does not change
  have hzero : ∀ {i o}, IsLoopAround (Y k) (Y i) o ∨ IsLoopAround x' (Y i) o → i ≠ k →
      (U.mutate k).y i = U.y i := fun {i o} hl hik => by
    suffices U.B k i = 0 by simp [SemifieldSeed.mutate, hik, this]
    rcases hl with hl | hl
    · exact (isArcMatrix_pair hU hl k).2.symm.trans (U.B_self k)
    · have := (isArcMatrix_pair hB' (i := k) (j := i)
        (by simpa [Function.update_of_ne hik] using hl) k).2
      simpa [Cluster.matrixMutation, hik, U.B_self] using this
  refine .of_presentations ⟨?_, hmax⟩ ?_ hinj' hY' htag' hB' fun i => ?_
  · intro a b hab
    exact hinj' (ArcSystem.tag_injective
      (ArcSystem.Tagged.toggle_injective σ (by rw [← htag', ← htag', hab])))
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [SemifieldSeed.mutate, Function.update_self]
      rw [exchange_relation hR hinj hY hY' hV hV' hf hq hk hx U.algebraicIndependent.ne_zero hU hK,
        hco]
      rfl
    · simp [SemifieldSeed.mutate, hik, h.cluster_eq]
  by_cases hik : i = k
  · subst hik
    obtain ⟨F1, -, F2, -⟩ := hq'.corners
    refine ⟨σ, _, hinj', hY', htag', fun l o hl => ?_, .of_square hV' F1 F2
      (hV'.label_eq_iff.1 hk') ?_⟩
    · by_cases hlk : l = i
      · rw [hlk] at hl
        exact ArcSystem.ne_of_isLoop (S := T.arcSystem hι) hl rfl
      · rw [Function.update_of_ne hlk, Function.update_self] at hl
        obtain ⟨m, hm⟩ := (hY.enclosed (S := T.arcSystem hι) hl (mem_range_self l)).1
        by_cases hmi : m = i
        · exact hne₀ (hmi ▸ hm.symm)
        · exact hmi (hinj' (by rw [Function.update_of_ne hmi, Function.update_self, hm]))
    · rw [M.coefficient_flip_swap, ← hK]
      simp [SemifieldSeed.mutate]
  by_cases hloop : ∃ l o, IsLoopAround (Y l) (Y i) o
  · obtain ⟨l, o, hl⟩ := hloop
    by_cases hlk : l = k
    · subst hlk
      refine ⟨σ, _, hinj', hY', htag', fun m o' hm => ?_, ?_⟩
      · rw [Function.update_of_ne hik] at hm
        by_cases hml : m = l
        · rw [hml, Function.update_self] at hm
          obtain ⟨-, hthree⟩ := hf.square_corners hq hk
          obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hk
          obtain ⟨c1, c2, c3, c4⟩ := hq.corners
          have hi₁ : Y i ∈ V.arcs := hV.arcs_eq ▸ mem_range_self i
          have hi₂ : Y i ∈ V'.arcs :=
            hV'.arcs_eq ▸ ⟨i, Function.update_of_ne hik _ _⟩
          have hx' : Quotient.mk _ s(q₁, s₁) = x'.1 := by simpa using hV'.label_eq_iff.1 hk'
          have t : ∀ {a b c : Sym2 C}, Quotient.mk _ a = (Y i).1 → Quotient.mk _ b = (Y i).1 →
              Quotient.mk _ c = (Y i).1 → V.label a = V.label b ∧ V.label b = V.label c :=
            fun h₁ h₂ h₃ => ⟨label_eq_of_mk_eq (h₁.trans h₂.symm),
              label_eq_of_mk_eq (h₂.trans h₃.symm)⟩
          rcases sides_of_diagonal_isLoopAround hq hl (hV.label_eq_iff.1 hk) hi₁ with
            ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ <;>
          rcases sides_of_diagonal_isLoopAround hq' hm hx' hi₂ with ⟨-, b1, b2⟩ | ⟨-, b1, b2⟩
          · exact hthree 0 1 2 (by decide) (by decide) (by decide) (t a1 a2 b2).1 (t a1 a2 b2).2
          · exact hthree 0 1 3 (by decide) (by decide) (by decide) (t a1 a2 b1).1 (t a1 a2 b1).2
          · exact hthree 1 2 3 (by decide) (by decide) (by decide) (t b1 a1 a2).1 (t b1 a1 a2).2
          · exact hthree 0 2 3 (by decide) (by decide) (by decide) (t b2 a1 a2).1 (t b2 a1 a2).2
        · rw [Function.update_of_ne hml] at hm
          exact hml (hinj (T.eq_of_isLoopAround_isLoopAround hι hY (mem_range_self _)
            (mem_range_self _) hm hl))
      · rw [hzero (Or.inl hl) hik]
        refine (isArcCoefficient_loop_iff hR hY hV hV' hf hik hl _).1
          (h.isArcCoefficient (hinj.comp (Equiv.injective _)) (by rwa [EquivLike.range_comp])
            (fun j => (htag j).trans (hY.toggle_tag_swap (S := T.arcSystem hι) hinj hl σ j).symm)
            fun m o' hm => ?_)
        simp only [Function.comp_apply, Equiv.swap_apply_left] at hm
        exact (T.arcSystem hι).not_isLoop_of_isLoop hm _ _ hl
    · -- a loop other than the exchanged one
      have hki : k ≠ i := Ne.symm hik
      have hkl : k ≠ l := Ne.symm hlk
      have hZinj : Function.Injective (Y ∘ Equiv.swap i l) := hinj.comp (Equiv.injective _)
      have hZ : (T.arcSystem hι).IsTriangulation (range (Y ∘ Equiv.swap i l)) := by
        rwa [EquivLike.range_comp]
      have hZtag := fun j =>
        (htag j).trans (hY.toggle_tag_swap (S := T.arcSystem hι) hinj hl σ j).symm
      have hupd : Function.update (Y ∘ Equiv.swap i l) k x' =
          Function.update Y k x' ∘ Equiv.swap i l := by
        funext m
        by_cases hmk : m = k
        · subst hmk
          simp [Equiv.swap_apply_of_ne_of_ne hki hkl]
        · have : Equiv.swap i l m ≠ k := fun e => hmk (by
            rw [← Equiv.swap_apply_self i l m, e, Equiv.swap_apply_of_ne_of_ne hki hkl])
          simp [Function.update_of_ne hmk, Function.update_of_ne this]
      let e' : κ ↪ ι := (Equiv.swap i l).toEmbedding.trans e
      have hswap : ∀ {W : FareySet.IdealTriangulation G p cusp ι} {Z : κ → ArcOrbit C G},
          W.ArcsAt Z e → W.ArcsAt (Z ∘ Equiv.swap i l) e' := fun hW =>
        ⟨fun m s hs => hW.1 _ s hs, fun j hj => by
          obtain ⟨m, rfl⟩ := hW.2 j hj
          exact ⟨Equiv.swap i l m, by simp [e']⟩⟩
      have hek : e' k = e k := by simp [e', Equiv.swap_apply_of_ne_of_ne hki hkl]
      have hl' : IsLoopAround (Function.update Y k x' l) (Function.update Y k x' i) o := by
        rwa [Function.update_of_ne hlk, Function.update_of_ne hik]
      have hnl : ∀ m o', ¬ IsLoopAround (Y m) (Y l) o' := fun m o' hm =>
        (T.arcSystem hι).not_isLoop_of_isLoop hm _ _ hl
      refine ⟨symmDiff {o} σ, Function.update (Y ∘ Equiv.swap i l) k x', ?_, ?_, fun j => ?_,
        fun m o' hm => ?_, ?_⟩
      · rw [hupd]; exact hinj'.comp (Equiv.injective _)
      · rw [hupd, EquivLike.range_comp]; exact hY'
      · rw [hupd]
        exact (htag' j).trans (hY'.toggle_tag_swap (S := T.arcSystem hι) hinj' hl' σ j).symm
      · rw [hupd, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
          Function.update_of_ne hlk] at hm
        exact (T.arcSystem hι).not_isLoop_of_isLoop hm _ _ hl
      have hZk : ∀ m o', ¬ IsLoopAround ((Y ∘ Equiv.swap i l) m) ((Y ∘ Equiv.swap i l) k) o' :=
        fun m o' => by
          simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkl]
          exact hin _ _
      refine (h.isArcCoefficient hZinj hZ hZtag fun m o' => ?_).flip
        (show V.HasEnoughEdges from hι) (hswap hV) (hupd ▸ hswap hV') (hek ▸ hf) hq (hek ▸ hk)
        (h.isArcMatrix hZinj hZ hZtag)
        ((h.isArcCoefficient hZinj hZ hZtag hZk).eq_of_corners (hswap hV) C1 C2
          ((hswap hV).label_eq_iff.1 (hek ▸ hk))) hik (fun m o' => ?_) (fun o' => ?_)
        |> fun hh => by simpa [SemifieldSeed.mutate, hik] using hh
      all_goals simp only [Function.comp_apply, Equiv.swap_apply_left]
      · exact hnl _ _
      · exact hnl _ _
      · exact fun hm => (T.arcSystem hι).not_isLoop_of_isLoop hm _ _ hl
  push Not at hloop
  by_cases hl' : ∃ o, IsLoopAround x' (Y i) o
  · obtain ⟨o, hl'⟩ := hl'
    have hloop' : IsLoopAround (Function.update Y k x' k) (Function.update Y k x' i) o := by
      rwa [Function.update_self, Function.update_of_ne hik]
    refine ⟨symmDiff {o} σ, Function.update Y k x' ∘ Equiv.swap i k,
      hinj'.comp (Equiv.injective _), by rwa [EquivLike.range_comp],
      fun j => (htag' j).trans (hY'.toggle_tag_swap (S := T.arcSystem hι) hinj' hloop' σ j).symm,
      fun m o' hm => ?_, ?_⟩
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Function.update_self] at hm
      exact (T.arcSystem hι).not_isLoop_of_isLoop hm _ _ hl'
    · rw [hzero (Or.inr hl') hik]
      have hupd : Function.update (Function.update Y k x') k (Y k) = Y := by simp
      refine (isArcCoefficient_loop_iff hR hY' hV' (by rw [hupd]; exact hV) hf.symm hik
        hloop' _).2 ?_
      rw [hupd]
      exact h.isArcCoefficient hinj hY htag hloop
  push Not at hl'
  refine ⟨σ, _, hinj', hY', htag', fun m o hm => ?_, ?_⟩
  · rw [Function.update_of_ne hik] at hm
    by_cases hmk : m = k
    · exact hl' o (by rwa [hmk, Function.update_self] at hm)
    · exact hloop m o (by rwa [Function.update_of_ne hmk] at hm)
  have := (h.isArcCoefficient hinj hY htag hloop).flip (show V.HasEnoughEdges from hι) hV hV' hf hq
    hk hU hK hik hloop hl'
  simpa [SemifieldSeed.mutate, hik] using this

omit [Finite D] in
/-- **Renumbering**: the seed of a renumbered tagged triangulation is renumbered. -/
theorem IsTaggedSeed.relabel {U' : SemifieldSeed P F κ} (τ : Equiv.Perm κ)
    (h : M.IsTaggedSeed E lab U) (h' : M.IsTaggedSeed E (lab ∘ τ) U') :
    U'.x = U.x ∘ τ ∧ U'.y = U.y ∘ τ ∧ U'.B = U.B.submatrix τ τ := by
  obtain ⟨Y, hass, hinj, hY, -⟩ := ArcSystem.exists_isAssociated h.isLabelling.1 h.isLabelling.2
  set σ := (T.arcSystem hι).unanimous (range lab)
  have htag : ∀ i, lab i = ((T.arcSystem hι).tag (Y i)).toggle σ := fun i => by
    rw [(ArcSystem.isAssociated_iff h.isLabelling.2).1 hass i, ArcSystem.Tagged.toggle_self]
  refine ⟨by funext i; simp only [h'.cluster_eq, h.cluster_eq, Function.comp_apply],
    funext fun i => ?_, isArcMatrix_unique (h'.isArcMatrix (hinj.comp τ.injective)
      (by rwa [EquivLike.range_comp]) fun j => htag (τ j))
      (isArcMatrix_relabel (h.isArcMatrix hinj hY htag) τ)⟩
  suffices key : ∀ (σ : Set (CuspOrbit C G)) (Z : κ → ArcOrbit C G), Function.Injective Z →
      (T.arcSystem hι).IsTriangulation (range Z) →
      (∀ j, lab j = ((T.arcSystem hι).tag (Z j)).toggle σ) →
      (∀ l o, ¬ IsLoopAround (Z l) (Z (τ i)) o) → U'.y i = U.y (τ i) by
    by_cases hl : ∃ l o, IsLoopAround (Y l) (Y (τ i)) o
    · obtain ⟨l, o, hl⟩ := hl
      refine key _ _ (hinj.comp (Equiv.injective _)) (by rwa [EquivLike.range_comp])
        (fun j => (htag j).trans (hY.toggle_tag_swap (S := T.arcSystem hι) hinj hl σ j).symm)
        fun m o' hm => ?_
      simp only [Function.comp_apply, Equiv.swap_apply_left] at hm
      exact (T.arcSystem hι).not_isLoop_of_isLoop hm _ _ hl
    · push Not at hl
      exact key σ Y hinj hY htag hl
  intro σ Z hZinj hZ hZtag hn
  obtain ⟨V, e, hV⟩ := T.exists_arcsAt hι hZinj hZ
  obtain ⟨a, b, c, d, c1, c2, hi⟩ := exists_corners_at hV (τ i)
  have h2 : ∀ t, IsSideOf (Z ∘ τ) t ↔ IsSideOf Z t := fun t => or_congr_right
    ⟨fun ⟨j, hj⟩ => ⟨τ j, hj⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
  have hy' := h'.isArcCoefficient (hZinj.comp τ.injective) (by rwa [EquivLike.range_comp])
    (fun j => hZtag (τ j)) (i := i) (fun l o => hn _ _) a b c d c1.1 c2.1 hi
  simp only [h2, isSideOf_iff hV (IsEdge.ne (T := V) c1.2.1),
    isSideOf_iff hV (IsEdge.ne (T := V) c1.2.2.1), isSideOf_iff hV (IsEdge.ne (T := V) c2.2.1),
    isSideOf_iff hV (IsEdge.ne (T := V) c2.2.2.1)] at hy'
  rw [hy' c1.2.1 c1.2.2.1 c2.2.1 c2.2.2.1,
    (h.isArcCoefficient hZinj hZ hZtag hn).eq_of_corners hV c1 c2 hi]

end Cluster.Farey.CuspModel
