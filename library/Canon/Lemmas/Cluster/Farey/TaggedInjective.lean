/-
Different tagged arcs of a Farey set have different cluster variables.
-/
import Canon.Lemmas.Cluster.Farey.EdgeCriterion
import Canon.Lemmas.Cluster.Farey.TaggedVariable
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystem
import Canon.Lemmas.MarkedSurface.ArcSystem.Presentation

/-!
# Different tagged arcs have different variables

Two rules that give seeds to tagged triangulations and share one seed, the second after a change
of tags, give all tagged arcs the same variables.  So the variables may be computed from any
triangulation, where an arc of it that encloses nothing is recognised by its variable: the value
at the point of ones of the variable of a pair of tagged cusps is the integer length, which is one
only at the edges, plain or notched at a cusp with one corner.

* `MarkedSurface.ArcSystem.var_toggle_eq_of_common_seed`: rules that share a seed agree.
* `MarkedSurface.ArcSystem.eq_of_var_eq_of_recognition`: variables separate connected tagged arcs
  when each arc of each triangulation is recognised by its variable.
* `Cluster.Farey.CuspModel.eq_tag_of_taggedVar_eq`: the recognition.
-/

open Set Function ClusterAlgebra

namespace MarkedSurface.ArcSystem

variable {A V κ : Type*} {Y : ArcSystem A V} [Fintype κ] [DecidableEq κ] {P : Type*}
  [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {φ φ' : Y.Tagged → F}
  {IsSeed IsSeed' : (κ → Y.Tagged) → Cluster.SemifieldSeed P F κ → Prop}

/-- Two rules that give seeds to tagged triangulations and share a seed, the second after a change
of tags, give the same variable to every tagged arc that exchanges lead to. -/
theorem var_toggle_eq_of_common_seed
    (hx : ∀ {lab S}, IsSeed lab S → S.x = φ ∘ lab)
    (hm : ∀ {lab S k γ}, IsSeed lab S → γ ≠ lab k →
      Y.IsTaggedTriangulation (range (update lab k γ)) → IsSeed (update lab k γ) (S.mutate k))
    (hx' : ∀ {lab S}, IsSeed' lab S → S.x = φ' ∘ lab)
    (hm' : ∀ {lab S k γ}, IsSeed' lab S → γ ≠ lab k →
      Y.IsTaggedTriangulation (range (update lab k γ)) → IsSeed' (update lab k γ) (S.mutate k))
    {σ : Set V} {lab : κ → Y.Tagged} {S : Cluster.SemifieldSeed P F κ}
    (hlab : Cluster.FlipSystem.IsLabelling (Tagged.Compatible (S := Y)) lab) (h : IsSeed lab S)
    (h' : IsSeed' (Tagged.toggle σ ∘ lab) S) {X : Set Y.Tagged}
    (hconn : Relation.ReflTransGen (Cluster.FlipSystem.IsExchange Tagged.Compatible) (range lab) X)
    {γ : Y.Tagged} (hγ : γ ∈ X) : φ' (γ.toggle σ) = φ γ := by
  obtain ⟨T, U, ⟨hT, hT'⟩, -, rfl⟩ := Cluster.FlipSystem.exists_of_step
    (Q := fun T U => IsSeed T U ∧ IsSeed' (Tagged.toggle σ ∘ T) U)
    (fun {T U k δ} hQ _ hne hmax => ⟨U.mutate k, hm hQ.1 hne hmax, by
      rw [comp_update]
      refine hm' hQ.2 (fun e => hne (Tagged.toggle_injective σ e)) ?_
      rw [← comp_update, range_comp]
      exact IsTaggedTriangulation.image_toggle hmax σ⟩)
    hlab ⟨h, h'⟩ hconn
  obtain ⟨i, rfl⟩ := hγ
  exact (congrFun (hx' hT') i).symm.trans (congrFun (hx hT) i)

/-- The variables of a rule for seeds separate the tagged arcs that exchanges lead to when, in a
rule started at any triangulation of it, each arc that encloses nothing is recognised by its
variable. -/
theorem eq_of_var_eq_of_recognition
    (hx : ∀ {lab S}, IsSeed lab S → S.x = φ ∘ lab)
    (hm : ∀ {lab S k γ}, IsSeed lab S → γ ≠ lab k →
      Y.IsTaggedTriangulation (range (update lab k γ)) → IsSeed (update lab k γ) (S.mutate k))
    {lab₁ : κ → Y.Tagged} {S₁ : Cluster.SemifieldSeed P F κ}
    (hlab₁ : Cluster.FlipSystem.IsLabelling (Tagged.Compatible (S := Y)) lab₁)
    (h₁ : IsSeed lab₁ S₁)
    (start : ∀ {lab S} {σ : Set V} {T₀ : κ → A}, IsSeed lab S → Injective T₀ →
      Y.IsTriangulation (range T₀) → (∀ i, lab i = (Y.tag (T₀ i)).toggle σ) →
      ∀ k, ¬ Y.IsEnclosing (T₀ k) →
        ∃ (φ' : Y.Tagged → F) (IsSeed' : (κ → Y.Tagged) → Cluster.SemifieldSeed P F κ → Prop),
          (∀ {lab S}, IsSeed' lab S → S.x = φ' ∘ lab) ∧
          (∀ {lab S k γ}, IsSeed' lab S → γ ≠ lab k →
            Y.IsTaggedTriangulation (range (update lab k γ)) →
              IsSeed' (update lab k γ) (S.mutate k)) ∧
          IsSeed' (Y.tag ∘ T₀) S ∧ ∀ γ, φ' γ = φ' (Y.tag (T₀ k)) → γ = Y.tag (T₀ k))
    {α β : Y.Tagged}
    (hα : ∃ X, Relation.ReflTransGen (Cluster.FlipSystem.IsExchange Tagged.Compatible)
      (range lab₁) X ∧ α ∈ X)
    (hβ : ∃ X, Relation.ReflTransGen (Cluster.FlipSystem.IsExchange Tagged.Compatible)
      (range lab₁) X ∧ β ∈ X)
    (hαβ : φ α = φ β) : α = β := by
  obtain ⟨X, hαX, hα⟩ := hα
  obtain ⟨X', hβX, hβ⟩ := hβ
  obtain ⟨lab, S, hS, hlab, rfl⟩ := Cluster.FlipSystem.exists_of_step (Q := IsSeed)
    (fun {T U k δ} hQ _ hne hmax => ⟨U.mutate k, hm hQ hne hmax⟩) hlab₁ h₁ hαX
  obtain ⟨k, rfl⟩ := hα
  have hsymm : ∀ {X X' : Set Y.Tagged},
      Relation.ReflTransGen (Cluster.FlipSystem.IsExchange Tagged.Compatible) X X' →
        Relation.ReflTransGen (Cluster.FlipSystem.IsExchange Tagged.Compatible) X' X := by
    intro X X' h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head h.symm ih
  obtain ⟨T', hass, hi', hX', -⟩ := exists_isAssociated hlab.1 hlab.2
  obtain ⟨σ, T₀, hinj, htri, htag, -, hk, -⟩ := exists_presentation_not_isEnclosing hi' hX'
    (σ := Y.unanimous (range lab)) (T := lab)
    (fun i => by rw [(isAssociated_iff hlab.2).1 hass i, Tagged.toggle_self]) k
  obtain ⟨φ', IsSeed', hx', hm', h', hrec⟩ := start hS hinj htri htag k hk
  have hcomp : Tagged.toggle σ ∘ lab = Y.tag ∘ T₀ := funext fun i => by simp [htag i]
  have hkk := var_toggle_eq_of_common_seed hx hm hx' hm' hlab hS (hcomp ▸ h') .refl
    (mem_range_self k)
  have hall := var_toggle_eq_of_common_seed hx hm hx' hm' hlab hS (hcomp ▸ h')
    ((hsymm hαX).trans hβX) hβ
  have hk' : (lab k).toggle σ = Y.tag (T₀ k) := congrFun hcomp k
  refine Tagged.toggle_injective σ ?_
  rw [hrec (β.toggle σ) (by rw [← hk', hall, hkk, hαβ]), hk']

end MarkedSurface.ArcSystem

namespace Cluster.Farey.CuspModel

open FareySet FareySet.IdealTriangulation MarkedSurface

variable {C G : Type*} [CircularOrder C] [Group G] [MulAction G C] [IsFareyAction G C]
  {S X ι κ : Type*} [TopologicalSpace S] [TopologicalSpace X] [MulAction G X]
  [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}
  {T U : FareySet.IdealTriangulation G p cusp ι} {hι : T.HasEnoughEdges} {D L : Type*} [Field L]
  [Finite D] {H : Chart D L} {π : C × C × C → D} {M : CuspModel H G U.label π} {P F : Type*}
  [CoefficientSemifield P] [Field F] {E : H.Evaluation P F}

/-- **An arc of a triangulation is recognised by its variable.**  Let the values at the point of
ones be read from the variables, let a cusp with one corner be enclosed, and let the tagged arcs
of the triangulation have different variables.  A tagged arc with the variable of an arc that
encloses nothing is that arc. -/
theorem eq_tag_of_taggedVar_eq (hT : FareySet.IdealTriangulation.IsLabelling G U.label) (hιU : U.HasEnoughEdges)
    {Y : κ → ArcOrbit C G} {e : κ ↪ ι} (hU : U.ArcsAt Y e)
    (hY : (T.arcSystem hι).IsTriangulation (range Y))
    (hν : ∀ {a b : L}, a ∈ H.pos → b ∈ H.pos → E.normalized a = E.normalized b →
      H.pos.value a = H.pos.value b)
    (hfold : ∀ {v x y : C}, IdealTriangulation.IsCorner U.label v x y →
      H.period (H.dest M.base (M.word x)) = 1 → U.label s(x, y) = U.label s(v, x))
    (hinj : Injective fun i => M.taggedVar E ((T.arcSystem hι).tag (Y i)))
    {k : κ} (hk : ¬ (T.arcSystem hι).IsEnclosing (Y k)) {γ : (T.arcSystem hι).Tagged}
    (h : M.taggedVar E γ = M.taggedVar E ((T.arcSystem hι).tag (Y k))) :
    γ = (T.arcSystem hι).tag (Y k) := by
  suffices hmem : ∃ i, γ = (T.arcSystem hι).tag (Y i) by
    obtain ⟨i, rfl⟩ := hmem
    exact congrArg _ (congrArg Y (hinj h))
  -- the variable of the enclosed-free arc has value one
  obtain ⟨t, hti, hts, ht⟩ := (Y k).exists_mk
  induction t using Sym2.ind with
  | _ a b =>
  have hab : U.IsEdge s(a, b) := U.isEdge_of_label_eq_some (hU.1 k _ (congrArg Subtype.val ht))
  obtain ⟨e1, e2⟩ := ArcSystem.tag_of_not_isEnclosing hk
  have hk' : M.taggedVar E ((T.arcSystem hι).tag (Y k)) =
      M.clusterVar E (a, false) (b, false) := by
    rw [taggedVar, e1, e2, M.arcVar_eq E ∅ (congrArg Subtype.val ht), pairVar_mk]
    simp [mark]
  obtain ⟨s, hsi, hss, hs⟩ := γ.arc.exists_mk
  induction s using Sym2.ind with
  | _ c d =>
  have hcd : c ≠ d := by simpa using hss.1
  have hγ : M.taggedVar E γ = M.clusterVar E (mark γ.notched c) (mark γ.notched d) := by
    rw [taggedVar, M.arcVar_eq E _ (congrArg Subtype.val hs), pairVar_mk]
  have hne : (mark γ.notched c).1 ≠ (mark γ.notched d).1 := by simpa using hcd
  have hone := H.natAbs_intLength_eq_one_of_clusterVar_eq E (M.apart hne)
    (H.length_mem (M.apart (p := (a, false)) (q := (b, false)) hab.ne))
    (by rw [H.value_length (M.apart (p := (a, false)) (q := (b, false)) hab.ne),
      M.natAbs_intLength_edge hT hab, Nat.cast_one])
    hν (hγ.symm.trans (h.trans hk'))
  obtain ⟨hedge, hc1, hd1⟩ := M.isSome_label_of_natAbs_intLength hT hne hone
  simp only [mark_fst] at hedge hc1 hd1
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hedge
  obtain ⟨i, rfl⟩ := hU.2 j ((U.isInnerPair_iff hj).1 hsi)
  have hγi : γ.arc = Y i := Subtype.ext ((congrArg Subtype.val hs).symm.trans (hU.label_eq_iff.1 hj))
  -- a notched end is enclosed by a loop of the triangulation
  have key : ∀ q ∈ γ.notched, ∃ l, IsLoopAround (Y l) γ.arc q := by
    intro q hq
    obtain ⟨hqe, hqp⟩ := γ.notched_subset hq
    have hperiod : ∀ {v w : C}, s(v, w) = s(c, d) → (CuspOrbit.mk v : CuspOrbit C G) = q →
        H.period (H.dest M.base (M.word v)) = 1 → ∃ l, IsLoopAround (Y l) γ.arc q := by
      intro v w hvw hvq hv
      have hlab : U.label s(v, w) = some (e i) := hvw ▸ hj
      obtain ⟨x, y, hc, hxy⟩ : ∃ x y, IdealTriangulation.IsCorner U.label x v y ∧
          (U.label s(x, v) = some (e i) ∨ U.label s(v, y) = some (e i)) := by
        obtain ⟨z, hz | hz⟩ := hT.exists_isCorner_of_isSome (Option.isSome_iff_exists.2 ⟨_, hlab⟩)
        · exact ⟨z, w, hz.rotate.rotate, Or.inr hlab⟩
        · exact ⟨w, z, hz, Or.inl (by rwa [Sym2.eq_swap])⟩
      have hf := hfold hc hv
      obtain ⟨l, hl, a', -, hloop, -, ha'⟩ :=
        exists_isLoopAround_of_corner hιU hc.rotate (by
          rw [hf, Sym2.eq_swap])
      have hyi : U.label s(v, y) = some (e i) := by
        rcases hxy with hxy | hxy
        · rwa [hf]
        · exact hxy
      have : a' = γ.arc := Subtype.ext (by rw [← ha', hU.label_eq_iff.1 hyi, hγi])
      obtain ⟨r, hri, hrs, rfl⟩ := l.exists_mk
      obtain ⟨m, hm⟩ := U.isEdge_iff_exists.1 (U.mk_mem_arcs_iff.1 hl)
      obtain ⟨l', rfl⟩ := hU.2 m ((U.isInnerPair_iff hm).1 hri)
      have hl' : Y l' = ArcOrbit.mk r hri hrs := Subtype.ext (hU.label_eq_iff.1 hm).symm
      exact ⟨l', hl'.symm ▸ this ▸ hvq ▸ hloop⟩
    change q ∈ γ.arc.ends at hqe
    rw [← hs, ArcOrbit.ends_mk] at hqe
    rcases hqe with rfl | rfl
    · refine hperiod rfl rfl (hc1 ?_)
      simp [mark, hq, CuspOrbit.isPunctureCusp_of_isPuncture hqp]
    · refine hperiod Sym2.eq_swap rfl (hd1 ?_)
      simp [mark, hq, CuspOrbit.isPunctureCusp_of_isPuncture hqp]
  rcases eq_empty_or_nonempty γ.notched with hn | ⟨q, hq⟩
  · exact ⟨i, by rw [← hγi]; exact (ArcSystem.tagged_eq_tag hn).symm⟩
  obtain ⟨l, hl⟩ := key q hq
  refine ⟨l, (ArcSystem.tagged_eq_tag_of_isLoop (S := T.arcSystem hι) hl ?_).symm⟩
  refine Subset.antisymm (fun q' hq' => ?_) (singleton_subset_iff.2 hq)
  -- a second notched end would be the base of the first loop
  by_contra hne'
  obtain ⟨l', hl''⟩ := key q' hq'
  obtain ⟨-, b', hb', ha, hbl⟩ := (T.arcSystem hι).ends_of_isLoop hl
  have hqb : q' = b' := by
    have := (γ.notched_subset hq').1
    rw [ha] at this
    exact this.resolve_right hne'
  exact ArcSystem.ne_of_isLoop (S := T.arcSystem hι) hl
    ((hY.enclosed hl'' (mem_range_self l')).2 (Y l) (mem_range_self l)
      (by rw [hbl, hqb]; exact rfl))

end Cluster.Farey.CuspModel
