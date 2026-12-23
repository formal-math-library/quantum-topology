/-
Translations of pieces with handles are found and determined from the side of the belt.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BeltNaturality
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Lifting
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.NullLift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction.Homotopy
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.ExistsTranslate
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.HandleUniqueness
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.SameCircleIsotopic
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Belts

/-!
# Translations from the side of the belt

An orientation-preserving diffeomorphism of the outgoing surfaces of two pieces of index one
which carries belt to belt is the outgoing map of a translation.  Its incoming map is determined
up to homotopy by the component to which it sends one foot: two incoming maps differ only by an
exchange of the components of the feet, and then these are two spheres, which the handle joins.
Read backwards the same holds for index two from the incoming surface.

## Main results

* `BordismPresentation.Surgery.exists_isTranslate_one_of_sameCircle`,
  `exists_isTranslate_two_of_sameCircle`: the translations.
* `BordismPresentation.Handle.IsBeltAt.homotopic_id_or_exchange`: a translation of a handle of
  index one to itself.
* `BordismPresentation.Surgery.Piece.IsTranslate.homotopic_of_foot`,
  `Piece.IsTranslate.homotopic_or_exchange`: the incoming map is determined.
* `BordismPresentation.Surgery.Piece.IsTranslate.isTranslate_reverse`: index two as index one.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation

variable {L M L' M' : ClosedOrientedManifold 2}

/-- A homeomorphism keeps components. -/
theorem apply_mem_connectedComponent {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {x y : X} : f y ∈ connectedComponent (f x) ↔ y ∈ connectedComponent x := by
  refine ⟨fun h => ?_, fun h => f.continuous.image_connectedComponent_subset x ⟨y, h, rfl⟩⟩
  simpa using f.symm.continuous.image_connectedComponent_subset (f x) (mem_image_of_mem _ h)

/-- Points in one component are in each other's. -/
theorem mem_connectedComponent_symm {X : Type*} [TopologicalSpace X] {x y : X}
    (h : y ∈ connectedComponent x) : x ∈ connectedComponent y :=
  connectedComponent_eq h ▸ mem_connectedComponent

namespace Handle.IsBeltAt

variable {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
  {γ : C(Circle, M.carrier)}

/-- The two pieces of a handle on given feet with a given belt. -/
theorem exists_pieces (hW : IsBeltAt W d γ) :
    ∃ e h, IsHandlePieces W d e h ∧
      ∀ u, W.outEnd (γ u) = h (⟨1 / 2, by norm_num, by norm_num⟩, Surgery.discBoundary u) := by
  obtain ⟨hd, e, h, hc, hh, hhi, hu, h0, h1, hm, hγ⟩ := hW
  exact ⟨e, h, ⟨hd, hc, hh, hhi, hu, fun i z => by cases i <;> simp [h0, h1], hm⟩, hγ⟩

/-- The belt as a set is the middle circle. -/
theorem hasBelt (hW : IsBeltAt W d γ) : HasBelt W (range γ) := by
  obtain ⟨hd, e, h, hc, hh, hhi, hu, h0, h1, hm, hγ⟩ := hW
  refine ⟨d, e, h, hd, hc, hh, hhi, hu, h0, h1, hm, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨_, ⟨rfl, (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u)⟩, (hγ u).symm⟩
  · rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    obtain ⟨u, rfl⟩ := StandardPiece.exists_discBoundary_eq z hz
    obtain rfl : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
    exact ⟨_, mem_range_self u, hγ u⟩

/-- The belt of a handle is an embedded circle. -/
theorem isEmbedding (hW : IsBeltAt W d γ) : IsEmbedding γ := by
  obtain ⟨e, h, H, hγ⟩ := hW.exists_pieces
  exact Surgery.isEmbedding_of_belt H hγ

variable (hW : IsBeltAt W d γ) {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier}
  {hf : L.orientation.Preserves L.orientation f}
  {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} {hg : M.orientation.Preserves M.orientation g}
  (h : CategoryStruct.comp (X := L) (Y := M) (Z := M) (Hom.mk W) (Hom.ofDiffeo g hg) =
    CategoryStruct.comp (X := L) (Y := L) (Z := M) (Hom.ofDiffeo f hf) (Hom.mk W))
  (hgi : (g.toHomeomorph : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier))
include hW h hgi

/-- The incoming map moves a component only to one which the handle joins to it. -/
theorem inEnd_apply_mem (z : L.carrier) :
    W.inEnd (f z) ∈ connectedComponent (W.inEnd z) := by
  obtain ⟨e, k, H, -⟩ := hW.exists_pieces
  obtain ⟨ψ, hin, hout⟩ := exists_map_of_comm h
  obtain ⟨ψ', h₁, h₂⟩ := exists_fixing_of_homotopic ψ _ hgi hout
  obtain ⟨y, hy⟩ := H.exists_outEnd_mem_connectedComponent (W.inEnd z)
  have := ψ'.continuous.image_connectedComponent_subset (W.inEnd z)
  have hy' := this ⟨_, hy, h₁ y⟩
  have hz := this ⟨_, mem_connectedComponent, (h₂ z).trans (hin z)⟩
  rw [connectedComponent_eq hy, ← connectedComponent_eq hy']
  exact hz

/-- A component which is moved holds a foot and goes to that of the other. -/
theorem exists_foot_of_moved {z : L.carrier} (hz : f z ∉ connectedComponent z) :
    ∃ i, d i 0 ∈ connectedComponent z ∧ d (!i) 0 ∈ connectedComponent (f z) := by
  obtain ⟨e, k, H, -⟩ := hW.exists_pieces
  have hm := inEnd_apply_mem hW h hgi z
  obtain ⟨i, hi⟩ := H.connectedComponent_inEnd hm hz
  obtain ⟨j, hj⟩ := H.connectedComponent_inEnd (mem_connectedComponent_symm hm)
    fun hz' => hz (mem_connectedComponent_symm hz')
  refine ⟨i, hi, ?_⟩
  obtain rfl | rfl : j = i ∨ j = !i := by cases i <;> cases j <;> simp
  · exact absurd (connectedComponent_eq hi ▸ connectedComponent_eq hj ▸
      mem_connectedComponent : f z ∈ connectedComponent z) hz
  · exact hj

/-- **A translation of a handle to itself.**  When the outgoing map is homotopic to the identity,
so is the incoming one, or it exchanges the components of the two feet, which are two spheres. -/
theorem homotopic_id_or_exchange :
    (f.toHomeomorph : C(L.carrier, L.carrier)).Homotopic (ContinuousMap.id L.carrier) ∨
      ∀ i, f (d i 0) ∈ connectedComponent (d (!i) 0) ∧ f (d i 0) ∉ connectedComponent (d i 0) ∧
        Surface.IsOfType (connectedComponent (d i 0)) 0 0 0 := by
  have hA := actsThroughTracks_of_comm (Handle.IsAscending.of_isOneHandle hW.isOneHandle) h hgi
  by_cases hk : ∀ z, f z ∈ connectedComponent z
  · exact .inl (hA.homotopic_id hf hk)
  push Not at hk
  obtain ⟨z, hz⟩ := hk
  obtain ⟨i, hi, hi'⟩ := exists_foot_of_moved hW h hgi hz
  -- the feet are apart
  have hne : d (!i) 0 ∉ connectedComponent (d i 0) := fun hh => hz (by
    rw [connectedComponent_eq hi, connectedComponent_eq hh, ← connectedComponent_eq hi']
    exact mem_connectedComponent)
  have hne' : ∀ j, d (!j) 0 ∉ connectedComponent (d j 0) := fun j => by
    rcases Bool.eq_or_eq_not j i with rfl | rfl
    · exact hne
    · exact fun hh => hne (by simpa using mem_connectedComponent_symm hh)
  have hfi : f (d i 0) ∈ connectedComponent (d (!i) 0) := by
    have e : f (d i 0) ∈ connectedComponent (f z) :=
      (apply_mem_connectedComponent f.toHomeomorph).2 hi
    rwa [connectedComponent_eq hi'] at e
  refine .inr fun j => ?_
  have hmoved : f (d j 0) ∉ connectedComponent (d j 0) := fun hh => by
    rcases Bool.eq_or_eq_not j i with rfl | rfl
    · exact hne' j (connectedComponent_eq hh ▸ mem_connectedComponent_symm hfi)
    · refine hne ((apply_mem_connectedComponent f.toHomeomorph).1 ?_)
      show f (d (!i) 0) ∈ connectedComponent (f (d i 0))
      rwa [← connectedComponent_eq hfi]
  refine ⟨?_, hmoved, hA.isOfType_zero hmoved⟩
  obtain ⟨k, hk, hk'⟩ := exists_foot_of_moved hW h hgi hmoved
  obtain rfl | rfl : k = j ∨ k = !j := by cases k <;> cases j <;> simp
  · exact mem_connectedComponent_symm hk'
  · exact absurd hk (hne' j)

end Handle.IsBeltAt

namespace Surgery

/-- **A translation from the outgoing end.** -/
theorem exists_isTranslate_one_of_sameCircle {x : L ⟶ M} {x' : L' ⟶ M'}
    {γ : C(Circle, M.carrier)} {γ' : C(Circle, M'.carrier)} (hp : IsBelt x γ) (hq : IsBelt x' γ')
    (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hg : M.orientation.Preserves M'.orientation g)
    (hγ : SameCircle ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp γ) γ') :
    ∃ f hf, (Piece.one γ hp).IsTranslate f hf g hg (Piece.one γ' hq) := by
  obtain ⟨W, d, rfl, hW⟩ := Handle.exists_isBeltAt hp
  obtain ⟨W', d', rfl, hW'⟩ := Handle.exists_isBeltAt hq
  have hi := isotopic_of_sameCircle (g.toHomeomorph.isEmbedding.comp hW.isEmbedding)
    hW'.isEmbedding hγ
  obtain ⟨q, ⟨f, hf, rfl⟩, e⟩ := Handle.exists_eq_comp_of_hasBelt hW.hasBelt hW'.hasBelt g hg
    (by rw [← range_comp]; exact hi)
  exact ⟨f, hf, ⟨e, rfl, .none, .some hγ⟩⟩

namespace Piece.IsTranslate

variable {x : L ⟶ M} {x' : L' ⟶ M'} {f f' : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier}
  {hf : L.orientation.Preserves L'.orientation f}
  {hf' : L.orientation.Preserves L'.orientation f'}
  {g g' : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier}
  {hg : M.orientation.Preserves M'.orientation g}
  {hg' : M.orientation.Preserves M'.orientation g'}

/-- Pieces of index two are translated as the reversed pieces of index one. -/
theorem isTranslate_reverse {γ : C(Circle, L.carrier)} {γ' : C(Circle, L'.carrier)}
    {hp : IsBelt (Hom.reverse x : M ⟶ L) γ} {hq : IsBelt (Hom.reverse x' : M' ⟶ L') γ'} :
    (Piece.two γ hp).IsTranslate f hf g hg (Piece.two γ' hq) ↔
      (Piece.one γ hp).IsTranslate g hg f hf (Piece.one γ' hq) := by
  refine ⟨fun h => ⟨comm_of_reverse ?_, rfl, .none, h.inCircle⟩,
    fun h => ⟨comm_of_reverse h.comm, rfl, h.outCircle, .none⟩⟩
  erw [Hom.reverse_reverse, Hom.reverse_reverse]
  exact h.comm

variable {γ : C(Circle, M.carrier)} {hp : IsBelt x γ} {q : Piece x'}
  {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}

/-- **The incoming map is determined by the image of a foot.**  Two translations of a handle of
index one with homotopic outgoing maps which send one foot to one component have homotopic
incoming maps. -/
theorem homotopic_of_foot (hxW : x = Hom.mk W) (hW : Handle.IsBeltAt W d γ)
    (h : (Piece.one γ hp).IsTranslate f hf g hg q)
    (h' : (Piece.one γ hp).IsTranslate f' hf' g' hg' q)
    (hgg : (g.toHomeomorph : C(M.carrier, M'.carrier)).Homotopic g'.toHomeomorph) (i : Bool)
    (hfoot : f' (d i 0) ∈ connectedComponent (f (d i 0))) :
    (f.toHomeomorph : C(L.carrier, L'.carrier)).Homotopic f'.toHomeomorph := by
  have hgi : ((g.trans g'.symm).toHomeomorph : C(M.carrier, M.carrier)).Homotopic
      (ContinuousMap.id M.carrier) := by
    have := (ContinuousMap.Homotopic.refl (g'.symm.toHomeomorph : C(M'.carrier, M.carrier))).comp
      hgg
    convert this using 1 <;> ext z <;> simp
  subst hxW
  rcases hW.homotopic_id_or_exchange (h.trans h'.symm).comm hgi with hid | hex
  · have key :=
      (ContinuousMap.Homotopic.refl (f'.toHomeomorph : C(L.carrier, L'.carrier))).comp hid
    convert key using 1 <;> ext z <;> simp
  · refine absurd ?_ (hex i).2.1
    have := (apply_mem_connectedComponent f'.symm.toHomeomorph).2
      (mem_connectedComponent_symm hfoot)
    simpa using this

/-- **The incoming map is determined up to an exchange of two joined spheres.**  Two translations
of a handle of index one with homotopic outgoing maps have homotopic incoming maps, or the feet
lie in two spheres and every translation of the handle to itself which exchanges them, and is
homotopic to the identity on the outgoing surface, carries the one incoming map to the other. -/
theorem homotopic_or_exchange (hxW : x = Hom.mk W) (hW : Handle.IsBeltAt W d γ)
    (h : (Piece.one γ hp).IsTranslate f hf g hg q)
    (h' : (Piece.one γ hp).IsTranslate f' hf' g' hg' q)
    (hgg : (g.toHomeomorph : C(M.carrier, M'.carrier)).Homotopic g'.toHomeomorph) :
    (f.toHomeomorph : C(L.carrier, L'.carrier)).Homotopic f'.toHomeomorph ∨
      ((∀ i, d (!i) 0 ∉ connectedComponent (d i 0) ∧
          Surface.IsOfType (connectedComponent (d i 0)) 0 0 0) ∧
        ∀ (s : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hs : L.orientation.Preserves L.orientation s)
          (t : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
          (ht : M.orientation.Preserves M.orientation t),
          (Piece.one γ hp).IsTranslate s hs t ht (Piece.one γ hp) →
          (t.toHomeomorph : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier) →
          (∃ i, s (d i 0) ∉ connectedComponent (d i 0)) →
          ((s.trans f).toHomeomorph : C(L.carrier, L'.carrier)).Homotopic f'.toHomeomorph) := by
  have hgi : ((g.trans g'.symm).toHomeomorph : C(M.carrier, M.carrier)).Homotopic
      (ContinuousMap.id M.carrier) := by
    have := (ContinuousMap.Homotopic.refl (g'.symm.toHomeomorph : C(M'.carrier, M.carrier))).comp
      hgg
    convert this using 1 <;> ext z <;> simp
  subst hxW
  rcases hW.homotopic_id_or_exchange (h.trans h'.symm).comm hgi with hid | hex
  · have key :=
      (ContinuousMap.Homotopic.refl (f'.toHomeomorph : C(L.carrier, L'.carrier))).comp hid
    exact .inl (by convert key using 1 <;> ext z <;> simp)
  refine .inr ⟨fun i => ⟨fun hh => (hex i).2.1 (connectedComponent_eq hh ▸ (hex i).1),
    (hex i).2.2⟩, fun s hs t ht hst hti => ?_⟩
  rintro ⟨i, hi⟩
  have hgg' : ((t.trans g).toHomeomorph : C(M.carrier, M'.carrier)).Homotopic g'.toHomeomorph := by
    have := hgg.comp hti
    convert this using 1
    all_goals ext z; simp
  refine (hst.trans h).homotopic_of_foot rfl hW h' hgg' i ?_
  rcases hW.homotopic_id_or_exchange hst.comm hti with hid | hsx
  · have : LocallyConnectedSpace L.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
    exact absurd (mem_of_homotopic hid.symm
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      (mem_connectedComponent (x := d i 0))) hi
  -- `f (d (!i) 0)` lies in the component of `f' (d i 0)`
  have h₁ : f (d (!i) 0) ∈ connectedComponent (f' (d i 0)) := by
    have := (apply_mem_connectedComponent f'.toHomeomorph).2 (hex (!i)).1
    simpa using this
  have h₂ : f (s (d i 0)) ∈ connectedComponent (f (d (!i) 0)) :=
    (apply_mem_connectedComponent f.toHomeomorph).2 (hsx i).1
  rw [← connectedComponent_eq h₁] at h₂
  exact mem_connectedComponent_symm h₂

end Piece.IsTranslate

/-- **A translation from the incoming end.** -/
theorem exists_isTranslate_two_of_sameCircle {x : L ⟶ M} {x' : L' ⟶ M'}
    {γ : C(Circle, L.carrier)} {γ' : C(Circle, L'.carrier)}
    (hp : IsBelt (Hom.reverse x : M ⟶ L) γ) (hq : IsBelt (Hom.reverse x' : M' ⟶ L') γ')
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hf : L.orientation.Preserves L'.orientation f)
    (hγ : SameCircle ((f.toHomeomorph : C(L.carrier, L'.carrier)).comp γ) γ') :
    ∃ g hg, (Piece.two γ hp).IsTranslate f hf g hg (Piece.two γ' hq) := by
  obtain ⟨g, hg, h⟩ := exists_isTranslate_one_of_sameCircle hp hq f hf hγ
  exact ⟨g, hg, Piece.IsTranslate.isTranslate_reverse.2 h⟩

end Surgery

end BordismPresentation
