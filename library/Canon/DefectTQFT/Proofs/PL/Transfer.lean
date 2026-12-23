/-
Common subdivisions of labelled complexes, read on the vertices of relative chains.
-/
import Canon.Lemmas.DefectTQFT.PL.RelativeChains
import Canon.Bridge.Proofs.Pachner.CommonSubdivision
import Canon.Bridge.Proofs.Stellar.LinkedCycles

/-!
# Common subdivisions over a boundary from piecewise linear homeomorphisms

Linked complexes of labels become complexes linked by starrings of edges with carriers once the
labels are placed on vertices off the boundary. So a piecewise linear homeomorphism gives a
common subdivision with carriers and positions of its vertices.

* `DefectTQFT.carEquiv_rename_of_linked`: linked complexes on the vertices of relative chains.
* `DefectTQFT.exists_carEquiv_of_linked`, `DefectTQFT.haveCommonSubdivision_of_linked`: from a
  common subdivision in labels.
* `DefectTQFT.exists_positionedSubdivision`: the same with positions of the vertices.
-/

open Finset Pachner
open Canon.Stellar (Label carrier baseLabel baseFaces labelledFaces IsComplex verts starEdge
  Linked)

namespace DefectTQFT

variable {U α β V : Type*} [DecidableEq U] [DecidableEq α] [DecidableEq β] [DecidableEq V]
  {P : Finset V}

/-- A finite family closed under subsets is a finite complex. -/
theorem isFiniteComplex_of_isComplex {A : Set (Finset U)} (h : IsComplex A) :
    IsFiniteComplex A where
  empty_mem := h.empty_mem
  mem_of_subset := h.mono
  bounded := ⟨h.finite.toFinset.biUnion id, fun _ ht =>
    subset_biUnion_of_mem id (h.finite.mem_toFinset.2 ht)⟩

omit [DecidableEq U] in
/-- The vertices of a complex. -/
theorem vertexSet_eq_verts {A : Set (Finset U)} (h : IsComplex A) : vertexSet A = verts A :=
  Set.ext fun _ => ⟨fun hx => ⟨_, hx, mem_singleton_self _⟩,
    fun ⟨_, hs, hx⟩ => h.mono hs (singleton_subset_iff.2 hx)⟩

/-- Starring an edge is the exchange of the edge for the new vertex. -/
theorem starEdge_eq_exchange {A : Set (Finset U)} (hA : IsComplex A) {u v w : U}
    (hw : w ∉ verts A) : starEdge u v w A = exchange A {u, v} {w} := by
  ext s
  rw [mem_exchange]
  refine and_congr_right fun _ => ?_
  by_cases hws : w ∈ s
  · have hs : s ∉ A := fun hs => hw ⟨s, hs, hws⟩
    rw [if_pos hws, sdiff_singleton_eq_erase, union_comm]
    simp [hs]
  · rw [if_neg hws, sdiff_singleton_eq_erase, erase_eq_of_notMem hws]
    exact ⟨Or.inl, fun h => h.elim id fun h => hA.mono h subset_union_right⟩

/-- Starring an edge that is absent changes nothing. -/
theorem starEdge_eq_self_of_notMem {A : Set (Finset U)} (hA : IsComplex A) {u v w : U}
    (hw : w ∉ verts A) (he : ({u, v} : Finset U) ∉ A) : starEdge u v w A = A :=
  Canon.Stellar.starEdge_eq_self (fun _ hs h => he (hA.mono hs h)) hw

/-- Linked complexes, placed on vertices off `P`, are linked by carried steps. -/
theorem carEquiv_rename_of_linked {car : U → Finset α} {K : Set (Finset α)} (φ : α → V)
    {j : U → V} (hj : Function.Injective j) (hjP : ∀ x, j x ∉ P) {c : V → Finset V}
    (hc : ∀ x, c (j x) = (car x).image φ) {A B : Set (Finset U)} (h : Linked car K A B) :
    CarEquiv P c (rename j A) (rename j B) := by
  induction h with
  | refl A => exact Relation.EqvGen.refl _
  | symm A B _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans A B C _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  | rel A B h =>
    have hP : ∀ {X : Set (Finset U)}, ∀ t ∈ rename j X, Disjoint P t := by
      rintro X _ ⟨s, -, rfl⟩
      exact disjoint_right.2 fun x hx => by
        obtain ⟨y, -, rfl⟩ := mem_image.1 hx
        exact hjP y
    cases h with
    | edge u v w hA huv hwu hwv hw hcw _ _ =>
      by_cases he : ({u, v} : Finset U) ∈ A
      swap
      · rw [starEdge_eq_self_of_notMem hA hw he]
        exact Relation.EqvGen.refl _
      have e : rename j (starEdge u v w A) = exchange (rename j A) {j u, j v} {j w} := by
        rw [starEdge_eq_exchange hA hw, rename_exchange (U := Set.univ) hj.injOn
          (fun _ _ => Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)]
        simp
      rw [e]
      refine Relation.EqvGen.rel _ _ ⟨(isFiniteComplex_of_isComplex hA).rename j, hP,
        Or.inl ⟨j u, j v, j w, hj.ne huv, ⟨{u, v}, he, by simp⟩, ?_, hjP w, ?_, rfl⟩⟩
      · rintro _ ⟨t, ht, rfl⟩ hwt
        obtain ⟨y, hy, hyw⟩ := mem_image.1 hwt
        exact hw ⟨t, ht, hj hyw ▸ hy⟩
      · rw [hc, hc, hc, hcw, image_union]
    | rename e hA he hcar _ _ =>
      classical
      have hfin : (verts A).Finite :=
        vertexSet_eq_verts hA ▸ (isFiniteComplex_of_isComplex hA).finite_vertexSet
      let f : V → V := fun y => if y ∈ P then y else Function.extend j (j ∘ e) id y
      have hfj : ∀ x, f (j x) = j (e x) := fun x => by
        simp only [f, if_neg (hjP x), hj.extend_apply, Function.comp_apply]
      have hfP : ∀ y ∈ P, f y = y := fun y hy => if_pos hy
      have hf : Set.InjOn f (P ∪ hfin.toFinset.image j : Finset V) := by
        intro a ha b hb hab
        simp only [coe_union, coe_image, Set.Finite.coe_toFinset, Set.mem_union, mem_coe,
          Set.mem_image] at ha hb
        rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
        · rwa [hfP a ha, hfP b hb] at hab
        · rw [hfP a ha, hfj] at hab
          exact absurd (hab ▸ ha) (hjP _)
        · rw [hfP b hb, hfj] at hab
          exact absurd (hab ▸ hb) (hjP _)
        · rw [hfj, hfj] at hab
          exact congrArg j (he hx hy (hj hab))
      obtain ⟨π, hπ⟩ := exists_perm_eqOn hf
      have hπj : ∀ x ∈ verts A, π (j x) = j (e x) := fun x hx =>
        (hπ _ (mem_union_right _ (mem_image_of_mem j (hfin.mem_toFinset.2 hx)))).trans (hfj x)
      refine Relation.EqvGen.rel _ _ ⟨(isFiniteComplex_of_isComplex hA).rename j, hP,
        Or.inr ⟨π, fun y hy => (hπ y (mem_union_left _ hy)).trans (hfP y hy), ?_, ?_⟩⟩
      · rintro _ ⟨t, ht, hty⟩
        obtain ⟨y, hy, rfl⟩ := mem_image.1 (hty.symm ▸ mem_singleton_self _)
        rw [hπj y ⟨t, ht, hy⟩, hc, hc, hcar y ⟨t, ht, hy⟩]
      · rw [rename_rename, show Finset.image e '' A = rename e A from rfl, rename_rename]
        exact rename_congr (isFiniteComplex_of_isComplex hA) fun x hx =>
          (hπj x ⟨_, hx, mem_singleton_self x⟩).symm

/-- Names of labels off `P` give a start: the vertices get the names of their own labels. -/
theorem exists_isStart [Fintype α] [Infinite V] (φ : α ↪ V) (L : AbstractSimplicialComplex α)
    {j : Label α → V} (hj : Function.Injective j) (hjP : ∀ x, j x ∉ P) {c : V → Finset V}
    (hc : ∀ x, c (j x) = (carrier x).image φ) :
    ∃ ι : Equiv.Perm V, IsStart P (rename φ (baseFaces L)) c ι ∧
      rename ι (rename φ (baseFaces L)) = rename j (labelledFaces L) := by
  classical
  let Q : Finset V := P ∪ univ.image (j ∘ baseLabel)
  obtain ⟨r, hr⟩ := exists_injOn_nat P
  let k := Q.finite_toSet.infinite_compl.natEmbedding
  let f : V → V := fun v =>
    if h : ∃ a, φ a = v then j (baseLabel h.choose) else (k (r v) : V)
  have hfφ : ∀ a, f (φ a) = j (baseLabel a) := fun a => by
    have h : ∃ b, φ b = φ a := ⟨a, rfl⟩
    simp only [f, dif_pos h]
    rw [φ.injective h.choose_spec]
  have hfP : ∀ v ∈ P, (¬∃ a, φ a = v) → f v ∉ Q := fun v _ h => by
    simp only [f, dif_neg h]
    exact (k (r v)).2
  have hmemQ : ∀ a, f (φ a) ∈ Q := fun a => by
    rw [hfφ]
    exact mem_union_right _ (mem_image_of_mem (j ∘ baseLabel) (mem_univ a))
  have hf : Set.InjOn f (P ∪ univ.image φ : Finset V) := by
    intro a ha b hb hab
    by_cases h : ∃ x, φ x = a <;> by_cases h' : ∃ y, φ y = b
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨y, rfl⟩ := h'
      rw [hfφ, hfφ] at hab
      exact congrArg φ (Canon.Stellar.baseLabel_injective (hj hab))
    · obtain ⟨x, rfl⟩ := h
      exact absurd (hab ▸ hmemQ x) (hfP b ((mem_union.1 hb).resolve_right fun hm =>
        h' (let ⟨y, _, hy⟩ := mem_image.1 hm; ⟨y, hy⟩)) h')
    · obtain ⟨y, rfl⟩ := h'
      exact absurd (hab.symm ▸ hmemQ y) (hfP a ((mem_union.1 ha).resolve_right fun hm =>
        h (let ⟨x, _, hx⟩ := mem_image.1 hm; ⟨x, hx⟩)) h)
    · simp only [f, dif_neg h, dif_neg h'] at hab
      exact hr ((mem_union.1 ha).resolve_right fun hm => h (let ⟨x, _, hx⟩ := mem_image.1 hm
        ⟨x, hx⟩)) ((mem_union.1 hb).resolve_right fun hm => h' (let ⟨y, _, hy⟩ := mem_image.1 hm
        ⟨y, hy⟩)) (k.injective (Subtype.ext hab))
  obtain ⟨ι, hι⟩ := exists_perm_eqOn hf
  have hιφ : ∀ a, ι (φ a) = j (baseLabel a) := fun a =>
    (hι _ (mem_union_right _ (mem_image_of_mem φ (mem_univ a)))).trans (hfφ a)
  refine ⟨ι, ⟨fun v hv => ?_, ?_⟩, ?_⟩
  · by_cases h : ∃ a, φ a = v
    · obtain ⟨a, rfl⟩ := h
      exact hιφ a ▸ hjP _
    · rw [hι v (mem_union_left _ hv)]
      exact fun h' => hfP v hv h (mem_union_left _ h')
  · rintro v ⟨s, -, hs⟩
    obtain ⟨a, -, rfl⟩ := mem_image.1 (hs.symm ▸ mem_singleton_self v)
    rw [hιφ, hc]
    exact ⟨hjP _, by simp [Canon.Stellar.carrier_baseLabel]⟩
  · rw [rename_rename, show labelledFaces L = rename baseLabel (baseFaces L) from rfl,
      rename_rename]
    exact congrArg (fun g => rename g (baseFaces L)) (funext hιφ)

/-- A common subdivision in labels placed on vertices off `P`: with the carriers renamed it is
linked to both complexes by steps with carriers. -/
theorem exists_carEquiv_of_linked [Fintype α] [Fintype β] [Infinite V]
    {L : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β} (φ : α ↪ V) (ψ : β ↪ V)
    {A : Set (Finset (Label α))} {e : Label α → Label β}
    (hL : Linked carrier (baseFaces L) (labelledFaces L) A) (he : Set.InjOn e (verts A))
    (hK : Linked carrier (baseFaces K) (labelledFaces K) (Finset.image e '' A)) :
    ∃ (j : Label α → V) (car car' : V → Finset V) (ι ι' : Equiv.Perm V),
      Function.Injective j ∧ (∀ x, j x ∉ P) ∧ (∀ x, car (j x) = (carrier x).image φ) ∧
      (∀ x ∈ verts A, car' (j x) = (carrier (e x)).image ψ) ∧
      IsStart P (rename φ (baseFaces L)) car ι ∧ IsStart P (rename ψ (baseFaces K)) car' ι' ∧
      CarEquiv P car (rename ι (rename φ (baseFaces L))) (rename j A) ∧
      CarEquiv P car' (rename ι' (rename ψ (baseFaces K))) (rename j A) := by
  classical
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat (Label α)
  obtain ⟨n', hn'⟩ := Countable.exists_injective_nat (Label β)
  let k := P.finite_toSet.infinite_compl.natEmbedding
  let j : Label α → V := fun x => k (n x)
  have hj : Function.Injective j := fun x y h => hn (k.injective (Subtype.ext h))
  have hjP : ∀ x, j x ∉ P := fun x => (k (n x)).2
  let j₀ : Label β → V := fun x => k (n' x)
  have hj₀ : Function.Injective j₀ := fun x y h => hn' (k.injective (Subtype.ext h))
  -- the names of the second complex follow those of the first on the subdivision
  have hA : IsComplex A := (PreAbstractSimplicialComplex.isComplex_iff_of_linked hL).1
    (PreAbstractSimplicialComplex.isComplex_image
      (PreAbstractSimplicialComplex.isComplex_baseFaces L) baseLabel)
  have hfin : (verts A).Finite :=
    vertexSet_eq_verts hA ▸ (isFiniteComplex_of_isComplex hA).finite_vertexSet
  let f : V → V := fun y =>
    if h : ∃ x ∈ verts A, j₀ (e x) = y then j h.choose else y
  have hfe : ∀ x ∈ verts A, f (j₀ (e x)) = j x := fun x hx => by
    have h : ∃ x' ∈ verts A, j₀ (e x') = j₀ (e x) := ⟨x, hx, rfl⟩
    simp only [f, dif_pos h]
    rw [he h.choose_spec.1 hx (hj₀ h.choose_spec.2)]
  have hfP : ∀ y ∈ P, f y = y := fun y hy =>
    dif_neg fun ⟨x, _, hx⟩ => (k (n' (e x))).2 (show j₀ (e x) ∈ P from hx ▸ hy)
  have hf : Set.InjOn f (P ∪ hfin.toFinset.image (j₀ ∘ e) : Finset V) := by
    intro a ha b hb hab
    simp only [coe_union, coe_image, Set.Finite.coe_toFinset, Set.mem_union, mem_coe,
      Set.mem_image, Function.comp_apply] at ha hb
    rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
    · rwa [hfP a ha, hfP b hb] at hab
    · rw [hfP a ha, hfe y hy] at hab
      exact absurd (hab ▸ ha) (hjP _)
    · rw [hfP b hb, hfe x hx] at hab
      exact absurd (hab ▸ hb) (hjP _)
    · rw [hfe x hx, hfe y hy] at hab
      rw [hj hab]
  obtain ⟨π, hπ⟩ := exists_perm_eqOn hf
  let j' : Label β → V := π ∘ j₀
  have hj' : Function.Injective j' := π.injective.comp hj₀
  have hπP : ∀ y ∈ P, π y = y := fun y hy => (hπ y (mem_union_left _ hy)).trans (hfP y hy)
  have hj'P : ∀ x, j' x ∉ P := fun x hx =>
    (k (n' x)).2 (show j₀ x ∈ P from π.injective (hπP _ hx) ▸ hx)
  have hjj' : ∀ x ∈ verts A, j' (e x) = j x := fun x hx =>
    (hπ _ (mem_union_right _ (mem_image_of_mem (j₀ ∘ e) (hfin.mem_toFinset.2 hx)))).trans
      (hfe x hx)
  let c : V → Finset V := Function.extend j (fun x => (carrier x).image φ) fun _ => ∅
  let c' : V → Finset V := Function.extend j' (fun x => (carrier x).image ψ) fun _ => ∅
  have hc : ∀ x, c (j x) = (carrier x).image φ := fun x => hj.extend_apply _ _ x
  have hc' : ∀ x, c' (j' x) = (carrier x).image ψ := fun x => hj'.extend_apply _ _ x
  obtain ⟨ι, hι, eι⟩ := exists_isStart φ L hj hjP hc
  obtain ⟨ι', hι', eι'⟩ := exists_isStart ψ K hj' hj'P hc'
  have heq : rename j' (Finset.image e '' A) = rename j A := by
    rw [show Finset.image e '' A = rename e A from rfl, rename_rename]
    exact rename_congr (isFiniteComplex_of_isComplex hA) fun x hx =>
      hjj' x ⟨_, hx, mem_singleton_self x⟩
  refine ⟨j, c, c', ι, ι', hj, hjP, hc, fun x hx => by rw [← hjj' x hx, hc'], hι, hι',
    eι ▸ carEquiv_rename_of_linked φ hj hjP hc hL, ?_⟩
  rw [eι', ← heq]
  exact carEquiv_rename_of_linked ψ hj' hj'P hc' hK

/-- A common subdivision in labels whose carriers have the same names wherever one of them lies
in `P` gives a common subdivision over `P`. -/
theorem haveCommonSubdivision_of_linked [Fintype α] [Fintype β] [Infinite V]
    {L : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β} (φ : α ↪ V) (ψ : β ↪ V)
    {A : Set (Finset (Label α))} {e : Label α → Label β}
    (hL : Linked carrier (baseFaces L) (labelledFaces L) A) (he : Set.InjOn e (verts A))
    (hK : Linked carrier (baseFaces K) (labelledFaces K) (Finset.image e '' A))
    (hagree : ∀ x ∈ verts A, (carrier x).image φ ⊆ P ∨ (carrier (e x)).image ψ ⊆ P →
      (carrier x).image φ = (carrier (e x)).image ψ) :
    HaveCommonSubdivision P (rename φ (baseFaces L)) (rename ψ (baseFaces K)) := by
  obtain ⟨j, c, c', ι, ι', hj, -, hc, hc', hι, hι', hA, hA'⟩ :=
    exists_carEquiv_of_linked (P := P) φ ψ hL he hK
  refine ⟨rename j A, c, c', ι, ι', hι, hι', hA, hA', ?_⟩
  rintro _ ⟨s, hs, hsx⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (hsx.symm ▸ mem_singleton_self _)
  rw [hc, hc' x ⟨s, hs, hx⟩]
  exact hagree x ⟨s, hs, hx⟩

/-- A common subdivision of `L` and `K` on vertices off `P`, with positions of its vertices
between which the homeomorphism `g` is linear. -/
structure IsPositionedSubdivision [Fintype α] [Fintype β] {L : AbstractSimplicialComplex α}
    {K : AbstractSimplicialComplex β} (P : Finset V) (φ : α ↪ V) (ψ : β ↪ V)
    (g : Canon.PLHomeomorph L K) (A : Set (Finset V)) (car car' : V → Finset V)
    (p : V → α → ℝ) : Prop where
  /-- The vertices are off `P`. -/
  disjoint : ∀ t ∈ A, Disjoint P t
  /-- The positions lie in the first complex. -/
  mem_realization : ∀ x ∈ vertexSet A, p x ∈ Canon.geometricRealization L
  /-- The first carrier is the support of the position. -/
  car_eq : ∀ x ∈ vertexSet A, car x = (univ.filter (p x · ≠ 0)).image φ
  /-- The second carrier is the support of the position in the second complex. -/
  car'_eq : ∀ x ∈ vertexSet A, car' x = (univ.filter (g.toFun (p x) · ≠ 0)).image ψ
  /-- The homeomorphism is linear between the positions of a simplex. -/
  linear : ∀ t ∈ A, ∀ a : V → ℝ, (∀ x ∈ t, 0 ≤ a x) → ∑ x ∈ t, a x = 1 →
    g.toFun (∑ x ∈ t, a x • p x) = ∑ x ∈ t, a x • g.toFun (p x)
  /-- The carriers of a simplex make a simplex of the first complex. -/
  carried : ∀ t ∈ A, t.biUnion car ∈ rename φ (baseFaces L)
  /-- The carriers of a simplex make a simplex of the second complex. -/
  carried' : ∀ t ∈ A, t.biUnion car' ∈ rename ψ (baseFaces K)

/-- A piecewise linear homeomorphism has a positioned common subdivision. -/
theorem exists_positionedSubdivision [Fintype α] [Fintype β] [Infinite V]
    {L : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β} (φ : α ↪ V) (ψ : β ↪ V)
    (g : Canon.PLHomeomorph L K) :
    ∃ (A : Set (Finset V)) (car car' : V → Finset V) (ι ι' : Equiv.Perm V) (p : V → α → ℝ),
      IsStart P (rename φ (baseFaces L)) car ι ∧ IsStart P (rename ψ (baseFaces K)) car' ι' ∧
      CarEquiv P car (rename ι (rename φ (baseFaces L))) A ∧
      CarEquiv P car' (rename ι' (rename ψ (baseFaces K))) A ∧
      IsPositionedSubdivision P φ ψ g A car car' p := by
  classical
  obtain ⟨A, e, p, hL, he, hK, hp, hlin, hcar⟩ := Canon.Stellar.exists_common_subdivision g
  obtain ⟨j, c, c', ι, ι', hj, hjP, hc, hc', hι, hι', hA, hA'⟩ :=
    exists_carEquiv_of_linked (P := P) φ ψ hL he hK
  let q : V → α → ℝ := Function.extend j p 0
  have hq : ∀ x, q (j x) = p x := fun x => hj.extend_apply _ _ x
  have hAc : IsComplex A := (PreAbstractSimplicialComplex.isComplex_iff_of_linked hL).1
    (PreAbstractSimplicialComplex.isComplex_image
      (PreAbstractSimplicialComplex.isComplex_baseFaces L) baseLabel)
  have hvert : ∀ y ∈ vertexSet (rename j A), ∃ x ∈ verts A, j x = y := by
    rintro _ ⟨s, hs, hsy⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (hsy.symm ▸ mem_singleton_self _)
    exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
  refine ⟨rename j A, c, c', ι, ι', q, hι, hι', hA, hA', ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, -, rfl⟩
    exact disjoint_right.2 fun z hz => let ⟨x, _, hx⟩ := mem_image.1 hz; hx ▸ hjP x
  · obtain ⟨x, hx, rfl⟩ := hvert y hy
    rw [hq]
    obtain ⟨s, hs, hxs⟩ := hx
    have hcar' := hL.carried_of_base {x} (hAc.mono hs (singleton_subset_iff.2 hxs))
    rw [singleton_biUnion] at hcar'
    exact Set.mem_iUnion₂.2 ⟨_, hcar'.resolve_left (Canon.Stellar.carrier_nonempty x).ne_empty,
      (hp x ⟨s, hs, hxs⟩).1⟩
  · obtain ⟨x, hx, rfl⟩ := hvert y hy
    rw [hc, hq]
    have h : carrier x = univ.filter (p x · ≠ 0) :=
      Finset.ext fun w => by simp [(hcar x hx).1 w]
    rw [h]
  · obtain ⟨x, hx, rfl⟩ := hvert y hy
    rw [hc' x hx, hq]
    have h : carrier (e x) = univ.filter (g.toFun (p x) · ≠ 0) :=
      Finset.ext fun w => by simp [(hcar x hx).2 w]
    rw [h]
  · rintro _ ⟨s, hs, rfl⟩ a ha hsum
    rw [sum_image hj.injOn] at hsum
    simp only [sum_image hj.injOn, hq]
    exact hlin s hs (a ∘ j) (fun x hx => ha _ (mem_image_of_mem j hx)) hsum
  · rintro _ ⟨s, hs, rfl⟩
    show (s.image j).biUnion c ∈ _
    rw [image_biUnion, biUnion_congr rfl fun x _ => hc x, ← biUnion_image]
    exact ⟨_, hL.carried_of_base s hs, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    show (s.image j).biUnion c' ∈ _
    rw [image_biUnion, biUnion_congr rfl fun x hx => hc' x ⟨s, hs, hx⟩, ← biUnion_image]
    exact ⟨_, image_biUnion (f := e) (t := carrier) ▸ hK.carried_of_base _ ⟨s, hs, rfl⟩, rfl⟩

end DefectTQFT
