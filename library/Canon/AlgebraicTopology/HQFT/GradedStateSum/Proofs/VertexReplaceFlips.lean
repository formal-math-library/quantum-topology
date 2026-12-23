/-
The replacement of a vertex with spherical link as a chain of oriented elementary moves.
-/
import Canon.Lemmas.SimplicialComplex.StellarMove
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.VertexReplace

/-!
# Replacing a vertex through oriented elementary moves

In an oriented singular 3-manifold let the link of the vertex `v` be a sphere and let `w` be a
point that is no vertex.  The moves of `Canon.Bistellar.exists_canFlip_partialReplace` are flips of
the complex: the tetrahedra containing the set that goes are those of the move, by the circles
around edges and, for the last move, the connectedness of the link.  The induced orientations keep
the old orderings and turn one of a tetrahedron at `v` into that with `w` in the place of the
vertex left out.  So the renaming of `v` as `w` is a chain of oriented elementary moves, each on `w` and the
vertices of a tetrahedron at `v`, removing a simplex at `v` and inserting one at `w`.

## Main definitions

* `PreAbstractSimplicialComplex.IsVertexStarFlip`: such a move.

## Main results

* `PreAbstractSimplicialComplex.reflTransGen_isVertexStarFlip_map_swap`: the chain.
-/

open Canon.Bistellar (partialReplace vertexLink replaceVertex mem_vertexLink mem_partialReplace
  omitting mem_omitting CanFlip card_filter_omitting)
open Canon.Pachner (IsSphereTriangles edgesOf vertsOf mem_edgesOf)

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- In a singular manifold a face with two or more vertices lies in a tetrahedron. -/
theorem IsSingularManifold.exists_tetrahedron_of_two_le {K : PreAbstractSimplicialComplex V}
    (hK : K.IsSingularManifold) {s : Finset V} (hs : s ∈ K) (h2 : 2 ≤ s.card) :
    ∃ t ∈ K, s ⊆ t ∧ t.card = 4 := by
  have h4 := hK.2.1 s hs
  obtain h | h | h : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  · exact hK.exists_tetrahedron hs h
  · obtain ⟨a, b, -, hx⟩ := hK.exists_two_tetrahedra hs h
    obtain ⟨ha, has⟩ := (hx a).2 (Or.inl rfl)
    exact ⟨_, has, Finset.subset_insert a s, by rw [Finset.card_insert_of_notMem ha, h]⟩
  · exact ⟨s, hs, le_rfl, h⟩

/-- Singular manifolds with the same vertices and tetrahedra are equal. -/
theorem IsSingularManifold.eq_of_tetrahedra {K L : PreAbstractSimplicialComplex V}
    (hK : K.IsSingularManifold) (hL : L.IsSingularManifold)
    (h₁ : ∀ x, ({x} : Finset V) ∈ K ↔ {x} ∈ L) (h₄ : ∀ g : Finset V, g.card = 4 → (g ∈ K ↔ g ∈ L)) :
    K = L := by
  ext g
  change g ∈ K ↔ g ∈ L
  constructor <;> intro hg
  all_goals
    have hne := nonempty_of_mem hg
    rcases lt_or_ge g.card 2 with hc | hc
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (show g.card = 1 by have := hne.card_pos; omega)
      first | exact (h₁ x).1 hg | exact (h₁ x).2 hg
  · obtain ⟨t, ht, hgt, htc⟩ := hK.exists_tetrahedron_of_two_le hg hc
    exact mem_of_subset ((h₄ t htc).1 ht) hgt hne
  · obtain ⟨t, ht, hgt, htc⟩ := hL.exists_tetrahedron_of_two_le hg hc
    exact mem_of_subset ((h₄ t htc).2 ht) hgt hne

/-- The complex `L` with the orderings `Q` is the oriented complex `(K, P)`, whose tetrahedra are
`F`, after the cone from `v` over the disc `D` of its link has been replaced from `w`. -/
structure IsPartialReplacement (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (F : Finset (Finset V)) (v w : V) (D : Finset (Finset V))
    (L : PreAbstractSimplicialComplex V) (Q : Set (Fin 4 → V)) : Prop where
  /-- The complex is a singular manifold. -/
  singular : L.IsSingularManifold
  /-- The orderings are an orientation. -/
  orientation : L.IsOrientation Q
  /-- The tetrahedra. -/
  tetrahedron_iff : ∀ g : Finset V, g.card = 4 → (g ∈ L ↔ g ∈ partialReplace F v w D)
  /-- The vertices are those of the tetrahedra and the isolated ones. -/
  vertex_iff : ∀ x : V, ({x} : Finset V) ∈ L ↔
    (∃ g ∈ partialReplace F v w D, x ∈ g) ∨ ({x} ∈ K ∧ ∀ f ∈ F, x ∉ f)
  /-- Orderings outside the cone over the disc stay. -/
  old : ∀ p ∈ P, (∀ t ∈ D, insert v t ≠ Finset.univ.image p) → p ∈ Q
  /-- In a new tetrahedron `w` stands for the vertex left out. -/
  new : ∀ p ∈ P, ∀ t ∈ D, ∀ m ∈ insert v t, (∀ s ∈ D, t.erase m ⊆ s → s = t) →
    Finset.univ.image p = insert v t → Equiv.swap m w ∘ p ∈ Q

section Star

variable {L : PreAbstractSimplicialComplex V} {G : Finset (Finset V)} {A B : Finset V}
  (hL : L.IsSingularManifold) (hG : ∀ g : Finset V, g.card = 4 → (g ∈ L ↔ g ∈ G))
  (h : CanFlip G A B)
include hL hG h

/-- A tetrahedron at a triangle of the five vertices that contains `A` is one of the move. -/
theorem mem_omitting_of_triangle {T g : Finset V} (hT : T.card = 3) (hAT : A ⊆ T)
    (hTU : T ⊆ A ∪ B) (hg : g ∈ L) (hgc : g.card = 4) (hTg : T ⊆ g) : g ∈ omitting A B := by
  have hTL : T ∈ L := mem_of_subset hg hTg (Finset.card_pos.1 (by omega))
  have hBT : (B \ T).card = 2 := by
    rw [show B \ T = (A ∪ B) \ T by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hAT,
          Finset.empty_union],
      Finset.card_sdiff_of_subset hTU, h.card_eq, hT]
  have hsub : (↑((omitting A B).filter fun f => T ⊆ f) : Set (Finset V)) ⊆
      {f | f ∈ L.faces ∧ T ⊆ f ∧ f.card = 4} := by
    intro f hf
    obtain ⟨hfo, hTf⟩ := Finset.mem_filter.1 hf
    obtain ⟨b, hb, rfl⟩ := mem_omitting.1 hfo
    have hc : ((A ∪ B).erase b).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_union_right A hb), h.card_eq]
    exact ⟨(hG _ hc).2 (h.mem b hb), hTf, hc⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hL.ncard_tetrahedra hTL hT, Set.ncard_coe_finset, card_filter_omitting A B T hTU, hBT])
    (hL.1.subset fun f hf => hf.1)
  exact (Finset.mem_filter.1 (show g ∈ (omitting A B).filter fun f => T ⊆ f from
    Finset.mem_coe.1 (heq ▸ (⟨hg, hTg, hgc⟩ : g ∈ {f | f ∈ L.faces ∧ T ⊆ f ∧ f.card = 4})))).1

/-- A tetrahedron at an edge of the five vertices that contains `A` is one of the move. -/
theorem mem_omitting_of_edge {e g : Finset V} (he : e.card = 2) (hAe : A ⊆ e)
    (heU : e ⊆ A ∪ B) (hg : g ∈ L) (hgc : g.card = 4) (heg : e ⊆ g) : g ∈ omitting A B := by
  have heL : e ∈ L := mem_of_subset hg heg (Finset.card_pos.1 (by omega))
  have hstep : ∀ T f : Finset V, T.card = 3 → e ⊆ T → T ⊆ A ∪ B → f ∈ L → f.card = 4 → T ⊆ f →
      f ⊆ A ∪ B := fun T f hT heT hTU hf hfc hTf => by
    obtain ⟨b, -, rfl⟩ :=
      mem_omitting.1 (mem_omitting_of_triangle hL hG h hT (hAe.trans heT) hTU hf hfc hTf)
    exact Finset.erase_subset _ _
  have hlink : ∀ x ∈ (L.link e).vertices, x ∈ A ∪ B := by
    refine fun x hx => (hL.2.2.1 e heL he).mem_of_forall_edge (fun y => y ∈ A ∪ B) ?_ ?_ hx
    · obtain ⟨b, hb, hbe⟩ : ∃ b ∈ B, b ∉ e := Finset.not_subset.1 fun hBe => by
        have := Finset.card_le_card (Finset.union_subset hAe hBe)
        rw [h.card_eq, he] at this
        omega
      obtain ⟨c, hc, hce⟩ : ∃ c ∈ (A ∪ B).erase b, c ∉ e := Finset.not_subset.1 fun hs => by
        have := Finset.card_le_card hs
        rw [Finset.card_erase_of_mem (Finset.mem_union_right A hb), h.card_eq, he] at this
        omega
      have hc' : ((A ∪ B).erase b).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_union_right A hb), h.card_eq]
      exact ⟨c, mem_vertices_link.2 ⟨hce, mem_of_subset ((hG _ hc').2 (h.mem b hb))
        (Finset.insert_subset hc (Finset.subset_erase.2 ⟨heU, hbe⟩)) (Finset.insert_nonempty _ _)⟩,
        Finset.mem_of_mem_erase hc⟩
    · intro a b hab ha
      obtain ⟨-, hd, hf⟩ := hab
      by_cases hne : a = b
      · exact hne ▸ ha
      have hae : a ∉ e := Finset.disjoint_left.1 hd (Finset.mem_insert_self a _)
      refine hstep (insert a e) _ (by rw [Finset.card_insert_of_notMem hae, he])
        (Finset.subset_insert a e) (Finset.insert_subset ha heU) hf
        (by rw [Finset.card_union_of_disjoint hd, Finset.card_pair hne, he]) ?_
        (Finset.mem_union_left e (by simp : b ∈ ({a, b} : Finset V)))
      exact Finset.insert_subset (Finset.mem_union_left e (Finset.mem_insert_self a _))
        Finset.subset_union_right
  obtain ⟨x, hxg, hxe⟩ : ∃ x ∈ g, x ∉ e := Finset.not_subset.1 fun hs => by
    have := Finset.card_le_card hs
    omega
  have hxL : insert x e ∈ L :=
    mem_of_subset hg (Finset.insert_subset hxg heg) (Finset.insert_nonempty _ _)
  exact mem_omitting_of_triangle hL hG h (by rw [Finset.card_insert_of_notMem hxe, he])
    (hAe.trans (Finset.subset_insert x e))
    (Finset.insert_subset (hlink x (mem_vertices_link.2 ⟨hxe, hxL⟩)) heU) hg hgc
    (Finset.insert_subset hxg heg)

end Star

variable {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} {F : Finset (Finset V)}
  {v w : V} {D : Finset (Finset V)} {L : PreAbstractSimplicialComplex V} {Q : Set (Fin 4 → V)}

/-- The tetrahedra that contain the set that goes are those of the move. -/
theorem IsPartialReplacement.mem_omitting_of_subset (hR : IsPartialReplacement K P F v w D L Q)
    (hw : ∀ f ∈ F, w ∉ f) (hS : IsSphereTriangles (vertexLink F v)) (hD : D ⊆ vertexLink F v)
    {t : Finset V} (ht : t ∈ vertexLink F v) {A B : Finset V}
    (h : CanFlip (partialReplace F v w D) A B) (hv : v ∈ A)
    (hAB : A ∪ B = insert w (insert v t)) {g : Finset V} (hg : g ∈ L) (hgc : g.card = 4)
    (hAg : A ⊆ g) : g ∈ omitting A B := by
  have hA4 : A.card ≤ 4 := hgc ▸ Finset.card_le_card hAg
  have hApos : 0 < A.card := Finset.card_pos.2 ⟨v, hv⟩
  obtain hc | hc | hc | hc : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
  rotate_left
  · exact mem_omitting_of_edge hR.singular hR.tetrahedron_iff h hc le_rfl Finset.subset_union_left
      hg hgc hAg
  · exact mem_omitting_of_triangle hR.singular hR.tetrahedron_iff h hc le_rfl
      Finset.subset_union_left hg hgc hAg
  · obtain ⟨b, hb⟩ := h.nonempty
    have hbA : b ∉ A := fun hbA => Finset.disjoint_left.1 h.disjoint hbA hb
    refine Canon.Bistellar.mem_omitting.2 ⟨b, hb, ?_⟩
    rw [← Finset.eq_of_subset_of_card_le hAg (by omega)]
    exact (Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.2 ⟨Finset.subset_union_left, hbA⟩)
      (by rw [Finset.card_erase_of_mem (Finset.mem_union_right A hb), h.card_eq, hc])).symm
  -- the last move: a tetrahedron at `v` meets the five vertices again
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
  obtain rfl := Finset.mem_singleton.1 hv
  have hedge : ∀ x ∈ ({v} ∪ B : Finset V), x ≠ v → ∀ f ∈ L, f.card = 4 → v ∈ f → x ∈ f →
      f ⊆ {v} ∪ B := fun x hx hxv f hf hfc hvf hxf => by
    obtain ⟨b, -, rfl⟩ := Canon.Bistellar.mem_omitting.1 (mem_omitting_of_edge hR.singular
      hR.tetrahedron_iff h (Finset.card_pair hxv.symm) (by simp)
      (by simpa [Finset.insert_subset_iff] using hx) hf hfc
      (by simp [Finset.insert_subset_iff, hvf, hxf]))
    exact Finset.erase_subset _ _
  by_cases hx : ∃ x ∈ g, x ≠ v ∧ x ∈ ({v} ∪ B : Finset V)
  · obtain ⟨x, hxg, hxv, hxU⟩ := hx
    exact mem_omitting_of_edge hR.singular hR.tetrahedron_iff h (Finset.card_pair hxv.symm)
      (by simp) (by simpa [Finset.insert_subset_iff] using hxU) hg hgc
      (by simp [Finset.insert_subset_iff, hAg (Finset.mem_singleton_self v), hxg])
  exfalso
  push Not at hx
  rw [hAB] at hedge hx
  have hvg := hAg (Finset.mem_singleton_self v)
  obtain ⟨htF, htv⟩ := mem_vertexLink.1 ht
  have hwv : w ≠ v := fun e => hw _ htF (e ▸ Finset.mem_insert_self v t)
  have hgF : g ∈ F ∧ ∀ s ∈ D, insert v s ≠ g := by
    refine (mem_partialReplace.1 ((hR.tetrahedron_iff g hgc).1 hg)).resolve_right ?_
    rintro ⟨s, -, m, -, -, rfl⟩
    exact hx w (Finset.mem_insert_self w _) hwv (Finset.mem_insert_self w _)
  -- every triangle reachable from that of `g` is outside the disc and is not `t`
  have key : ∀ q, Relation.ReflTransGen (fun p q => p ∈ vertexLink F v ∧ q ∈ vertexLink F v ∧
      (p ∩ q).card = 2) (g.erase v) q → q ∈ vertexLink F v ∧ q ∉ D ∧ q ≠ t := by
    intro q hq
    induction hq with
    | refl =>
      refine ⟨mem_vertexLink.2 ⟨by rw [Finset.insert_erase hvg]; exact hgF.1,
        Finset.notMem_erase v g⟩, fun hD' => hgF.2 _ hD' (Finset.insert_erase hvg), fun he => ?_⟩
      obtain ⟨x, hxt⟩ : t.Nonempty := Finset.card_pos.1 (by rw [hS.card_eq t ht]; omega)
      have hxg : x ∈ g.erase v := he ▸ hxt
      exact hx x (Finset.mem_of_mem_erase hxg) (Finset.ne_of_mem_erase hxg)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxt))
    | @tail p q _ hpq ih =>
      obtain ⟨-, hpD, hpt⟩ := ih
      obtain ⟨hp, hq, hc2⟩ := hpq
      obtain ⟨hpF, hpv⟩ := mem_vertexLink.1 hp
      have hp3 := hS.card_eq p hp
      have hpc : (insert v p).card = 4 := by rw [Finset.card_insert_of_notMem hpv, hp3]
      have hpL : insert v p ∈ L := (hR.tetrahedron_iff _ hpc).2
        (mem_partialReplace.2 (Or.inl ⟨hpF, fun s hs he => hpD (by
          have := congrArg (Finset.erase · v) he
          rw [Finset.erase_insert (mem_vertexLink.1 (hD hs)).2, Finset.erase_insert hpv] at this
          exact this ▸ hs)⟩))
      -- an edge of `p` inside `t` puts `p` there
      have hnot : ¬ p ∩ q ⊆ t := fun hsub => by
        obtain ⟨x, hxi⟩ : (p ∩ q).Nonempty := Finset.card_pos.1 (by omega)
        have hxp := (Finset.mem_inter.1 hxi).1
        have hU := hedge x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxi)))
          (fun e => hpv (e ▸ hxp)) _ hpL hpc (Finset.mem_insert_self v p)
          (Finset.mem_insert_of_mem hxp)
        refine hpt (Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [hp3, hS.card_eq t ht]))
        rcases Finset.mem_insert.1 (hU (Finset.mem_insert_of_mem hy)) with rfl | hy'
        · exact absurd (Finset.mem_insert_of_mem hy) (hw _ hpF)
        · exact (Finset.mem_insert.1 hy').resolve_left fun e => hpv (e ▸ hy)
      refine ⟨hq, fun hqD => hnot ?_, fun e => hnot (e ▸ Finset.inter_subset_right)⟩
      obtain ⟨hqF, hqv⟩ := mem_vertexLink.1 hq
      have hq3 := hS.card_eq q hq
      obtain ⟨m, hm, hmp⟩ : ∃ m ∈ q, m ∉ p ∩ q := Finset.not_subset.1 fun hs => by
        have := Finset.card_le_card hs
        omega
      have hqe : q.erase m = p ∩ q := (Finset.eq_of_subset_of_card_le
        (fun y hy => Finset.mem_erase.2 ⟨fun e : y = m => hmp (e ▸ hy), (Finset.mem_inter.1 hy).2⟩)
        (by rw [Finset.card_erase_of_mem hm, hq3, hc2])).symm
      have hrim : ∀ r ∈ D, q.erase m ⊆ r → r = q := fun r hr hsub => by
        by_contra hne
        rw [hqe] at hsub
        have hsub3 : ({r, q, p} : Finset (Finset V)) ⊆
            (vertexLink F v).filter fun x => p ∩ q ⊆ x := by
          simp [Finset.insert_subset_iff, hD hr, hq, hp, hsub]
        have := Finset.card_le_card hsub3
        rw [hS.edge _ (mem_edgesOf.2 ⟨p, hp, Finset.inter_subset_left, hc2⟩),
          Finset.card_eq_three.2 ⟨r, q, p, hne, fun e => hpD (e ▸ hr),
            fun e => hpD (e ▸ hqD), rfl⟩] at this
        omega
      have hN := (mem_partialReplace (F := F) (v := v) (w := w)).2
        (Or.inr ⟨q, hqD, m, Finset.mem_insert_of_mem hm, hrim, rfl⟩)
      rw [Finset.erase_insert_of_ne fun e : v = m => hqv (e ▸ hm), hqe] at hN
      have hwe : w ∉ p ∩ q := fun hh => hw _ hpF
        (Finset.mem_insert_of_mem (Finset.mem_inter.1 hh).1)
      have hve : v ∉ p ∩ q := fun hh => hpv (Finset.mem_inter.1 hh).1
      have hNc : (insert w (insert v (p ∩ q))).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hwv, hwe]),
          Finset.card_insert_of_notMem hve, hc2]
      have hU := hedge w (Finset.mem_insert_self w _) hwv _ ((hR.tetrahedron_iff _ hNc).2 hN) hNc
        (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) (Finset.mem_insert_self w _)
      intro y hy
      have hy' := hU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))
      exact (Finset.mem_insert.1 ((Finset.mem_insert.1 hy').resolve_left
        fun e => hwe (e ▸ hy))).resolve_left fun e => hve (e ▸ hy)
  exact (key t (hS.connected _ (mem_vertexLink.2 ⟨by rw [Finset.insert_erase hvg]; exact hgF.1,
    Finset.notMem_erase v g⟩) t ht)).2.2 rfl

/-- An oriented elementary move on `w` and the vertices of one of the tetrahedra `F` at `v`, which
removes a simplex at `v` and inserts one at `w`. -/
def IsVertexStarFlip (F : Finset (Finset V)) (v w : V)
    (X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)) : Prop :=
  X.1.IsSingularManifold ∧ X.1.IsOrientation X.2 ∧
    ∃ s t : Finset V, X.1.Flippable s t ∧ s.card + t.card = 5 ∧ v ∈ s ∧ w ∈ t ∧
      (∃ f ∈ F, v ∈ f ∧ s ∪ t = insert w f) ∧ Y = (X.1.flip s t, flipOrientation X.2 s t)

/-- **One triangle more is one oriented elementary move.** -/
theorem IsPartialReplacement.exists_step (hR : IsPartialReplacement K P F v w D L Q)
    (hF : ∀ f, f ∈ F ↔ f ∈ K ∧ f.card = 4) (hP : K.IsOrientation P) (hw : {w} ∉ K)
    (hvF : ∃ f ∈ F, v ∈ f) (hS : IsSphereTriangles (vertexLink F v)) (hD : D ⊆ vertexLink F v)
    {t : Finset V} (ht : t ∈ vertexLink F v) (htD : t ∉ D)
    (hcase : D = ∅ ∨ ∃ e ⊆ t, e ∈ edgesOf D ∧
      ((∀ c ∈ t, c ∉ e → c ∉ vertsOf D) ∨ ∃ e' ⊆ t, e' ∈ edgesOf D ∧ e' ≠ e)) :
    ∃ L' Q', IsVertexStarFlip F v w (L, Q) (L', Q') ∧
      IsPartialReplacement K P F v w (insert t D) L' Q' := by
  have hwF : ∀ f ∈ F, w ∉ f := fun f hf hwf => hw
    (mem_of_subset ((hF f).1 hf).1 (Finset.singleton_subset_iff.2 hwf)
      (Finset.singleton_nonempty w))
  obtain ⟨A, B, h, hvA, hwB, hAB, hflip⟩ :=
    Canon.Bistellar.exists_canFlip_partialReplace hwF hS hD ht htD hcase
  obtain ⟨htF, htv⟩ := mem_vertexLink.1 ht
  have hwA : w ∉ A := fun hwA => Finset.disjoint_left.1 h.disjoint hwA hwB
  have hUw : (A ∪ B).erase w = insert v t := by
    rw [hAB, Finset.erase_insert (hwF _ htF)]
  have hAt : A ⊆ insert v t := fun x hx => hUw ▸
    Finset.mem_erase.2 ⟨fun e => hwA (e ▸ hx), Finset.mem_union_left B hx⟩
  have hUc : ∀ x ∈ A ∪ B, ((A ∪ B).erase x).card = 4 := fun x hx => by
    rw [Finset.card_erase_of_mem hx, h.card_eq]
  have hgc : ∀ g ∈ partialReplace F v w D, g.card = 4 := fun g hg => by
    rcases mem_partialReplace.1 hg with ⟨hgF, -⟩ | ⟨s, hs, m, hm, -, rfl⟩
    · exact ((hF g).1 hgF).2
    · obtain ⟨hsF, -⟩ := mem_vertexLink.1 (hD hs)
      rw [Finset.card_insert_of_notMem fun e => hwF _ hsF (Finset.mem_of_mem_erase e),
        Finset.card_erase_of_mem hm, ((hF _).1 hsF).2]
  have hstar : ∀ g ∈ partialReplace F v w D, A ⊆ g → g ∈ omitting A B := fun g hg hAg =>
    hR.mem_omitting_of_subset hwF hS hD ht h hvA hAB ((hR.tetrahedron_iff g (hgc g hg)).2 hg)
      (hgc g hg) hAg
  have hnew : ∀ g ∈ omitting B A, g.card = 4 ∧ g ⊆ A ∪ B ∧ ¬ A ⊆ g := fun g hg => by
    obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hg
    rw [Finset.union_comm B A]
    exact ⟨hUc a (Finset.mem_union_left B ha), Finset.erase_subset _ _,
      fun hs => Finset.notMem_erase a _ (hs ha)⟩
  have hnot : ∀ g ∈ partialReplace F v w (insert t D), ¬ A ⊆ g := fun g hg hAg => by
    rw [hflip, Canon.Bistellar.mem_flip] at hg
    rcases hg with ⟨hg, hgo⟩ | hg
    · exact hgo (hstar g hg hAg)
    · exact (hnew g hg).2.2 hAg
  have hF' : L.Flippable A B := by
    refine ⟨?_, fun hBL => ?_, h.nonempty, h.disjoint,
      fun g hg => ⟨fun ⟨hd, hm⟩ => ?_, fun hs => ?_⟩⟩
    · refine mem_of_subset ((hR.tetrahedron_iff _ (hUc w (Finset.mem_union_right A hwB))).2
        (h.mem w hwB)) (hUw.symm ▸ hAt) ⟨v, hvA⟩
    · rcases lt_or_ge B.card 2 with hc | hc
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1
          (show B.card = 1 by have := h.nonempty.card_pos; omega)
        rcases (hR.vertex_iff b).1 hBL with ⟨g, hg, hbg⟩ | ⟨hbK, -⟩
        · exact h.not_face g hg (Finset.singleton_subset_iff.2 hbg)
        · exact hw (Finset.mem_singleton.1 hwB ▸ hbK)
      · obtain ⟨g, hg, hBg, hg4⟩ := hR.singular.exists_tetrahedron_of_two_le hBL hc
        exact h.not_face g ((hR.tetrahedron_iff g hg4).1 hg) hBg
    · have hc : 2 ≤ (g ∪ A).card := by
        rw [Finset.card_union_of_disjoint hd]
        have := hg.card_pos
        have := Finset.card_pos.2 ⟨v, hvA⟩
        omega
      obtain ⟨f, hf, hsub, hf4⟩ := hR.singular.exists_tetrahedron_of_two_le hm hc
      obtain ⟨b, hb, rfl⟩ := mem_omitting.1 (hstar f ((hR.tetrahedron_iff f hf4).1 hf)
        (Finset.subset_union_right.trans hsub))
      refine Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2
        ⟨b, hb, fun hbg => Finset.notMem_erase b _ (hsub (Finset.mem_union_left A hbg))⟩
      exact (Finset.mem_union.1 (Finset.mem_of_mem_erase (hsub (Finset.mem_union_left A hx))))
        |>.resolve_left (Finset.disjoint_left.1 hd hx)
    · obtain ⟨b, hb, hbg⟩ := Finset.exists_of_ssubset hs
      have hd : Disjoint g A := h.disjoint.symm.mono_left hs.1
      refine ⟨hd, mem_of_subset ((hR.tetrahedron_iff _ (hUc b (Finset.mem_union_right A hb))).2
        (h.mem b hb)) (Finset.subset_erase.2
          ⟨Finset.union_subset (hs.1.trans Finset.subset_union_right) Finset.subset_union_left,
            fun hb' => ?_⟩) (hg.mono Finset.subset_union_left)⟩
      exact (Finset.mem_union.1 hb').elim hbg
        fun hbA => Finset.disjoint_left.1 h.disjoint hbA hb
  have hcard : A.card + B.card = 5 := by
    rw [← Finset.card_union_of_disjoint h.disjoint, h.card_eq]
  refine ⟨_, _, ⟨hR.singular, hR.orientation, A, B, hF', hcard, hvA, hwB,
      ⟨_, htF, Finset.mem_insert_self v t, hAB⟩, rfl⟩,
    hR.singular.flip hF' hcard, hR.orientation.flip hF' hcard, fun g hg4 => ?_, fun x => ?_,
    fun p hp hpt => ?_, fun p hp s hs m hm hrim him => ?_⟩
  · rw [mem_flip, hflip, Canon.Bistellar.mem_flip]
    constructor
    · rintro ⟨hAg, hg | ⟨-, hgU⟩⟩
      · refine Or.inl ⟨(hR.tetrahedron_iff g hg4).1 hg, fun hgo => hAg ?_⟩
        obtain ⟨b, hb, rfl⟩ := mem_omitting.1 hgo
        exact Finset.subset_erase.2
          ⟨Finset.subset_union_left, fun hbA => Finset.disjoint_left.1 h.disjoint hbA hb⟩
      · obtain ⟨a, ha, hag⟩ := Finset.not_subset.1 hAg
        refine Or.inr (mem_omitting.2 ⟨a, ha, ?_⟩)
        rw [Finset.union_comm B A]
        exact (Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨hgU, hag⟩)
          (by rw [hUc a (Finset.mem_union_left B ha), hg4])).symm
    · rintro (⟨hg, hgo⟩ | hg)
      · exact ⟨fun hAg => hgo (hstar g hg hAg), Or.inl ((hR.tetrahedron_iff g hg4).2 hg)⟩
      · exact ⟨(hnew g hg).2.2, Or.inr ⟨Finset.card_pos.1 (by omega), (hnew g hg).2.1⟩⟩
  · rw [mem_flip, hflip]
    simp only [Canon.Bistellar.mem_flip, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨hAx, hx⟩
      by_cases hxU : x ∈ A ∪ B
      · obtain ⟨a, ha, hax⟩ := Finset.not_subset.1 hAx
        exact Or.inl ⟨(B ∪ A).erase a, Or.inr (mem_omitting.2 ⟨a, ha, rfl⟩), Finset.mem_erase.2
          ⟨fun e => hax (e ▸ Finset.mem_singleton_self x), Finset.union_comm A B ▸ hxU⟩⟩
      · obtain ⟨g, hg, hxg⟩ | hiso :=
          (hR.vertex_iff x).1 (hx.resolve_right fun hh => hxU hh.2)
        · refine Or.inl ⟨g, Or.inl ⟨hg, fun hgo => hxU ?_⟩, hxg⟩
          obtain ⟨b, -, rfl⟩ := mem_omitting.1 hgo
          exact Finset.mem_of_mem_erase hxg
        · exact Or.inr hiso
    · rintro (⟨g, hg, hxg⟩ | ⟨hxK, hxF⟩)
      · have hAx : ¬ A ⊆ {x} := fun hs => by
          have hAg : A ⊆ g := hs.trans (Finset.singleton_subset_iff.2 hxg)
          rcases hg with ⟨hg, hgo⟩ | hg
          · exact hgo (hstar g hg hAg)
          · exact (hnew g hg).2.2 hAg
        refine ⟨hAx, ?_⟩
        rcases hg with ⟨hg, -⟩ | hg
        · exact Or.inl ((hR.vertex_iff x).2 (Or.inl ⟨g, hg, hxg⟩))
        · exact Or.inr ⟨Finset.singleton_nonempty x, (hnew g hg).2.1 hxg⟩
      · refine ⟨fun hs => ?_, Or.inl ((hR.vertex_iff x).2 (Or.inr ⟨hxK, hxF⟩))⟩
        obtain ⟨f, hf, hvf⟩ := hvF
        exact hxF f hf (Finset.mem_singleton.1 (hs hvA) ▸ hvf)
  · have hp' : p ∈ Q := hR.old p hp fun s hs => hpt s (Finset.mem_insert_of_mem hs)
    refine Or.inl ⟨hp', hnot _ (mem_partialReplace.2 (Or.inl ⟨(hF _).2 ⟨(hP.1 p hp).2, ?_⟩, hpt⟩))⟩
    exact card_image_of_injective_ordering (hP.1 p hp).1
  · have hinj := (hP.1 p hp).1
    have hmem : insert w ((insert v s).erase m) ∈ partialReplace F v w (insert t D) :=
      mem_partialReplace.2 (Or.inr ⟨s, hs, m, hm, hrim, rfl⟩)
    rcases Finset.mem_insert.1 hs with rfl | hsD
    · have hmA : m ∈ A := by
        by_contra hmA
        exact hnot _ hmem fun x hx => Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨fun e => hmA (e ▸ hx), hAt hx⟩)
      have hp' : p ∈ Q := hR.old p hp fun r hr he => htD (by
        rw [him] at he
        have := congrArg (Finset.erase · v) he
        rw [Finset.erase_insert (mem_vertexLink.1 (hD hr)).2, Finset.erase_insert htv] at this
        exact this ▸ hr)
      exact Or.inr ⟨p, hp', m, hmA, w, hwB, him ▸ hAt, him ▸ hwF _ htF, rfl⟩
    · refine Or.inl ⟨hR.new p hp s hsD m hm (fun r hr => hrim r (Finset.mem_insert_of_mem hr)) him,
        ?_⟩
      rw [image_swap_comp (him ▸ hm) (him ▸ hwF _ (mem_vertexLink.1 (hD hsD)).1), him]
      exact hnot _ hmem

/-- **A vertex with spherical link is renamed by oriented elementary moves**: in an oriented
singular 3-manifold with tetrahedra `F`, renaming `v` as a point `w` that is no vertex is a chain of
such moves. -/
theorem reflTransGen_isVertexStarFlip_map_swap (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (hF : ∀ f, f ∈ F ↔ f ∈ K ∧ f.card = 4) (hw : {w} ∉ K) (hvF : ∃ f ∈ F, v ∈ f)
    (hS : IsSphereTriangles (vertexLink F v)) :
    Relation.ReflTransGen (IsVertexStarFlip F v w) (K, P)
      (K.map (Equiv.swap v w), (fun p => Equiv.swap v w ∘ p) '' P) := by
  have h₀ : IsPartialReplacement K P F v w ∅ K P := by
    refine ⟨hK, hP, fun g hg => ?_, fun x => ?_, fun p hp _ => hp, fun p hp s hs => ?_⟩
    · rw [Canon.Bistellar.partialReplace_empty, hF]
      exact (and_iff_left hg).symm
    · rw [Canon.Bistellar.partialReplace_empty]
      refine ⟨fun hx => ?_, ?_⟩
      · by_cases h : ∃ f ∈ F, x ∈ f
        · exact Or.inl h
        · exact Or.inr ⟨hx, fun f hf hxf => h ⟨f, hf, hxf⟩⟩
      · rintro (⟨f, hf, hxf⟩ | ⟨hx, -⟩)
        · exact mem_of_subset ((hF f).1 hf).1 (Finset.singleton_subset_iff.2 hxf)
            (Finset.singleton_nonempty x)
        · exact hx
    · simp at hs
  obtain ⟨L, Q, hch, hR⟩ := hS.exhaustion_induction
    (P := fun D => ∃ L Q, Relation.ReflTransGen (IsVertexStarFlip F v w) (K, P) (L, Q) ∧
      IsPartialReplacement K P F v w D L Q)
    (by obtain ⟨f, hf, hvf⟩ := hvF
        exact ⟨f.erase v, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hf, hvf⟩)⟩)
    (fun t ht => by
      obtain ⟨L, Q, hst, hR⟩ := h₀.exists_step hF hP hw hvF hS (Finset.empty_subset _) ht
        (Finset.notMem_empty t) (Or.inl rfl)
      exact ⟨L, Q, .single hst, by simpa using hR⟩)
    (fun D hD t ht htD e het heD hcase ⟨L, Q, hch, hR⟩ => by
      obtain ⟨L', Q', hst, hR'⟩ := hR.exists_step hF hP hw hvF hS hD ht htD
        (Or.inr ⟨e, het, heD, hcase⟩)
      exact ⟨L', Q', hch.tail hst, hR'⟩)
  have hwv : w ≠ v := fun e => by
    obtain ⟨f, hf, hvf⟩ := hvF
    exact hw (e ▸ mem_of_subset ((hF f).1 hf).1 (Finset.singleton_subset_iff.2 hvf)
      (Finset.singleton_nonempty v))
  have hwK : w ∉ K.vertices := hw
  have hsw : ∀ f ∈ F, f.image (Equiv.swap v w) = if v ∈ f then insert w (f.erase v) else f :=
    fun f hf => by
    have hwf := notMem_of_notMem_vertices hwK ((hF f).1 hf).1
    split_ifs with hvf
    · exact image_swap_of_mem hvf hwf
    · exact image_swap_of_notMem hvf hwf
  have hinj : Set.InjOn (Equiv.swap v w) K.vertices := (Equiv.injective _).injOn
  have hL : L = K.map (Equiv.swap v w) := by
    refine hR.singular.eq_of_tetrahedra (hK.map_of_injOn hinj) (fun x => ?_) fun g hg => ?_
    · rw [hR.vertex_iff, Canon.Bistellar.partialReplace_vertexLink hS]
      simp only [replaceVertex, Finset.mem_image]
      constructor
      · rintro (⟨_, ⟨f, hf, rfl⟩, hxg⟩ | ⟨hxK, hxF⟩)
        · exact mem_of_subset (mem_faces_map.2 ⟨f, ((hF f).1 hf).1, rfl⟩)
            (Finset.singleton_subset_iff.2 (hsw f hf ▸ hxg)) (Finset.singleton_nonempty x)
        · have hxv : x ≠ v := fun e => by
            obtain ⟨f, hf, hvf⟩ := hvF
            exact hxF f hf (e ▸ hvf)
          refine ⟨{x}, hxK, ?_⟩
          simp only [Finset.image_singleton]
          rw [
            Equiv.swap_apply_of_ne_of_ne hxv fun e : x = w => hw (e ▸ hxK)]
      · rintro ⟨y, hyK, hy⟩
        simp only at hy
        have hc : y.card = 1 := by
          rw [← Finset.card_image_of_injective y (Equiv.swap v w).injective, hy,
            Finset.card_singleton]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
        rw [Finset.image_singleton, Finset.singleton_inj] at hy
        by_cases h : ∃ f ∈ F, a ∈ f
        · obtain ⟨f, hf, haf⟩ := h
          exact Or.inl ⟨_, ⟨f, hf, rfl⟩, hsw f hf ▸ hy ▸ Finset.mem_image_of_mem _ haf⟩
        · push Not at h
          have hav : a ≠ v := fun e => by
            obtain ⟨f, hf, hvf⟩ := hvF
            exact h f hf (e ▸ hvf)
          rw [Equiv.swap_apply_of_ne_of_ne hav fun e : a = w => hw (e ▸ hyK)] at hy
          exact Or.inr (hy ▸ ⟨hyK, h⟩)
    · rw [hR.tetrahedron_iff g hg, Canon.Bistellar.partialReplace_vertexLink hS]
      simp only [replaceVertex, Finset.mem_image]
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨f, ((hF f).1 hf).1, hsw f hf⟩
      · rintro ⟨f, hf, rfl⟩
        have hfc : f.card = 4 := by
          rwa [Finset.card_image_of_injective _ (Equiv.injective _)] at hg
        exact ⟨f, (hF f).2 ⟨hf, hfc⟩, (hsw f ((hF f).2 ⟨hf, hfc⟩)).symm⟩
  subst hL
  convert hch using 2
  refine IsOrientation.eq_of_subset (hP.map_of_injOn hinj) hR.orientation ?_
  rintro _ ⟨p, hp, rfl⟩
  have hpF : Finset.univ.image p ∈ F :=
    (hF _).2 ⟨(hP.1 p hp).2, card_image_of_injective_ordering (hP.1 p hp).1⟩
  by_cases hv : v ∈ Finset.univ.image p
  · refine hR.new p hp ((Finset.univ.image p).erase v) ?_ v (Finset.mem_insert_self _ _) ?_
      (Finset.insert_erase hv).symm
    · exact mem_vertexLink.2 ⟨by rwa [Finset.insert_erase hv], Finset.notMem_erase _ _⟩
    · intro s hs hsub
      rw [Finset.erase_idem] at hsub
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [hS.card_eq s hs, Finset.card_erase_of_mem hv, ((hF _).1 hpF).2]
  · have hfix : Equiv.swap v w ∘ p = p := funext fun i =>
      Equiv.swap_apply_of_ne_of_ne
        (fun e => hv (e ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)))
        (fun e => notMem_of_notMem_vertices hwK (hP.1 p hp).2
          (e ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)))
    change Equiv.swap v w ∘ p ∈ Q
    rw [hfix]
    exact hR.old p hp fun t _ e => hv (e ▸ Finset.mem_insert_self v t)

end PreAbstractSimplicialComplex
