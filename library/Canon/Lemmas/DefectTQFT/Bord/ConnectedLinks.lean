/-
Connected links in complexes modelled on defect data.
-/
import Canon.Lemmas.DefectTQFT.Bord.Contract
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.Bord.NearbyPoints
import Canon.Lemmas.DefectTQFT.Bord.StrataAdjacency
import Canon.Lemmas.DefectTQFT.Bord.SurfaceChains
import Canon.Lemmas.FurtherTheory.RTDefect.Suspension
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Connected links

In a complex of dimension at least two that is modelled on defect data the links of the vertices are
connected.  So are the parts of the links in the strata up to some index, if these are more than the
line of the vertex.

## Main definitions

* `DefectTQFT.StratifiedComplex.upTo P m`: the simplices in strata of index at most `m`.

## Main results

* `DefectTQFT.StratifiedComplex.isLinked_iff`: a complex is connected exactly if its realisation is.
* `DefectTQFT.StratifiedComplex.isLinked_link_upTo`: the strata up to some index.
* `DefectTQFT.StratifiedComplex.isLinked_link`: links of modelled vertices.
-/

open Finset Relation Topology

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c m : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

section Points

variable {T : Set (Finset ℕ)} (hTP : T ⊆ P.faces) (hT : ∀ s ∈ T, ∀ t ⊆ s, t.Nonempty → t ∈ T)

include hTP hT in
/-- A subcomplex is connected exactly if its points are. -/
theorem isLinked_iff : IsLinked T ↔ {x : P.Space | P.support x.1 ∈ T}.Nontrivial ∧
    IsPreconnected {x : P.Space | P.support x.1 ∈ T} := by
  set C : Set P.Space := {x | P.support x.1 ∈ T} with hC
  constructor
  · intro h
    constructor
    · obtain ⟨v, w, hvw, hv, hw⟩ := h.nontrivial
      obtain ⟨x, hx⟩ := exists_support_eq (hTP hv)
      obtain ⟨y, hy⟩ := exists_support_eq (hTP hw)
      exact ⟨x, by rwa [hC, Set.mem_ofPred_eq, hx], y, by rwa [hC, Set.mem_ofPred_eq, hy],
        fun e => hvw (singleton_injective (hx.symm.trans (e ▸ hy)))⟩
    -- the points of a simplex lie in one component
    have key : ∀ s ∈ T, ∀ x y : P.Space, P.support x.1 ⊆ s → P.support y.1 ⊆ s →
        connectedComponentIn C x = connectedComponentIn C y := fun s hs x y hx hy => by
      obtain ⟨γ, hγ⟩ := exists_segment (hTP hs) hx hy
      have h0 : γ 0 = x := Subtype.ext (by simp [hγ])
      have h1 : γ 1 = y := Subtype.ext (by simp [hγ])
      have hr : Set.range γ ⊆ C := by
        rintro _ ⟨t, rfl⟩
        refine hT s hs _ (fun v hv => by_contra fun hvs => ?_) (nonempty_of_mem_faces (γ t).2.2.2.1)
        refine (mem_support.1 hv).2 ?_
        simp [hγ, eq_zero_of_support_subset x hx hvs, eq_zero_of_support_subset y hy hvs]
      exact connectedComponentIn_eq ((isPreconnected_range γ.continuous).subset_connectedComponentIn
        ⟨0, h0⟩ hr ⟨1, h1⟩)
    have hpath : ∀ v w, ReflTransGen (fun x y => {x, y} ∈ T) v w → ∀ x ∈ C, ∀ y ∈ C,
        v ∈ P.support x.1 → w ∈ P.support y.1 →
          connectedComponentIn C x = connectedComponentIn C y := fun v w hvw x hx => by
      have hvert : ∀ y ∈ C, ∀ u ∈ P.support y.1, ∃ p : P.Space, P.support p.1 = {u} ∧ p ∈ C ∧
          connectedComponentIn C p = connectedComponentIn C y := fun y hy u hu => by
        have hus := singleton_subset_iff.2 hu
        obtain ⟨p, hp⟩ := exists_support_eq (hTP (hT _ hy _ hus (singleton_nonempty u)))
        exact ⟨p, hp, by rw [hC, Set.mem_ofPred_eq, hp]; exact hT _ hy _ hus (singleton_nonempty u),
          key _ hy p y (hp ▸ hus) subset_rfl⟩
      induction hvw with
      | refl =>
        intro y hy hvx hvy
        obtain ⟨p, hp, -, hpx⟩ := hvert x hx v hvx
        exact hpx.symm.trans (key _ hy p y (hp ▸ singleton_subset_iff.2 hvy) subset_rfl)
      | @tail u w _ huw ih =>
        intro y hy hvx hwy
        obtain ⟨q, hq, hqC, hqy⟩ := hvert y hy w hwy
        have hu := hT _ huw {u} (by simp) (singleton_nonempty u)
        obtain ⟨p, hp⟩ := exists_support_eq (hTP hu)
        rw [ih p (by rwa [hC, Set.mem_ofPred_eq, hp]) hvx (hp ▸ mem_singleton_self u), ← hqy]
        exact key _ huw p q (by simp [hp]) (by simp [hq])
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
    obtain ⟨w, hw⟩ := nonempty_of_mem_faces y.2.2.2.1
    have h1 := hpath v w (h.connected v w (hT _ hx _ (singleton_subset_iff.2 hv)
      (singleton_nonempty v)) (hT _ hy _ (singleton_subset_iff.2 hw) (singleton_nonempty w)))
      x hx y hy hv hw
    exact ⟨connectedComponentIn C x, connectedComponentIn_subset C x, mem_connectedComponentIn hx,
      h1 ▸ mem_connectedComponentIn hy, isPreconnected_connectedComponentIn⟩
  · rintro ⟨⟨a, ha, b, hb, hab⟩, hpre⟩
    constructor
    · by_contra! h
      obtain ⟨v, hv⟩ := nonempty_of_mem_faces a.2.2.2.1
      have hvT := hT _ ha _ (singleton_subset_iff.2 hv) (singleton_nonempty v)
      have hsingle : ∀ x ∈ C, x.1 = Pi.single v 1 := fun x hx =>
        eq_single_of_support_subset_singleton x fun w hw => mem_singleton.2 <| by_contra fun hwv =>
          h w v hwv (hT _ hx _ (singleton_subset_iff.2 hw) (singleton_nonempty w)) hvT
      exact hab (Subtype.ext ((hsingle a ha).trans (hsingle b hb).symm))
    · intro v w hv hw
      have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hpre
      let good : C → Prop := fun y =>
        ∀ u ∈ P.support y.1.1, ReflTransGen (fun x y => {x, y} ∈ T) v u
      have hloc : IsLocallyConstant good := (IsLocallyConstant.iff_eventually_eq good).2 fun y => by
        filter_upwards [continuous_subtype_val.continuousAt.eventually
          (eventually_support_subset y.1)] with z hsub
        obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_faces y.1.2.2.2.1
        exact propext ⟨fun h u hu => h u (hsub hu), fun h u hu => (h u₀ hu₀).tail
          (hT _ z.2 _ (insert_subset (hsub hu₀) (singleton_subset_iff.2 hu)) (insert_nonempty _ _))⟩
      obtain ⟨x, hx⟩ := exists_support_eq (hTP hv)
      obtain ⟨y, hy⟩ := exists_support_eq (hTP hw)
      exact (hloc.apply_eq_of_preconnectedSpace ⟨x, by rwa [hC, Set.mem_ofPred_eq, hx]⟩
        ⟨y, by rwa [hC, Set.mem_ofPred_eq, hy]⟩).mp
        (fun u hu => by rw [hx, mem_singleton] at hu; rw [hu]) w (hy ▸ mem_singleton_self w)

end Points

/-- The simplices in strata of index at most `m`. -/
def upTo (P : StratifiedComplex L c) (m : ℕ) : Set (Finset ℕ) :=
  {s | ∃ x, P.label s = some x ∧ (x.1 : ℕ) ≤ m}

theorem upTo_subset_faces : P.upTo m ⊆ P.faces := fun _ ⟨_, hx, _⟩ => mem_faces.2 (hx ▸ rfl)

theorem upTo_eq_faces : P.upTo n = P.faces := upTo_subset_faces.antisymm fun _ hs => by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
  exact ⟨x, hx, x.1.is_le⟩

theorem Frontier.mem_upTo (hP : P.Frontier) {s t : Finset ℕ} (hs : s ∈ P.upTo m) (hts : t ⊆ s)
    (ht : t.Nonempty) : t ∈ P.upTo m := by
  obtain ⟨x, hx, hxm⟩ := hs
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (P.isSome_of_subset (hx ▸ rfl) hts ht)
  refine ⟨y, hy, ?_⟩
  rcases hP hx hts hy with rfl | h
  exacts [hxm, (Fin.lt_def.1 h).le.trans hxm]

/-- The strata up to one index in the link of a vertex. -/
theorem linkAt_upTo (v : ℕ) : linkAt (P.upTo m) v = (P.link v).upTo m := by
  ext s
  constructor
  · rintro ⟨hv, hne, x, hx, hxm⟩
    exact ⟨x, (if_neg (not_or.2 ⟨hv, hne.ne_empty⟩)).trans hx, hxm⟩
  · rintro ⟨x, hx, hxm⟩
    have hs : s ∈ (P.link v).faces := mem_faces.2 (hx ▸ rfl)
    exact ⟨(mem_faces_link.1 hs).1, nonempty_of_mem_faces hs, x, label_link_of_mem hs ▸ hx, hxm⟩

/-- Isomorphisms keep connectedness of the strata up to one index. -/
theorem _root_.DefectTQFT.IsLinked.of_iso (h : IsLinked (Q.upTo m)) (hP : P.Frontier)
    (e : Iso P Q) : IsLinked (P.upTo m) := by
  have hQ : Q.Frontier := hP.of_iso e.symm
  have hC : e.toHomeomorph ⁻¹' {y | Q.support y.1 ∈ Q.upTo m} = {x | P.support x.1 ∈ P.upTo m} := by
    ext x
    have := e.labelAt_eq x
    rw [labelAt, labelAt] at this
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, upTo, this]
  rw [isLinked_iff upTo_subset_faces fun s hs t hts ht => hQ.mem_upTo hs hts ht] at h
  rw [isLinked_iff upTo_subset_faces fun s hs t hts ht => hP.mem_upTo hs hts ht, ← hC]
  exact ⟨h.1.preimage e.toHomeomorph.surjective, e.toHomeomorph.isPreconnected_preimage.2 h.2⟩

/-- The link of a vertex satisfies the frontier condition. -/
theorem Frontier.link (hP : P.Frontier) (v : ℕ) : (P.link v).Frontier := by
  intro s t x y hs hts ht
  rw [label_link_of_mem (mem_faces.2 (hs ▸ rfl))] at hs
  rw [label_link_of_mem (mem_faces.2 (ht ▸ rfl))] at ht
  exact hP hs (insert_subset_insert v hts) ht

section Join

variable {x : Σ i, L i} {o : ℤˣ} {S : StratifiedComplex L (x.1 + 1)} {u : Finset ℕ} {i : ℕ}

/-- A vertex of the plain sphere can be added to the simplices of a join. -/
theorem insert_mem_upTo_joinSphere (hu : u ∈ (joinSphere c x o S).upTo m)
    (h : insert i (evenPart u) ⊂ range (x.1 + 1 - c + 1)) :
    insert (2 * i) u ∈ (joinSphere c x o S).upTo m := by
  obtain ⟨y, hy, hym⟩ := hu
  have huf : u ∈ (joinSphere c x o S).faces := mem_faces.2 (hy ▸ rfl)
  obtain ⟨-, ⟨-, hc⟩, ho⟩ := mem_faces_joinSphere_iff.1 huf
  refine ⟨y, ?_, hym⟩
  rw [label_joinSphere_of_mem (mem_faces_joinSphere_iff.2 ⟨insert_nonempty _ _,
    ⟨by rwa [evenPart_insert_two_mul], hc⟩, by rwa [oddPart_insert_two_mul]⟩),
    oddPart_insert_two_mul, ← label_joinSphere_of_mem huf, hy]

/-- The vertices of the plain sphere of a join. -/
theorem singleton_mem_upTo_joinSphere (hc : c ≤ x.1) (hi : i ≤ x.1 + 1 - c) (hm : (x.1 : ℕ) ≤ m) :
    {2 * i} ∈ (joinSphere c x o S).upTo m := by
  have he : evenPart {2 * i} = {i} := by
    ext k
    simp [mem_evenPart]
  have ho : oddPart {2 * i} = ∅ := by
    ext k
    simp [mem_oddPart, show 2 * k + 1 ≠ 2 * i by omega]
  refine ⟨x, ?_, hm⟩
  rw [label_joinSphere_of_mem (mem_faces_joinSphere_iff.2 ⟨singleton_nonempty _,
    ⟨?_, by omega⟩, .inl ho⟩), if_pos ho]
  rw [he]
  exact Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 (mem_range.2 (by omega)), fun h => by
    have := congrArg card h
    rw [card_singleton, card_range] at this
    omega⟩

/-- A join of a plain sphere of positive dimension is connected. -/
theorem isLinked_joinSphere_of_lt (hc : c < x.1) (hm : (x.1 : ℕ) ≤ m) :
    IsLinked ((joinSphere c x o S).upTo m) := by
  refine .of_forall (a := 2 * 0) (b := 2 * 1) (by norm_num)
    (singleton_mem_upTo_joinSphere hc.le (by omega) hm)
    (singleton_mem_upTo_joinSphere hc.le (by omega) hm) fun v hv =>
      .single (insert_mem_upTo_joinSphere hv ?_)
  have hsub := (mem_faces_joinSphere_iff.1 (upTo_subset_faces hv)).2.1.1.1
  refine Finset.ssubset_iff_subset_ne.2 ⟨insert_subset (mem_range.2 (by omega)) hsub, fun h => ?_⟩
  have h1 := congrArg card h
  have h2 := card_insert_le 0 (evenPart {v})
  have h3 : (evenPart {v}).card ≤ 1 := (card_image_le.trans (card_filter_le _ _)).trans_eq
    (card_singleton v)
  rw [card_range] at h1
  omega

/-- A join of two points with another stratum is connected. -/
theorem isLinked_joinSphere_of_eq (hJ : (joinSphere c x o S).Frontier) (hc : c = x.1)
    (hm : (x.1 : ℕ) ≤ m) (hu : u ∈ (joinSphere c x o S).upTo m)
    (hux : (joinSphere c x o S).label u ≠ some x) : IsLinked ((joinSphere c x o S).upTo m) := by
  have hodd : (oddPart u).Nonempty := nonempty_iff_ne_empty.2 fun h =>
    hux ((label_joinSphere_of_mem (upTo_subset_faces hu)).trans (if_pos h))
  obtain ⟨p, hp⟩ := hodd
  have hw := hJ.mem_upTo hu (singleton_subset_iff.2 (mem_oddPart.1 hp)) (singleton_nonempty _)
  have heven : ∀ q, evenPart {2 * q + 1} = ∅ := fun q => by
    ext k
    simp [mem_evenPart, show 2 * k ≠ 2 * q + 1 by omega]
  -- both points are joined to all others
  have hjoin : ∀ i ≤ 1, ∀ q, {2 * q + 1} ∈ (joinSphere c x o S).upTo m →
      {2 * i, 2 * q + 1} ∈ (joinSphere c x o S).upTo m := fun i hi q hq => by
    refine insert_mem_upTo_joinSphere hq ?_
    rw [heven]
    refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h => ?_⟩
    · exact singleton_subset_iff.2 (mem_range.2 (by omega))
    · have := congrArg card h
      rw [insert_empty_eq, card_singleton, card_range] at this
      omega
  refine .of_forall (a := 2 * 0) (b := 2 * 1) (by norm_num)
    (singleton_mem_upTo_joinSphere hc.le (by omega) hm)
    (singleton_mem_upTo_joinSphere hc.le (by omega) hm) fun v hv => ?_
  rcases Nat.even_or_odd' v with ⟨q, rfl | rfl⟩
  · have hsub := (mem_faces_joinSphere_iff.1 (upTo_subset_faces hv)).2.1.1.1
      (mem_evenPart.2 (mem_singleton_self (2 * q)))
    rw [mem_range] at hsub
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · exact .refl
    · refine .tail (.single (hjoin 0 (by omega) p hw)) ?_
      rw [pair_comm]
      exact hjoin 1 le_rfl p hw
  · exact .single (hjoin 0 (by omega) q hv)

/-- The simplices of the transverse sphere in a join. -/
theorem label_image_odd_joinSphere (hc : c ≤ x.1 + 1) {s : Finset ℕ} (hs : s ∈ S.faces) :
    (joinSphere c x o S).label (s.image (2 * · + 1)) = S.label s := by
  have he : evenPart (s.image (2 * · + 1)) = ∅ := by
    ext k
    simp only [mem_evenPart, mem_image, notMem_empty, iff_false]
    rintro ⟨q, -, hq⟩
    omega
  have ho : oddPart (s.image (2 * · + 1)) = s := by
    ext k
    simp [mem_oddPart]
  have hne := nonempty_of_mem_faces hs
  rw [label_joinSphere_of_mem (mem_faces_joinSphere_iff.2 ⟨hne.image _,
    ⟨he.symm ▸ empty_ssubset.2 ⟨0, mem_range.2 (by omega)⟩, hc⟩, .inr (ho.symm ▸ hs)⟩), ho,
    if_neg hne.ne_empty]

/-- A join of nothing with a connected complex is connected. -/
theorem isLinked_joinSphere_of_succ_eq (hc : c = x.1 + 1) (hS : IsLinked S.faces) :
    IsLinked (joinSphere c x o S).faces := by
  have hmem : ∀ s ∈ S.faces, s.image (2 * · + 1) ∈ (joinSphere c x o S).faces := fun s hs => by
    rw [mem_faces, label_image_odd_joinSphere hc.le hs]
    exact hs
  have hvert : ∀ v, {v} ∈ (joinSphere c x o S).faces → ∃ p, {p} ∈ S.faces ∧ 2 * p + 1 = v :=
    fun v hv => by
      obtain ⟨-, ⟨he, -⟩, ho⟩ := mem_faces_joinSphere_iff.1 hv
      rcases Nat.even_or_odd' v with ⟨q, rfl | rfl⟩
      · have hq := he.1 (mem_evenPart.2 (mem_singleton_self (2 * q)))
        have hcard := card_lt_card he
        have := card_pos.2 ⟨q, mem_evenPart.2 (mem_singleton_self (2 * q))⟩
        rw [card_range] at hcard
        omega
      · have hq : oddPart {2 * q + 1} = {q} := by
          ext k
          simp [mem_oddPart]
        rw [hq] at ho
        exact ⟨q, ho.resolve_left (singleton_ne_empty q), rfl⟩
  obtain ⟨p, q, hpq, hp, hq⟩ := hS.nontrivial
  refine ⟨⟨2 * p + 1, 2 * q + 1, by omega, hmem _ hp, hmem _ hq⟩, fun v w hv hw => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hvert v hv
  obtain ⟨b, hb, rfl⟩ := hvert w hw
  exact (hS.connected a b ha hb).lift (2 * · + 1) fun y z hyz => by
    simpa [image_insert] using hmem _ hyz

end Join

/-- The complex of an end and the direction of the bordism. -/
theorem isLinked_endCone {M : StratifiedComplex L (c + 1)} {v : ℕ} {κ : ℤˣ} (hv : {v} ∈ M.faces)
    (hne : (M.link v).faces.Nonempty) : IsLinked (M.endCone v κ).faces := by
  have h0 : {0} ∈ (M.endCone v κ).faces := mem_faces_endCone.2 ⟨singleton_nonempty 0, by
    simpa using empty_mem_coneBase hv⟩
  have hins : ∀ w, {w} ∈ (M.endCone v κ).faces → {0, w} ∈ (M.endCone v κ).faces := fun w hw => by
    refine mem_faces_endCone.2 ⟨insert_nonempty _ _, ?_⟩
    rw [erase_insert_eq_erase]
    exact (mem_faces_endCone.1 hw).2
  obtain ⟨s, hs⟩ := hne
  obtain ⟨w, hw⟩ := nonempty_of_mem_faces hs
  obtain ⟨hvw, -, hins'⟩ := mem_faces_link.1 ((M.link v).isSome_of_subset hs
    (singleton_subset_iff.2 hw) (singleton_nonempty w))
  refine .of_forall (a := 0) (b := w + 1) (by omega) h0 (mem_faces_endCone.2
    ⟨singleton_nonempty _, ?_⟩) fun u hu => .single (hins u hu)
  rw [erase_eq_of_notMem (by simp)]
  exact ⟨by simpa using hvw, by simpa using hins'⟩

section Spheres

variable {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)} {i : Fin n}
  {S : StratifiedComplex L (i + 1)}

theorem frontier_underlying : P.underlying.Frontier := fun s t x y hs _ ht => by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ht
  exact .inl rfl

/-- A decorated sphere of positive dimension is connected. -/
theorem IsDefectSphere.isLinked (h : IsDefectSphere adj (i := i) S) (hi : (i : ℕ) + 2 ≤ n) :
    IsLinked S.faces := by
  obtain ⟨-, o, ⟨e⟩⟩ := h
  rw [← faces_underlying, ← upTo_eq_faces]
  exact IsLinked.of_iso (isLinked_joinSphere_of_lt (by simp only [Fin.val_last]; omega) le_rfl)
    frontier_underlying e

/-- A decorated sphere is not empty. -/
theorem IsDefectSphere.nonempty (h : IsDefectSphere adj (i := i) S) : S.faces.Nonempty := by
  obtain ⟨-, o, ⟨e⟩⟩ := h
  have := i.isLt
  obtain ⟨z, -⟩ := exists_support_eq (upTo_subset_faces (singleton_mem_upTo_joinSphere
    (c := i + 1) (x := ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩) (o := o) (S := empty (bulkLabels n) (n + 1))
    (i := 0) (by simp only [Fin.val_last]; omega) (by omega) le_rfl))
  rw [← faces_underlying]
  exact ⟨_, (e.toHomeomorph.symm z).2.2.2.1⟩

end Spheres

section Models

variable {v : ℕ}

/-- At a modelled vertex the strata up to an index are connected in the link, if they are more than
the line of the vertex. -/
theorem isLinked_link_upTo {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    (hv : IsModelledAt adj P v) (hP : P.Frontier) {x : Σ i, L i} (hx : P.label {v} = some x)
    (hcx : c < x.1) (hxm : (x.1 : ℕ) ≤ m)
    (h : (x.1 : ℕ) = c + 1 → ∃ t ∈ P.upTo m, v ∈ t ∧ P.label t ≠ some x) :
    IsLinked ((P.link v).upTo m) := by
  obtain ⟨x', o, hx', -, hl⟩ := hv
  obtain rfl := Option.some_inj.1 (hx.symm.trans hx')
  obtain ⟨S, ⟨e⟩⟩ : ∃ S, Equivalent (P.link v) (joinSphere (c + 1) x o S) := by
    obtain ⟨-, -, h⟩ | ⟨i, y, ε, S, rfl, -, -, -, -, h⟩ := hl
    exacts [⟨_, h⟩, ⟨S, h⟩]
  refine IsLinked.of_iso ?_ (hP.link v) e
  rcases (Nat.succ_le_of_lt hcx).lt_or_eq with hlt | heq
  · exact isLinked_joinSphere_of_lt hlt hxm
  · obtain ⟨t, ⟨y, hy, hym⟩, hvt, htx⟩ := h heq.symm
    have hu : (P.link v).label (t.erase v) = some y := by
      rw [label_link_of_mem (mem_faces_link.2 ⟨notMem_erase _ _, ?_, ?_⟩), insert_erase hvt, hy]
      · rw [nonempty_iff_ne_empty, Ne, erase_eq_empty_iff]
        rintro (rfl | rfl)
        exacts [notMem_empty v hvt, htx hx]
      · rw [insert_erase hvt]
        exact mem_faces.2 (hy ▸ rfl)
    obtain ⟨u, hu⟩ := e.exists_label_eq hu
    exact isLinked_joinSphere_of_eq ((hP.link v).of_iso e.symm) heq hxm ⟨y, hu, hym⟩
      fun h => htx (hy.trans (hu.symm.trans h))

variable {D : DefectData.{u} n} {P : StratifiedComplex D.Label c}

/-- Every representative of a class of defect data is isomorphic to a decorated sphere. -/
theorem exists_isDefectSphere_equivalent {i : Fin n} {y : D.Label i.castSucc} {ε : ℤˣ}
    {S : StratifiedComplex D.Label (i + 1)} (hS : Class.mk S = D.adjacency i y ε) :
    ∃ S', Equivalent S S' ∧ IsDefectSphere D.adjacency (i := i) S' := by
  obtain ⟨S', h, h'⟩ := D.exists_isDefectSphere i y ε
  exact ⟨S', class_mk_eq_mk_iff.1 (hS.trans h.symm), h'⟩

/-- The representatives of the classes of defect data are not empty. -/
theorem nonempty_faces_of_mk_eq {i : Fin n} {y : D.Label i.castSucc} {ε : ℤˣ}
    {S : StratifiedComplex D.Label (i + 1)} (hS : Class.mk S = D.adjacency i y ε) :
    S.faces.Nonempty := by
  obtain ⟨S', ⟨f⟩, hS'⟩ := exists_isDefectSphere_equivalent hS
  obtain ⟨s, hs⟩ := hS'.nonempty
  obtain ⟨z, -⟩ := exists_support_eq hs
  exact ⟨_, (f.toHomeomorph.symm z).2.2.2.1⟩

/-- The link of a modelled vertex in a complex of positive dimension is not empty. -/
theorem nonempty_link (hv : IsModelledAt D.adjacency P v) (hc : c < n) :
    (P.link v).faces.Nonempty := by
  obtain ⟨x, o, hx, hcx, hl⟩ := hv
  suffices h : ∃ S, Equivalent (P.link v) (joinSphere (c + 1) x o S) ∧
      (joinSphere (c + 1) x o S).faces.Nonempty by
    obtain ⟨S, ⟨e⟩, s, hs⟩ := h
    obtain ⟨z, -⟩ := exists_support_eq hs
    exact ⟨_, (e.toHomeomorph.symm z).2.2.2.1⟩
  obtain ⟨hn, -, h⟩ | ⟨i, y, ε, S, rfl, hS, -, -, -, h⟩ := hl
  · refine ⟨_, h, _, upTo_subset_faces
      (singleton_mem_upTo_joinSphere (i := 0) ?_ (by omega) le_rfl)⟩
    rw [hn, Fin.val_last]
    omega
  · obtain ⟨s, hs⟩ := nonempty_faces_of_mk_eq hS
    exact ⟨S, h, s.image (2 * · + 1), by
      rw [mem_faces, label_image_odd_joinSphere (Nat.succ_le_succ hcx) hs]
      exact hs⟩

/-- The link of a modelled vertex in a complex of dimension at least two is connected. -/
theorem isLinked_link (hv : IsModelledAt D.adjacency P v) (hP : P.Frontier) (hc : c + 2 ≤ n) :
    IsLinked (P.link v).faces := by
  obtain ⟨x, o, hx, hcx, hl⟩ := hv
  suffices h : ∃ S, Equivalent (P.link v) (joinSphere (c + 1) x o S) ∧
      IsLinked (joinSphere (c + 1) x o S).faces by
    obtain ⟨S, ⟨e⟩, h⟩ := h
    rw [← upTo_eq_faces] at h ⊢
    exact h.of_iso (hP.link v) e
  obtain ⟨hn, -, h⟩ | ⟨i, y, ε, S, rfl, hS, -, -, -, h⟩ := hl
  · refine ⟨_, h, upTo_eq_faces ▸ isLinked_joinSphere_of_lt ?_ x.1.is_le⟩
    rw [hn, Fin.val_last]
    omega
  refine ⟨S, h, ?_⟩
  obtain ⟨e⟩ := h
  rcases (show c ≤ i from hcx).eq_or_lt with heq | hlt
  · obtain ⟨S', ⟨f⟩, hS'⟩ := exists_isDefectSphere_equivalent hS
    have hF := (frontier_of_isModelledAt D.exists_isDefectSphere S' hS'.1).of_iso f
    refine isLinked_joinSphere_of_succ_eq (congrArg Nat.succ heq) ?_
    rw [← upTo_eq_faces]
    exact IsLinked.of_iso (upTo_eq_faces ▸ hS'.isLinked (by omega)) hF f
  rw [← upTo_eq_faces]
  rcases (Nat.succ_le_of_lt hlt).eq_or_lt with heq | hlt
  · obtain ⟨s, hs⟩ := nonempty_faces_of_mk_eq hS
    have hl := label_image_odd_joinSphere (c := c + 1) (x := ⟨i.castSucc, y⟩) (o := o)
      (Nat.succ_le_succ hcx) hs
    refine isLinked_joinSphere_of_eq ((hP.link v).of_iso e.symm) heq (Fin.is_le _)
      (by rw [upTo_eq_faces, mem_faces, hl]; exact hs) fun h => ?_
    have : s.card + ((i : ℕ) + 1) ≤ i + 1 := S.card_le (hl.symm.trans h)
    have := (nonempty_of_mem_faces hs).card_pos
    omega
  · exact isLinked_joinSphere_of_lt hlt (Fin.is_le _)

end Models

end StratifiedComplex

end DefectTQFT
