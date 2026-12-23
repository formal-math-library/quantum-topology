/-
Gluing homeomorphisms of bordisms that keep labels and orientations.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.TopIsoComp
import Canon.Lemmas.DefectTQFT.SmoothBord.Gluing
import Canon.Lemmas.Topology.BallGluing

/-!
# Gluing homeomorphisms that keep labels and orientations

Homeomorphisms of two bordisms that keep labels and orientations and are the identity on the common
end glue to one of the composites.  So a homeomorphism that is the identity on both ends extends, by
the identity of the cylinders, to the bordisms with cylinders attached, and there it is the identity
near the ends.

## Main results

* `StratifiedComplex.exists_isTopIso_of_cover`: gluing homeomorphisms of two subcomplexes that
  cover a complex.
* `Prebordism.exists_isTopIso_comp`: gluing homeomorphisms of bordisms along the common end.
* `DefectBordism.exists_isIdNearEnds`: from the identity on the ends to the identity near the ends.
-/

open Filter Set Topology SignedModel

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u} {P Q P₁ P₂ Q₁ Q₂ : StratifiedComplex L c}
  {N N' : StratifiedComplex L c'} {f f' : ℕ → ℕ}

theorem Sub.isClosedEmbedding (h : Sub P₁ P) : IsClosedEmbedding h.point :=
  h.continuous_point.isClosedEmbedding h.injective_point

/-- Near a point of a simplex of a subcomplex, the points of the simplex are near in the
subcomplex. -/
theorem Sub.eventually (h : Sub P₁ P) {y : P₁.Space} {p : P.Space → Prop}
    (hp : ∀ᶠ z in 𝓝 y, p (h.point z)) :
    ∀ᶠ x in 𝓝 (h.point y), P.support x.1 = P₁.support y.1 → p x := by
  rw [h.isClosedEmbedding.isInducing.nhds_eq_comap, eventually_comap] at hp
  exact hp.mono fun x hx hxs => hx ⟨x.1, h.mem_points_of_support x y.2.2.2.1 hxs.subset⟩ rfl

/-- The orientation of a map that is given on a subcomplex. -/
theorem orientation_of_sub (h : Sub P₁ P) (k : Sub Q₁ Q) {g₁ : P₁.Space ≃ₜ Q₁.Space}
    (hg₁ : IsTopIso g₁) {g : P.Space → Q.Space} (hg : ∀ y, g (h.point y) = k.point (g₁ y))
    {m : ℕ} {s t : Finset ℕ} (hs : s.card = m + 1) (ht : t.card = m + 1) (hsP : P.IsTop s)
    (htQ : Q.IsTop t) (y : P₁.Space) (hy : P.support (h.point y).1 = s)
    (hgy : Q.support (g (h.point y)).1 = t) :
    ∃ f, HasLocalDegree (P.orient s * Q.orient t) f (simplexCoords hs (h.point y).1) ∧
      ∀ᶠ z in 𝓝 (h.point y), P.support z.1 = s → simplexCoords ht (g z).1 =
        f (simplexCoords hs z.1) := by
  have hy₁ : P₁.support y.1 = s := (h.support_point y).symm.trans hy
  rw [hg] at hgy
  have hgy₁ : Q₁.support (g₁ y).1 = t := (k.support_point _).symm.trans hgy
  have hs₁ := (h.isTop_iff (hy₁ ▸ y.2.2.2.1)).1 hsP
  have ht₁ := (k.isTop_iff (hgy₁ ▸ (g₁ y).2.2.2.1)).1 htQ
  obtain ⟨f, hf, hfz⟩ := hg₁.orientation hs ht hs₁ ht₁ y hy₁ hgy₁
  refine ⟨f, by rwa [h.orient_eq s hs₁, k.orient_eq t ht₁], ?_⟩
  have h1 := h.eventually (p := fun z => P.support z.1 = s → simplexCoords ht (g z).1 =
    f (simplexCoords hs z.1)) (hfz.mono fun z hz hzs => by
      rw [hg]
      exact hz ((h.support_point z).symm.trans hzs))
  exact h1.mono fun z hz hzs => hz (hzs.trans hy₁.symm) hzs

/-- Homeomorphisms of the halves of a complex that agree, in both directions, on the common points
glue to one that keeps labels and orientations if both do. -/
theorem exists_isTopIso_of_cover (h₁ : Sub P₁ P) (h₂ : Sub P₂ P) (k₁ : Sub Q₁ Q) (k₂ : Sub Q₂ Q)
    (hP : P.faces ⊆ P₁.faces ∪ P₂.faces) (hQ : Q.faces ⊆ Q₁.faces ∪ Q₂.faces)
    {g₁ : P₁.Space ≃ₜ Q₁.Space} {g₂ : P₂.Space ≃ₜ Q₂.Space} (hg₁ : IsTopIso g₁) (hg₂ : IsTopIso g₂)
    (agree : ∀ y z, y.1 = z.1 → (g₁ y).1 = (g₂ z).1)
    (agree' : ∀ y z, y.1 = z.1 → (g₁.symm y).1 = (g₂.symm z).1) :
    ∃ g : P.Space ≃ₜ Q.Space, IsTopIso g ∧ (∀ y, g (h₁.point y) = k₁.point (g₁ y)) ∧
      ∀ z, g (h₂.point z) = k₂.point (g₂ z) := by
  have hcov : ∀ {R R₁ R₂ : StratifiedComplex L c} (h₁ : Sub R₁ R) (h₂ : Sub R₂ R),
      R.faces ⊆ R₁.faces ∪ R₂.faces → range h₁.point ∪ range h₂.point = univ :=
    fun h₁ h₂ h => eq_univ_of_forall fun x => exists_point_of_cover h₁ h₂ h x
  let H : ∀ {R R' S S' : StratifiedComplex L c} (h : Sub R R') (k : Sub S S'), R.Space ≃ₜ S.Space →
      range h.point ≃ₜ range k.point := fun h k g =>
    h.isClosedEmbedding.isEmbedding.toHomeomorph.symm.trans
      (g.trans k.isClosedEmbedding.isEmbedding.toHomeomorph)
  have hH : ∀ {R R' S S' : StratifiedComplex L c} (h : Sub R R') (k : Sub S S')
      (g : R.Space ≃ₜ S.Space) (x : range h.point) (y : R.Space), h.point y = x →
        (H h k g x : S'.Space) = k.point (g y) := by
    intro R R' S S' h k g x y hy
    have e : h.isClosedEmbedding.isEmbedding.toHomeomorph.symm x = y :=
      (h.isClosedEmbedding.isEmbedding.toHomeomorph.symm_apply_eq).2 (Subtype.ext hy.symm)
    simp only [H, Homeomorph.trans_apply, e]
    rfl
  obtain ⟨g, hg, hg'⟩ := exists_homeomorph_of_closedCover h₁.isClosedEmbedding.isClosed_range
    h₂.isClosedEmbedding.isClosed_range (hcov h₁ h₂ hP) k₁.isClosedEmbedding.isClosed_range
    k₂.isClosedEmbedding.isClosed_range (hcov k₁ k₂ hQ) (H h₁ k₁ g₁) (H h₂ k₂ g₂) (fun x => by
      obtain ⟨y, hy⟩ := x.2
      rw [hH h₁ k₁ g₁ x y hy, ← hy]
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨g₂ z, Subtype.ext (agree y z (congrArg Subtype.val hz).symm).symm⟩
      · rintro ⟨z, hz⟩
        have h := agree' (g₁ y) z (congrArg Subtype.val hz).symm
        rw [g₁.symm_apply_apply] at h
        exact ⟨g₂.symm z, Subtype.ext h.symm⟩)
    (fun x ⟨y, hy⟩ ⟨z, hz⟩ => (hH h₁ k₁ g₁ _ y hy).trans ((Subtype.ext
      (agree y z (congrArg Subtype.val (hy.trans hz.symm)))).trans (hH h₂ k₂ g₂ _ z hz).symm))
  have hgy : ∀ y, g (h₁.point y) = k₁.point (g₁ y) := fun y =>
    (hg ⟨_, y, rfl⟩).trans (hH _ _ _ _ y rfl)
  have hgz : ∀ z, g (h₂.point z) = k₂.point (g₂ z) := fun z =>
    (hg' ⟨_, z, rfl⟩).trans (hH _ _ _ _ z rfl)
  refine ⟨g, ⟨fun x => ?_, fun hs ht hsP htQ x hx hgx => ?_⟩, hgy, hgz⟩
  · rcases exists_point_of_cover h₁ h₂ hP x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [hgy, k₁.labelAt_point, h₁.labelAt_point, hg₁.labelAt_eq]
    · rw [hgz, k₂.labelAt_point, h₂.labelAt_point, hg₂.labelAt_eq]
  · rcases exists_point_of_cover h₁ h₂ hP x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact orientation_of_sub h₁ k₁ hg₁ hgy hs ht hsP htQ y hx hgx
    · exact orientation_of_sub h₂ k₂ hg₂ hgz hs ht hsP htQ z hx hgx

/-- The map `h` extends the map `g`, whose source and target lie in those of `h` through the
markings `f` and `f'` of their vertices. -/
def Extends (f f' : ℕ → ℕ) (g : N.Space → N'.Space) (h : P.Space → Q.Space) : Prop :=
  ∀ y, ∃ x, x.1 = markPoint f N.vertexFinset y.1 ∧ (h x).1 = markPoint f' N'.vertexFinset (g y).1

theorem mem_vertexFinset_of_eq_markPoint {x : P.Space} {y : N.Space}
    (h : x.1 = markPoint f N.vertexFinset y.1) {v : ℕ} (hv : v ∈ N.vertexFinset) (hy : y.1 v ≠ 0) :
    f v ∈ P.vertexFinset := by
  by_contra hf
  have h' := congrFun h (f v)
  rw [x.2.2.1 _ hf, markPoint] at h'
  exact hy ((Finset.sum_eq_zero_iff_of_nonneg fun u _ => y.2.1 u).1 h'.symm v
    (Finset.mem_filter.2 ⟨hv, rfl⟩))

/-- Extensions of extensions. -/
theorem Extends.trans {c'' : ℕ} {R S : StratifiedComplex L c''} {k k' : ℕ → ℕ}
    {g : N.Space → N'.Space} {h : P.Space → Q.Space} {i : R.Space → S.Space}
    (hg : Extends f f' g h) (hh : Extends k k' h i) : Extends (k ∘ f) (k' ∘ f') g i := fun y => by
  obtain ⟨x, hx, hx'⟩ := hg y
  obtain ⟨z, hz, hz'⟩ := hh x
  refine ⟨z, ?_, ?_⟩
  · rw [hz, hx, markPoint_markPoint fun v hv => mem_vertexFinset_of_eq_markPoint hx hv]
  · rw [hz', hx', markPoint_markPoint fun v hv => mem_vertexFinset_of_eq_markPoint hx' hv]

/-- A homeomorphism that keeps labels and orientations does so after its source and target have
been renamed. -/
theorem exists_isTopIso_map (hf : InjOn f P.vertices) (hf' : InjOn f' Q.vertices)
    {g : P.Space ≃ₜ Q.Space} (hg : IsTopIso g) :
    ∃ h : (P.map f).Space ≃ₜ (Q.map f').Space, IsTopIso h ∧ Extends f f' g h := by
  obtain ⟨a, ha⟩ := exists_iso_map P hf
  obtain ⟨b, hb⟩ := exists_iso_map Q hf'
  refine ⟨a.toHomeomorph.symm.trans (g.trans b.toHomeomorph),
    a.isTopIso.symm.trans (hg.trans b.isTopIso), fun y => ⟨a.toHomeomorph y, ha y, ?_⟩⟩
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, Homeomorph.trans_apply, hb]

theorem markPoint_id_self (x : P.Space) {s : Finset ℕ} (hs : P.support x.1 ⊆ s) :
    markPoint id s x.1 = x.1 := by
  rw [markPoint_id]
  exact funext fun v => ite_eq_left_iff.2 fun hv => (eq_zero_of_support_subset x hs hv).symm

/-- A complex that is embedded into another one by a marking of its vertices. -/
theorem exists_space_eq_markPoint (hf : InjOn f N.vertices) (h : ∀ s ∈ N.faces, s.image f ∈ P.faces)
    (y : N.Space) : ∃ x : P.Space, x.1 = markPoint f N.vertexFinset y.1 := by
  have hy := y.2.2.2.1
  refine ⟨⟨markPoint f (N.support y.1) y.1, markPoint_mem_points (h _ hy)
    (hf.mono (coe_subset_vertices hy)) y.2.1 (sum_eq_one N y (subset_vertexFinset hy) subset_rfl)⟩,
    (markPoint_eq_of_subset (subset_vertexFinset hy) fun v _ hv => ?_).symm⟩
  exact eq_zero_of_support_subset y subset_rfl hv

/-- Homeomorphisms of two parts that keep labels and orientations and are the identity on the
common simplices glue. -/
theorem exists_isTopIso_union (hP : MeetAlong P₁ P₂ N.faces f) (hQ : MeetAlong Q₁ Q₂ N.faces f')
    {g₁ : P₁.Space ≃ₜ Q₁.Space} {g₂ : P₂.Space ≃ₜ Q₂.Space} (hg₁ : IsTopIso g₁) (hg₂ : IsTopIso g₂)
    (h₁ : Extends f f' (id : N.Space → N.Space) g₁)
    (h₂ : Extends f f' (id : N.Space → N.Space) g₂) :
    ∃ g : (P₁.union P₂).Space ≃ₜ (Q₁.union Q₂).Space,
      IsTopIso g ∧ Extends id id g₁ g ∧ Extends id id g₂ g := by
  have sP := Sub.union_right hP.label_eq hP.orient_eq
  obtain ⟨g, hg, hgy, hgz⟩ := exists_isTopIso_of_cover (Sub.union_left P₁ P₂) sP
    (Sub.union_left Q₁ Q₂) (Sub.union_right hQ.label_eq hQ.orient_eq) (faces_union _ _).subset
    (faces_union _ _).subset hg₁ hg₂ (fun y z hyz => by
      obtain ⟨u, hu⟩ := hP.exists_markPoint y z hyz
      obtain ⟨y', hy, hy'⟩ := h₁ u
      obtain ⟨z', hz, hz'⟩ := h₂ u
      obtain rfl : y' = y := Subtype.ext (hy.trans hu.symm)
      obtain rfl : z' = z := Subtype.ext (hz.trans (hu.symm.trans hyz))
      exact hy'.trans hz'.symm) fun y z hyz => by
      obtain ⟨u, hu⟩ := hQ.exists_markPoint y z hyz
      obtain ⟨y', hy, hy'⟩ := h₁ u
      obtain ⟨z', hz, hz'⟩ := h₂ u
      obtain rfl : g₁ y' = y := Subtype.ext (hy'.trans hu.symm)
      obtain rfl : g₂ z' = z := Subtype.ext (hz'.trans (hu.symm.trans hyz))
      rw [g₁.symm_apply_apply, g₂.symm_apply_apply, hy, hz]
  refine ⟨g, hg, fun y => ⟨(Sub.union_left P₁ P₂).point y, ?_, ?_⟩,
    fun z => ⟨sP.point z, ?_, ?_⟩⟩
  · exact (markPoint_id_self y (subset_vertexFinset y.2.2.2.1)).symm
  · rw [hgy, markPoint_id_self _ (subset_vertexFinset (g₁ y).2.2.2.1)]
    rfl
  · exact (markPoint_id_self z (subset_vertexFinset z.2.2.2.1)).symm
  · rw [hgz, markPoint_id_self _ (subset_vertexFinset (g₂ z).2.2.2.1)]
    rfl

end StratifiedComplex

open StratifiedComplex

namespace Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {M N P : DefectObj D} {W W' : Prebordism M N}
  {V V' : Prebordism N P}

/-- A map that is the identity on the incoming end. -/
theorem HasEnds.extends_in (hW : W.HasEnds) {K : StratifiedComplex D.Label 0} {f : ℕ → ℕ}
    {g : W.complex.Space → K.Space} (h : ∀ x (y : M.complex.Space),
      x.1 = markPoint W.inMap M.complex.vertexFinset y.1 →
        (g x).1 = markPoint f M.complex.vertexFinset y.1) :
    Extends W.inMap f (id : M.complex.Space → M.complex.Space) g := fun y =>
  have ⟨x, hx⟩ := exists_space_eq_markPoint hW.injOn_in (fun _ hs => image_in_mem_faces hW hs) y
  ⟨x, hx, h x y hx⟩

/-- A map that is the identity on the outgoing end. -/
theorem HasEnds.extends_out (hW : W.HasEnds) {K : StratifiedComplex D.Label 0} {f : ℕ → ℕ}
    {g : W.complex.Space → K.Space} (h : ∀ x (y : N.complex.Space),
      x.1 = markPoint W.outMap N.complex.vertexFinset y.1 →
        (g x).1 = markPoint f N.complex.vertexFinset y.1) :
    Extends W.outMap f (id : N.complex.Space → N.complex.Space) g := fun y =>
  have ⟨x, hx⟩ := exists_space_eq_markPoint hW.injOn_out (fun _ hs => image_out_mem_faces hW hs) y
  ⟨x, hx, h x y hx⟩

/-- **Gluing** homeomorphisms that keep labels and orientations and are the identity on the common
end. -/
theorem exists_isTopIso_comp (hW : W.HasEnds) (hW' : W'.HasEnds) (hV : V.HasEnds)
    (hV' : V'.HasEnds) {g : W.complex.Space ≃ₜ W'.complex.Space}
    {h : V.complex.Space ≃ₜ V'.complex.Space} (hg : IsTopIso g) (hh : IsTopIso h)
    (ho : Extends W.outMap W'.outMap (id : N.complex.Space → N.complex.Space) g)
    (hi : Extends V.inMap V'.inMap (id : N.complex.Space → N.complex.Space) h) :
    ∃ k : (W.comp V).complex.Space ≃ₜ (W'.comp V').complex.Space, IsTopIso k ∧
      Extends (3 * ·) (3 * ·) g k ∧ Extends (3 * · + 2) (3 * · + 2) h k := by
  obtain ⟨a, ha, hga⟩ := exists_isTopIso_map (injOn_three _) (injOn_three _) hg
  obtain ⟨b, hb, hhb⟩ := exists_isTopIso_map (injOn_three_add_two _) (injOn_three_add_two _) hh
  obtain ⟨m, hm, hcm⟩ := exists_isTopIso_map (injOn_collarMap hW hV) (injOn_collarMap hW' hV')
    (.refl (prism N.complex))
  have hc := hasEnds_cylinder N
  have e₁ : ∀ (W : Prebordism M N) (V : Prebordism N P),
      collarMap W V ∘ (cylinder N).inMap = fun v => 3 * W.outMap v := fun W V => funext fun v => by
    simp [cylinder, collarMap_low]
  have e₂ : ∀ (W : Prebordism M N) (V : Prebordism N P),
      collarMap W V ∘ (cylinder N).outMap = fun v => 3 * V.inMap v + 2 := fun W V =>
    funext fun v => by
      simp [cylinder, collarMap_high, show (3 * v + 2) % 3 = 2 by omega,
        show (3 * v + 2) / 3 = v by omega]
  have hlow := (hc.extends_in (g := id) fun _ _ h => h).trans hcm
  have hhigh := (hc.extends_out (g := id) fun _ _ h => h).trans hcm
  rw [e₁, e₁] at hlow
  rw [e₂, e₂] at hhigh
  obtain ⟨u, hu, hau, hmu⟩ := exists_isTopIso_union (meet_left hW hV) (meet_left hW' hV') ha hm
    (ho.trans hga) hlow
  obtain ⟨k, hk, huk, hbk⟩ := exists_isTopIso_union (meet_right hW hV) (meet_right hW' hV') hu hb
    (hhigh.trans hmu) (hi.trans hhb)
  exact ⟨k, hk, hga.trans (hau.trans huk), hhb.trans hbk⟩

/-- A simplex of a composite with a vertex that lies in the first bordism alone. -/
theorem exists_image_three (hW : W.HasEnds) (hV : V.HasEnds) {s : Finset ℕ}
    (hs : s ∈ (W.comp V).complex.faces) {u : ℕ} (hu : 3 * u ∈ s)
    (h : ∀ v ∈ N.complex.vertices, W.outMap v ≠ u) :
    ∃ t ∈ W.complex.faces, t.image (3 * ·) = s := by
  rw [comp_complex, faces_union, faces_union] at hs
  rcases hs with (hs | hs) | hs
  · exact exists_of_mem_faces_map hs
  · obtain ⟨v, hv, he | he | he⟩ := mem_vertices_collar hW hV (mem_vertices_of_mem hs hu)
    · exact absurd (by omega) (h v hv)
    all_goals omega
  · have := mod_of_mem_map_three_add_two (mem_vertices_of_mem hs hu)
    omega

/-- A simplex of a composite with a vertex that lies in the second bordism alone. -/
theorem exists_image_three_add_two (hW : W.HasEnds) (hV : V.HasEnds) {s : Finset ℕ}
    (hs : s ∈ (W.comp V).complex.faces) {u : ℕ} (hu : 3 * u + 2 ∈ s)
    (h : ∀ v ∈ N.complex.vertices, V.inMap v ≠ u) :
    ∃ t ∈ V.complex.faces, t.image (3 * · + 2) = s := by
  rw [comp_complex, faces_union, faces_union] at hs
  rcases hs with (hs | hs) | hs
  · have := mod_of_mem_map_three (mem_vertices_of_mem hs hu)
    omega
  · obtain ⟨v, hv, he | he | he⟩ := mem_vertices_collar hW hV (mem_vertices_of_mem hs hu)
    on_goal 3 => exact absurd (by omega) (h v hv)
    all_goals omega
  · exact exists_of_mem_faces_map hs

end Prebordism

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- **Ends.**  A homeomorphism that keeps labels and orientations and is the identity on the two
ends gives one of the bordisms with cylinders attached that is the identity near the ends. -/
theorem exists_isIdNearEnds (W W' : DefectBordism M N) (g : W.complex.Space ≃ₜ W'.complex.Space)
    (hg : IsTopIso g)
    (hin : ∀ (x : W.complex.Space) (y : M.complex.Space),
      x.1 = markPoint W.inMap M.complex.vertexFinset y.1 →
        (g x).1 = markPoint W'.inMap M.complex.vertexFinset y.1)
    (hout : ∀ (x : W.complex.Space) (y : N.complex.Space),
      x.1 = markPoint W.outMap N.complex.vertexFinset y.1 →
        (g x).1 = markPoint W'.outMap N.complex.vertexFinset y.1) :
    ∃ h : (((cylinder M).comp W).comp (cylinder N)).complex.Space ≃ₜ
        (((cylinder M).comp W').comp (cylinder N)).complex.Space,
      IsTopIso h ∧ IsIdNearEnds _ _ h := by
  have hM := Prebordism.hasEnds_cylinder M
  have hN := Prebordism.hasEnds_cylinder N
  obtain ⟨i, hi, hli, hri⟩ := Prebordism.exists_isTopIso_comp hM hM W.hasEnds W'.hasEnds
    (.refl (Prebordism.cylinder M).complex) hg (hM.extends_out fun _ _ h => h)
    (W.hasEnds.extends_in hin)
  obtain ⟨h, hh, hlh, hrh⟩ := Prebordism.exists_isTopIso_comp (hM.comp W.hasEnds)
    (hM.comp W'.hasEnds) hN hN hi (.refl (Prebordism.cylinder N).complex)
    ((W.hasEnds.extends_out hout).trans hri) (hN.extends_in fun _ _ h => h)
  refine ⟨h, hh, id, fun _ _ => rfl, fun _ _ => rfl, fun x ⟨v, hv, hxv⟩ => ?_⟩
  rw [markPoint_id_self x subset_rfl]
  have hs := x.2.2.2.1
  rw [ne_zero_iff_mem_support] at hxv
  rcases hv with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
  · obtain ⟨t, ht, hts⟩ := Prebordism.exists_image_three (hM.comp W.hasEnds) hN hs
      (u := 3 * (3 * a)) hxv fun v _ => by
        change 3 * W.outMap v + 2 ≠ _
        omega
    have hat : 3 * (3 * a) ∈ t := by
      rw [← hts] at hxv
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hxv
      obtain rfl : b = 3 * (3 * a) := Nat.eq_of_mul_eq_mul_left three_pos hab
      exact hb
    obtain ⟨q, hq, hqt⟩ := Prebordism.exists_image_three hM W.hasEnds ht hat fun v _ => by
      change 3 * v + 2 ≠ _
      omega
    obtain ⟨y, hy⟩ := exists_eq_markPoint (r := (3 * ·) ∘ (3 * ·)) hq (fun u _ v _ huv => by
      simp only [Function.comp_apply] at huv
      omega) (by rw [← hts, ← hqt, Finset.image_image])
    obtain ⟨x', hx, hx'⟩ := (hli.trans hlh) y
    obtain rfl : x' = x := Subtype.ext (hx.trans hy.symm)
    exact hx'.trans hy.symm
  · obtain ⟨t, ht, hts⟩ := Prebordism.exists_image_three_add_two (hM.comp W.hasEnds) hN hs
      (u := 3 * a + 2) hxv fun v _ => by
        change 3 * v ≠ _
        omega
    obtain ⟨y, hy⟩ := exists_eq_markPoint (r := (3 * · + 2)) ht (fun u _ v _ huv => by
      simp only at huv
      omega) hts.symm
    obtain ⟨x', hx, hx'⟩ := hrh y
    obtain rfl : x' = x := Subtype.ext (hx.trans hy.symm)
    exact hx'.trans hy.symm

end DefectBordism

end DefectTQFT
