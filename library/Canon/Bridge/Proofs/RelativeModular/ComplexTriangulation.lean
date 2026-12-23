/-
The triangulation given by a realisation of a complex of tetrahedra in a space.
-/
import Canon.Bridge.Proofs.RelativeModular.LinkPolygon
import Canon.Bridge.Proofs.Stellar.TopChain
import Canon.Lemmas.Manifold.LocalSignCycle
import Canon.Lemmas.RelativeModular.StateSum.Basic.Numbering
import Canon.Lemmas.RelativeModular.StateSum.Gluing.OfComplex
import Canon.Lemmas.Triangulation.Realization
import Canon.Triangulation.Simplex

/-!
# Triangulations from complexes of tetrahedra

Maps of the standard tetrahedron into a space, one for each tetrahedron of an oriented closed
complex, that cover the space and identify the points with the same coordinates on the vertices of
the complex make a triangulation of the space. The positive orders of the tetrahedra give signs
with which the tetrahedra form a cycle; where the maps have local sign one, they are fundamental.

## Main definitions

* `RelativeModular.TetComplex.IsRealization`.
* `RelativeModular.TetComplex.IsRealization.triangulation`, `…orientation`.

## Main results

* `RelativeModular.TetComplex.IsRealization.toHomeomorph_map`
* `RelativeModular.TetComplex.IsRealization.topChain_comp`
* `RelativeModular.TetComplex.IsRealization.isFundamental`
-/

open Set Function AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace RelativeModular

namespace TetComplex

variable {V : Type} [DecidableEq V] [Fintype V] {M : Type*} [TopologicalSpace M]

/-- The maps `q` of the standard tetrahedron, one for each tetrahedron of `C`, cover `M` and take
the same value exactly at points with the same coordinates on the vertices of `C`; each vertex
occurs. -/
structure IsRealization (C : TetComplex V) (q : C.Tet → C(stdSimplex ℝ (Fin 4), M)) : Prop where
  /-- Every vertex occurs. -/
  vertex_surjective : ∀ v, ∃ t a, C.vertex t a = v
  /-- The maps cover the space. -/
  surjective : ∀ p, ∃ t x, q t x = p
  /-- The points identified. -/
  eq_iff : ∀ t x t' x', q t x = q t' x' ↔
    stdSimplex.map (C.vertex t) x = stdSimplex.map (C.vertex t') x'

namespace IsRealization

variable {C : TetComplex V} {q : C.Tet → C(stdSimplex ℝ (Fin 4), M)}

variable (C) in
/-- The numbers of the vertices of a tetrahedron. -/
def numbered (t : C.Tet) : Fin 4 → Fin (Fintype.card V) :=
  Fintype.equivFin V ∘ C.vertex t

theorem numbered_injective (t : C.Tet) : Injective (numbered C t) :=
  (Fintype.equivFin V).injective.comp (C.vertex_injective t)

/-- The map of one tetrahedron is one to one. -/
theorem injective (h : C.IsRealization q) (t : C.Tet) : Injective (q t) := fun x y e => by
  have e' := congrArg Subtype.val ((h.eq_iff t x t y).1 e)
  refine stdSimplex.ext (funext fun a => ?_)
  have key : ∀ z : stdSimplex ℝ (Fin 4),
      (stdSimplex.map (C.vertex t) z : V → ℝ) (C.vertex t a) = z a := fun z => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single a (fun b hb hne => absurd (C.vertex_injective t (by
        simpa using hb)) hne) fun hn => absurd (by simp) hn]
  rw [← key x, ← key y]
  exact congrFun e' _

/-- The complex on the numbered vertices. -/
def numberedComplex (h : C.IsRealization q) : AbstractSimplicialComplex (Fin (Fintype.card V)) where
  faces := {s | s.Nonempty ∧ ∃ t, s ⊆ Finset.univ.image (numbered C t)}
  isRelLowerSet_faces := fun _ ⟨hne, t, hs⟩ => ⟨hne, fun _ hu hune => ⟨hune, t, hu.trans hs⟩⟩
  singleton_mem i := by
    obtain ⟨t, a, ha⟩ := h.vertex_surjective ((Fintype.equivFin V).symm i)
    exact ⟨Finset.singleton_nonempty i, t, Finset.singleton_subset_iff.2
      (Finset.mem_image.2 ⟨a, Finset.mem_univ a, by simp [numbered, ha]⟩)⟩

theorem map_numbered_mem (h : C.IsRealization q) (t : C.Tet) (x : stdSimplex ℝ (Fin 4)) :
    (stdSimplex.map (numbered C t) x : Fin (Fintype.card V) → ℝ) ∈
      h.numberedComplex.stdRealization :=
  h.numberedComplex.map_mem_realization _ (s := Finset.univ.image (numbered C t))
    ⟨Finset.univ_nonempty.image _, t, subset_rfl⟩
    (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) x

/-- Every point of the realisation lies in the image of a tetrahedron. -/
theorem exists_map_numbered (h : C.IsRealization q) (y : h.numberedComplex.stdRealization) :
    ∃ t x, (stdSimplex.map (numbered C t) x : Fin (Fintype.card V) → ℝ) = y := by
  obtain ⟨s, ⟨-, t, hs⟩, hy⟩ := mem_iUnion₂.1 y.2
  have hz : ∀ i ∉ Finset.univ.image (numbered C t), (y : Fin (Fintype.card V) → ℝ) i = 0 :=
    fun i hi => hy.2 i fun his => hi (hs his)
  refine ⟨t, ⟨fun a => (y : Fin (Fintype.card V) → ℝ) (numbered C t a), fun a => hy.1.1 _, ?_⟩, ?_⟩
  · rw [← hy.1.2, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (numbered C t)))
      fun i _ hi => hz i hi, Finset.sum_image (numbered_injective t).injOn]
  · funext i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    by_cases hi : i ∈ Finset.univ.image (numbered C t)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
      rw [Finset.sum_eq_single a (fun b hb hne => absurd (numbered_injective t (by
        simpa using hb)) hne) fun hn => absurd (by simp) hn]
      rfl
    · rw [Finset.sum_eq_zero fun b hb => absurd (Finset.mem_image.2 ⟨b, Finset.mem_univ b, by
        simpa using hb⟩) hi, hz i hi]

/-- Equal points of the realisation are equal coordinates on the vertices. -/
theorem map_numbered_eq_iff (t t' : C.Tet) (x x' : stdSimplex ℝ (Fin 4)) :
    stdSimplex.map (numbered C t) x = stdSimplex.map (numbered C t') x' ↔
      stdSimplex.map (C.vertex t) x = stdSimplex.map (C.vertex t') x' := by
  simp only [numbered, ← stdSimplex.map_comp_apply]
  refine ⟨fun e => ?_, congrArg _⟩
  have := congrArg (stdSimplex.map (Fintype.equivFin V).symm) e
  simpa only [stdSimplex.map_comp_apply, ← Function.comp_assoc, Equiv.symm_comp_self,
    Function.id_comp, stdSimplex.map_id_apply] using this

variable [T2Space M]

theorem exists_homeomorph (h : C.IsRealization q) :
    ∃ Φ : h.numberedComplex.stdRealization ≃ₜ M,
      ∀ t x, Φ ⟨stdSimplex.map (numbered C t) x, h.map_numbered_mem t x⟩ = q t x := by
  choose t x htx using h.exists_map_numbered
  have hspec : ∀ s y, q (t ⟨_, h.map_numbered_mem s y⟩) (x ⟨_, h.map_numbered_mem s y⟩) = q s y :=
    fun s y => (h.eq_iff _ _ _ _).2 ((map_numbered_eq_iff _ _ _ _).1 (Subtype.ext (htx _)))
  let F : h.numberedComplex.stdRealization → M := fun y => q (t y) (x y)
  have hF : Bijective F := by
    refine ⟨fun y y' e => Subtype.ext ?_, fun p => ?_⟩
    · rw [← htx y, ← htx y', (map_numbered_eq_iff _ _ _ _).2 ((h.eq_iff _ _ _ _).1 e)]
    · obtain ⟨s, y, rfl⟩ := h.surjective p
      exact ⟨⟨_, h.map_numbered_mem s y⟩, hspec s y⟩
  let g : (Σ _ : C.Tet, stdSimplex ℝ (Fin 4)) → h.numberedComplex.stdRealization := fun z =>
    ⟨(stdSimplex.map (numbered C z.1) z.2 : Fin (Fintype.card V) → ℝ),
      h.map_numbered_mem z.1 z.2⟩
  have hg : Continuous g := by
    refine continuous_sigma fun s => Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp (stdSimplex.continuous_map (numbered C s))
  have hgs : Surjective g := fun y => ⟨⟨t y, x y⟩, Subtype.ext (htx y)⟩
  have hc : Continuous F := by
    rw [(hg.isClosedMap.isQuotientMap hg hgs).continuous_iff,
      show F ∘ g = fun z => q z.1 z.2 from funext fun z => hspec z.1 z.2]
    exact continuous_sigma fun s => (q s).continuous
  exact ⟨(show Continuous (Equiv.ofBijective F hF) from hc).homeoOfEquivCompactToT2,
    fun s y => hspec s y⟩

/-- The triangulation of a realisation. -/
def triangulation (h : C.IsRealization q) : TriangulationB M :=
  TriangulationB.ofHomeomorph h.numberedComplex h.exists_homeomorph.choose

theorem faces_triangulation (h : C.IsRealization q) {s : Finset (Fin (Fintype.card V))} :
    s ∈ h.triangulation.faces ↔ s.Nonempty ∧ ∃ t, s ⊆ Finset.univ.image (numbered C t) :=
  Iff.rfl

/-- The homeomorphism of the triangulation is the map of each tetrahedron. -/
theorem toHomeomorph_map (h : C.IsRealization q) (t : C.Tet) (x : stdSimplex ℝ (Fin 4)) :
    h.triangulation.toHomeomorph ⟨stdSimplex.map (numbered C t) x, h.map_numbered_mem t x⟩ =
      q t x :=
  h.exists_homeomorph.choose_spec t x

/-- A tetrahedron as a simplex of the triangulation. -/
def simplexOf (h : C.IsRealization q) (t : C.Tet) : h.triangulation.Simplex 3 :=
  ⟨Finset.univ.image (numbered C t), ⟨Finset.univ_nonempty.image _, t, subset_rfl⟩,
    (Finset.card_image_of_injective _ (numbered_injective t)).trans (Fintype.card_fin 4)⟩

theorem simplexOf_injective (h : C.IsRealization q) : Injective h.simplexOf := fun t t' e =>
  C.eq_of_vertices t t' fun a => by
    have : numbered C t a ∈ Finset.univ.image (numbered C t') := by
      rw [← show Finset.univ.image (numbered C t) = Finset.univ.image (numbered C t') from
        congrArg Subtype.val e]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 this
    exact ⟨b, (Fintype.equivFin V).injective hb⟩

/-- A top simplex is a tetrahedron in some order. -/
theorem exists_vertex_eq (h : C.IsRealization q) (s : h.triangulation.Simplex 3) :
    ∃ (t : C.Tet) (π : Equiv.Perm (Fin 4)), ⇑s.vertex = numbered C t ∘ π := by
  obtain ⟨-, t, hs⟩ := h.faces_triangulation.1 s.2.1
  have hmem : ∀ i, ∃ a, numbered C t a = s.vertex i := fun i => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hs (Finset.orderEmbOfFin_mem s.1 s.2.2 i))
    exact ⟨a, ha⟩
  choose a ha using hmem
  have hinj : Injective a := fun i j e =>
    s.vertex.injective (by rw [← ha i, ← ha j, e])
  exact ⟨t, Equiv.ofBijective a ((Finite.injective_iff_bijective).1 hinj),
    funext fun i => (ha i).symm⟩

theorem simplexOf_eq (h : C.IsRealization q) {s : h.triangulation.Simplex 3} {t : C.Tet}
    {π : Equiv.Perm (Fin 4)} (e : ⇑s.vertex = numbered C t ∘ π) : h.simplexOf t = s := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_)
    (s.2.2.trans (h.simplexOf t).2.2.symm).le)
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
  have := congrFun e (π.symm a)
  rw [comp_apply, Equiv.apply_symm_apply] at this
  exact this ▸ Finset.orderEmbOfFin_mem s.1 s.2.2 _

theorem vertex_eq_unique (h : C.IsRealization q) {s : h.triangulation.Simplex 3} {t t' : C.Tet}
    {π π' : Equiv.Perm (Fin 4)} (e : ⇑s.vertex = numbered C t ∘ π)
    (e' : ⇑s.vertex = numbered C t' ∘ π') : t = t' ∧ π = π' := by
  obtain rfl : t = t' := h.simplexOf_injective ((h.simplexOf_eq e).trans (h.simplexOf_eq e').symm)
  exact ⟨rfl, Equiv.ext fun i => numbered_injective t (congrFun (e.symm.trans e') i)⟩

omit [T2Space M] in
/-- The numbered triangle of a side is the tetrahedron without the opposite vertex. -/
theorem image_triangle (t : C.Tet) (a : Fin 4) :
    (C.triangle (t, a)).image (Fintype.equivFin V) =
      (Finset.univ.image (numbered C t)).erase (numbered C t a) := by
  rw [← Finset.image_erase (numbered_injective t), TetComplex.triangle, Finset.image_image]
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_erase, comp_apply, numbered, true_and,
    and_true]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, (by decide : ∀ a j, faceFrame a j ≠ a) _ _, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, rfl⟩ := exists_faceFrame_eq hb
    exact ⟨i, rfl⟩

end IsRealization

end TetComplex

/-- Three numbers are in increasing cyclic order. -/
private def cyclic (f : Fin 3 → Fin 4) : Bool :=
  f 0 < f 1 && f 1 < f 2 || f 1 < f 2 && f 2 < f 0 || f 2 < f 0 && f 0 < f 1

private theorem sign_mul_pow : ∀ (π : Equiv.Perm (Fin 4)) (a : Fin 4),
    (Equiv.Perm.sign π : ℤ) * (-1) ^ ((π.symm a : Fin 4) : ℕ) =
      if cyclic (fun i => π.symm (faceFrame a i)) then 1 else -1 := by
  decide +kernel

private theorem cyclic_reverse {f g : Fin 3 → Fin 4} {α : Type*} [LinearOrder α] {F G : Fin 4 → α}
    (hF : StrictMono F) (hG : StrictMono G) (hf : Injective f) (k : Fin 3)
    (h : ∀ i, G (g (k - i)) = F (f i)) : cyclic g = !cyclic f := by
  have key : ∀ i j, (g i < g j ↔ f (k - i) < f (k - j)) := fun i j => by
    rw [← hG.lt_iff_lt, ← hF.lt_iff_lt, ← h (k - i), ← h (k - j), sub_sub_cancel, sub_sub_cancel]
  rw [show cyclic g = cyclic fun i => f (k - i) by simp [cyclic, key]]
  exact (by decide +kernel : ∀ f : Fin 3 → Fin 4, Injective f → ∀ k : Fin 3,
    cyclic (fun i => f (k - i)) = !cyclic f) f hf k

namespace TetComplex.IsRealization

variable {V : Type} [DecidableEq V] [Fintype V] {M : Type*} [TopologicalSpace M] [T2Space M]
  {C : TetComplex V} {q : C.Tet → C(stdSimplex ℝ (Fin 4), M)}

/-- The sign of a top simplex: that of the permutation from the positive to the increasing
order. -/
def sign (h : C.IsRealization q) (s : h.triangulation.Simplex 3) : ℤˣ :=
  Equiv.Perm.sign (h.exists_vertex_eq s).choose_spec.choose

theorem sign_eq (h : C.IsRealization q) {s : h.triangulation.Simplex 3} {t : C.Tet}
    {π : Equiv.Perm (Fin 4)} (e : ⇑s.vertex = numbered C t ∘ π) :
    h.sign s = Equiv.Perm.sign π := by
  rw [sign, (h.vertex_eq_unique (h.exists_vertex_eq s).choose_spec.choose_spec e).2]

/-- The signed tetrahedra form a cycle. -/
def orientation (h : C.IsRealization q) : h.triangulation.Orientation 3 where
  sign := h.sign
  boundary_eq_zero τ _ := by
    classical
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_product', ← Finset.sum_filter]
    by_cases hside : ∃ p : C.Tet × Fin 4, (C.triangle p).image (Fintype.equivFin V) = τ
    swap
    · refine Finset.sum_eq_zero fun x hx => absurd ?_ hside
      obtain ⟨t, π, e⟩ := h.exists_vertex_eq x.1
      refine ⟨(t, π x.2), ?_⟩
      rw [image_triangle, ← (Finset.mem_filter.1 hx).2, congrFun e x.2, comp_apply,
        ← h.simplexOf_eq e]
      rfl
    obtain ⟨p, rfl⟩ := hside
    -- a side as a simplex with an omitted vertex
    have himage : ∀ p : C.Tet × Fin 4, ∃ x : h.triangulation.Simplex 3 × Fin 4,
        x.1.1.erase (x.1.vertex x.2) = (C.triangle p).image (Fintype.equivFin V) ∧
        ∃ π : Equiv.Perm (Fin 4), ⇑x.1.vertex = numbered C p.1 ∘ π ∧ x.2 = π.symm p.2 := by
      intro p
      obtain ⟨t, π, e⟩ := h.exists_vertex_eq (h.simplexOf p.1)
      obtain rfl : t = p.1 := h.simplexOf_injective (h.simplexOf_eq e)
      refine ⟨(h.simplexOf p.1, π.symm p.2), ?_, π, e, rfl⟩
      rw [image_triangle, congrFun e (π.symm p.2), comp_apply, Equiv.apply_symm_apply]
      rfl
    choose φ hφ π hπ hπ' using himage
    have hφinj : Injective φ := fun p p' e => by
      have h' := hπ p
      rw [e] at h'
      obtain ⟨ht, hp⟩ := h.vertex_eq_unique h' (hπ p')
      have h2 := (hπ' p).symm.trans ((congrArg Prod.snd e).trans (hπ' p'))
      rw [hp] at h2
      exact Prod.ext ht ((π p').symm.injective h2)
    have hset : (Finset.univ ×ˢ Finset.univ).filter (fun x : h.triangulation.Simplex 3 × Fin 4 =>
        x.1.1.erase (x.1.vertex x.2) = (C.triangle p).image (Fintype.equivFin V)) =
        {φ p, φ (C.opposite p)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hx => ?_, ?_⟩
      · obtain ⟨t, σ, e⟩ := h.exists_vertex_eq x.1
        have hxφ : x = φ (t, σ x.2) := by
          obtain ⟨hs, hp⟩ : x.1 = (φ (t, σ x.2)).1 ∧ σ = π (t, σ x.2) := by
            have hs : x.1 = (φ (t, σ x.2)).1 :=
              (h.simplexOf_eq e).symm.trans (h.simplexOf_eq (hπ (t, σ x.2)))
            exact ⟨hs, (h.vertex_eq_unique (hs ▸ e) (hπ (t, σ x.2))).2⟩
          exact Prod.ext hs (by rw [hπ', ← hp, Equiv.symm_apply_apply])
        have htri : C.triangle (t, σ x.2) = C.triangle p := by
          refine Finset.image_injective (Fintype.equivFin V).injective ?_
          rw [← hx, ← hφ (t, σ x.2), ← hxφ]
        exact hxφ ▸ (C.eq_or_eq_opposite htri).imp (congrArg φ) (congrArg φ)
      · rintro (rfl | rfl)
        · exact hφ p
        · rw [hφ, (C.isOpposite_opposite p).triangle_eq]
    refine (Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl).trans
      ((Finset.sum_pair (hφinj.ne (C.opposite_ne p).symm)).trans ?_)
    · rw [← hset]
      simp only [Finset.mem_filter]
    have hval : ∀ r, (-1) ^ ((φ r).2 : ℕ) * (h.sign (φ r).1 : ℤ) =
        if cyclic (fun i => (π r).symm (faceFrame r.2 i)) then 1 else -1 := fun r => by
      rw [h.sign_eq (hπ r), hπ' r, mul_comm]
      exact sign_mul_pow _ _
    simp only [hval]
    rw [cyclic_reverse (f := fun i => (π p).symm (faceFrame p.2 i))
      (g := fun i => (π (C.opposite p)).symm (faceFrame (C.opposite p).2 i))
      (φ p).1.vertex.strictMono (φ (C.opposite p)).1.vertex.strictMono
      ((π p).symm.injective.comp (faceFrame_injective _)) (C.oppositeShift p) fun i => by
        rw [hπ, hπ, comp_apply, comp_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact congrArg _ (C.isOpposite_opposite p i)]
    cases cyclic _ <;> simp

/-- The chain of the orientation takes the sign of the permutation at an order of a
tetrahedron. -/
theorem topChain_comp (h : C.IsRealization q) (t : C.Tet) (σ : Equiv.Perm (Fin 4)) :
    Canon.Stellar.topChain h.orientation (numbered C t ∘ σ) = (Equiv.Perm.sign σ : ℤ) := by
  obtain ⟨t', π, e⟩ := h.exists_vertex_eq (h.simplexOf t)
  obtain rfl : t' = t := h.simplexOf_injective (h.simplexOf_eq e)
  have he : numbered C t' ∘ σ = (h.simplexOf t').vertex ∘ (π.symm * σ : Equiv.Perm (Fin 4)) := by
    rw [e]
    funext i
    exact congrArg (numbered C t') (π.apply_symm_apply (σ i)).symm
  erw [he, Canon.Stellar.topChain_vertex_comp, show h.orientation.sign (h.simplexOf t') =
    Equiv.Perm.sign π from h.sign_eq e, ← Units.val_mul, map_mul, Equiv.Perm.sign_symm,
    mul_right_comm, Int.units_mul_self, one_mul]

end TetComplex.IsRealization

end RelativeModular
