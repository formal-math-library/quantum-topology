/-
The deck group of the universal covering of a triangulated punctured surface is free of finite rank.
-/
import Canon.Lemmas.Checks.PleatedSurface.LiftedFaces
import Canon.Lemmas.Covering.DeckLifts
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# The deck group of a triangulated punctured surface is free

Let `p : X → S` be a universal covering of a space with an ideal triangulation.  A labelling of the
sides of the faces with elements of a group `G` gives a covering of `S` with an action of `G`, glued
from copies of the faces.  The universal covering is of this kind, for the group of its deck
transformations.  So a homomorphism from this group to a group `Q` comes from a labelling with
elements of `Q`, and a labelling with elements of a group `G` above `Q` gives a lift of the
homomorphism.  A group whose homomorphisms lift through all surjections is free.

## Main definitions

* `Checks.PleatedSurface.groupMap`: the map of the coverings given by a homomorphism of groups.

## Main results

* `Checks.PleatedSurface.exists_groupCover_map`: the universal covering is glued from translates of
  one lift of every face.
* `Checks.PleatedSurface.exists_lift_hom`: homomorphisms from the deck group lift through
  surjections.
* `Checks.PleatedSurface.isFreeGroup_deckTransformations`,
  `Checks.PleatedSurface.fg_deckTransformations`: the deck group is free and finitely generated.
-/

open Set Topology Surface Surface.IdealRealization
open Teichmuller hiding sidePoint continuous_sidePoint

namespace Checks.PleatedSurface

universe u

section GroupMap

variable {F E G H : Type*} [Group G] [Group H] {side : F → Fin 3 → E}

/-- A homomorphism of groups that respects the labels of the sides maps the covering glued from the
copies indexed by the first group to the covering glued from the copies indexed by the second. -/
def groupMap (h : G →* H) {c : F → Fin 3 → G} {c' : F → Fin 3 → H}
    (hc : ∀ f k, h (c f k) = c' f k) :
    IdealRealization (groupSide side c) → IdealRealization (groupSide side c') :=
  lift (fun p x => mk _ (h p.1, p.2) x) (by
    rintro ⟨⟨n, f⟩, x⟩ ⟨⟨m, g⟩, y⟩ ⟨k, l, hne, hl, rest⟩
    simp only [groupSide, Prod.mk.injEq] at hl
    refine Quot.sound ⟨k, l, fun e => hne ?_, ?_, rest⟩
    · simp only [Prod.mk.injEq] at e ⊢
      obtain ⟨⟨-, rfl⟩, rfl⟩ := e
      exact ⟨⟨mul_right_cancel hl.1, rfl⟩, rfl⟩
    · simp only [groupSide, ← hc, ← map_mul, hl.1, hl.2])

variable (h : G →* H) {c : F → Fin 3 → G} {c' : F → Fin 3 → H} (hc : ∀ f k, h (c f k) = c' f k)

/-- The map of coverings given by a homomorphism is continuous. -/
theorem continuous_groupMap : Continuous (groupMap (side := side) h hc) :=
  continuous_lift _ fun p => continuous_mk _ (h p.1, p.2)

/-- The map of coverings given by a homomorphism is equivariant for it. -/
theorem groupMap_smul (g : G) (a : IdealRealization (groupSide side c)) :
    groupMap h hc (g • a) = h g • groupMap h hc a := by
  obtain ⟨p, x, rfl⟩ := exists_rep a
  exact congrArg (fun n => mk (groupSide side c') (n, p.2) x) (map_mul h g p.1)

/-- The map of coverings given by a homomorphism lies over the identity of the base. -/
theorem groupProj_groupMap (a : IdealRealization (groupSide side c)) :
    groupProj side c' (groupMap h hc a) = groupProj side c a := by
  obtain ⟨p, x, rfl⟩ := exists_rep a
  rfl

/-- The map of coverings given by a surjective homomorphism is surjective. -/
theorem surjective_groupMap (hh : Function.Surjective h) :
    Function.Surjective (groupMap (side := side) h hc) := by
  intro a
  obtain ⟨⟨n, f⟩, x, rfl⟩ := exists_rep a
  obtain ⟨m, rfl⟩ := hh n
  exact ⟨mk _ (m, f) x, rfl⟩

/-- The group acts freely on the covering glued from copies of the faces. -/
theorem eq_one_of_smul_eq (hs : SideLeTwo side) {c : F → Fin 3 → G} {g : G}
    {a : IdealRealization (groupSide side c)} (h : g • a = a) : g = 1 := by
  obtain ⟨⟨n, f⟩, x, rfl⟩ := exists_rep a
  rw [smul_mk] at h
  rcases (mk_eq_mk_iff (sideLeTwo_groupSide c hs)).1 h with h | ⟨k, l, -, hkl, hk, hl, -⟩
  · simpa using h.1
  · obtain rfl := side_unique x.2 hk hl
    simpa [groupSide, mul_assoc] using hkl

end GroupMap

variable {S : Type*} {X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- A map over `S` from a simply connected covering to the covering glued from copies of the faces
is equivariant for a homomorphism from the group of the deck transformations. -/
theorem exists_hom_of_map_groupCover [SimplyConnectedSpace X] (T : IdealTriangulation S F E)
    {p : X → S} {G : Type*} [Group G] {c : F → Fin 3 → G}
    {Ψ : X → IdealRealization (groupSide T.side c)} (hΨ : Continuous Ψ)
    (h : ∀ y, T.toHomeomorph (groupProj T.side c (Ψ y)) = p y) :
    ∃ ρ : deckTransformations p →* G, ∀ D x, Ψ (D.1 x) = ρ D • Ψ x := by
  have hD (D : deckTransformations p) (x : X) :
      groupProj T.side c (Ψ (D.1 x)) = groupProj T.side c (Ψ x) :=
    T.toHomeomorph.injective (((h _).trans (congrFun D.2 x)).trans (h x).symm)
  have key (D : deckTransformations p) : ∃ g : G, ∀ x, Ψ (D.1 x) = g • Ψ x := by
    obtain ⟨x₀⟩ : Nonempty X := inferInstance
    obtain ⟨g, hg⟩ := (groupProj_eq_iff c T.sideLeTwo).1 (hD D x₀)
    exact ⟨g, congrFun ((isCoveringMap_groupProj c T.sideLeTwo).eq_of_comp_eq
      (hΨ.comp D.1.continuous) (hΨ.const_smul g)
      (funext fun x => (hD D x).trans (groupProj_smul T.side c g _).symm) x₀ hg.symm)⟩
  choose ρ hρ using key
  refine ⟨MonoidHom.mk' ρ fun D D' => ?_, hρ⟩
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have e : (ρ D * ρ D') • Ψ x₀ = ρ (D * D') • Ψ x₀ := by
    rw [← hρ, mul_smul, ← hρ, ← hρ]
    rfl
  have e' : ((ρ (D * D'))⁻¹ * (ρ D * ρ D')) • Ψ x₀ = Ψ x₀ := by
    rw [mul_smul, e, inv_smul_smul]
  exact (inv_mul_eq_one.1 (eq_one_of_smul_eq T.sideLeTwo e'))

/-- A universal covering is glued from the translates of one lift of every face: there are a
labelling of the sides by deck transformations and an equivariant map over `S` from the covering
glued from the copies of the faces. -/
theorem exists_groupCover_map [SimplyConnectedSpace X] (T : IdealTriangulation S F E) {p : X → S}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ∃ (c : F → Fin 3 → deckTransformations p) (Ξ : IdealRealization (groupSide T.side c) → X),
      Continuous Ξ ∧ (∀ z, p (Ξ z) = T.toHomeomorph (groupProj T.side c z)) ∧
        ∀ (D : deckTransformations p) z, Ξ (D • z) = D.1 (Ξ z) := by
  have := locallyPathConnectedSpace T
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  -- the midpoints of the edges
  let h : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hflip : flipParam h = h := Subtype.ext (by norm_num [flipParam, h])
  have hmid : ∀ e : E, ∃ m : X, ∀ f k, T.side f k = e →
      p m = T.faceMap f (Teichmuller.sidePoint k h) := by
    intro e
    obtain ⟨f₀, k₀, rfl⟩ := T.side_surjective e
    obtain ⟨m, hm⟩ := hs (T.faceMap f₀ (Teichmuller.sidePoint k₀ h))
    refine ⟨m, fun f k hfk => ?_⟩
    by_cases hne : (f, k) = (f₀, k₀)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      exact hm
    · rw [hm, faceMap_sidePoint_eq T hne hfk, hflip]
  choose m hm using hmid
  -- the lifts of the faces
  have hlift : ∀ f : F, ∃ J : idealTriangle → X, IsFaceLift T p f J := by
    intro f
    obtain ⟨x, hx⟩ := hs (T.faceMap f (Teichmuller.sidePoint 0 h))
    obtain ⟨J, hJ, -⟩ := exists_isFaceLift T hp f _ hx
    exact ⟨J, hJ⟩
  choose J hJ using hlift
  have hc : ∀ f k, ∃ D : deckTransformations p,
      D.1 (m (T.side f k)) = J f (Teichmuller.sidePoint k h) :=
    fun f k => (hp.existsUnique_deck ((hm _ f k rfl).trans ((hJ f).2 _).symm)).exists
  choose c hc using hc
  have hDp (D : deckTransformations p) (x : X) : p (D.1 x) = p x := congrFun D.2 x
  refine ⟨c, lift (fun g y => g.1.1 (J g.2 y)) ?_, continuous_lift _ fun g =>
    g.1.1.continuous.comp (hJ g.2).1, fun z => ?_, fun D z => ?_⟩
  · rintro ⟨⟨D, f⟩, y⟩ ⟨⟨D', f'⟩, y'⟩ ⟨k, l, hne, hl, hy, hy', h1, h2⟩
    simp only [groupSide, Prod.mk.injEq] at hl
    have hne' : (f, k) ≠ (f', l) := fun e => hne (by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [mul_right_cancel hl.1])
    have hpos := idealTriangle_pos_of_side y.2 hy
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
    have key : (fun t => D.1 (J f (Teichmuller.sidePoint k t))) =
        fun t => D'.1 (J f' (Teichmuller.sidePoint l (flipParam t))) := by
      refine hp.eq_of_comp_eq
        (D.1.continuous.comp ((hJ f).1.comp (Teichmuller.continuous_sidePoint k)))
        (D'.1.continuous.comp ((hJ f').1.comp
          ((Teichmuller.continuous_sidePoint l).comp continuous_flipParam)))
        (funext fun t => ?_) h ?_
      · show p (D.1 _) = p (D'.1 _)
        rw [hDp, hDp, (hJ f).2, (hJ f').2, faceMap_sidePoint_eq T hne' hl.2]
      · show D.1 _ = D'.1 _
        rw [hflip, ← hc, ← hc, hl.2]
        exact congrArg (fun g : deckTransformations p => g.1 (m (T.side f' l))) hl.1
    have hp' : (y' : Fin 3 → ℝ) (l + 1) = 1 - (y : Fin 3 → ℝ) (k + 1) := by
      rw [h2]
      linarith [idealTriangle_sum y.2 k]
    have ey : y = Teichmuller.sidePoint k ⟨_, hpos.2, idealTriangle_lt_one y.2 _⟩ :=
      Subtype.ext (eq_sideAt y.2 hy)
    have ey' : y' = Teichmuller.sidePoint l
        (flipParam ⟨(y : Fin 3 → ℝ) (k + 1), hpos.2, idealTriangle_lt_one y.2 _⟩) :=
      Subtype.ext ((eq_sideAt y'.2 hy').trans (by rw [hp']; rfl))
    show D.1 (J f y) = D'.1 (J f' y')
    rw [ey, ey']
    exact congrFun key _
  · obtain ⟨g, y, rfl⟩ := exists_rep z
    exact (hDp g.1 _).trans ((hJ g.2).2 y)
  · obtain ⟨g, y, rfl⟩ := exists_rep z
    rfl

/-- The universal covering is, equivariantly, a part of the covering glued from the translates of
one lift of every face. -/
theorem exists_equivariant_map [SimplyConnectedSpace X] (T : IdealTriangulation S F E) {p : X → S}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ∃ (c : F → Fin 3 → deckTransformations p)
      (Ψ : C(X, IdealRealization (groupSide T.side c))),
      (∀ x, T.toHomeomorph (groupProj T.side c (Ψ x)) = p x) ∧
        ∀ (D : deckTransformations p) x, Ψ (D.1 x) = D • Ψ x := by
  have := locallyPathConnectedSpace T
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨c, Ξ, hΞ, hΞp, hΞD⟩ := exists_groupCover_map T hp hs
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, Ξ z₀ = x₀ := by
    obtain ⟨f, y, hy⟩ := T.exists_faceMap_eq (p x₀)
    obtain ⟨D, hD, -⟩ := hp.existsUnique_deck ((hΞp (mk _ (1, f) y)).trans hy)
    exact ⟨D • mk _ (1, f) y, (hΞD _ _).trans hD⟩
  obtain ⟨Ψ, hΨ₀, hΨ⟩ := exists_map_groupCover T hp c x₀ z₀ ((hΞp z₀).symm.trans (by rw [hz₀]))
  have hid : ∀ x, Ξ (Ψ x) = x := congrFun (hp.eq_of_comp_eq (hΞ.comp Ψ.continuous) continuous_id
    (funext fun x => (hΞp _).trans (hΨ x)) x₀ (by rw [hΨ₀, hz₀]))
  obtain ⟨θ, hθ⟩ := exists_hom_of_map_groupCover T Ψ.continuous hΨ
  refine ⟨c, Ψ, hΨ, fun D x => ?_⟩
  have h := congrArg Ξ (hθ D x)
  rw [hid, hΞD, hid] at h
  rw [hθ, ← hp.deck_eq_of_apply_eq h]

/-- **Homomorphisms from the deck group lift through surjections.**  The universal covering maps
equivariantly to the covering with group `Q` given by the homomorphism, and through a covering with
group `G`. -/
theorem exists_lift_hom [SimplyConnectedSpace X] (T : IdealTriangulation S F E) {p : X → S}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) {G Q : Type*} [Group G] [Group Q]
    {q : G →* Q} (hq : Function.Surjective q) (r : deckTransformations p →* Q) :
    ∃ ρ : deckTransformations p →* G, ∀ D, q (ρ D) = r D := by
  obtain ⟨c, Ψ, hΨ, hD⟩ := exists_equivariant_map T hp hs
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  choose c' hc' using fun f k => hq (r (c f k))
  obtain ⟨a₀, ha₀⟩ := surjective_groupMap (side := T.side) q hc' hq
    (groupMap r (fun _ _ => rfl) (Ψ x₀))
  obtain ⟨Φ, hΦ₀, hΦ⟩ := exists_map_groupCover T hp c' x₀ a₀ (by
    rw [← groupProj_groupMap q hc', ha₀, groupProj_groupMap, hΨ])
  have hΦΨ : ∀ x, groupMap q hc' (Φ x) = groupMap r (fun _ _ => rfl) (Ψ x) :=
    congrFun ((isCoveringMap_groupProj _ T.sideLeTwo).eq_of_comp_eq
      ((continuous_groupMap q hc').comp Φ.continuous)
      ((continuous_groupMap r fun _ _ => rfl).comp Ψ.continuous)
      (funext fun x => T.toHomeomorph.injective (by
        simp only [Function.comp_apply, groupProj_groupMap, hΦ, hΨ])) x₀
      (by rw [hΦ₀, ha₀]))
  obtain ⟨ρ, hρ⟩ := exists_hom_of_map_groupCover T Φ.continuous hΦ
  refine ⟨ρ, fun D => ?_⟩
  have h : q (ρ D) • groupMap r (fun _ _ => rfl) (Ψ x₀) =
      r D • groupMap r (fun _ _ => rfl) (Ψ x₀) := by
    rw [← hΦΨ, ← groupMap_smul, ← hρ, hΦΨ, hD, groupMap_smul, hΦΨ]
  exact (inv_mul_eq_one.1 (eq_one_of_smul_eq T.sideLeTwo (a := groupMap r (fun _ _ => rfl) (Ψ x₀))
    (by rw [mul_smul, h, inv_smul_smul]))).symm

/-- **The deck group of the universal covering of a triangulated punctured surface is free.** -/
theorem isFreeGroup_deckTransformations [SimplyConnectedSpace X] (T : IdealTriangulation S F E)
    {p : X → S} (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    IsFreeGroup (deckTransformations p) := by
  obtain ⟨ρ, hρ⟩ := exists_lift_hom T hp hs (q := FreeGroup.lift (id : deckTransformations p → _))
    (fun D => ⟨FreeGroup.of D, FreeGroup.lift_apply_of⟩) (MonoidHom.id _)
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective
    (Function.LeftInverse.injective (g := FreeGroup.lift id) hρ)).symm

/-- **The deck group is finitely generated**, by the labels of the sides: the universal covering is
connected, so the copies of the faces that it consists of lie in one coset of the subgroup that the
labels generate. -/
theorem fg_deckTransformations [SimplyConnectedSpace X] (T : IdealTriangulation S F E) {p : X → S}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) : Group.FG (deckTransformations p) := by
  have := T.finite_faces
  obtain ⟨c, Ψ, -, hD⟩ := exists_equivariant_map T hp hs
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let H : Subgroup (deckTransformations p) :=
    Subgroup.closure (range fun s : F × Fin 3 => c s.1 s.2)
  let _ : TopologicalSpace (deckTransformations p ⧸ H) := ⊥
  have : DiscreteTopology (deckTransformations p ⧸ H) := ⟨rfl⟩
  have hc (f k) : c f k ∈ H := Subgroup.subset_closure ⟨(f, k), rfl⟩
  let κ : IdealRealization (groupSide T.side c) → deckTransformations p ⧸ H :=
    lift (fun g _ => (g.1 : deckTransformations p ⧸ H)) (by
      rintro ⟨⟨g, f⟩, y⟩ ⟨⟨g', f'⟩, y'⟩ ⟨k, l, -, hl, -⟩
      have h : g * c f k = g' * c f' l := congrArg Prod.fst hl
      refine QuotientGroup.eq.2 ?_
      rw [show g⁻¹ * g' = c f k * (c f' l)⁻¹ by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h]; group]
      exact H.mul_mem (hc f k) (H.inv_mem (hc f' l)))
  have hκ : Continuous κ := continuous_lift _ fun _ => continuous_const
  obtain ⟨⟨g, f⟩, y, hy⟩ := exists_rep (Ψ x₀)
  refine Group.fg_iff.2 ⟨_, (Subgroup.eq_top_iff' H).2 fun D => ?_, finite_range _⟩
  have h : κ (Ψ ((g * D⁻¹ * g⁻¹).1 x₀)) = κ (Ψ x₀) :=
    PreconnectedSpace.constant inferInstance (hκ.comp Ψ.continuous)
  rw [hD, ← hy, smul_mk] at h
  have h' : (g * D⁻¹ * g⁻¹ * g)⁻¹ * g ∈ H := QuotientGroup.eq.1 h
  rwa [show (g * D⁻¹ * g⁻¹ * g)⁻¹ * g = D by group] at h'

end Checks.PleatedSurface
