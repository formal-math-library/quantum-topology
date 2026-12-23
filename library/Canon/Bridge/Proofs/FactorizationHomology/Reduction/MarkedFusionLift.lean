/-
Morphisms into a fused family of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFamilyShrink
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusion

/-!
# Morphisms into fused families

A family of connected marked surfaces maps to a fusion in one way only through the family that
is fused: each member lands in one of the disjoint open images.  The lift is continuous, so paths
lift, and it covers the marked points when the morphism does.  More generally composition with a
morphism that loses no member is an embedding on the morphisms out of nonempty members, and its
image holds the morphisms that send each member into one image.

* `Bridge.exists_range_subset_of_forall_mem`, `Bridge.exists_comp_eq_of_range_subset`, `Bridge.isEmbedding_postcomp`: composition with a
  morphism that loses no member.
* `Bridge.IsFusion.existsUnique_comp_eq`: the lift.
* `Bridge.connectedSpace_of_eq_plane_or`: planes with or without mark are connected.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

/-- A plane, with or without its origin marked, is connected. -/
theorem connectedSpace_of_eq_plane_or {M : MarkedPointSurface.{u}}
    (h : M = plane ∨ M = markedPlane) : ConnectedSpace M.surface := by
  have key : ConnectedSpace (Surface.plane.{u} false) :=
    { toPreconnectedSpace := ⟨by
        simpa using DiskCover.isPreconnected_range_comp (g := id) continuous_id⟩
      toNonempty := ⟨ModelDisk.ofPlane 0⟩ }
  rcases h with rfl | rfl <;> exact key

variable {X X' Y : Families.{u}} {F' : X' ⟶ Y}

/-- The image of a member is open. -/
theorem isOpen_range_slot (G : X ⟶ Y) {i : Fin X.1} {j : Fin Y.1}
    (h : Fam.Hom.index G i = some j) :
    IsOpen (range (Surface.Hom.toContinuousMap (slot G h).1)) :=
  (Surface.Hom.isOpenEmbedding (slot G h).1).isOpen_range

/-- A morphism into a family covers the marks if it does so after a morphism that loses no
member. -/
theorem coversMarks_of_comp_of_exists_index (hF' : ∀ a, ∃ j, Fam.Hom.index F' a = some j)
    {l : X ⟶ X'} (h : CoversMarks (l ≫ F')) : CoversMarks l := fun a q hq => by
  obtain ⟨j, hj⟩ := hF' a
  obtain ⟨i, e, he, x, hx⟩ := h j (forget.map (slot F' hj) q) (((slot F' hj).2 q).2 hq)
  obtain ⟨a', f, g, hf, hg, rfl⟩ := (Fam.compComponent_eq_inr_iff _ _ _ _).1 he
  have hx' : forget.map g (forget.map f x) = forget.map (slot F' hj) q :=
    (forget.map_comp_apply f g x).symm.trans hx
  have hg' := Fam.Hom.index_of_eq_inr F' hg
  obtain rfl : a' = a := by
    by_contra hne
    exact disjoint_left.1 (F'.2.2 a' a j g _ hne hg (slot_spec F' hj)) ⟨_, hx'⟩ ⟨q, rfl⟩
  obtain rfl : slot F' hj = g := slot_eq F' hj hg
  exact ⟨i, f, hf, x, injective_markedForget_map _ hx'⟩

/-- A connected member whose points are in the disjoint open images of another morphism lands in
one of them. -/
theorem exists_range_subset_of_forall_mem (G : X ⟶ Y) {i : Fin X.1} {j : Fin Y.1}
    (h : Fam.Hom.index G i = some j) [ConnectedSpace (X.2 i).surface] (F' : X' ⟶ Y)
    (hmem : ∀ x, ∃ (a : Fin X'.1) (ha : Fam.Hom.index F' a = some j),
      forget.map (slot G h) x ∈ range (forget.map (slot F' ha))) :
    ∃ (a : Fin X'.1) (ha : Fam.Hom.index F' a = some j),
      range (Surface.Hom.toContinuousMap (slot G h).1) ⊆
        range (Surface.Hom.toContinuousMap (slot F' ha).1) := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace (X.2 i).surface›.toNonempty
  obtain ⟨a, ha, h₀⟩ := hmem x₀
  refine ⟨a, ha, isPreconnected_range (Surface.Hom.toContinuousMap (slot G h).1).continuous
    |>.subset_left_of_subset_union (isOpen_range_slot F' ha)
      (isOpen_iUnion fun b : {b : Fin X'.1 // b ≠ a ∧ Fam.Hom.index F' b = some j} =>
        isOpen_range_slot F' b.2.2)
      (Set.disjoint_iUnion_right.2 fun b => disjoint_slot F' b.2.1.symm ha b.2.2)
      ?_ ⟨_, mem_range_self x₀, h₀⟩⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨b, hb, hx⟩ := hmem x
  by_cases hne : b = a
  · subst hne
    exact Or.inl hx
  · exact Or.inr (mem_iUnion.2 ⟨⟨b, hne, hb⟩, hx⟩)

/-- The values of a composite are in the images of the second morphism. -/
theorem exists_mem_range_of_comp {l : X ⟶ X'} {F' : X' ⟶ Y} {G : X ⟶ Y} (w : l ≫ F' = G)
    {i : Fin X.1} {j : Fin Y.1} (h : Fam.Hom.index G i = some j) (x : (X.2 i).surface) :
    ∃ (a : Fin X'.1) (ha : Fam.Hom.index F' a = some j),
      forget.map (slot G h) x ∈ range (forget.map (slot F' ha)) := by
  subst w
  rcases hl : Fam.Hom.index l i with _ | a
  · rw [Fam.Hom.index_comp, hl] at h
    exact absurd h.symm (Option.some_ne_none _)
  · have ha : Fam.Hom.index F' a = some j := by rwa [Fam.Hom.index_comp, hl] at h
    exact ⟨a, ha, forget.map (slot l hl) x, (forget.map_comp_apply _ _ x).symm.trans
      (congrArg (fun φ => forget.map φ x) (slot_comp _ _ hl ha h).symm)⟩

/-- A morphism that sends each member into one image of another factors through it. -/
theorem exists_comp_eq_of_range_subset (F' : X' ⟶ Y) (G : X ⟶ Y)
    (hsub : ∀ i j (h : Fam.Hom.index G i = some j), ∃ (a : Fin X'.1)
      (ha : Fam.Hom.index F' a = some j), range (Surface.Hom.toContinuousMap (slot G h).1) ⊆
        range (Surface.Hom.toContinuousMap (slot F' ha).1)) : ∃ l : X ⟶ X', l ≫ F' = G := by
  have key : ∀ i j (h : Fam.Hom.index G i = some j),
      ∃ (a : Fin X'.1) (ha : Fam.Hom.index F' a = some j) (f : X.2 i ⟶ X'.2 a),
        f ≫ slot F' ha = slot G h := fun i j h => by
    obtain ⟨a, ha, hsub⟩ := hsub i j h
    obtain ⟨f, hf⟩ := exists_markedFactor (slot F' ha) (slot G h) hsub
    exact ⟨a, ha, f, hf⟩
  choose a ha f hf using key
  let α : Fin X.1 → Option (Fin X'.1) := fun i =>
    if h : ∃ j, Fam.Hom.index G i = some j then some (a i h.choose h.choose_spec) else none
  have hα : ∀ i j (h : Fam.Hom.index G i = some j), α i = some (a i j h) := fun i j h => by
    have he : ∃ j, Fam.Hom.index G i = some j := ⟨j, h⟩
    have key : ∀ j' (h' : Fam.Hom.index G i = some j'), a i j' h' = a i j h := fun j' h' => by
      obtain rfl : j' = j := Option.some_injective _ (h'.symm.trans h)
      rfl
    exact (dif_pos he).trans (congrArg some (key _ _))
  have hcomp : ∀ i b (hb : α i = some b), ∃ g : X.2 i ⟶ X'.2 b,
      (∃ j, Fam.Hom.index F' b = some j ∧ Fam.Hom.index G i = some j) ∧
        ∀ j (hj : Fam.Hom.index F' b = some j) (hG : Fam.Hom.index G i = some j),
          g ≫ slot F' hj = slot G hG := by
    intro i b hb
    by_cases he : ∃ j, Fam.Hom.index G i = some j
    · obtain ⟨j, hj⟩ := he
      obtain rfl : a i j hj = b := Option.some_injective _ ((hα i j hj).symm.trans hb)
      refine ⟨f i j hj, ⟨j, ha i j hj, hj⟩, fun j' hj' hG' => ?_⟩
      obtain rfl : j' = j := Option.some_injective _ (hG'.symm.trans hj)
      exact hf i j' hj
    · exact absurd ((dif_neg he).symm.trans hb) (by simp)
  choose g hgj hg using hcomp
  choose t ht htG using hgj
  have hdisj : ∀ i i', i ≠ i' → ∀ b hb hb',
      Disjoint (range (forget.map (g i b hb))) (range (forget.map (g i' b hb'))) := by
    intro i i' hne b hb hb'
    have htG' : Fam.Hom.index G i' = some (t i b hb) :=
      (htG i' b hb').trans ((ht i' b hb').symm.trans (ht i b hb))
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
    refine disjoint_left.1 (disjoint_slot G hne (htG i b hb) htG') ⟨x, rfl⟩ ⟨x', ?_⟩
    rw [← hg i b hb _ (ht i b hb) (htG i b hb), ← hg i' b hb' _ (ht i b hb) htG',
      forget.map_comp_apply, forget.map_comp_apply, hx']
  obtain ⟨l, hl, hslot⟩ := exists_hom_of_slots α g
    (fun i b hb => injective_markedForget_map _) hdisj
  have hidx : ∀ i, Fam.Hom.index (l ≫ F') i = Fam.Hom.index G i := fun i => by
    rw [Fam.Hom.index_comp, hl]
    rcases hb : α i with _ | b
    · by_cases he : ∃ j, Fam.Hom.index G i = some j
      · obtain ⟨j, hj⟩ := he
        exact absurd ((hα i j hj).symm.trans hb) (Option.some_ne_none _)
      · rcases hG : Fam.Hom.index G i with _ | j
        · rfl
        · exact absurd ⟨j, hG⟩ he
    · exact (ht i b hb).trans (htG i b hb).symm
  refine ⟨l, hom_ext_slots (funext hidx) fun i j h h' => ?_⟩
  obtain ⟨b, hb, hbj⟩ : ∃ b, α i = some b ∧ Fam.Hom.index F' b = some j := by
    rcases hb : α i with _ | b
    · rw [Fam.Hom.index_comp, hl, hb] at h
      exact absurd h.symm (Option.some_ne_none _)
    · rw [Fam.Hom.index_comp, hl, hb] at h
      exact ⟨b, rfl, h⟩
  obtain rfl : j = t i b hb := Option.some_injective _ (hbj.symm.trans (ht i b hb))
  rw [slot_comp l F' ((congrFun hl i).trans hb) hbj h, hslot i b hb]
  exact hg i b hb _ (ht i b hb) (htG i b hb)

/-- The index of a member of a composite with a morphism that loses no member. -/
theorem index_comp_eq_none_iff (hF' : ∀ a, ∃ j, Fam.Hom.index F' a = some j) (l : X ⟶ X')
    (i : Fin X.1) : Fam.Hom.index (l ≫ F') i = none ↔ Fam.Hom.index l i = none := by
  rw [Fam.Hom.index_comp]
  rcases Fam.Hom.index l i with _ | a
  · exact iff_of_true rfl rfl
  · obtain ⟨j, hj⟩ := hF' a
    exact iff_of_false (fun h => Option.some_ne_none j (hj.symm.trans h)) (Option.some_ne_none a)

/-- A point in an image determines the member of a factor. -/
theorem index_eq_of_mem_range (l : X ⟶ X') {i : Fin X.1} {j : Fin Y.1} {b : Fin X'.1}
    (h : Fam.Hom.index (l ≫ F') i = some j) (hb : Fam.Hom.index F' b = some j)
    (x : (X.2 i).surface)
    (hx : forget.map (slot (l ≫ F') h) x ∈ range (forget.map (slot F' hb))) :
    Fam.Hom.index l i = some b := by
  rcases hl : Fam.Hom.index l i with _ | a
  · rw [Fam.Hom.index_comp, hl] at h
    exact absurd h.symm (Option.some_ne_none _)
  · have ha : Fam.Hom.index F' a = some j := by rwa [Fam.Hom.index_comp, hl] at h
    refine congrArg some (by_contra fun hne => ?_)
    refine disjoint_left.1 (disjoint_slot F' hne ha hb) ⟨forget.map (slot l hl) x, ?_⟩ hx
    exact (forget.map_comp_apply _ _ x).symm.trans
      (congrArg (fun φ => forget.map φ x) (slot_comp _ _ hl ha h).symm)

variable (hF' : ∀ a, ∃ j, Fam.Hom.index F' a = some j) (hX : ∀ i, Nonempty (X.2 i).surface)

include hF' hX in
/-- A factor through a morphism that loses no member is unique. -/
theorem injective_postcomp : Function.Injective fun l : X ⟶ X' => l ≫ F' := by
  intro l l' e
  replace e : l ≫ F' = l' ≫ F' := e
  have hidx : ∀ i, Fam.Hom.index l i = Fam.Hom.index l' i := fun i => by
    rcases hb : Fam.Hom.index l' i with _ | b
    · rw [← index_comp_eq_none_iff hF', e, index_comp_eq_none_iff hF', hb]
    · obtain ⟨j, hj⟩ := hF' b
      have h' : Fam.Hom.index (l' ≫ F') i = some j := by rw [Fam.Hom.index_comp, hb]; exact hj
      obtain ⟨x⟩ := hX i
      refine index_eq_of_mem_range l (e.symm ▸ h') hj x ?_
      rw [slot_congr e _ h', slot_comp l' F' hb hj h']
      exact ⟨forget.map (slot l' hb) x, (forget.map_comp_apply _ _ x).symm⟩
  refine hom_ext_slots (funext hidx) fun i b h h' => ?_
  obtain ⟨j, hj⟩ := hF' b
  have hh : Fam.Hom.index (l ≫ F') i = some j := by rw [Fam.Hom.index_comp, h]; exact hj
  have := mono_hom (slot F' hj).1
  exact Subtype.ext ((cancel_mono (slot F' hj).1).1 (congrArg Subtype.val
    ((slot_comp l F' h hj hh).symm.trans ((slot_congr e hh (e ▸ hh)).trans
      (slot_comp l' F' h' hj (e ▸ hh))))))

include hF' hX in
/-- **Composition with a morphism that loses no member embeds the morphisms.** -/
theorem isEmbedding_postcomp : IsEmbedding fun l : X ⟶ X' => l ≫ F' := by
  let Φ : (X ⟶ X') → (X ⟶ Y) := fun l => l ≫ F'
  let Ψ : range Φ → (X ⟶ X') := fun G => G.2.choose
  have hΨ : ∀ G : range Φ, Ψ G ≫ F' = G.1 := fun G => G.2.choose_spec
  have hfib : ∀ (i : Fin X.1) (a : Option (Fin Y.1)),
      IsOpen {G : range Φ | Fam.Hom.index G.1 i = a} := fun i a =>
    (((Fam.isLocallyConstant_hom_index X Y).comp fun α => α i).isOpen_fiber a).preimage
      continuous_subtype_val
  have hloc : ∀ G₀ : range Φ, ∀ i, ∀ᶠ G in 𝓝 G₀,
      Fam.Hom.index (Ψ G) i = Fam.Hom.index (Ψ G₀) i := fun G₀ i => by
    rcases hb : Fam.Hom.index (Ψ G₀) i with _ | b
    · have h₀ : Fam.Hom.index G₀.1 i = none := by
        rw [← hΨ, index_comp_eq_none_iff hF', hb]
      filter_upwards [(hfib i none).mem_nhds h₀] with G hG
      rw [← index_comp_eq_none_iff hF', hΨ]
      exact hG
    · obtain ⟨j, hj⟩ := hF' b
      obtain ⟨x⟩ := hX i
      have hc : Continuous fun G : {G : range Φ | Fam.Hom.index G.1 i = some j} =>
          Surface.Hom.toContinuousMap (slot G.1.1 G.2).1 x :=
        (continuous_eval_const x).comp (continuous_subtype_val.comp ((continuous_val _ _).comp
          (continuous_slot (continuous_subtype_val.comp continuous_subtype_val) fun G => G.2)))
      have hO := (hfib i (some j)).isOpenEmbedding_subtypeVal.isOpenMap _
        (hc.isOpen_preimage _ (isOpen_range_slot F' hj))
      have h₀ : Fam.Hom.index G₀.1 i = some j := by
        rw [← hΨ, Fam.Hom.index_comp, hb]; exact hj
      have h₁ : Fam.Hom.index (Ψ G₀ ≫ F') i = some j := by rwa [hΨ]
      filter_upwards [hO.mem_nhds ⟨⟨G₀, h₀⟩, ⟨forget.map (slot _ hb) x,
        (forget.map_comp_apply _ _ x).symm.trans (congrArg (fun φ => forget.map φ x)
          ((slot_comp _ F' hb hj h₁).symm.trans (slot_congr (hΨ G₀) h₁ h₀)))⟩, rfl⟩] with G hG
      obtain ⟨⟨G, hGj⟩, hGx, rfl⟩ := hG
      refine index_eq_of_mem_range (Ψ G) (by rwa [hΨ]) hj x ?_
      rw [slot_congr (hΨ G) _ hGj]
      exact hGx
  have hidx : IsLocallyConstant fun G : range Φ => Fam.Hom.index (Ψ G) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun G₀ => by
      filter_upwards [Filter.eventually_all.2 (hloc G₀)] with G hG using funext hG
  have hcont : Continuous Ψ := continuous_iff_continuousAt.2 fun G₀ => by
    let U : Set (range Φ) := {G | Fam.Hom.index (Ψ G) = Fam.Hom.index (Ψ G₀)}
    have hU : IsOpen U := hidx.isOpen_fiber _
    refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hU.mem_nhds rfl)
    refine continuous_of_slots _ (fun G => G.2) fun i b hb => ?_
    obtain ⟨j, hj⟩ := hF' b
    have hG : ∀ G : U, Fam.Hom.index G.1.1 i = some j := fun G => by
      rw [← hΨ, Fam.Hom.index_comp, congrFun G.2 i, hb]
      exact hj
    refine (IsInducing.subtypeVal.comp (isInducing_markedVal _ _)).continuous_iff.2 ?_
    refine (ContinuousMap.isInducing_postcomp (Surface.Hom.toContinuousMap (slot F' hj).1)
      (Surface.Hom.isOpenEmbedding (slot F' hj).1).isInducing).continuous_iff.2 ?_
    refine (continuous_subtype_val.comp ((continuous_val _ _).comp (continuous_slot
      (continuous_subtype_val.comp continuous_subtype_val) hG))).congr fun G => ?_
    have h2 : Fam.Hom.index (Ψ G.1 ≫ F') i = some j := by rw [hΨ]; exact hG G
    exact congrArg (fun φ => φ.1.1) ((slot_congr (hΨ G.1) h2 (hG G)).symm.trans
      (slot_comp _ _ ((congrFun G.2 i).trans hb) hj h2))
  exact IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding (f := Ψ)
    (g := rangeFactorization Φ)
    (fun l => injective_postcomp hF' hX (rangeFactorization Φ l).2.choose_spec) hcont
    (((Fam.continuous_comp_hom X X' Y).comp
      (continuous_id.prodMk continuous_const)).subtype_mk _))

/-- Composition with a covering morphism that loses no member embeds the covering morphisms. -/
theorem isEmbedding_wide_postcomp {X X' Y : coveringClass.{u}.Wide} (f : X' ⟶ Y)
    (hF' : ∀ a, ∃ j, Fam.Hom.index f.1 a = some j) (hX : ∀ i, Nonempty (X.fam.2 i).surface) :
    IsEmbedding fun l : X ⟶ X' => l ≫ f :=
  have hval : ∀ A B : coveringClass.{u}.Wide, IsEmbedding fun g : A ⟶ B => g.1 := fun _ _ =>
    ⟨IsInducing.induced _, Subtype.val_injective⟩
  (hval X Y).of_comp_iff.1 ((isEmbedding_postcomp hF' hX).comp (hval X X'))

/-- A covering morphism that sends each member into one image of another factors through it. -/
theorem exists_wide_comp_eq {X X' Y : coveringClass.{u}.Wide} (f : X' ⟶ Y) (g : X ⟶ Y)
    (hF' : ∀ a, ∃ j, Fam.Hom.index f.1 a = some j)
    (hsub : ∀ i j (h : Fam.Hom.index g.1 i = some j), ∃ (a : Fin X'.fam.1)
      (ha : Fam.Hom.index f.1 a = some j), range (Surface.Hom.toContinuousMap (slot g.1 h).1) ⊆
        range (Surface.Hom.toContinuousMap (slot f.1 ha).1)) : ∃ l : X ⟶ X', l ≫ f = g := by
  obtain ⟨l, hl⟩ := exists_comp_eq_of_range_subset f.1 g.1 hsub
  exact ⟨⟨l, coversMarks_of_comp_of_exists_index hF' (hl ▸ g.2)⟩, FamClass.wide_ext hl⟩

namespace IsFusion

/-- A connected member lands in one image. -/
theorem exists_range_subset (hF' : IsFusion F') (G : X ⟶ Y) {i : Fin X.1} {j : Fin Y.1}
    (h : Fam.Hom.index G i = some j) [ConnectedSpace (X.2 i).surface] :
    ∃ (a : Fin X'.1) (ha : Fam.Hom.index F' a = some j),
      range (Surface.Hom.toContinuousMap (slot G h).1) ⊆
        range (Surface.Hom.toContinuousMap (slot F' ha).1) :=
  exists_range_subset_of_forall_mem G h F' fun x => by
    obtain ⟨a, ha, y, hy⟩ := hF'.exists_eq j (forget.map (slot G h) x)
    exact ⟨a, ha, y, hy⟩

/-- **Morphisms of connected members factor uniquely through a fusion.** -/
theorem existsUnique_comp_eq (hF' : IsFusion F') (G : X ⟶ Y)
    (hX : ∀ i, ConnectedSpace (X.2 i).surface) : ∃! l : X ⟶ X', l ≫ F' = G := by
  obtain ⟨l, hl⟩ := exists_comp_eq_of_range_subset F' G fun i j h => by
    have := hX i
    exact hF'.exists_range_subset G h
  exact ⟨l, hl, fun l' hl' => injective_postcomp hF'.exists_index (fun i => (hX i).toNonempty)
    (hl'.trans hl.symm)⟩

variable (hF' : IsFusion F') (hX : ∀ i, ConnectedSpace (X.2 i).surface)

end IsFusion

end FactorizationHomology.Bridge

end
