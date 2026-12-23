/-
Surfaces between circles given by labels, in the undotted category of the other part of the library.
-/
import Canon.Bridge.Proofs.BarNatan.CircleFlip
import Canon.Bridge.Proofs.BarNatan.SpannedCobordism
import Canon.Lemmas.BarNatan.NeckMove
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps

/-!
# Labelled surfaces

A labelling of the circles of the two ends, with a genus for every label, gives a morphism of
`UndottedCob ℤ 0`.  The surfaces of linked points are of this form, and the composites with the
cylinders along an injection of circles, the other circles bounding disks, only forget labels.

## Main definitions

* `BarNatan.labelledSurface`.

## Main results

* `BarNatan.pointSurface_eq_labelledSurface`, `BarNatan.pointSurface_eq_cupCylinders`,
  `BarNatan.pointSurface_eq_capCylinders`;
* `BarNatan.cupCylinders_comp`, `BarNatan.comp_capCylinders`;
* `BarNatan.cupCylinders_comp_handle_sub_tube_comp_capCylinders`: cylinders into two circles, a
  handle less a tube there and cylinders back make minus a flip.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Finset

namespace BarNatan

open Canon.BarNatan (Atom ComponentData UndottedCob)
open Canon.BarNatan.Cobordism (spanned LinkStep mem_linkClass)

variable {S T U : Canon.BarNatan.Smoothing 0} {L M : Type} [DecidableEq L] [DecidableEq M]

/-- The surface in which circles with one label bound one component, of the genus of the label. -/
noncomputable def labelledSurface (f : S.Circle ⊕ T.Circle → L) (γ : L → ℕ) :
    (⟨S⟩ : UndottedCob ℤ 0) ⟶ ⟨T⟩ :=
  eqToHom (congrArg UndottedCob.mk (otherSmoothing_circleLoops S).symm) ≫
    undottedMap (Cob3l.homMk (Cobordism.surf (O := circleLoops S) (O' := circleLoops T) f γ 0)) ≫
      eqToHom (congrArg UndottedCob.mk (otherSmoothing_circleLoops T))

/-- Labellings with the same classes and genera give one surface. -/
theorem labelledSurface_congr {f : S.Circle ⊕ T.Circle → L} {g : S.Circle ⊕ T.Circle → M}
    {γ : L → ℕ} {δ : M → ℕ} (h : ∀ x y, f x = f y ↔ g x = g y) (hg : ∀ x, γ (f x) = δ (g x)) :
    labelledSurface f γ = labelledSurface g δ :=
  congrArg (fun C => eqToHom _ ≫ undottedMap (Cob3l.homMk C) ≫ eqToHom _)
    (Cobordism.surf_ext (O := circleLoops S) (O' := circleLoops T) h hg rfl)

/-- The cylinders on all circles are the identity. -/
theorem labelledSurface_id (S : Canon.BarNatan.Smoothing 0) :
    labelledSurface (Sum.elim id id : S.Circle ⊕ S.Circle → S.Circle) (fun _ => 0) =
      𝟙 (⟨S⟩ : UndottedCob ℤ 0) := by
  unfold labelledSurface
  rw [← Cobordism.id_eq_surf (circleLoops S), Cob3l.homMk_id, undottedMap_id, Category.id_comp,
    eqToHom_trans, eqToHom_refl]

/-- The flip of one circle. -/
theorem flipCircles_singleton (S : Canon.BarNatan.Smoothing 0) (C : S.Circle) :
    flipCircles S {C} = 𝟙 (⟨S⟩ : UndottedCob ℤ 0) -
      labelledSurface (Cobordism.flipLabel (circleLoops S) C)
        (Sum.elim (fun _ => 0) fun _ => 1) := by
  have h : flipSet (circleLoops S) {C} = flipLoop (circleLoops S) C := by
    rw [← insert_empty, flipSet_insert (Finset.notMem_empty C), flipSet_empty, Category.comp_id]
  rw [flipCircles, h, flipLoop, show undottedMap (𝟙 (Cob3l.of (circleLoops S)) -
      Cob3l.homMk (Cobordism.flipCut (circleLoops S) C)) = 𝟙 _ - undottedMap (Cob3l.homMk _) from
    toUndotted.map_sub.trans (congrArg (· - _) (undottedMap_id _)),
    Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, eqToHom_trans, eqToHom_refl]
  rfl

/-- Composites of labelled surfaces. -/
theorem labelledSurface_comp_eq {Q : Type} [DecidableEq Q] {f : S.Circle ⊕ T.Circle → L}
    {γ : L → ℕ} {g : T.Circle ⊕ U.Circle → M} {δ : M → ℕ} {h : S.Circle ⊕ U.Circle → Q} {η : Q → ℕ}
    (hc : (Cobordism.surf (O := circleLoops S) (O' := circleLoops T) f γ 0).comp
        (Cobordism.surf (O' := circleLoops U) g δ 0) = Cobordism.surf h η 0) :
    labelledSurface f γ ≫ labelledSurface g δ = labelledSurface h η := by
  unfold labelledSurface
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (undottedMap _) (undottedMap _) (eqToHom _), ← undottedMap_comp,
    Cob3l.homMk_comp, hc]

/-- **Cylinders back and disks**: forget the circles off the range of a map. -/
theorem comp_capCylinders (f : S.Circle ⊕ T.Circle → L) (γ : L → ℕ) (e : U.Circle → T.Circle)
    (h : ∀ y, ∃ x, f (Sum.map id e x) = f (Sum.inr y)) :
    labelledSurface f γ ≫ labelledSurface (Sum.elim id e) (fun _ => 0) =
      labelledSurface (f ∘ Sum.map id e) γ := by
  refine labelledSurface_comp_eq ((Cobordism.surf_comp (μ := id) (ν := fun b => f (Sum.inr b)) γ
    (fun _ => rfl) (fun u => ?_) (fun u u' e' => ?_) fun q hq => ?_).trans ?_)
  · by_cases hu : ∃ y, f (Sum.inr y) = f u
    · exact .inl hu
    · exact .inr ⟨fun u' e' => e', fun u' e' => hu ⟨_, e'⟩⟩
  · set C := Cobordism.surf (O := circleLoops S) (O' := circleLoops T) f γ 0
    set C' := Cobordism.surf (O := circleLoops T) (O' := circleLoops U) (Sum.elim id e)
      (fun _ => 0) 0
    have mid : ∀ v : T.Circle ⊕ U.Circle, (C.glue C').r
        (Cobordism.upPort (circleLoops S) (Sum.inr v))
        (Cobordism.lowPort (circleLoops U) (Sum.inr (Sum.inr (Sum.elim id e v)))) := fun v =>
      C.glue_upPort C' (q := Sum.inr (Sum.inl (Sum.elim id e v))) rfl
    exact (C.glue C').trans (mid u) ((C.glue C').trans
      (C.glue_lowPort C' (p := Sum.inr (Sum.inr (Sum.elim id e u)))
        (q := Sum.inr (Sum.inr (Sum.elim id e u'))) e') ((C.glue C').symm (mid u')))
  · have hq' : ∃ u, f u = q := hq.elim id fun ⟨u, hu⟩ => ⟨_, hu⟩
    have hs : ∑ a ∈ (univ.image f).filter (fun a => a = q), (1 - (γ a : ℤ)) = 1 - (γ q : ℤ) :=
      Finset.sum_eq_single_of_mem q (mem_filter.2 ⟨mem_image.2
        (hq'.imp fun u hu => ⟨mem_univ _, hu⟩), rfl⟩) fun a ha hne => absurd (mem_filter.1 ha).2 hne
    simp only [id]
    rw [hs, Finset.image_univ_of_surjective (f := (Sum.elim id e : T.Circle ⊕ U.Circle → T.Circle))
        fun b => ⟨.inl b, rfl⟩]
    simp
  · have : ((univ.image fun y => id (f (Sum.inr y))).filter fun q => ∀ x,
        Cobordism.compLabel (O := circleLoops S) (O' := circleLoops T) (O'' := circleLoops U) f
          (Sum.elim id e) id (fun b => f (Sum.inr b)) x ≠ q) =
          (∅ : Finset L) := by
      refine filter_eq_empty_iff.2 fun q hq hall => ?_
      obtain ⟨y, -, rfl⟩ := mem_image.1 hq
      obtain ⟨x | x, hx⟩ := h y <;> [exact hall (Sum.inl x) hx; exact hall (Sum.inr x) hx]
    simp only [this, Finset.empty_val, Multiset.map_zero, add_zero]
    refine Cobordism.surf_ext (fun x y => ?_) (fun x => ?_) rfl <;> rcases x with x | x <;>
      try rcases y with y | y
    all_goals rfl

/-- **Disks and cylinders**: forget the circles off the range of a map. -/
theorem cupCylinders_comp (g : T.Circle ⊕ U.Circle → M) (δ : M → ℕ) (e : S.Circle → T.Circle)
    (h : ∀ y, ∃ x, g (Sum.map e id x) = g (Sum.inl y)) :
    labelledSurface (Sum.elim e id) (fun _ => 0) ≫ labelledSurface g δ =
      labelledSurface (g ∘ Sum.map e id) δ := by
  refine labelledSurface_comp_eq ((Cobordism.surf_comp (μ := fun b => g (Sum.inl b)) (ν := id) δ
    (fun _ => rfl) (fun u => .inl ?_) (fun u u' e' => ?_) fun q hq => ?_).trans ?_)
  · exact ⟨Sum.elim e id u, rfl⟩
  · exact Cobordism.glue_upPort _ _ (q := Sum.inr u') e'
  · have hq' : ∃ u, g u = q := hq.elim (fun ⟨u, hu⟩ => ⟨_, hu⟩) id
    have hs : ∑ a ∈ (univ.image g).filter (fun a => a = q), (1 - (δ a : ℤ)) = 1 - (δ q : ℤ) :=
      Finset.sum_eq_single_of_mem q (mem_filter.2 ⟨mem_image.2
        (hq'.imp fun u hu => ⟨mem_univ _, hu⟩), rfl⟩) fun a ha hne => absurd (mem_filter.1 ha).2 hne
    simp only [id]
    rw [hs, Finset.image_univ_of_surjective (f := (Sum.elim e id : S.Circle ⊕ T.Circle → T.Circle))
        fun b => ⟨.inr b, rfl⟩]
    simp
  · have : ((univ.image fun y => g (Sum.inl (id y))).filter fun q => ∀ x,
        Cobordism.compLabel (O := circleLoops S) (O' := circleLoops T) (O'' := circleLoops U)
          (Sum.elim e id) g (fun b => g (Sum.inl b)) id x ≠ q) =
          (∅ : Finset M) := by
      refine filter_eq_empty_iff.2 fun q hq hall => ?_
      obtain ⟨y, -, rfl⟩ := mem_image.1 hq
      obtain ⟨x | x, hx⟩ := h y <;> [exact hall (Sum.inl x) hx; exact hall (Sum.inr x) hx]
    simp only [Sum.elim_inr, id] at this ⊢
    simp only [this, Finset.empty_val, Multiset.map_zero, add_zero]
    refine Cobordism.surf_ext (fun x y => ?_) (fun x => ?_) rfl <;> rcases x with x | x <;>
      try rcases y with y | y
    all_goals rfl

/-- Two cylinders joined by a tube. -/
def joinCircles (b a : T.Circle) : T.Circle ⊕ T.Circle → T.Circle :=
  fun x => if Sum.elim id id x = a then b else Sum.elim id id x

/-- **Cylinders into two circles, a handle less a tube there, cylinders back** make minus the
flip: the injections of circles agree off `K`, where one goes to `a`, the other to `b`. -/
theorem cupCylinders_comp_handle_sub_tube_comp_capCylinders (eN eM : S.Circle → T.Circle)
    (hN : Function.Injective eN) (hM : Function.Injective eM) (K : S.Circle)
    (hoff : ∀ C, C ≠ K → eN C = eM C) (hne : eN K ≠ eM K) (hb : ∀ C, eN C ≠ eM K)
    (hcover : ∀ y, (∃ C, eN C = y) ∨ y = eM K) :
    labelledSurface (Sum.elim eN id) (fun _ => 0) ≫
        (labelledSurface (Sum.elim id id : T.Circle ⊕ T.Circle → T.Circle)
            (fun y => if y = eM K then 1 else 0) -
          labelledSurface (joinCircles (eM K) (eN K)) fun _ => 0) ≫
        labelledSurface (Sum.elim id eM) (fun _ => 0) = -flipCircles S {K} := by
  have hmem : ∀ y, ∃ x, Sum.elim eN eM x = y := fun y =>
    (hcover y).elim (fun ⟨C, hC⟩ => ⟨.inl C, hC⟩) fun e => ⟨.inr K, e.symm⟩
  rw [← Category.assoc, Preadditive.comp_sub, cupCylinders_comp _ _ eN fun y => ⟨.inr y, rfl⟩,
    cupCylinders_comp _ _ eN fun y => ⟨.inr y, rfl⟩, Preadditive.sub_comp,
    comp_capCylinders _ _ eM fun y => ?_, comp_capCylinders _ _ eM fun y => ?_]
  rotate_left
  · obtain ⟨x | x, hx⟩ := hmem y
    exacts [⟨.inl x, congrArg (fun z => if z = eN K then eM K else z) hx⟩,
      ⟨.inr x, congrArg (fun z => if z = eN K then eM K else z) hx⟩]
  · obtain ⟨x | x, hx⟩ := hmem y
    exacts [⟨.inl x, hx⟩, ⟨.inr x, hx⟩]
  rw [flipCircles_singleton, neg_sub]
  congr 1
  · refine labelledSurface_congr (fun x y => ?_) fun x => ?_
    · have key : ∀ C, eM C = eM K ↔ C = K := fun C => hM.eq_iff
      rcases x with x | x <;> rcases y with y | y <;>
        simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id,
          Cobordism.flipLabel]
      · exact hN.eq_iff.trans Sum.inl_injective.eq_iff.symm
      · by_cases hy : y = K
        · simp [hy, hb]
        · simp [hy, ← hoff y hy, hN.eq_iff]
      · by_cases hx : x = K
        · simp [hx, Ne.symm (hb y)]
        · simp [hx, ← hoff x hx, hN.eq_iff]
      · by_cases hx : x = K <;> by_cases hy : y = K <;> simp [hx, hy, hM.eq_iff, Ne.symm]
    · rcases x with x | x
      · simp [hb, Cobordism.flipLabel]
      · by_cases hx : x = K <;> simp [hx, Cobordism.flipLabel, hM.eq_iff]
  · rw [← labelledSurface_id]
    refine labelledSurface_congr (fun x y => ?_) fun _ => rfl
    have key : ∀ x : S.Circle ⊕ S.Circle,
        joinCircles (eM K) (eN K) (Sum.map eN id (Sum.map id eM x)) = eM (Sum.elim id id x) := by
      have hMK : ∀ C, eM C ≠ eN K := fun C e => by
        by_cases hC : C = K
        · exact hne (hC ▸ e).symm
        · exact hC (hN ((hoff C hC).trans e))
      rintro (C | C) <;> simp only [joinCircles, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
        Sum.elim_inr, id]
      · by_cases hC : C = K
        · simp [hC]
        · rw [if_neg fun e => hC (hN e), hoff C hC]
      · rw [if_neg (hMK C)]
    have hk : ∀ x, (joinCircles (eM K) (eN K) ∘ Sum.map eN id ∘ Sum.map id eM) x =
        eM (Sum.elim id id x) := by
      rintro (C | C) <;> exact key _
    simp only [Function.comp_assoc] at hk ⊢
    rw [hk, hk, hM.eq_iff]

/-- A surface spanned by links is labelled by a labelling that separates its components. -/
theorem spanned_eq_labelledSurface (R : S.Circle → T.Circle → Prop) (w : T.Circle → ℕ)
    (f : S.Circle ⊕ T.Circle → L) (γ : L → ℕ) (hR : ∀ C C', R C C' → f (.inl C) = f (.inr C'))
    (hgen : ∀ x y, f x = f y → Relation.EqvGen
      (fun a b => ∃ C C', a = Sum.inl C ∧ b = Sum.inr C' ∧ R C C') x y)
    (hγ : ∀ x, γ (f x) = ∑ C' ∈ univ.filter (fun C' => f (.inr C') = f x), w C') :
    UndottedCob.ofCobordism (X := ⟨S⟩) (Y := ⟨T⟩)
        (spanned R (Sum.elim (fun _ => 0) (Sum.elim w fun _ => 0)))
        (Canon.BarNatan.Cobordism.isUndotted_spanned _ _) = labelledSurface f γ := by
  classical
  unfold labelledSurface
  obtain ⟨A, N⟩ := S
  obtain rfl : N = (Canon.BarNatan.Smoothing.ofCircles A).matching :=
    OrientedTangleDiagram.matching_eq ⟨A, N⟩ (.ofCircles A)
  obtain ⟨A', N'⟩ := T
  obtain rfl : N' = (Canon.BarNatan.Smoothing.ofCircles A').matching :=
    OrientedTangleDiagram.matching_eq ⟨A', N'⟩ (.ofCircles A')
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Subtype.ext (Eq.trans (congrArg (Canon.BarNatan.localClass _)
    (Canon.BarNatan.Cobordism.ext ?_)) (toUndotted_map_homMk (O := circleLoops (.ofCircles A))
      (O' := circleLoops (.ofCircles A')) (Cobordism.surf f γ 0)).symm)
  let g : Atom (Canon.BarNatan.Smoothing.ofCircles A) (.ofCircles A') → L :=
    Sum.elim (fun C => f (.inl C)) (Sum.elim (fun C => f (.inr C)) fun i => i.elim0)
  have hrel : ∀ a b, g a = g b ↔ Relation.EqvGen
      (LinkStep (S := .ofCircles A) (T := .ofCircles A') R) a b := by
    refine fun a b => ⟨fun e => ?_, fun e => ?_⟩
    · have key : ∀ x y,
          Relation.EqvGen (fun a b => ∃ C C', a = Sum.inl C ∧ b = Sum.inr C' ∧ R C C') x y →
          Relation.EqvGen (LinkStep (S := .ofCircles A) (T := .ofCircles A') R)
            (Sum.map id Sum.inl x) (Sum.map id Sum.inl y) := by
        intro x y h
        induction h with
        | rel a b h => obtain ⟨C, C', rfl, rfl, h⟩ := h; exact .rel _ _ ⟨C, C', rfl, rfl, h⟩
        | refl => exact .refl _
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
      rcases a with a | a | i <;> rcases b with b | b | j <;>
        first | exact i.elim0 | exact j.elim0 | exact key _ _ (hgen _ _ e)
    · induction e with
      | rel a b h => obtain ⟨C, C', rfl, rfl, h⟩ := h; exact hR C C' h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i j => exact i.trans j
  refine (spanned_components_eq (O := circleLoops (.ofCircles A))
    (O' := circleLoops (.ofCircles A')) (ε := Equiv.refl _) (ε' := Equiv.refl _)
    (Cobordism.surf f γ 0) rfl (fun x y => ?_) fun x => ?_).trans ?_
  · rcases x with i | x
    · exact i.elim0
    rcases y with i | y
    · exact i.elim0
    refine Iff.trans ?_ (hrel _ _)
    rcases x with x | x <;> rcases y with y | y <;> exact Iff.rfl
  · rcases x with i | x
    · exact i.elim0
    refine (hγ x).trans ?_
    refine Finset.sum_bij_ne_zero (fun C' _ _ => Sum.inr (Sum.inl C')) ?_ ?_ ?_ (fun _ _ _ => rfl)
    · intro C' h _
      refine (mem_linkClass _).2 ((hrel _ _).1 ?_)
      rcases x with x | x <;> exact (mem_filter.1 h).2.symm
    · exact fun _ _ _ _ _ _ e => Sum.inl_injective (Sum.inr_injective e)
    · rintro (C | C | i) h hne
      · exact absurd rfl hne
      · refine ⟨C, mem_filter.2 ⟨mem_univ _, ?_⟩, hne, rfl⟩
        have := (hrel _ _).2 ((mem_linkClass _).1 h)
        rcases x with x | x <;> exact this.symm
      · exact i.elim0
  · refine (Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id _)
    have : (Canon.BarNatan.atomMap (S' := otherSmoothing (circleLoops (.ofCircles A)))
        (T' := otherSmoothing (circleLoops (.ofCircles A'))) (S := .ofCircles A)
        (T := .ofCircles A')
        (Equiv.refl A) (Equiv.refl A') id) = id :=
      funext fun a => by rcases a with a | a | a <;> rfl
    exact ComponentData.ext ((congrArg (p.boundary.image ·) this).trans image_id) rfl rfl

section PointSurface

open Canon.LinkHomology Canon.UnorientedVirtualTangleDiagram

variable {D D' : Canon.LinkDiagram}
  (hD : (Canon.VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (Canon.VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

/-- A surface of linked points is labelled by a labelling that separates its components, the
genera counting the handles. -/
theorem pointSurface_eq_labelledSurface {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)}
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D'.toUnorientedDiagram))
    (f : (stateSmoothing hD B).Circle ⊕ (stateSmoothing hD' B').Circle → L) (γ : L → ℕ)
    (hR : ∀ p q, R p q → f (.inl (closedCircleOf hD B p)) = f (.inr (closedCircleOf hD' B' q)))
    (hgen : ∀ x y, f x = f y → Relation.EqvGen (fun a b => ∃ p q, R p q ∧
      a = Sum.inl (closedCircleOf hD B p) ∧ b = Sum.inr (closedCircleOf hD' B' q)) x y)
    (hγ : ∀ x, γ (f x) = (H.filter fun q => f (.inr (closedCircleOf hD' B' q)) = f x).card) :
    pointSurface ℤ hD hD' B B' R H = labelledSurface f γ := by
  classical
  refine spanned_eq_labelledSurface _ _ f γ ?_ (fun x y e => ?_) fun x => (hγ x).trans ?_
  · rintro _ _ ⟨p, q, h, rfl, rfl⟩
    exact hR p q h
  · have key : ∀ a b, Relation.EqvGen (fun a b => ∃ p q, R p q ∧
        a = Sum.inl (closedCircleOf hD B p) ∧ b = Sum.inr (closedCircleOf hD' B' q)) a b →
        Relation.EqvGen (fun a b => ∃ C C', a = Sum.inl C ∧ b = Sum.inr C' ∧
          ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C') a b := by
      intro a b h
      induction h with
      | rel a b h =>
        obtain ⟨p, q, h, rfl, rfl⟩ := h
        exact .rel _ _ ⟨_, _, rfl, rfl, p, q, h, rfl, rfl⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
    exact key _ _ (hgen x y e)
  · refine (Finset.card_eq_sum_card_fiberwise (f := closedCircleOf hD' B')
      (t := univ.filter fun C' => f (.inr C') = f x) fun q hq =>
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2⟩).trans
          (Finset.sum_congr rfl fun C' hC' => ?_)
    refine congrArg card ?_
    ext q
    simp only [mem_filter] at hC' ⊢
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hC'.2⟩, h.2⟩⟩

/-- Points linked to their images are cylinders and disks. -/
theorem pointSurface_eq_cupCylinders {B : Finset (Fin D.numCrossings)}
    {A : Finset (Fin D'.numCrossings)}
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (e : (stateSmoothing hD B).Circle → (stateSmoothing hD' A).Circle)
    (he : ∀ p, e (closedCircleOf hD B p) = closedCircleOf hD' A (φ p)) :
    pointSurface ℤ hD hD' B A (fun p q => q = φ p) =
      labelledSurface (Sum.elim e id) fun _ => 0 := by
  refine pointSurface_eq_labelledSurface hD hD' _ ∅ _ _ (fun p q h => h ▸ he p) ?_ (fun _ => rfl)
  have hlink : ∀ C, Relation.EqvGen (fun a b => ∃ p q, q = φ p ∧
      a = Sum.inl (closedCircleOf hD B p) ∧ b = Sum.inr (closedCircleOf hD' A q))
      (.inl C) (.inr (e C)) := fun C => by
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact .rel _ _ ⟨p, _, rfl, rfl, congrArg Sum.inr (he p)⟩
  rintro (x | x) (y | y) h <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at h
  · exact .trans _ _ _ (hlink x) (h ▸ .symm _ _ (hlink y))
  · exact h ▸ hlink x
  · exact h ▸ .symm _ _ (hlink y)
  · exact h ▸ .refl _

/-- The same surfaces turned over. -/
theorem pointSurface_eq_capCylinders {B : Finset (Fin D.numCrossings)}
    {A : Finset (Fin D'.numCrossings)}
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (e : (stateSmoothing hD B).Circle → (stateSmoothing hD' A).Circle)
    (he : ∀ p, e (closedCircleOf hD B p) = closedCircleOf hD' A (φ p)) :
    pointSurface ℤ hD' hD A B (fun q p => q = φ p) =
      labelledSurface (Sum.elim id e) fun _ => 0 := by
  refine pointSurface_eq_labelledSurface hD' hD _ ∅ _ _ (fun q p h => h ▸ (he p).symm) ?_
    (fun _ => rfl)
  have hlink : ∀ C, Relation.EqvGen (fun a b => ∃ q p, q = φ p ∧
      a = Sum.inl (closedCircleOf hD' A q) ∧ b = Sum.inr (closedCircleOf hD B p))
      (.inl (e C)) (.inr C) := fun C => by
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact .rel _ _ ⟨_, p, rfl, congrArg Sum.inl (he p), rfl⟩
  rintro (x | x) (y | y) h <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at h
  · exact h ▸ .refl _
  · exact h ▸ hlink y
  · exact h ▸ .symm _ _ (hlink x)
  · exact .trans _ _ _ (.symm _ _ (hlink x)) (h ▸ hlink y)

/-- A handle on the cylinders of a state, by labels. -/
theorem pointSurface_handle_eq_labelledSurface (B : Finset (Fin D.numCrossings))
    (x : MarkedPoint D.toUnorientedDiagram) :
    pointSurface ℤ hD hD B B Eq {x} =
      labelledSurface (Sum.elim id id) fun C => if C = closedCircleOf hD B x then 1 else 0 := by
  classical
  refine pointSurface_eq_labelledSurface hD hD Eq _ _ _
    (fun p q h => congrArg (closedCircleOf hD B) h)
    ?_ fun y => ?_
  · have hlink : ∀ C, Relation.EqvGen (fun a b => ∃ p q, p = q ∧
        a = Sum.inl (closedCircleOf hD B p) ∧ b = Sum.inr (closedCircleOf hD B q))
        (.inl C) (.inr C) := fun C => by
      obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
      exact .rel _ _ ⟨p, p, rfl, rfl, rfl⟩
    rintro (u | u) (v | v) h <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at h <;> subst h
    exacts [.refl _, hlink u, .symm _ _ (hlink u), .refl _]
  · rw [Finset.filter_singleton]
    simp only [Sum.elim_inr, id, eq_comm (a := closedCircleOf hD B x)]
    split_ifs <;> rfl

/-- A tube on the cylinders of a state, by labels. -/
theorem pointSurface_tube_eq_labelledSurface (B : Finset (Fin D.numCrossings))
    (x y : MarkedPoint D.toUnorientedDiagram) :
    pointSurface ℤ hD hD B B (fun p q => p = q ∨ (p = x ∧ q = y)) =
      labelledSurface (joinCircles (closedCircleOf hD B x) (closedCircleOf hD B y)) fun _ => 0 := by
  classical
  refine pointSurface_eq_labelledSurface hD hD _ ∅ _ _ (fun p q h => ?_) ?_ fun _ => rfl
  · rcases h with rfl | ⟨rfl, rfl⟩
    · rfl
    · simp only [joinCircles, Sum.elim_inl, Sum.elim_inr, id]
      split_ifs <;> simp_all
  · set b := closedCircleOf hD B x with hb
    set a := closedCircleOf hD B y with ha
    let E := Relation.EqvGen (fun u v => ∃ p q, (p = q ∨ (p = x ∧ q = y)) ∧
        u = Sum.inl (closedCircleOf hD B p) ∧ v = Sum.inr (closedCircleOf hD B q))
    have hlink : ∀ C, E (.inl C) (.inr C) := fun C => by
      obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
      exact .rel _ _ ⟨p, p, .inl rfl, rfl, rfl⟩
    have hba : E (.inl b) (.inl a) := .trans _ _ _
      (.rel _ _ ⟨x, y, .inr ⟨rfl, rfl⟩, rfl, rfl⟩) (.symm _ _ (hlink a))
    have hup : ∀ u, E u (.inl (joinCircles b a u)) := by
      rintro (u | u) <;> simp only [joinCircles, Sum.elim_inl, Sum.elim_inr, id] <;>
        split_ifs with h
      · subst h; exact .symm _ _ hba
      · exact .refl _
      · subst h; exact .trans _ _ _ (.symm _ _ (hlink a)) (.symm _ _ hba)
      · exact .symm _ _ (hlink u)
    intro u v h
    exact .trans _ _ _ (hup u) (h ▸ .symm _ _ (hup v))

end PointSurface

end BarNatan
