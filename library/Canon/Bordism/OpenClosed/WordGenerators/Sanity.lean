/-
Tests for the generating morphisms of 2Cob^ext.
-/
import Canon.Bordism.OpenClosed.WordGenerators
import Canon.Bordism.OpenClosed.Generators.Sanity
import Canon.Bordism.OpenClosed.InducedMaps
import Canon.Lemmas.OpenClosedBordism.GlueEuler
import Canon.Lemmas.OpenClosedBordism.GluingComponents
import Canon.Lemmas.OpenClosedBordism.HeightCriticalPoints
import Canon.Lemmas.OpenClosedBordism.MergeFreeArcs
import Canon.Lemmas.OpenClosedTFT.GeneratorValues
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Canon.Lemmas.OpenClosedTFT.ZigZag
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the generating morphisms

Each generator with two non-empty ends is not a composite through the empty sequence, each
with one end has only connected representatives, every generator read on the one-manifolds
themselves has only its own surface, and closing up a disc or a half disc gives a
morphism which is not an identity.

Moved to the circle and the interval, each generator is the cobordism of the same name: it has
the Euler characteristic of a planar surface without holes, and the merging and the splitting
strip keep the order of their intervals. The generators satisfy the relations of a knowledgeable
Frobenius algebra, the pairing and the copairing of intervals satisfy the zig-zag identities,
while a window or a change of order changes them. The half disc, the merging strip, the zipper and
their reverses have height functions with exactly one critical point; zipper and cozipper
compose to a cylinder with one hole, and in the other order to an annulus between two intervals.
-/

noncomputable section

namespace OpenClosedWord.GeneratorsSanity

open CategoryTheory MonoidalCategory OpenClosedBordism OpenClosedBordism.GeneratorsSanity
open Set Function

variable {A B X Y Z : CompactOrientedCurve}

theorem not_preconnected_glue_empty (U : OpenClosedBordism X CompactOrientedCurve.empty)
    (V : OpenClosedBordism CompactOrientedCurve.empty Z) [Nonempty U.carrier]
    [Nonempty V.carrier] : ¬ PreconnectedSpace (glue U V).carrier := by
  intro h
  have hcl : Continuous (glueInl U V) := GluedSpace.continuous_inl
  have hcr : Continuous (glueInr U V) := GluedSpace.continuous_inr
  have hd : Disjoint (range (glueInl U V)) (range (glueInr U V)) :=
    disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ =>
      isEmptyElim ((glueInl_eq_glueInr_iff U V a b).1 (ha.trans hb.symm)).choose
  have hc : IsCompl (range (glueInl U V)) (range (glueInr U V)) :=
    ⟨hd, codisjoint_iff.2 (range_glueInl_union U V)⟩
  have hl : IsClosed (range (glueInl U V)) :=
    (isCompact_range hcl).isClosed
  have hr : IsClosed (range (glueInr U V)) :=
    (isCompact_range hcr).isClosed
  have ho : IsOpen (range (glueInl U V)) := by
    rw [← hc.symm.compl_eq]
    exact hr.isOpen_compl
  rcases (isClopen_iff (α := (glue U V).carrier)).1 ⟨hl, ho⟩ with h0 | h0
  · exact (range_nonempty _).ne_empty h0
  · obtain ⟨b⟩ := ‹Nonempty V.carrier›
    exact disjoint_left.1 hd (h0.symm.subset (mem_univ _)) ⟨b, rfl⟩

theorem ne_comp_of_preconnected {W : OpenClosedBordism X Y} [PreconnectedSpace W.carrier]
    (hX : Nonempty X.carrier) (hY : Nonempty Y.carrier)
    (f : X ⟶ CompactOrientedCurve.empty) (g : CompactOrientedCurve.empty ⟶ Y) :
    Hom.mk W ≠ f ≫ g := by
  intro h
  obtain ⟨U, rfl⟩ := Hom.exists_rep f
  obtain ⟨V, rfl⟩ := Hom.exists_rep g
  obtain ⟨x⟩ := hX
  obtain ⟨y⟩ := hY
  have : Nonempty U.carrier := ⟨U.inEnd x⟩
  have : Nonempty V.carrier := ⟨V.outEnd y⟩
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 (h.trans (Hom.mk_comp_mk (isGluing_glue U V)))
  exact not_preconnected_glue_empty U V
    (ψ.toHomeomorph.surjective.denseRange.preconnectedSpace ψ.toHomeomorph.continuous)

theorem ne_comp_of_iso {W : OpenClosedBordism X Y} [PreconnectedSpace W.carrier]
    (hX : Nonempty X.carrier) (hY : Nonempty Y.carrier)
    (a : A ⟶ X) (a' : X ⟶ A) (ha : a' ≫ a = 𝟙 X)
    (b : Y ⟶ B) (b' : B ⟶ Y) (hb : b ≫ b' = 𝟙 Y)
    (F : A ⟶ CompactOrientedCurve.empty) (G : CompactOrientedCurve.empty ⟶ B) :
    a ≫ Hom.mk W ≫ b ≠ F ≫ G := by
  intro e
  refine ne_comp_of_preconnected (W := W) hX hY (a' ≫ F) (G ≫ b') ?_
  calc Hom.mk W = (a' ≫ a) ≫ Hom.mk W ≫ b ≫ b' := by
        rw [ha, hb, Category.id_comp]
        exact (Hom.comp_id (Hom.mk W)).symm
    _ = a' ≫ (a ≫ Hom.mk W ≫ b) ≫ b' := by simp only [Category.assoc]
    _ = (a' ≫ F) ≫ G ≫ b' := by rw [e]; simp only [Category.assoc]

theorem ne_comp_of_conj {W : OpenClosedBordism X Y} [PreconnectedSpace W.carrier]
    (hX : Nonempty X.carrier) (hY : Nonempty Y.carrier) {v w : OpenClosedWord}
    (a : v.toCurve ⟶ X) (a' : X ⟶ v.toCurve) (ha : a' ≫ a = 𝟙 X)
    (b : Y ⟶ w.toCurve) (b' : w.toCurve ⟶ Y) (hb : b ≫ b' = 𝟙 Y)
    {h : v ⟶ w} (hh : forget.map h = a ≫ Hom.mk W ≫ b) (f : v ⟶ 𝟙_ OpenClosedWord)
    (g : 𝟙_ OpenClosedWord ⟶ w) : h ≠ f ≫ g := fun e =>
  ne_comp_of_iso hX hY a a' ha b b' hb (forget.map f) (forget.map g)
    (hh.symm.trans ((congrArg forget.map e).trans (forget.map_comp f g)))

theorem nonempty_sum_left (h : Nonempty A.carrier) : Nonempty (A.sum B).carrier :=
  h.map Sum.inl

theorem pantsHom_ne_comp (f : circle ⊗ circle ⟶ 𝟙_ OpenClosedWord)
    (g : 𝟙_ OpenClosedWord ⟶ circle) : pantsHom ≠ f ≫ g := by
  have := connected_pants
  exact ne_comp_of_conj (nonempty_sum_left exists_circle_point) exists_circle_point
    ((tensorIso circle circle).inv ≫ (circleIso.hom ⊗ₘ circleIso.hom))
    ((circleIso.inv ⊗ₘ circleIso.inv) ≫ (tensorIso circle circle).hom)
    (by
      rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
        id_tensorHom_id]
      rfl)
    circleIso.inv circleIso.hom circleIso.inv_hom_id
    ((fullyFaithfulForget.map_preimage _).trans (Category.assoc _ _ _).symm) f g

theorem mergeHom_ne_comp (f : interval ⊗ interval ⟶ 𝟙_ OpenClosedWord)
    (g : 𝟙_ OpenClosedWord ⟶ interval) : mergeHom ≠ f ≫ g := by
  have := connected_merge
  exact ne_comp_of_conj (nonempty_sum_left exists_interval_point) exists_interval_point
    ((tensorIso interval interval).inv ≫ (intervalIso.hom ⊗ₘ intervalIso.hom))
    ((intervalIso.inv ⊗ₘ intervalIso.inv) ≫ (tensorIso interval interval).hom)
    (by
      rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
        id_tensorHom_id]
      rfl)
    intervalIso.inv intervalIso.hom intervalIso.inv_hom_id
    ((fullyFaithfulForget.map_preimage _).trans (Category.assoc _ _ _).symm) f g

theorem copantsHom_ne_comp (f : circle ⟶ 𝟙_ OpenClosedWord)
    (g : 𝟙_ OpenClosedWord ⟶ circle ⊗ circle) : copantsHom ≠ f ≫ g := by
  have := connected_copants
  exact ne_comp_of_conj exists_circle_point (nonempty_sum_left exists_circle_point)
    circleIso.hom circleIso.inv circleIso.inv_hom_id
    ((circleIso.inv ⊗ₘ circleIso.inv) ≫ (tensorIso circle circle).hom)
    ((tensorIso circle circle).inv ≫ (circleIso.hom ⊗ₘ circleIso.hom))
    (by
      rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
        id_tensorHom_id]
      rfl)
    (fullyFaithfulForget.map_preimage _) f g

theorem splitHom_ne_comp (f : interval ⟶ 𝟙_ OpenClosedWord)
    (g : 𝟙_ OpenClosedWord ⟶ interval ⊗ interval) : splitHom ≠ f ≫ g := by
  have := connected_split
  exact ne_comp_of_conj exists_interval_point (nonempty_sum_left exists_interval_point)
    intervalIso.hom intervalIso.inv intervalIso.inv_hom_id
    ((intervalIso.inv ⊗ₘ intervalIso.inv) ≫ (tensorIso interval interval).hom)
    ((tensorIso interval interval).inv ≫ (intervalIso.hom ⊗ₘ intervalIso.hom))
    (by
      rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
        id_tensorHom_id]
      rfl)
    (fullyFaithfulForget.map_preimage _) f g

theorem zipperHom_ne_comp (f : circle ⟶ 𝟙_ OpenClosedWord)
    (g : 𝟙_ OpenClosedWord ⟶ interval) : zipperHom ≠ f ≫ g := by
  have := connected_zipper
  exact ne_comp_of_conj exists_circle_point exists_interval_point
    circleIso.hom circleIso.inv circleIso.inv_hom_id
    intervalIso.inv intervalIso.hom intervalIso.inv_hom_id
    (fullyFaithfulForget.map_preimage _) f g

theorem cozipperHom_ne_comp (f : interval ⟶ 𝟙_ OpenClosedWord)
    (g : 𝟙_ OpenClosedWord ⟶ circle) : cozipperHom ≠ f ≫ g := by
  have := connected_cozipper
  exact ne_comp_of_conj exists_interval_point exists_circle_point
    intervalIso.hom intervalIso.inv intervalIso.inv_hom_id
    circleIso.inv circleIso.hom circleIso.inv_hom_id
    (fullyFaithfulForget.map_preimage _) f g

theorem map_discHom : forget.map discHom = Hom.mk disc ≫ circleIso.inv :=
  fullyFaithfulForget.map_preimage _

theorem map_capHom : forget.map capHom = circleIso.hom ≫ Hom.mk cap :=
  fullyFaithfulForget.map_preimage _

theorem map_halfDiscHom : forget.map halfDiscHom = Hom.mk halfDisc ≫ intervalIso.inv :=
  fullyFaithfulForget.map_preimage _

theorem map_halfDiscCapHom : forget.map halfDiscCapHom = intervalIso.hom ≫ Hom.mk halfDiscCap :=
  fullyFaithfulForget.map_preimage _

theorem preconnected_of_mk_eq {W W' : OpenClosedBordism X Y} [PreconnectedSpace W.carrier]
    (h : Hom.mk W = Hom.mk W') : PreconnectedSpace W'.carrier := by
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 h
  exact ψ.toHomeomorph.surjective.denseRange.preconnectedSpace ψ.toHomeomorph.continuous

theorem discHom_rep {W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.circle}
    (h : Hom.mk W = forget.map discHom ≫ circleIso.hom) : W.Equiv disc := by
  rw [map_discHom] at h
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact Hom.mk_eq_mk_iff.1 h

theorem capHom_rep {W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.empty}
    (h : Hom.mk W = circleIso.inv ≫ forget.map capHom) : W.Equiv cap := by
  rw [map_capHom] at h
  erw [Iso.inv_hom_id_assoc] at h
  exact Hom.mk_eq_mk_iff.1 h

theorem halfDiscHom_rep
    {W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.interval}
    (h : Hom.mk W = forget.map halfDiscHom ≫ intervalIso.hom) : W.Equiv halfDisc := by
  rw [map_halfDiscHom] at h
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact Hom.mk_eq_mk_iff.1 h

theorem halfDiscCapHom_rep
    {W : OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.empty}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map halfDiscCapHom) : W.Equiv halfDiscCap := by
  rw [map_halfDiscCapHom] at h
  erw [Iso.inv_hom_id_assoc] at h
  exact Hom.mk_eq_mk_iff.1 h

theorem preconnected_discHom_rep
    {W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.circle}
    (h : Hom.mk W = forget.map discHom ≫ circleIso.hom) : PreconnectedSpace W.carrier := by
  have := connected_disc
  exact preconnected_of_mk_eq (Hom.mk_eq_mk_iff.2 (discHom_rep h).symm)

theorem preconnected_halfDiscHom_rep
    {W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.interval}
    (h : Hom.mk W = forget.map halfDiscHom ≫ intervalIso.hom) : PreconnectedSpace W.carrier := by
  have := connected_halfDisc
  exact preconnected_of_mk_eq (Hom.mk_eq_mk_iff.2 (halfDiscHom_rep h).symm)

theorem preconnected_capHom_rep
    {W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.empty}
    (h : Hom.mk W = circleIso.inv ≫ forget.map capHom) : PreconnectedSpace W.carrier := by
  have := connected_cap
  exact preconnected_of_mk_eq (Hom.mk_eq_mk_iff.2 (capHom_rep h).symm)

theorem preconnected_halfDiscCapHom_rep
    {W : OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.empty}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map halfDiscCapHom) :
    PreconnectedSpace W.carrier := by
  have := connected_halfDiscCap
  exact preconnected_of_mk_eq (Hom.mk_eq_mk_iff.2 (halfDiscCapHom_rep h).symm)

/-- Undoing the changes of ends on both sides of a morphism leaves it. -/
theorem merge_cancel {A B C D E : CompactOrientedCurve} (t : B ≅ C) (p : B ≅ A) (q : D ≅ E)
    (f : A ⟶ E) : p.inv ≫ t.hom ≫ (t.inv ≫ p.hom ≫ f ≫ q.inv) ≫ q.hom = f := by simp

theorem split_cancel {A B C D E : CompactOrientedCurve} (t : B ≅ C) (p : B ≅ A) (q : D ≅ E)
    (f : E ⟶ A) : q.inv ≫ (q.hom ≫ f ≫ p.inv ≫ t.hom) ≫ t.inv ≫ p.hom = f := by simp

theorem conj_cancel {A B C D : CompactOrientedCurve} (a : A ≅ B) (b : C ≅ D) (f : B ⟶ D) :
    a.inv ≫ (a.hom ≫ f ≫ b.inv) ≫ b.hom = f := by simp

/-- Read on the interval itself, the merging morphism has only the merging strip as surface. -/
theorem mergeHom_rep {W : OpenClosedBordism
    (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval) CompactOrientedCurve.interval}
    (h : Hom.mk W = (intervalIso.inv ⊗ₘ intervalIso.inv) ≫ (tensorIso interval interval).hom ≫
      forget.map mergeHom ≫ intervalIso.hom) : W.Equiv merge := by
  refine Hom.mk_eq_mk_iff.1 (h.trans ?_)
  rw [show forget.map mergeHom = _ from fullyFaithfulForget.map_preimage _]
  exact merge_cancel (tensorIso interval interval) (intervalIso ⊗ᵢ intervalIso) intervalIso
    (Hom.mk merge)

/-- The only surface of this morphism, read on the one-manifolds themselves. -/
theorem pantsHom_rep {W : OpenClosedBordism
    (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle) CompactOrientedCurve.circle}
    (h : Hom.mk W = (circleIso.inv ⊗ₘ circleIso.inv) ≫ (tensorIso circle circle).hom ≫
      forget.map pantsHom ≫ circleIso.hom) : W.Equiv pants := by
  refine Hom.mk_eq_mk_iff.1 (h.trans ?_)
  rw [show forget.map pantsHom = _ from fullyFaithfulForget.map_preimage _]
  exact merge_cancel (tensorIso circle circle) (circleIso ⊗ᵢ circleIso) circleIso (Hom.mk pants)

/-- The only surface of this morphism, read on the one-manifolds themselves. -/
theorem splitHom_rep {W : OpenClosedBordism CompactOrientedCurve.interval
    (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map splitHom ≫
      (tensorIso interval interval).inv ≫ (intervalIso.hom ⊗ₘ intervalIso.hom)) :
    W.Equiv split := by
  refine Hom.mk_eq_mk_iff.1 (h.trans ?_)
  rw [show forget.map splitHom = _ from fullyFaithfulForget.map_preimage _]
  exact split_cancel (tensorIso interval interval) (intervalIso ⊗ᵢ intervalIso) intervalIso
    (Hom.mk split)

/-- The only surface of this morphism, read on the one-manifolds themselves. -/
theorem copantsHom_rep {W : OpenClosedBordism CompactOrientedCurve.circle
    (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle)}
    (h : Hom.mk W = circleIso.inv ≫ forget.map copantsHom ≫
      (tensorIso circle circle).inv ≫ (circleIso.hom ⊗ₘ circleIso.hom)) :
    W.Equiv copants := by
  refine Hom.mk_eq_mk_iff.1 (h.trans ?_)
  rw [show forget.map copantsHom = _ from fullyFaithfulForget.map_preimage _]
  exact split_cancel (tensorIso circle circle) (circleIso ⊗ᵢ circleIso) circleIso (Hom.mk copants)

/-- The only surface of this morphism, read on the one-manifolds themselves. -/
theorem zipperHom_rep
    {W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.interval}
    (h : Hom.mk W = circleIso.inv ≫ forget.map zipperHom ≫ intervalIso.hom) : W.Equiv zipper := by
  refine Hom.mk_eq_mk_iff.1 (h.trans ?_)
  rw [show forget.map zipperHom = _ from fullyFaithfulForget.map_preimage _]
  exact conj_cancel circleIso intervalIso (Hom.mk zipper)

/-- The only surface of this morphism, read on the one-manifolds themselves. -/
theorem cozipperHom_rep
    {W : OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.circle}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map cozipperHom ≫ circleIso.hom) :
    W.Equiv cozipper := by
  refine Hom.mk_eq_mk_iff.1 (h.trans ?_)
  rw [show forget.map cozipperHom = _ from fullyFaithfulForget.map_preimage _]
  exact conj_cancel intervalIso circleIso (Hom.mk cozipper)

theorem glue_ne_cylinder_empty (U : OpenClosedBordism CompactOrientedCurve.empty Y)
    (V : OpenClosedBordism Y CompactOrientedCurve.empty) [Nonempty U.carrier] :
    Hom.mk U ≫ Hom.mk V ≠ 𝟙 CompactOrientedCurve.empty := by
  intro h
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 ((Hom.mk_comp_mk (isGluing_glue U V)).symm.trans h)
  obtain ⟨u⟩ := ‹Nonempty U.carrier›
  exact isEmptyElim (ψ (glueInl U V u)).2

theorem discHom_comp_capHom_ne_id : discHom ≫ capHom ≠ 𝟙 (𝟙_ OpenClosedWord) := by
  intro h
  obtain ⟨y⟩ := exists_circle_point
  have : Nonempty disc.carrier := nonempty_carrier y
  refine glue_ne_cylinder_empty disc cap ?_
  have e := congrArg forget.map h
  rw [forget.map_comp, forget.map_id, map_discHom, map_capHom] at e
  erw [Category.assoc, Iso.inv_hom_id_assoc] at e
  exact e

theorem halfDiscHom_comp_halfDiscCapHom_ne_id :
    halfDiscHom ≫ halfDiscCapHom ≠ 𝟙 (𝟙_ OpenClosedWord) := by
  intro h
  obtain ⟨y⟩ := exists_interval_point
  have : Nonempty halfDisc.carrier := nonempty_carrier y
  refine glue_ne_cylinder_empty halfDisc halfDiscCap ?_
  have e := congrArg forget.map h
  rw [forget.map_comp, forget.map_id, map_halfDiscHom, map_halfDiscCapHom] at e
  erw [Category.assoc, Iso.inv_hom_id_assoc] at e
  exact e

theorem euler_of_equiv {W W' : OpenClosedBordism X Y} (h : W.Equiv W') :
    AlgebraicTopology.eulerCharacteristic W.carrier =
      AlgebraicTopology.eulerCharacteristic W'.carrier := by
  obtain ⟨ψ, -⟩ := h
  exact AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph ψ.toHomeomorph

theorem euler_discHom
    {W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.circle}
    (h : Hom.mk W = forget.map discHom ≫ circleIso.hom) :
    AlgebraicTopology.eulerCharacteristic W.carrier = 1 :=
  (euler_of_equiv (discHom_rep h)).trans connected_euler_disc.2

theorem euler_capHom
    {W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.empty}
    (h : Hom.mk W = circleIso.inv ≫ forget.map capHom) :
    AlgebraicTopology.eulerCharacteristic W.carrier = 1 :=
  (euler_of_equiv (capHom_rep h)).trans connected_euler_disc.2

theorem euler_halfDiscHom
    {W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.interval}
    (h : Hom.mk W = forget.map halfDiscHom ≫ intervalIso.hom) :
    AlgebraicTopology.eulerCharacteristic W.carrier = 1 :=
  (euler_of_equiv (halfDiscHom_rep h)).trans connected_euler_halfDisc.2

theorem euler_halfDiscCapHom
    {W : OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.empty}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map halfDiscCapHom) :
    AlgebraicTopology.eulerCharacteristic W.carrier = 1 :=
  (euler_of_equiv (halfDiscCapHom_rep h)).trans connected_euler_halfDisc.2

theorem euler_pantsHom {W : OpenClosedBordism
      (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle) CompactOrientedCurve.circle}
    (h : Hom.mk W = (circleIso.inv ⊗ₘ circleIso.inv) ≫ (tensorIso circle circle).hom ≫
      forget.map pantsHom ≫ circleIso.hom) :
    AlgebraicTopology.eulerCharacteristic W.carrier = -1 :=
  (euler_of_equiv (pantsHom_rep h)).trans connected_euler_pants.2

theorem euler_copantsHom {W : OpenClosedBordism CompactOrientedCurve.circle
      (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle)}
    (h : Hom.mk W = circleIso.inv ≫ forget.map copantsHom ≫ (tensorIso circle circle).inv ≫
      (circleIso.hom ⊗ₘ circleIso.hom)) :
    AlgebraicTopology.eulerCharacteristic W.carrier = -1 :=
  (euler_of_equiv (copantsHom_rep h)).trans connected_euler_pants.2

theorem euler_mergeHom {W : OpenClosedBordism
      (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)
      CompactOrientedCurve.interval}
    (h : Hom.mk W = (intervalIso.inv ⊗ₘ intervalIso.inv) ≫ (tensorIso interval interval).hom ≫
      forget.map mergeHom ≫ intervalIso.hom) :
    AlgebraicTopology.eulerCharacteristic W.carrier = 1 :=
  (euler_of_equiv (mergeHom_rep h)).trans connected_euler_merge.2

theorem euler_splitHom {W : OpenClosedBordism CompactOrientedCurve.interval
      (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map splitHom ≫ (tensorIso interval interval).inv ≫
      (intervalIso.hom ⊗ₘ intervalIso.hom)) :
    AlgebraicTopology.eulerCharacteristic W.carrier = 1 :=
  (euler_of_equiv (splitHom_rep h)).trans connected_euler_merge.2

theorem euler_zipperHom
    {W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.interval}
    (h : Hom.mk W = circleIso.inv ≫ forget.map zipperHom ≫ intervalIso.hom) :
    AlgebraicTopology.eulerCharacteristic W.carrier = 0 :=
  (euler_of_equiv (zipperHom_rep h)).trans connected_euler_zipper.2

theorem euler_cozipperHom
    {W : OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.circle}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map cozipperHom ≫ circleIso.hom) :
    AlgebraicTopology.eulerCharacteristic W.carrier = 0 :=
  (euler_of_equiv (cozipperHom_rep h)).trans connected_euler_zipper.2

theorem joined_of_equiv {W W' : OpenClosedBordism X Y} (h : W.Equiv W') {S : Set W.carrier}
    (hS : IsPreconnected S) (hsub : S ⊆ W.freeBoundary) : ∃ ψ : W.carrier → W'.carrier,
      IsPreconnected (ψ '' S) ∧ ψ '' S ⊆ W'.freeBoundary ∧
        (∀ x, ψ (W.inEnd x) = W'.inEnd x) ∧ ∀ y, ψ (W.outEnd y) = W'.outEnd y := by
  obtain ⟨ψ, -, hi, ho⟩ := h
  refine ⟨ψ, hS.image _ ψ.contMDiff.continuous.continuousOn, ?_, hi, ho⟩
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨((ψ.isLocalDiffeomorph w).isBoundaryPoint_iff (by simp)).1 (hsub hw).1, ?_⟩
  rintro (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
  · exact (hsub hw).2 (Or.inl ⟨x, hx, ψ.injective ((hi x).trans e)⟩)
  · exact (hsub hw).2 (Or.inr ⟨y, hy, ψ.injective ((ho y).trans e)⟩)

theorem mergeHom_order {W : OpenClosedBordism
      (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)
      CompactOrientedCurve.interval}
    (h : Hom.mk W = (intervalIso.inv ⊗ₘ intervalIso.inv) ≫ (tensorIso interval interval).hom ≫
      forget.map mergeHom ≫ intervalIso.hom)
    {x x' : CompactOrientedCurve.interval.carrier}
    (hx : CompactOrientedCurve.intervalVal x = 1) (hx' : CompactOrientedCurve.intervalVal x' = 0) :
    ∃ S : Set W.carrier, IsPreconnected S ∧ S ⊆ W.freeBoundary ∧
      W.inEnd (Sum.inl x) ∈ S ∧ W.inEnd (Sum.inr x') ∈ S := by
  obtain ⟨S, hS, hsub, h₁, h₂⟩ := merge_joined hx hx'
  obtain ⟨ψ, hc, hf, hi, -⟩ := joined_of_equiv (mergeHom_rep h).symm hS hsub
  exact ⟨ψ '' S, hc, hf, ⟨_, h₁, hi _⟩, ⟨_, h₂, hi _⟩⟩

theorem splitHom_order {W : OpenClosedBordism CompactOrientedCurve.interval
      (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map splitHom ≫ (tensorIso interval interval).inv ≫
      (intervalIso.hom ⊗ₘ intervalIso.hom))
    {x x' : CompactOrientedCurve.interval.carrier}
    (hx : CompactOrientedCurve.intervalVal x = 1) (hx' : CompactOrientedCurve.intervalVal x' = 0) :
    ∃ S : Set W.carrier, IsPreconnected S ∧ S ⊆ W.freeBoundary ∧
      W.outEnd (Sum.inl x) ∈ S ∧ W.outEnd (Sum.inr x') ∈ S := by
  obtain ⟨S, hS, hsub, h₁, h₂⟩ := merge_joined hx hx'
  have hsub' : S ⊆ split.freeBoundary := fun w hw =>
    ⟨(hsub hw).1, fun hu => (hsub hw).2 hu.symm⟩
  obtain ⟨ψ, hc, hf, -, ho⟩ := joined_of_equiv (splitHom_rep h).symm hS hsub'
  exact ⟨ψ '' S, hc, hf, ⟨_, h₁, ho _⟩, ⟨_, h₂, ho _⟩⟩

theorem discHom_whiskerRight_pantsHom : discHom ▷ circle ≫ pantsHom = (λ_ circle).hom :=
  planarGenerators.one_mulC

theorem circle_whiskerLeft_discHom_pantsHom : circle ◁ discHom ≫ pantsHom = (ρ_ circle).hom :=
  planarGenerators.mul_oneC

theorem pantsHom_assoc :
    pantsHom ▷ circle ≫ pantsHom = (α_ _ _ _).hom ≫ circle ◁ pantsHom ≫ pantsHom :=
  planarGenerators.mul_assocC

theorem pantsHom_comm : (β_ circle circle).hom ≫ pantsHom = pantsHom :=
  planarGenerators.mul_commC

theorem copantsHom_capHom : copantsHom ≫ capHom ▷ circle = (λ_ circle).inv :=
  planarGenerators.counit_comulC

/-- The right counit law of the disc read backwards. -/
theorem copantsHom_capHom_right : copantsHom ≫ circle ◁ capHom = (ρ_ circle).inv :=
  planarGenerators.comul_counitC

/-- The reversed pants are coassociative. -/
theorem copantsHom_coassoc :
    copantsHom ≫ copantsHom ▷ circle ≫ (α_ _ _ _).hom = copantsHom ≫ circle ◁ copantsHom :=
  planarGenerators.comul_assocC.symm

theorem pantsHom_copantsHom : pantsHom ≫ copantsHom =
    copantsHom ▷ circle ≫ (α_ _ _ _).hom ≫ circle ◁ pantsHom :=
  planarGenerators.mul_comulC

theorem halfDiscHom_whiskerRight_mergeHom : halfDiscHom ▷ interval ≫ mergeHom = (λ_ interval).hom :=
  planarGenerators.one_mulA

theorem interval_whiskerLeft_halfDiscHom_mergeHom :
    interval ◁ halfDiscHom ≫ mergeHom = (ρ_ interval).hom :=
  planarGenerators.mul_oneA

theorem mergeHom_assoc :
    mergeHom ▷ interval ≫ mergeHom = (α_ _ _ _).hom ≫ interval ◁ mergeHom ≫ mergeHom :=
  planarGenerators.mul_assocA

theorem splitHom_halfDiscCapHom : splitHom ≫ halfDiscCapHom ▷ interval = (λ_ interval).inv :=
  planarGenerators.counit_comulA

theorem mergeHom_splitHom : mergeHom ≫ splitHom =
    splitHom ▷ interval ≫ (α_ _ _ _).hom ≫ interval ◁ mergeHom :=
  planarGenerators.mul_comulA

theorem mergeHom_halfDiscCapHom_symm :
    (β_ interval interval).hom ≫ mergeHom ≫ halfDiscCapHom = mergeHom ≫ halfDiscCapHom :=
  planarGenerators.braiding_mul_counitA

theorem discHom_zipperHom : discHom ≫ zipperHom = halfDiscHom :=
  planarGenerators.one_ι

theorem pantsHom_zipperHom : pantsHom ≫ zipperHom = (zipperHom ⊗ₘ zipperHom) ≫ mergeHom :=
  planarGenerators.mul_ι

theorem zipperHom_central : zipperHom ▷ interval ≫ mergeHom =
    zipperHom ▷ interval ≫ (β_ interval interval).hom ≫ mergeHom :=
  planarGenerators.knowledge

theorem cozipperHom_adjoint : circle ◁ cozipperHom ≫ pantsHom ≫ capHom =
    zipperHom ▷ interval ≫ mergeHom ≫ halfDiscCapHom :=
  planarGenerators.duality

theorem splitHom_mergeHom_cardy :
    splitHom ≫ (β_ interval interval).hom ≫ mergeHom = cozipperHom ≫ zipperHom :=
  planarGenerators.cardy

theorem mergeHom_not_comm : (β_ interval interval).hom ≫ mergeHom ≠ mergeHom := by
  intro h
  have hop : IsPlanar ((β_ interval interval).hom ≫ mergeHom) mulOpSucc :=
    planarGenerators.isPlanar_mulOp
  obtain ⟨i⟩ := (h ▸ hop : IsPlanar mergeHom mulOpSucc).nonempty_iso isPlanar_mergeHom
  exact absurd (DFunLike.congr_fun i.succ_eq (Sum.inl firstInterval)) (by decide)

theorem pantsHom_window_ne : pantsHom ≫ zipperHom ≫ cozipperHom ≠ pantsHom := by
  intro e
  obtain ⟨Z, φ, ψ, h⟩ := OpenClosedTQFT.exists_generatorValues
    (OpenClosedTQFT.scalarData 2 two_ne_zero)
  have hm := h.pants (Z.closedUnit) (Z.closedUnit)
  rw [← e, Z.toFunctor.map_comp, Z.toFunctor.map_comp] at hm
  simp only [OpenClosedTQFT.closedUnit] at hm
  erw [h.cozipper, h.zipper, h.pants, h.disc] at hm
  change (2 : ℂ)⁻¹ * ((1 : ℂ) * 1) = 1 * 1 at hm
  norm_num at hm

theorem capHom_comp_discHom_ne_zipperHom : capHom ≫ halfDiscHom ≠ zipperHom :=
  (zipperHom_ne_comp _ _).symm

theorem circle_ne_interval : circle ≠ interval := by
  intro h
  simpa [circle, interval] using congrArg seq h

/-! ### Height functions, windows and zig-zags -/

open Manifold OpenClosedBordism.Height
open scoped Manifold ContDiff Topology
open CompactOrientedCurve (circleVal intervalVal)

/-- Some height function on `W` has the values `0` and `1` exactly on the incoming and on the
outgoing end, no point where its differential vanishes, and on the free boundary exactly one local
extremum off the ends: one critical point. -/
def HasOneCriticalHeight (W : OpenClosedBordism X Y) : Prop :=
  ∃ f : W.carrier → ℝ, ContMDiff quarterPlane 𝓘(ℝ, ℝ) ∞ f ∧ (∀ w, 0 ≤ f w ∧ f w ≤ 1) ∧
    (∀ w, f w = 0 ↔ w ∈ range W.inEnd) ∧ (∀ w, f w = 1 ↔ w ∈ range W.outEnd) ∧
    (∀ w, mfderiv quarterPlane 𝓘(ℝ, ℝ) f w ≠ 0) ∧
    ∃! w, w ∈ W.freeBoundary ∧ f w ≠ 0 ∧ f w ≠ 1 ∧ IsLocalExtrOn f W.freeBoundary w

/-- An embedding carries local extrema on a set to local extrema on its image. -/
theorem isLocalExtrOn_comp_iff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {ι : α → β} (hι : Topology.IsEmbedding ι) (F : β → ℝ) (S : Set α) (w : α) :
    IsLocalExtrOn (F ∘ ι) S w ↔ IsLocalExtrOn F (ι '' S) (ι w) := by
  simp only [IsLocalExtrOn, IsExtrFilter, IsMinFilter, IsMaxFilter,
    ← hι.map_nhdsWithin_eq, Filter.eventually_map, Function.comp_apply]

/-- A height in the plane gives one on a cobordism embedded there. -/
theorem hasOneCriticalHeight_of_model {W : OpenClosedBordism X Y} {ι : W.carrier → ℂ}
    (h : W.IsPlanarEmbedding ι) (F : ℂ → ℝ) {T : Set ℂ}
    (hF : ∀ w, ContDiffAt ℝ ∞ F (ι w))
    (hd : ∀ w, ∃ v : ℂ, ∃ d : ℝ, d ≠ 0 ∧ HasLineDerivAt ℝ F d (ι w) v)
    (hb : ∀ w, 0 ≤ F (ι w) ∧ F (ι w) ≤ 1)
    (h0 : ∀ w, F (ι w) = 0 ↔ w ∈ range W.inEnd) (h1 : ∀ w, F (ι w) = 1 ↔ w ∈ range W.outEnd)
    (hT : ι '' W.freeBoundary = T)
    (hc : ∃! z, z ∈ T ∧ F z ≠ 0 ∧ F z ≠ 1 ∧ IsLocalExtrOn F T z) :
    HasOneCriticalHeight W := by
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 h
  have hemb := OpenClosedBordism.IsPlanarEmbedding.isEmbedding h
  refine ⟨F ∘ ι, fun w => (hF w).comp_contMDiffAt (hs.contMDiff w), hb, h0, h1, fun w e => ?_, ?_⟩
  · obtain ⟨v, d, hd0, hv⟩ := hd w
    have hFd : DifferentiableAt ℝ F (ι w) := (hF w).differentiableAt (by simp)
    obtain ⟨u, hu⟩ := (ho w).bijective_mfderiv.2 v
    rw [mfderiv_comp w hFd.mdifferentiableAt ((hs.contMDiff w).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv] at e
    have e' := DFunLike.congr_fun e u
    change fderiv ℝ F (ι w) (mfderiv quarterPlane 𝓘(ℝ, ℂ) ι w u) = 0 at e'
    rw [hu] at e'
    exact hd0 ((hv.unique (hFd.hasFDerivAt.hasLineDerivAt v)).trans e')
  · obtain ⟨z, ⟨hz, hz0, hz1, hzx⟩, huniq⟩ := hc
    subst hT
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨w, ⟨hw, hz0, hz1, (isLocalExtrOn_comp_iff hemb F _ w).2 hzx⟩, ?_⟩
    rintro w' ⟨hw', h0', h1', hx'⟩
    exact hs.injective (huniq _ ⟨mem_image_of_mem ι hw', h0', h1',
      (isLocalExtrOn_comp_iff hemb F _ w').1 hx'⟩)

/-- Reading backwards turns a height upside down. -/
theorem HasOneCriticalHeight.reverse {W : OpenClosedBordism X Y} (h : HasOneCriticalHeight W) :
    HasOneCriticalHeight W.reverse := by
  obtain ⟨f, hs, hb, h0, h1, hd, w, ⟨hw, hw0, hw1, hx⟩, huniq⟩ := h
  have hfree : W.reverse.freeBoundary = W.freeBoundary := freeBoundary_reverse W
  refine ⟨fun v => 1 - f v, contMDiff_const.sub hs,
    fun v => ⟨sub_nonneg.2 (hb v).2, sub_le_self 1 (hb v).1⟩,
    fun v => (by rw [sub_eq_zero]; exact ⟨Eq.symm, Eq.symm⟩ : 1 - f v = 0 ↔ f v = 1).trans (h1 v),
    fun v => (by constructor <;> intro e <;> linarith : 1 - f v = 1 ↔ f v = 0).trans (h0 v),
    fun v e => hd v ?_, w, ⟨hfree.symm ▸ hw, ?_, ?_, ?_⟩, ?_⟩
  · have hfd : MDifferentiableAt quarterPlane 𝓘(ℝ, ℝ) f v :=
      (hs v).mdifferentiableAt (by simp)
    have := HasMFDerivAt.mfderiv ((hasMFDerivAt_const (1 : ℝ) v).sub hfd.hasMFDerivAt)
    exact neg_eq_zero.1 ((zero_sub _).symm.trans (this.symm.trans e))
  · exact fun e => hw1 (by linarith)
  · exact fun e => hw0 (by linarith)
  · rw [hfree]
    exact hx.elim (fun hm => Or.inr (hm.mono fun _ hh => sub_le_sub_left hh 1))
      (fun hm => Or.inl (hm.mono fun _ hh => sub_le_sub_left hh 1))
  · rintro v ⟨hv, hv0, hv1, hvx⟩
    refine huniq v ⟨hfree ▸ hv, fun e => hv1 (by simp [e]), fun e => hv0 (by simp [e]), ?_⟩
    rw [hfree] at hvx
    exact hvx.elim
      (fun hm => Or.inr (hm.mono fun x (hh : 1 - f v ≤ 1 - f x) => show f x ≤ f v by linarith))
      (fun hm => Or.inl (hm.mono fun x (hh : 1 - f x ≤ 1 - f v) => show f v ≤ f x by linarith))

/-- Equivalent cobordisms have such heights alike. -/
theorem HasOneCriticalHeight.of_equiv {W W' : OpenClosedBordism X Y} (h : W.Equiv W')
    (h' : HasOneCriticalHeight W') : HasOneCriticalHeight W := by
  obtain ⟨ψ, -, hi, ho⟩ := h
  obtain ⟨f, hs, hb, h0, h1, hd, w, ⟨hw, hw0, hw1, hx⟩, huniq⟩ := h'
  have hfree : ∀ v, ψ v ∈ W'.freeBoundary ↔ v ∈ W.freeBoundary := fun v => by
    refine and_congr ((ψ.isLocalDiffeomorph v).isBoundaryPoint_iff (by simp)).symm (not_congr ?_)
    constructor
    · rintro (⟨x, hx', e⟩ | ⟨y, hy', e⟩)
      · exact Or.inl ⟨x, hx', ψ.injective ((hi x).trans e)⟩
      · exact Or.inr ⟨y, hy', ψ.injective ((ho y).trans e)⟩
    · rintro (⟨x, hx', rfl⟩ | ⟨y, hy', rfl⟩)
      · exact Or.inl ⟨x, hx', (hi x).symm⟩
      · exact Or.inr ⟨y, hy', (ho y).symm⟩
  have himg : ψ '' W.freeBoundary = W'.freeBoundary := by
    refine Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact (hfree v).2 hv) fun v hv => ?_
    exact ⟨ψ.symm v, (hfree _).1 (by rwa [ψ.apply_symm_apply]), ψ.apply_symm_apply v⟩
  have hext : ∀ v, IsLocalExtrOn (f ∘ ψ) W.freeBoundary v ↔
      IsLocalExtrOn f W'.freeBoundary (ψ v) := fun v => by
    rw [← himg]
    exact isLocalExtrOn_comp_iff (ι := ψ) ψ.toHomeomorph.isEmbedding f _ v
  refine ⟨f ∘ ψ, hs.comp ψ.contMDiff, fun v => hb _, fun v => (h0 _).trans ?_,
    fun v => (h1 _).trans ?_, fun v e => hd (ψ v) ?_, ψ.symm w, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun ⟨x, e⟩ => ⟨x, ψ.injective ((hi x).trans e)⟩,
      fun ⟨x, e⟩ => ⟨x, by rw [← hi, e]⟩⟩
  · exact ⟨fun ⟨x, e⟩ => ⟨x, ψ.injective ((ho x).trans e)⟩,
      fun ⟨x, e⟩ => ⟨x, by rw [← ho, e]⟩⟩
  · rw [mfderiv_comp v ((hs _).mdifferentiableAt (by simp))
      ((ψ.contMDiff v).mdifferentiableAt (by simp))] at e
    refine ContinuousLinearMap.ext fun u => ?_
    obtain ⟨u', rfl⟩ := (ψ.mfderivToContinuousLinearEquiv (by simp) v).surjective u
    exact DFunLike.congr_fun e u'
  · exact (hfree _).1 (by rwa [ψ.apply_symm_apply])
  · simpa using hw0
  · simpa using hw1
  · rw [hext]
    simpa using hx
  · rintro v ⟨hv, hv0, hv1, hvx⟩
    rw [← huniq (ψ v) ⟨(hfree v).2 hv, hv0, hv1, (hext v).1 hvx⟩, ψ.symm_apply_apply]

/-- A point of the chord of the half disc, ends included, is the image of a point of the
interval. -/
theorem exists_chord_point {z : ℂ} (hz : z.im = -1 / 2) (hn : ‖z‖ ≤ 1) :
    ∃ y : CompactOrientedCurve.interval.carrier,
      ((√3 / 2 * (2 * intervalVal y - 1) : ℝ) : ℂ) - Complex.I / 2 = z := by
  rcases hn.lt_or_eq with h | h
  · obtain ⟨y, -, -, hy⟩ := exists_chord_eq hz h
    exact ⟨y, hy⟩
  · have hsq := re_sq_of_norm_eq_one h
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [hz] at hsq
    rcases mul_self_eq_mul_self_iff.1 (by nlinarith : z.re * z.re = (√3 / 2) * (√3 / 2)) with e | e
    · refine ⟨(⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1), ?_⟩
      show ((√3 / 2 * (2 * 1 - 1) : ℝ) : ℂ) - Complex.I / 2 = z
      apply Complex.ext <;> simp [e, hz] <;> ring
    · refine ⟨(⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1), ?_⟩
      show ((√3 / 2 * (2 * 0 - 1) : ℝ) : ℂ) - Complex.I / 2 = z
      apply Complex.ext <;> simp [e, hz]
      ring

theorem height_halfDisc : HasOneCriticalHeight halfDisc := by
  obtain ⟨ι, h⟩ := halfDisc_model
  have hmem : ∀ w, ι w ∈ halfDiscSet := fun w => h.2.1.le (mem_range_self w)
  have hy : ∀ w, -1 / 2 ≤ (ι w).im ∧ (ι w).im ≤ 1 := fun w =>
    ⟨(hmem w).2, (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hmem w).1)⟩
  refine hasOneCriticalHeight_of_model h.1 halfDiscHeight (fun w => contDiffAt_halfDiscHeight _)
    (fun w => halfDisc_deriv_ne_zero _) (fun w => ?_) (fun w => ⟨fun e => ?_, ?_⟩)
    (fun w => ⟨fun e => ?_, ?_⟩) ?_ existsUnique_halfDisc
  · constructor <;> simp only [halfDiscHeight] <;> linarith [(hy w).1, (hy w).2]
  · simp only [halfDiscHeight] at e
    linarith [(hy w).2]
  · rintro ⟨x, -⟩
    exact isEmptyElim x
  · simp only [halfDiscHeight] at e
    obtain ⟨y, hy'⟩ := exists_chord_point (z := ι w) (by linarith) (hmem w).1
    exact ⟨y, h.1.isSmoothDomain.injective ((h.2.2 y).trans hy')⟩
  · rintro ⟨y, rfl⟩
    rw [h.2.2, halfDiscHeight]
    simp
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨(mem_freeBoundary_halfDisc_iff h w).1 hw, (hmem w).2⟩
    · obtain ⟨w, rfl⟩ : z ∈ range ι := h.2.1 ▸ ⟨hz.1.le, hz.2⟩
      exact ⟨w, (mem_freeBoundary_halfDisc_iff h w).2 hz.1, rfl⟩

theorem height_zipper : HasOneCriticalHeight zipper := by
  obtain ⟨ι, h⟩ := zipper_model
  have hmem : ∀ w, ι w ∈ zipperSet := fun w => h.2.1.le (mem_range_self w)
  have hn : ∀ z : ℂ, z.re * z.re + z.im * z.im = ‖z‖ * ‖z‖ := fun z => by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, sq]
  refine hasOneCriticalHeight_of_model h.1 zipperHeight
    (fun w => contDiffAt_zipperHeight (hmem w)) (fun w => zipper_deriv_ne_zero (hmem w))
    (fun w => ?_) (fun w => ⟨fun e => ?_, ?_⟩) (fun w => ⟨fun e => ?_, ?_⟩) ?_ existsUnique_zipper
  · obtain ⟨hA, hB, hd⟩ := zipper_parts (hmem w)
    exact ⟨div_nonneg hA hd.le, (div_le_one hd).2 (by linarith)⟩
  · obtain ⟨hA, hB, hd⟩ := zipper_parts (hmem w)
    rw [zipperHeight, div_eq_zero_iff] at e
    have hA0 := e.resolve_right hd.ne'
    rw [hn] at hA0
    have hr : ‖ι w‖ = 1 / 6 := by nlinarith [norm_nonneg (ι w)]
    obtain ⟨x, hx⟩ := exists_circleVal_eq (z := 6 * ι w) (by rw [norm_mul, hr]; norm_num)
    exact ⟨x, h.1.isSmoothDomain.injective ((h.2.2.1 x).trans (by rw [hx]; ring))⟩
  · rintro ⟨x, rfl⟩
    rw [h.2.2.1, zipperHeight, hn, norm_div, show ‖circleVal x‖ = 1 from Circle.norm_coe _]
    norm_num
  · obtain ⟨hA, hB, hd⟩ := zipper_parts (hmem w)
    rw [zipperHeight, div_eq_one_iff_eq hd.ne'] at e
    obtain ⟨y, hy'⟩ := exists_chord_point (z := ι w) (by linarith) (hmem w).1
    exact ⟨y, h.1.isSmoothDomain.injective ((h.2.2.2 y).trans hy')⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨hA, hB, hd⟩ := zipper_parts (hmem (zipper.outEnd y))
    rw [zipperHeight, div_eq_one_iff_eq hd.ne']
    have : (ι (zipper.outEnd y)).im = -1 / 2 := by rw [h.2.2.2]; simp; norm_num
    linarith
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨(mem_freeBoundary_zipper_iff h w).1 hw, (hmem w).2.1⟩
    · obtain ⟨w, rfl⟩ : z ∈ range ι := h.2.1 ▸ ⟨hz.1.le, hz.2, by rw [hz.1]; norm_num⟩
      exact ⟨w, (mem_freeBoundary_zipper_iff h w).2 hz.1, rfl⟩

/-- The free boundary of the standard merging strip consists of the top and the two lower slanted
sides of the hexagon. -/
theorem image_freeBoundary_merge {ι : merge.carrier → ℂ} (h : IsStandardMerge merge ι) :
    ι '' merge.freeBoundary = mergeSides := by
  obtain ⟨he, hr, hl, hrt, hout⟩ := h
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  have hv : ∀ y : CompactOrientedCurve.interval.carrier, 0 ≤ intervalVal y ∧ intervalVal y ≤ 1 :=
    fun y => Subtype.prop (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1) y
  have hb := mem_boundary_iff_notMem_interior_range hs ho
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, b, c, d, e, f⟩ : ι w ∈ mergeSet := hr.le (mem_range_self w)
    by_contra hno
    simp only [mergeSides, mem_ofPred_eq, not_or, not_and, not_le] at hno
    obtain ⟨n1, n2, n3⟩ := hno
    by_cases hy0 : (ι w).im = 0
    · have hx : 1 < (ι w).re ∧ (ι w).re < 2 := by
        refine ⟨lt_of_le_of_ne (by linarith) fun e' => ?_, lt_of_le_of_ne (by linarith) fun e' => ?_⟩
        · linarith [n2 (by linarith) (by linarith)]
        · linarith [n3 (by linarith) (by linarith)]
      have hx' : 0 ≤ (ι w).re - 1 ∧ (ι w).re - 1 ≤ 1 := ⟨by linarith, by linarith⟩
      let y : CompactOrientedCurve.interval.carrier := (⟨(ι w).re - 1, hx'⟩ : Icc (0 : ℝ) 1)
      refine hw.2 (Or.inr ⟨y, (CompactOrientedCurve.mem_interior_interval_iff y).2
        ⟨(show (0 : ℝ) < (ι w).re - 1 by linarith).ne',
          (show (ι w).re - 1 < 1 by linarith).ne⟩, hs.injective ?_⟩)
      rw [hout, show intervalVal y = (ι w).re - 1 from rfl]
      apply Complex.ext <;> simp [hy0]
    by_cases hL : (ι w).im - (ι w).re = 1
    · have hx : 0 < (ι w).re ∧ (ι w).re < 1 := by
        refine ⟨lt_of_le_of_ne (by linarith) fun e' => ?_, lt_of_le_of_ne (by linarith) fun e' => ?_⟩
        · linarith [n2 (by linarith) (by linarith)]
        · linarith [n1 (by linarith) (by linarith)]
      let y : CompactOrientedCurve.interval.carrier :=
        (⟨(ι w).re, hx.1.le, hx.2.le⟩ : Icc (0 : ℝ) 1)
      refine hw.2 (Or.inl ⟨Sum.inl y, ModelWithCorners.interiorPoint_inl y
        ((CompactOrientedCurve.mem_interior_interval_iff y).2 ⟨hx.1.ne', hx.2.ne⟩),
        hs.injective ?_⟩)
      rw [hl, show intervalVal y = (ι w).re from rfl]
      apply Complex.ext <;> simp
      linarith
    by_cases hR : (ι w).re + (ι w).im = 4
    · have hx : 2 < (ι w).re ∧ (ι w).re < 3 := by
        refine ⟨lt_of_le_of_ne (by linarith) fun e' => ?_, lt_of_le_of_ne (by linarith) fun e' => ?_⟩
        · linarith [n1 (by linarith) (by linarith)]
        · linarith [n3 (by linarith) (by linarith)]
      have hx' : 0 ≤ (ι w).re - 2 ∧ (ι w).re - 2 ≤ 1 := ⟨by linarith, by linarith⟩
      let y : CompactOrientedCurve.interval.carrier := (⟨(ι w).re - 2, hx'⟩ : Icc (0 : ℝ) 1)
      refine hw.2 (Or.inl ⟨Sum.inr y, ModelWithCorners.interiorPoint_inr y
        ((CompactOrientedCurve.mem_interior_interval_iff y).2
          ⟨(show (0 : ℝ) < (ι w).re - 2 by linarith).ne',
            (show (ι w).re - 2 < 1 by linarith).ne⟩), hs.injective ?_⟩)
      rw [hrt, show intervalVal y = (ι w).re - 2 from rfl]
      apply Complex.ext <;> simp
      linarith
    have h2 := mem_range_of_notMem_interior (S := range ι)
      (O := {z : ℂ | 0 < z.im} ∩ ({z | z.im < 2} ∩ ({z | 1 < z.re + z.im} ∩
        ({z | z.re + z.im < 4} ∩ ({z | z.im - z.re < 1} ∩ {z | z.re - z.im < 2})))))
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt Complex.continuous_im continuous_const).inter
        ((isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im)).inter
        ((isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const).inter
        ((isOpen_lt (Complex.continuous_im.sub Complex.continuous_re) continuous_const).inter
          (isOpen_lt (Complex.continuous_re.sub Complex.continuous_im) continuous_const))))))
      (fun z hz => hr.ge ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.1.le,
        hz.2.2.2.2.2.le⟩) ((hb w).1 hw.1)
    refine h2 ⟨lt_of_le_of_ne a (Ne.symm hy0), lt_of_le_of_ne b fun e' => ?_,
      lt_of_le_of_ne c fun e' => ?_, lt_of_le_of_ne d hR, lt_of_le_of_ne e hL,
      lt_of_le_of_ne f fun e' => ?_⟩
    · linarith [n1 e' (by linarith)]
    · linarith [n2 e'.symm (by linarith)]
    · linarith [n3 e' (by linarith)]
  · have hm : z ∈ range ι := hr.ge (by
      rcases hz with ⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    obtain ⟨w, rfl⟩ := hm
    refine ⟨w, ⟨(hb w).2 fun hi => ?_, ?_⟩, rfl⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
      have hout' : ∀ v : ℂ, ‖v‖ = 1 → ι w + (ε / 2 : ℝ) • v ∈ mergeSet := fun v hv => by
        refine hr.le (hball ?_)
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, hv, mul_one,
          Real.norm_of_nonneg (by linarith)]
        linarith
      obtain ⟨-, q2, -⟩ := hout' Complex.I Complex.norm_I
      obtain ⟨-, -, r3, -, -, -⟩ := hout' (-1) (by simp)
      obtain ⟨-, -, -, -, -, s6⟩ := hout' 1 (by simp)
      simp at q2 r3 s6
      rcases hz with ⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩ <;> linarith
    · rintro (⟨y | y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · obtain ⟨g0, g1⟩ := (CompactOrientedCurve.mem_interior_interval_iff y).1
          (ModelWithCorners.isInteriorPoint_disjointUnion_left hy rfl)
        rw [hl] at hz
        simp [mergeSides] at hz
        have := hv y
        rcases hz with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
        · exact g1 (by linarith)
        · exact g0 (by linarith)
        · linarith
      · obtain ⟨g0, g1⟩ := (CompactOrientedCurve.mem_interior_interval_iff y).1
          (ModelWithCorners.isInteriorPoint_disjointUnion_right hy rfl)
        rw [hrt] at hz
        simp [mergeSides] at hz
        have := hv y
        rcases hz with ⟨h2, -⟩ | ⟨h2, h0, h1⟩ | ⟨h2, -⟩
        · exact g0 (by linarith)
        · linarith
        · exact g1 (by linarith)
      · obtain ⟨g0, g1⟩ := (CompactOrientedCurve.mem_interior_interval_iff y).1 hy
        rw [hout] at hz
        simp [mergeSides] at hz
        have := hv y
        rcases hz with h2 | h2
        · exact g0 (by linarith)
        · exact g1 (by linarith)

theorem height_merge : HasOneCriticalHeight merge := by
  obtain ⟨ι, h⟩ := merge_model
  have hmem : ∀ w, ι w ∈ mergeSet := fun w => h.2.1.le (mem_range_self w)
  refine hasOneCriticalHeight_of_model h.1 mergeHeight
    (fun w => contDiffAt_mergeHeight (hmem w)) (fun w => merge_deriv_ne_zero (hmem w))
    (fun w => ?_) (fun w => ⟨fun e => ?_, ?_⟩) (fun w => ⟨fun e => ?_, ?_⟩)
    (image_freeBoundary_merge h) existsUnique_merge
  · obtain ⟨hP, hd⟩ := merge_parts (hmem w)
    exact ⟨div_nonneg hP hd.le, (div_le_one hd).2 (by linarith [(hmem w).1])⟩
  · obtain ⟨hP, hd⟩ := merge_parts (hmem w)
    obtain ⟨a, b, c, d, e', f⟩ := hmem w
    rw [mergeHeight, div_eq_zero_iff] at e
    rcases mul_eq_zero.1 (e.resolve_right hd.ne') with h0 | h0
    · have hx : 0 ≤ (ι w).re ∧ (ι w).re ≤ 1 := ⟨by linarith, by linarith⟩
      let y : CompactOrientedCurve.interval.carrier := (⟨(ι w).re, hx⟩ : Icc (0 : ℝ) 1)
      refine ⟨Sum.inl y, h.1.isSmoothDomain.injective ?_⟩
      rw [h.2.2.1, show intervalVal y = (ι w).re from rfl]
      apply Complex.ext <;> simp
      linarith
    · have hx : 0 ≤ (ι w).re - 2 ∧ (ι w).re - 2 ≤ 1 := ⟨by linarith, by linarith⟩
      let y : CompactOrientedCurve.interval.carrier := (⟨(ι w).re - 2, hx⟩ : Icc (0 : ℝ) 1)
      refine ⟨Sum.inr y, h.1.isSmoothDomain.injective ?_⟩
      rw [h.2.2.2.1, show intervalVal y = (ι w).re - 2 from rfl]
      apply Complex.ext <;> simp
      linarith
  · rintro ⟨x | x, rfl⟩
    · rw [h.2.2.1, mergeHeight]
      simp
    · rw [h.2.2.2.1, mergeHeight, div_eq_zero_iff]
      left
      simp
      ring_nf
      simp
  · obtain ⟨hP, hd⟩ := merge_parts (hmem w)
    obtain ⟨a, b, c, d, e', f⟩ := hmem w
    rw [mergeHeight, div_eq_one_iff_eq hd.ne'] at e
    have hx : 0 ≤ (ι w).re - 1 ∧ (ι w).re - 1 ≤ 1 := ⟨by linarith, by linarith⟩
    let y : CompactOrientedCurve.interval.carrier := (⟨(ι w).re - 1, hx⟩ : Icc (0 : ℝ) 1)
    refine ⟨y, h.1.isSmoothDomain.injective ?_⟩
    rw [h.2.2.2.2, show intervalVal y = (ι w).re - 1 from rfl]
    apply Complex.ext <;> simp
    linarith
  · rintro ⟨y, rfl⟩
    have : 0 ≤ intervalVal y ∧ intervalVal y ≤ 1 :=
      Subtype.prop (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1) y
    rw [h.2.2.2.2, mergeHeight]
    simp
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Every surface of the half disc has a height with one critical point. -/
theorem halfDiscHom_height
    {W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.interval}
    (h : Hom.mk W = forget.map halfDiscHom ≫ intervalIso.hom) : HasOneCriticalHeight W :=
  height_halfDisc.of_equiv (halfDiscHom_rep h)

/-- Every surface of the half disc read backwards has a height with one critical point. -/
theorem halfDiscCapHom_height
    {W : OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.empty}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map halfDiscCapHom) : HasOneCriticalHeight W :=
  height_halfDisc.reverse.of_equiv (halfDiscCapHom_rep h)

/-- Every surface of the merging morphism has a height with one critical point. -/
theorem mergeHom_height {W : OpenClosedBordism
    (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval) CompactOrientedCurve.interval}
    (h : Hom.mk W = (intervalIso.inv ⊗ₘ intervalIso.inv) ≫ (tensorIso interval interval).hom ≫
      forget.map mergeHom ≫ intervalIso.hom) : HasOneCriticalHeight W :=
  height_merge.of_equiv (mergeHom_rep h)

/-- Every surface of the zipper has a height with one critical point. -/
theorem zipperHom_height
    {W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.interval}
    (h : Hom.mk W = circleIso.inv ≫ forget.map zipperHom ≫ intervalIso.hom) :
    HasOneCriticalHeight W :=
  height_zipper.of_equiv (zipperHom_rep h)

/-- Every surface of the cozipper has a height with one critical point. -/
theorem cozipperHom_height
    {W : OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.circle}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map cozipperHom ≫ circleIso.hom) :
    HasOneCriticalHeight W :=
  height_zipper.reverse.of_equiv (cozipperHom_rep h)

/-- The comparisons with the curves cancel inside a composite. -/
theorem iso_cancel {C : Type*} [Category C] {a b c a' b' c' : C} (i : a ≅ a') (j : b ≅ b')
    (k : c ≅ c') (f : a' ⟶ b') (g : b' ⟶ c') :
    i.inv ≫ ((i.hom ≫ f ≫ j.inv) ≫ (j.hom ≫ g ≫ k.inv)) ≫ k.hom = f ≫ g := by
  simp

/-- The closed window, zipper and then cozipper: every surface is connected, has the Euler
characteristic of a cylinder with one hole, and its free boundary is one circle which meets
neither end. -/
theorem closedWindow_shape {W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.circle}
    (h : Hom.mk W = circleIso.inv ≫ forget.map (zipperHom ≫ cozipperHom) ≫ circleIso.hom) :
    PreconnectedSpace W.carrier ∧ AlgebraicTopology.eulerCharacteristic W.carrier = -1 ∧
      W.freeBoundary.Nonempty := by
  have e : W.Equiv (glue zipper cozipper) := by
    refine Hom.mk_eq_mk_iff.1 (h.trans ?_)
    rw [forget.map_comp, show forget.map zipperHom = _ from fullyFaithfulForget.map_preimage _,
      show forget.map cozipperHom = _ from fullyFaithfulForget.map_preimage _,
      ← Hom.mk_comp_mk (isGluing_glue zipper cozipper)]
    exact iso_cancel circleIso intervalIso circleIso (Hom.mk zipper) (Hom.mk cozipper)
  obtain ⟨ψ, -⟩ := e.symm
  have := window_connected_euler.1
  exact ⟨ψ.toHomeomorph.surjective.denseRange.preconnectedSpace ψ.toHomeomorph.continuous,
    (euler_of_equiv e).trans window_connected_euler.2,
    Equiv.freeBoundary_nonempty e.symm window_freeBoundary.1⟩

/-- The right hand side of the Cardy condition is a cylinder, as drawn in (3.45): every surface
of the cozipper followed by the zipper is connected with Euler characteristic `0`, and no
connected part of its free boundary meets both intervals. -/
theorem cozipperHom_zipperHom_cylinder
    {W : OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.interval}
    (h : Hom.mk W = intervalIso.inv ≫ forget.map (cozipperHom ≫ zipperHom) ≫ intervalIso.hom) :
    PreconnectedSpace W.carrier ∧ AlgebraicTopology.eulerCharacteristic W.carrier = 0 ∧
      ∀ (x y : CompactOrientedCurve.interval.carrier) (S : Set W.carrier), IsPreconnected S →
        S ⊆ W.freeBoundary → W.inEnd x ∈ S → W.outEnd y ∉ S := by
  have e : W.Equiv (glue cozipper zipper) := by
    refine Hom.mk_eq_mk_iff.1 (h.trans ?_)
    rw [forget.map_comp, show forget.map zipperHom = _ from fullyFaithfulForget.map_preimage _,
      show forget.map cozipperHom = _ from fullyFaithfulForget.map_preimage _,
      ← Hom.mk_comp_mk (isGluing_glue cozipper zipper)]
    exact iso_cancel intervalIso circleIso intervalIso (Hom.mk cozipper) (Hom.mk zipper)
  have := cozipper_zipper_connected_euler.1
  refine ⟨?_, (euler_of_equiv e).trans cozipper_zipper_connected_euler.2,
    fun x y S hS hsub hx hy => ?_⟩
  · obtain ⟨ψ, -⟩ := e.symm
    exact ψ.toHomeomorph.surjective.denseRange.preconnectedSpace ψ.toHomeomorph.continuous
  obtain ⟨ψ, hψS, hψsub, hi, ho⟩ := joined_of_equiv e hS hsub
  have hg := isGluing_glue cozipper zipper
  have hcl : IsClosed (range (glueInl cozipper zipper)) :=
    (isCompact_range hg.continuous_pair.1).isClosed
  have hcr : IsClosed (range (glueInr cozipper zipper)) :=
    (isCompact_range hg.continuous_pair.2).isClosed
  obtain ⟨v, hv, ⟨a, rfl⟩, ⟨b, hb⟩⟩ := isPreconnected_closed_iff.1 hψS
    _ _ hcl hcr (fun v _ => hg.range_union.symm ▸ mem_univ v)
    ⟨_, ⟨_, hx, hi x⟩, ⟨_, rfl⟩⟩ ⟨_, ⟨_, hy, ho y⟩, ⟨_, rfl⟩⟩
  obtain ⟨c, hc, -⟩ := (glueInl_eq_glueInr_iff cozipper zipper a b).1 hb.symm
  have ha := (hg.mem_freeBoundary_left_iff a).1 (hψsub hv)
  exact ha.2 (Or.inr ⟨c, mem_interior_circle c, (hc.trans (cozipper.outCollar_zero c)).symm⟩)

/-- The zig-zag identities (3.47) of the open pairing and copairing. -/
theorem open_pairing_zigzag :
    ((halfDiscHom ≫ splitHom) ▷ OpenClosedWord.interval) ≫
          (α_ OpenClosedWord.interval OpenClosedWord.interval OpenClosedWord.interval).hom ≫
          (OpenClosedWord.interval ◁ (mergeHom ≫ halfDiscCapHom)) =
        (λ_ OpenClosedWord.interval).hom ≫ (ρ_ OpenClosedWord.interval).inv ∧
      (OpenClosedWord.interval ◁ (halfDiscHom ≫ splitHom)) ≫
          (α_ OpenClosedWord.interval OpenClosedWord.interval OpenClosedWord.interval).inv ≫
          ((mergeHom ≫ halfDiscCapHom) ▷ OpenClosedWord.interval) =
        (ρ_ OpenClosedWord.interval).hom ≫ (λ_ OpenClosedWord.interval).inv :=
  ⟨zigzag_interval_left, zigzag_interval_right⟩

/-- The right counit law of the half disc read backwards. -/
theorem splitHom_halfDiscCapHom_right :
    splitHom ≫ interval ◁ halfDiscCapHom = (ρ_ interval).inv :=
  planarGenerators.comul_counitA

end OpenClosedWord.GeneratorsSanity

end
