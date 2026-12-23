/-
The open 5-manifold made of a plane over the boundary and three strips over three fillings.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.PlaneLift
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SumCollar

/-!
# The space of the tripod

The product of the plane with `Y` is glued with `(-2, 2)` times each of three fillings of `Y`,
along three half strips: the first filling to the left, the second upwards, the third to the
right.

## Main definitions

* `BordismPresentation.Signature.Tripod.Space A B C`, with the maps `planeIn` and `stripIn` and
  the orientation `orientation A B C`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature.Tripod

open BordismB

variable {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier] (A B C : Filling Y)

/-- The three fillings, side by side. -/
abbrev Arms : Type := A.carrier ⊕ (B.carrier ⊕ C.carrier)

/-- The orientation of the three fillings. -/
def armsOrientation : Manifold.Orientation (𝓡 4) (Arms A B C) :=
  A.orientation.sum (B.orientation.sum C.orientation)

/-- The points of the three ends. -/
def onEnd : Set (Arms A B C) :=
  {x | Sum.elim (· ∈ range A.endMap) (Sum.elim (· ∈ range B.endMap) (· ∈ range C.endMap)) x}

omit [Nonempty Y.carrier] in
theorem isOpen_onEnd : IsOpen (onEnd A B C) :=
  isOpen_sum_iff.2 ⟨A.isOpenEmbedding_endMap.isOpen_range,
    isOpen_sum_iff.2 ⟨B.isOpenEmbedding_endMap.isOpen_range,
      C.isOpenEmbedding_endMap.isOpen_range⟩⟩

/-- The parts of the three ends which are not glued. -/
def tails : Set (Arms A B C) :=
  {x | Sum.elim (· ∈ A.endMap '' {p | -3 ≤ p.1})
    (Sum.elim (· ∈ B.endMap '' {p | -3 ≤ p.1}) (· ∈ C.endMap '' {p | -3 ≤ p.1})) x}

omit [Nonempty Y.carrier] in
theorem isClosed_tails : IsClosed (tails A B C) :=
  isOpen_compl_iff.1 (isOpen_sum_iff.2 ⟨(A.isClosed_image_ge _).isOpen_compl,
    isOpen_sum_iff.2 ⟨(B.isClosed_image_ge _).isOpen_compl, (C.isClosed_image_ge _).isOpen_compl⟩⟩)

/-- The three strips. -/
def stripDomain : Opens (ℝ × Arms A B C) :=
  ⟨{p | |p.1| < 2 ∧ p.2 ∉ tails A B C},
    (isOpen_lt continuous_fst.abs continuous_const).inter
      ((isClosed_tails A B C).isOpen_compl.preimage continuous_snd)⟩

/-- The plane over `Y`, with the charts of the first filling. -/
abbrev Plane : Type :=
  ℝ × (⟨range A.endMap, A.isOpenEmbedding_endMap.isOpen_range⟩ : Opens A.carrier)

/-- The coordinates of the plane over `Y`. -/
def pl (p : ℝ × (ℝ × Y.carrier)) : Plane A := (p.1, ⟨A.endMap p.2, mem_range_self _⟩)

omit [Nonempty Y.carrier] in
theorem injective_pl : Injective (pl A) := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :) (A.injective_endMap (congrArg (fun q => (q.2 : A.carrier)) h))

omit [Nonempty Y.carrier] in
theorem surjective_pl : Surjective (pl A) := by
  rintro ⟨s, ⟨_, p, rfl⟩⟩
  exact ⟨(s, p), rfl⟩

/-- The end of the first filling, into its image. -/
def endIn (q : ℝ × Y.carrier) : (⟨range A.endMap, A.isOpenEmbedding_endMap.isOpen_range⟩ :
    Opens A.carrier) :=
  ⟨A.endMap q, mem_range_self _⟩

omit [Nonempty Y.carrier] in
theorem isLocalDiffeomorph_endIn :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (endIn A) := fun q =>
  Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
    (Manifold.isLocalDiffeomorph_subtype_val _ _) (A.isLocalDiffeomorph_endMap q)
    (A.isOpenEmbedding_endMap.continuous.subtype_mk _).continuousAt

omit [Nonempty Y.carrier] in
theorem isLocalDiffeomorph_pl :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ (pl A) :=
  fun p => ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap
    (isLocalDiffeomorph_endIn A p.2)

/-- The orientation of the plane over `Y`. -/
def planeOrientation : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 4)) (Plane A) :=
  Manifold.lineOrientation.prod (A.orientation.restrictOpens _)

omit [Nonempty Y.carrier] in
theorem preserves_pl : (Manifold.lineOrientation.prod
    (Manifold.lineOrientation.prod Y.orientation)).Preserves (planeOrientation A) (pl A) := by
  intro p
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (endIn A) p.2 :=
    (isLocalDiffeomorph_endIn A p.2).mdifferentiableAt (by simp)
  have h : (Manifold.lineOrientation.prod Y.orientation).PreservesAt
      (A.orientation.restrictOpens _) (endIn A) p.2 :=
    Manifold.Orientation.PreservesAt.of_comp_left (A.orientation.restrictOpens_preserves _ _)
      (A.preserves_endMap p.2)
      ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) _ _).mdifferentiableAt one_ne_zero) hd
  exact (Manifold.Orientation.preservesAt_id _ _).prodMap h mdifferentiableAt_id hd

/-- The place of the left strip in the plane. -/
def toLeft (q : ℝ × ℝ) : ℝ × ℝ := (q.1, q.2 - 2)

/-- The place of the upper strip in the plane. -/
def toTop (q : ℝ × ℝ) : ℝ × ℝ := (-q.2, q.1)

/-- The place of the right strip in the plane. -/
def toRight (q : ℝ × ℝ) : ℝ × ℝ := (-q.1, 2 - q.2)

/-- The gluing map of the strips. -/
def attachMap (p : ℝ × Arms A B C) : Plane A :=
  Sum.elim (fun a => pl A (lift toLeft (p.1, A.coord a)))
    (Sum.elim (fun b => pl A (lift toTop (p.1, B.coord b)))
      (fun c => pl A (lift toRight (p.1, C.coord c)))) p.2

/-- One of the three fillings, with its inclusion and its place in the plane. -/
structure IsArm (F : Filling Y) (ι : F.carrier → Arms A B C) (j : ℝ × ℝ → ℝ × ℝ) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ι
  injective : Injective ι
  preserves : F.orientation.Preserves (armsOrientation A B C) ι
  mem_tails : ∀ a, ι a ∈ tails A B C ↔ a ∈ F.endMap '' {p | -3 ≤ p.1}
  mem_onEnd : ∀ a, ι a ∈ onEnd A B C ↔ a ∈ range F.endMap
  attach : ∀ s a, attachMap A B C (s, ι a) = pl A (lift j (s, F.coord a))
  smooth : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ j q
  injective_place : Injective j
  preserves_lift : (Manifold.lineOrientation.prod
    (Manifold.lineOrientation.prod Y.orientation)).Preserves
      (Manifold.lineOrientation.prod (Manifold.lineOrientation.prod Y.orientation)) (lift j)

/-- A smooth map of the plane with a smooth inverse is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_inverse {j k : ℝ × ℝ → ℝ × ℝ} (hj : ContDiff ℝ ∞ j)
    (hk : ContDiff ℝ ∞ k) (h₁ : ∀ q, k (j q) = q) (h₂ : ∀ q, j (k q) = q) (q : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ j q :=
  (Diffeomorph.mk ⟨j, k, h₁, h₂⟩ hj.contMDiff hk.contMDiff).isLocalDiffeomorph q

theorem isArm_left : IsArm A B C A Sum.inl toLeft where
  isLocalDiffeomorph a := isLocalDiffeomorphAt_inl a
  injective := Sum.inl_injective
  preserves := Manifold.Orientation.preserves_inl _ _
  mem_tails _ := Iff.rfl
  mem_onEnd _ := Iff.rfl
  attach _ _ := rfl
  smooth := isLocalDiffeomorphAt_of_inverse (k := fun q => (q.1, q.2 + 2))
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
    (fun q => by simp [toLeft]) (fun q => by simp [toLeft])
  injective_place := fun q q' h => by
    simp only [toLeft, Prod.mk.injEq, sub_left_inj] at h
    exact Prod.ext h.1 h.2
  preserves_lift := preserves_lift_affine (a := id) (b := fun t => t - 2) (.inl rfl)
    hasDerivAt_id fun t => (hasDerivAt_id t).sub_const 2

theorem isArm_top : IsArm A B C B (Sum.inr ∘ Sum.inl) toTop where
  isLocalDiffeomorph a := (isLocalDiffeomorphAt_inl a).comp _ _ (isLocalDiffeomorphAt_inr _)
  injective := Sum.inr_injective.comp Sum.inl_injective
  preserves := (Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2
    (Manifold.Orientation.preserves_inl _ _)
  mem_tails _ := Iff.rfl
  mem_onEnd _ := Iff.rfl
  attach _ _ := rfl
  smooth := isLocalDiffeomorphAt_of_inverse (k := fun q => (q.2, -q.1))
    (contDiff_snd.neg.prodMk contDiff_fst) (contDiff_snd.prodMk contDiff_fst.neg)
    (fun q => by simp [toTop]) (fun q => by simp [toTop])
  injective_place := fun q q' h => by
    simp only [toTop, Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.2 h.1
  preserves_lift := preserves_lift_turn

theorem isArm_right : IsArm A B C C (Sum.inr ∘ Sum.inr) toRight where
  isLocalDiffeomorph a := (isLocalDiffeomorphAt_inr a).comp _ _ (isLocalDiffeomorphAt_inr _)
  injective := Sum.inr_injective.comp Sum.inr_injective
  preserves := (Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2
    (Manifold.Orientation.preserves_inr _ _)
  mem_tails _ := Iff.rfl
  mem_onEnd _ := Iff.rfl
  attach _ _ := rfl
  smooth := isLocalDiffeomorphAt_of_inverse (k := fun q => (-q.1, 2 - q.2))
    (contDiff_fst.neg.prodMk (contDiff_const.sub contDiff_snd))
    (contDiff_fst.neg.prodMk (contDiff_const.sub contDiff_snd))
    (fun q => by simp [toRight]) (fun q => by simp [toRight])
  injective_place := fun q q' h => by
    simp only [toRight, Prod.mk.injEq, neg_inj, sub_right_inj] at h
    exact Prod.ext h.1 h.2
  preserves_lift := preserves_lift_affine (a := fun t => -t) (b := fun t => 2 - t) (.inr rfl)
    hasDerivAt_neg fun t => (hasDerivAt_id t).const_sub 2

/-- Every point of the three fillings is in one arm. -/
theorem exists_arm (x : Arms A B C) :
    ∃ (F : Filling Y) (ι : F.carrier → Arms A B C) (j : ℝ × ℝ → ℝ × ℝ) (a : F.carrier),
      IsArm A B C F ι j ∧ ι a = x := by
  rcases x with a | b | c
  · exact ⟨A, _, _, a, isArm_left A B C, rfl⟩
  · exact ⟨B, _, _, b, isArm_top A B C, rfl⟩
  · exact ⟨C, _, _, c, isArm_right A B C, rfl⟩

variable {A B C}

theorem IsArm.isLocalDiffeomorphAt_prod {F : Filling Y} {ι : F.carrier → Arms A B C}
    {j : ℝ × ℝ → ℝ × ℝ} (h : IsArm A B C F ι j) (p : ℝ × F.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ (Prod.map id ι) p :=
  ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap (h.isLocalDiffeomorph p.2)

theorem IsArm.preservesAt_prod {F : Filling Y} {ι : F.carrier → Arms A B C}
    {j : ℝ × ℝ → ℝ × ℝ} (h : IsArm A B C F ι j) (p : ℝ × F.carrier) :
    (Manifold.lineOrientation.prod F.orientation).PreservesAt
      (Manifold.lineOrientation.prod (armsOrientation A B C)) (Prod.map id ι) p :=
  (Manifold.Orientation.preservesAt_id _ _).prodMap (h.preserves p.2) mdifferentiableAt_id
    ((h.isLocalDiffeomorph.contMDiff p.2).mdifferentiableAt (by simp))

theorem IsArm.isLocalDiffeomorphAt_attach {F : Filling Y} {ι : F.carrier → Arms A B C}
    {j : ℝ × ℝ → ℝ × ℝ} (h : IsArm A B C F ι j) {s : ℝ} {a : F.carrier}
    (ha : a ∈ range F.endMap) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ (attachMap A B C)
      (s, ι a) := by
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map id ι) (w := (s, a))
    (h.isLocalDiffeomorphAt_prod (s, a)) ?_
  rw [show attachMap A B C ∘ Prod.map id ι = pl A ∘ lift j ∘ Prod.map id F.coord from
    funext fun p => h.attach p.1 p.2]
  refine IsLocalDiffeomorphAt.comp _ _ ?_ (isLocalDiffeomorph_pl A _)
  exact IsLocalDiffeomorphAt.comp _ _
    (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap
      (F.isLocalDiffeomorphAt_coord ha)) (isLocalDiffeomorphAt_lift (h.smooth _))

theorem IsArm.preservesAt_attach {F : Filling Y} {ι : F.carrier → Arms A B C}
    {j : ℝ × ℝ → ℝ × ℝ} (h : IsArm A B C F ι j) {s : ℝ} {a : F.carrier}
    (ha : a ∈ range F.endMap) :
    (Manifold.lineOrientation.prod (armsOrientation A B C)).PreservesAt (planeOrientation A)
      (attachMap A B C) (s, ι a) := by
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id ι) (w := (s, a))
    (h.preservesAt_prod (s, a)) ?_
    ((h.isLocalDiffeomorphAt_attach ha).mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorphAt_prod (s, a)).mdifferentiableAt (by simp))
  rw [show attachMap A B C ∘ Prod.map id ι = pl A ∘ (lift j ∘ Prod.map id F.coord) from
    funext fun p => h.attach p.1 p.2]
  have hc := (F.contMDiffAt_coord ha).mdifferentiableAt (n := ∞) (by simp)
  have hl := (isLocalDiffeomorphAt_lift (p := Prod.map id F.coord (s, a))
    (h.smooth _)).mdifferentiableAt (n := ∞) (by simp)
  exact ((preserves_pl A) _).comp ((h.preserves_lift _).comp
    ((Manifold.Orientation.preservesAt_id _ _).prodMap (F.preservesAt_coord ha)
      mdifferentiableAt_id hc) hl (mdifferentiableAt_id.prodMap hc))
    ((isLocalDiffeomorph_pl A _).mdifferentiableAt (by simp))
    (hl.comp _ (mdifferentiableAt_id.prodMap hc))

variable (A B C)

/-- The glued points of the strips. -/
def glued : Opens (stripDomain A B C) :=
  ⟨{p | p.1.2 ∈ onEnd A B C}, (isOpen_onEnd A B C).preimage
    (continuous_snd.comp continuous_subtype_val)⟩

theorem injOn_attachMap :
    InjOn (fun p : stripDomain A B C => attachMap A B C p.1) (glued A B C) := by
  rintro ⟨⟨s, x⟩, hs, hx⟩ hxe ⟨⟨s', x'⟩, hs', hx'⟩ hxe' he
  replace hs : |s| < 2 := hs
  replace hs' : |s'| < 2 := hs'
  replace hxe : x ∈ onEnd A B C := hxe
  replace hxe' : x' ∈ onEnd A B C := hxe'
  replace he : attachMap A B C (s, x) = attachMap A B C (s', x') := he
  have key : ∀ {F : Filling Y} (t : ℝ) (z : Y.carrier), F.endMap (t, z) ∉
      F.endMap '' {p | -3 ≤ p.1} → t < -3 := fun t z h =>
    lt_of_not_ge fun h' => h ⟨(t, z), h', rfl⟩
  rw [abs_lt] at hs hs'
  rcases x with a | b | c <;> rcases x' with a' | b' | c' <;>
    obtain ⟨⟨t, z⟩, rfl⟩ := hxe <;> obtain ⟨⟨t', z'⟩, rfl⟩ := hxe' <;>
    have ht := key t z hx <;> have ht' := key t' z' hx' <;>
    simp only [attachMap, Sum.elim_inl, Sum.elim_inr, Filling.coord_endMap] at he <;>
    have he' := injective_pl A he <;>
    simp only [lift, toLeft, toTop, toRight, Prod.mk.injEq] at he'
  all_goals try (exfalso; linarith [he'.1, he'.2.1])
  all_goals
    obtain ⟨h₁, h₂, rfl⟩ := he'
    obtain rfl : s = s' := by linarith
    obtain rfl : t = t' := by linarith
    rfl

theorem isLocalDiffeomorphAt_attachMap_val (p : stripDomain A B C) (hp : p ∈ glued A B C) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞
      (fun q : stripDomain A B C => attachMap A B C q.1) p := by
  obtain ⟨⟨s, x⟩, h⟩ := p
  obtain ⟨F, ι, j, a, hF, rfl⟩ := exists_arm A B C x
  exact IsLocalDiffeomorphAt.comp (g := attachMap A B C) _ _
    (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) (stripDomain A B C) ⟨(s, ι a), h⟩)
    (hF.isLocalDiffeomorphAt_attach ((hF.mem_onEnd a).1 hp))

theorem exists_gluing : ∃ D : Manifold.OpenGluing (stripDomain A B C) (Plane A),
    D.U = glued A B C ∧
      (D.V : Set (Plane A)) = (fun q : stripDomain A B C => attachMap A B C q.1) '' glued A B C ∧
      D.σ = (fun q : stripDomain A B C => attachMap A B C q.1) ∧
      D.IsSmooth (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ := by
  have : Nonempty (stripDomain A B C) := ⟨⟨(0, Sum.inl (A.endMap (-4, Classical.arbitrary _))),
    by simp, fun h => by
      obtain ⟨⟨t, z⟩, ht : (-3 : ℝ) ≤ t, he⟩ := h
      cases A.injective_endMap he
      norm_num at ht⟩⟩
  exact Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt _ _ (injOn_attachMap A B C)
    (isLocalDiffeomorphAt_attachMap_val A B C)

/-- The gluing data of the tripod. -/
def gluing : Manifold.OpenGluing (stripDomain A B C) (Plane A) := (exists_gluing A B C).choose

theorem gluing_U : (gluing A B C).U = glued A B C := (exists_gluing A B C).choose_spec.1

theorem gluing_σ :
    (gluing A B C).σ = fun q : stripDomain A B C => attachMap A B C q.1 :=
  (exists_gluing A B C).choose_spec.2.2.1

theorem isSmooth_gluing : (gluing A B C).IsSmooth (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ :=
  (exists_gluing A B C).choose_spec.2.2.2

/-- The space of the tripod. -/
abbrev Space : Type := (gluing A B C).Space

instance : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ (Space A B C) :=
  Manifold.OpenGluing.isManifold (isSmooth_gluing A B C)

instance : T2Space (Space A B C) := by
  refine Manifold.OpenGluing.t2Space _ fun x y hx hy => ?_
  obtain ⟨⟨s, e⟩, he⟩ := x
  obtain ⟨F, ι, j, a, hF, rfl⟩ := exists_arm A B C e
  have ha : a ∉ range F.endMap := fun h => hx (by
    rw [gluing_U]
    exact (hF.mem_onEnd a).2 h)
  obtain ⟨⟨y₁, y₂, y₃⟩, rfl⟩ := surjective_pl A y
  set r : ℝ := |y₁| + |y₂| + 9 with hr
  let far : Set (Arms A B C) := {x | Sum.elim (· ∈ A.endMap '' {p | -r ≤ p.1})
    (Sum.elim (· ∈ B.endMap '' {p | -r ≤ p.1}) (· ∈ C.endMap '' {p | -r ≤ p.1})) x}
  have hfar : IsClosed far := isOpen_compl_iff.1 (isOpen_sum_iff.2
    ⟨(A.isClosed_image_ge _).isOpen_compl, isOpen_sum_iff.2
      ⟨(B.isClosed_image_ge _).isOpen_compl, (C.isClosed_image_ge _).isOpen_compl⟩⟩)
  refine ⟨{p | p.1.2 ∉ far}, pl A '' {p | |p.1| < |y₁| + 1 ∧ |p.2.1| < |y₂| + 1},
    hfar.isOpen_compl.preimage (continuous_snd.comp continuous_subtype_val),
    (isLocalDiffeomorph_pl A).isLocalHomeomorph.isOpenMap _
      ((isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const)),
    ?_, ⟨_, ⟨lt_add_one _, lt_add_one _⟩, rfl⟩, ?_⟩
  · show ι a ∉ far
    intro h
    have hsub : ι a ∈ far → a ∈ range F.endMap := fun h => (hF.mem_onEnd a).1 (by
      revert h
      rcases ι a with u | u | u <;> exact fun ⟨p, _, hp⟩ => ⟨p, hp⟩)
    exact ha (hsub h)
  · rintro ⟨⟨s', e'⟩, hs'⟩ he' hU ⟨⟨z₁, z₂, z₃⟩, ⟨h₁, h₂⟩, hz⟩
    replace he' : e' ∉ far := he'
    rw [gluing_σ] at hz
    rw [gluing_U] at hU
    replace hU : e' ∈ onEnd A B C := hU
    have hs : |s'| < 2 := hs'.1
    rw [abs_lt] at hs
    have b₁ := abs_lt.1 (show |z₁| < |y₁| + 1 from h₁)
    have b₂ := abs_lt.1 (show |z₂| < |y₂| + 1 from h₂)
    rcases e' with u | u | u <;> obtain ⟨⟨t, z⟩, rfl⟩ := hU <;>
      simp only [attachMap, Sum.elim_inl, Sum.elim_inr, Filling.coord_endMap] at hz <;>
      have hz' := injective_pl A hz <;>
      simp only [lift, toLeft, toTop, toRight, Prod.mk.injEq] at hz' <;>
      have ht : t < -r := lt_of_not_ge fun h => he' ⟨(t, z), h, rfl⟩
    all_goals linarith [hz'.1, hz'.2.1, abs_nonneg y₁, abs_nonneg y₂]

/-- The tripod has an orientation which is that of the plane and of the strips. -/
theorem exists_orientation : ∃ o : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 4)) (Space A B C),
    ((Manifold.lineOrientation.prod (armsOrientation A B C)).restrictOpens
      (stripDomain A B C)).Preserves o (gluing A B C).inl ∧
      (planeOrientation A).Preserves o (gluing A B C).inr := by
  refine Manifold.OpenGluing.exists_orientation
    ⟨fun x hx => ((isSmooth_gluing A B C).1 x hx).of_le (by simp),
      fun x hx => ((isSmooth_gluing A B C).2 x hx).of_le (by simp)⟩ _ _ fun p hp => ?_
  rw [gluing_U] at hp
  rw [gluing_σ]
  obtain ⟨⟨s, x⟩, h⟩ := p
  obtain ⟨F, ι, j, a, hF, rfl⟩ := exists_arm A B C x
  exact Manifold.Orientation.PreservesAt.comp (f := (Subtype.val : stripDomain A B C → _))
    (x := ⟨(s, ι a), h⟩) (hF.preservesAt_attach ((hF.mem_onEnd a).1 hp))
    (Manifold.Orientation.restrictOpens_preserves _ _ _)
    ((hF.isLocalDiffeomorphAt_attach ((hF.mem_onEnd a).1 hp)).mdifferentiableAt (by simp))
    ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) _ _).mdifferentiableAt one_ne_zero)

/-- The orientation of the tripod. -/
def orientation : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 4)) (Space A B C) :=
  (exists_orientation A B C).choose

/-- The plane over `Y` in the tripod. -/
def planeIn (p : ℝ × (ℝ × Y.carrier)) : Space A B C := (gluing A B C).inr (pl A p)

open Classical in
/-- The strips in the tripod, extended arbitrarily. -/
def stripIn (p : ℝ × Arms A B C) : Space A B C :=
  if h : p ∈ stripDomain A B C then (gluing A B C).inl ⟨p, h⟩
  else planeIn A B C (0, (0, Classical.arbitrary _))

theorem injective_planeIn : Injective (planeIn A B C) :=
  (gluing A B C).inr_injective.comp (injective_pl A)

theorem isLocalDiffeomorph_planeIn :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞
      (planeIn A B C) := fun p =>
  IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_pl A p)
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inr (isSmooth_gluing A B C) _)

theorem isLocalDiffeomorphAt_stripIn {p : ℝ × Arms A B C} (hp : p ∈ stripDomain A B C) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ (stripIn A B C) p := by
  refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j' := (gluing A B C).inl)
    (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) (stripDomain A B C) ⟨p, hp⟩)
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inl (isSmooth_gluing A B C) _)
    (.of_forall fun q => dif_pos q.2)

theorem preservesAt_stripIn {p : ℝ × Arms A B C} (hp : p ∈ stripDomain A B C) :
    (Manifold.lineOrientation.prod (armsOrientation A B C)).PreservesAt (orientation A B C)
      (stripIn A B C) p := by
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (j := (Subtype.val : stripDomain A B C → ℝ × Arms A B C)) (w := ⟨p, hp⟩)
    (Manifold.Orientation.restrictOpens_preserves _ _ _) ?_
    ((isLocalDiffeomorphAt_stripIn A B C hp).mdifferentiableAt (by simp))
    ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) _ _).mdifferentiableAt one_ne_zero)
  rw [show stripIn A B C ∘ Subtype.val = (gluing A B C).inl from funext fun q => dif_pos q.2]
  exact (exists_orientation A B C).choose_spec.1 _

/-- On its end an arm is the place of the strip in the plane. -/
theorem IsArm.stripIn_endMap {F : Filling Y} {ι : F.carrier → Arms A B C} {j : ℝ × ℝ → ℝ × ℝ}
    (h : IsArm A B C F ι j) {s t : ℝ} (hs : |s| < 2) (ht : t < -3) (z : Y.carrier) :
    stripIn A B C (s, ι (F.endMap (t, z))) = planeIn A B C (lift j (s, (t, z))) := by
  have hmem : (s, ι (F.endMap (t, z))) ∈ stripDomain A B C := ⟨hs, fun hT => by
    obtain ⟨⟨t', z'⟩, ht' : (-3 : ℝ) ≤ t', he⟩ := (h.mem_tails _).1 hT
    cases F.injective_endMap he
    linarith⟩
  have hU : (⟨_, hmem⟩ : stripDomain A B C) ∈ (gluing A B C).U := by
    rw [gluing_U]
    exact (h.mem_onEnd _).2 (mem_range_self _)
  rw [stripIn, dif_pos hmem, ← (gluing A B C).inr_σ hU, gluing_σ]
  show (gluing A B C).inr (attachMap A B C (s, ι (F.endMap (t, z)))) = _
  rw [h.attach, Filling.coord_endMap]
  rfl

/-- A point of the strips off the ends is not in the plane. -/
theorem stripIn_ne_planeIn {p : ℝ × Arms A B C} (hp : p ∈ stripDomain A B C)
    (he : p.2 ∉ onEnd A B C) (q : ℝ × (ℝ × Y.carrier)) :
    stripIn A B C p ≠ planeIn A B C q := by
  intro h
  rw [stripIn, dif_pos hp] at h
  obtain ⟨hU, -⟩ := (gluing A B C).inl_eq_inr_iff.1 h
  rw [gluing_U] at hU
  exact he hU

theorem injOn_stripIn : InjOn (stripIn A B C) (stripDomain A B C) := fun p hp q hq h => by
  rw [stripIn, dif_pos (show p ∈ stripDomain A B C from hp), stripIn,
    dif_pos (show q ∈ stripDomain A B C from hq)] at h
  exact congrArg Subtype.val ((gluing A B C).inl_injective h)

/-- Every point of the tripod is in the plane or in a strip. -/
theorem exists_planeIn_or_stripIn (x : Space A B C) :
    (∃ q, planeIn A B C q = x) ∨ ∃ p ∈ stripDomain A B C, stripIn A B C p = x := by
  obtain ⟨p | q, rfl⟩ := (gluing A B C).surjective_proj x
  · exact .inr ⟨p.1, p.2, dif_pos p.2⟩
  · obtain ⟨r, rfl⟩ := surjective_pl A q
    exact .inl ⟨r, rfl⟩

end BordismPresentation.Signature.Tripod
