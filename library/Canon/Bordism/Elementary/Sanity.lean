/-
Tests for elementary cobordisms.
-/
import Canon.Bordism.Elementary
import Canon.Bordism.DisjointUnion
import Canon.Bordism.Morse
import Canon.Bordism.Morse.Sanity
import Canon.Bordism.Reverse
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.CutMorse
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.Bordism.DiscHeight
import Canon.Lemmas.Bordism.ElementarySlab
import Canon.Lemmas.Bordism.EndsConnected
import Canon.Lemmas.Bordism.MorseAdapted
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Bordism.MorseModelsPants
import Canon.Lemmas.Bordism.MorsePeel
import Canon.Lemmas.Bordism.MorseSlicing
import Canon.Lemmas.Bordism.MorseTorus
import Canon.Lemmas.Bordism.MorseTwoLevels
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Bordism.TrivialCobordism
import Canon.Lemmas.Bordism.TwoDim

/-!
# Tests for `Canon.Bordism.Elementary`

* Examples: a connected bordism between its two ends has its own form; the cylinder over the
  circle, and the part of it between any two levels of the height function, is a union of
  cylinders; the disc with its radial height function is elementary with the form of the disc,
  and the reversed disc with the form of the reversed disc; the disjoint union of a disc and a
  cylinder is elementary, a union of one cylinder and one disc; two cylinders side by side are
  a trivial cobordism.
* Non-examples: the disc is not a union of cylinders (it is not a trivial cobordism), the
  cylinder has no component of the form of a disc, and in the union of a disc and a cylinder the
  component of the form of a disc is the disc, not the cylinder; a disc beside a cylinder is not
  a trivial cobordism, and neither is the pair of pants, cut by any Morse function, nor a single
  level of the cylinder, nor the cylinder between the level `0` and a level above `1`, which no
  point reaches.
* Properties: a trivial cobordism is one that is elementary with the form of a cylinder at each
  of its points, and each of its components joins the two levels, which are different; read
  backwards it is again a trivial cobordism, and if it is connected it has one incoming circle;
  the component of the form `E` meets the lower level exactly when `E` has an incoming circle
  and the upper level exactly when it has an outgoing one; the form only depends on `E` up to
  equivalence of bordisms; reversing the direction of time exchanges the two ends; in a slicing
  of a Morse function, a component of the form of a disc with outgoing boundary contains no
  circle of the lower level.
* The form named by a number: the disc, cut by its radial height function or by any Morse
  function adapted to it, is of the kind `0` and of no other kind, the reversed disc of the kind
  `2` only, the pair of pants and the reversed pair of pants of the kind `1` only; the cylinder
  and the union of two discs are of no kind; the exceptional component meets the lower level
  unless the kind is `0` and the upper level unless it is `2`, and has as many circles at each
  level as its form.
* By index: the whole of a bordism, between the levels `0` and `1` of a Morse function adapted
  to it, is an elementary cobordism exactly when the function has one critical point, at this
  point and of its index.  So the disc, cut by any Morse function with one critical point, is an
  elementary cobordism of index `0` only, the disc with incoming boundary of index `2` only, the
  two pairs of pants of index `1` only; the disc with its radial height function is one at its
  centre, for every lower level beneath the critical value, and the union of a disc and a
  cylinder is one at a minimum in the disc.  The cylinder and the union of two discs, cut by any
  Morse function, are not elementary cobordisms, nor is a union of a disc and a cylinder with
  three critical points, nor the disc between the levels `-1` and `1`, or between its critical
  level and `1`.  The marked point of an elementary cobordism is the only critical point between
  the two levels, which are regular and lie between `0` and `1`; it is non-degenerate, and its
  index, the number of negative eigenvalues of its Hessian, is at most `2`; the form is a disc
  with outgoing boundary for the index `0`, a disc with incoming boundary for `2`, a pair of
  pants for `1`; reversing the direction of time replaces the index `k` by `2 - k`.
* Morse decompositions: every slab of a slicing of a Morse function with a critical point is an
  elementary cobordism at exactly one point, its critical point, and of one index, the index of
  this point; so a torus, cut by a Morse function with four critical points, is cut into four
  elementary cobordisms, of the indices `0`, `1`, `1` and `2`; a Morse function without critical
  points has no elementary part; an elementary cobordism changes the number of circles by one; a
  Morse function without critical points makes the bordism a trivial cobordism, and the two
  levels of a trivial cobordism have the same number of circles.
* Operators: a connected elementary cobordism has the circles of its form, none and one for the
  index `0`, one and none for the index `2`, two and one or one and two for the index `1`; cut
  in one slab, its operator is the unit of the Frobenius algebra for the index `0`, the counit
  for the index `2`, the product or the coproduct for the index `1`; the disc, the reversed
  disc and the two pairs of pants are such cobordisms.
-/

namespace BordismB

namespace ElementarySanity

open scoped Manifold ContDiff
open Set

variable {M N M' N' : ClosedOrientedManifold 1}

/-! ### General properties -/

/-- Property. The distinguished point of an elementary cobordism lies between the two
levels. -/
theorem IsElementaryBetween.mem_Icc {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} {E : BordismB M' N'} (h : IsElementaryBetween W f a b x E) :
    f x ∈ Icc a b :=
  h.1

/-- A component of the form `E` meets the lower level exactly when `E` has an incoming
circle. -/
theorem HasFormBetween.exists_apply_eq_left_iff {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} {x : W.carrier} {E : BordismB M' N'} (h : HasFormBetween W f a b x E) :
    (∃ y ∈ connectedComponentIn (f ⁻¹' Icc a b) x, f y = a) ↔ Nonempty M'.carrier := by
  obtain ⟨e, he, -⟩ := h
  constructor
  · rintro ⟨y, hy, hya⟩
    have h1 : e ⟨y, hy⟩ ∈ E.inCollar '' {p | p.1.1 0 = 0} := he ▸ mem_image_of_mem e hya
    obtain ⟨p, -, -⟩ := h1
    exact ⟨p.2⟩
  · rintro ⟨m⟩
    have h1 : E.inCollar (Manifold.halfLineMk 0, m) ∈ e '' {y | f y = a} :=
      he ▸ mem_image_of_mem _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
    obtain ⟨y, hy, -⟩ := h1
    exact ⟨y, y.2, hy⟩

/-- A component of the form `E` meets the upper level exactly when `E` has an outgoing
circle. -/
theorem HasFormBetween.exists_apply_eq_right_iff {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} {x : W.carrier} {E : BordismB M' N'} (h : HasFormBetween W f a b x E) :
    (∃ y ∈ connectedComponentIn (f ⁻¹' Icc a b) x, f y = b) ↔ Nonempty N'.carrier := by
  obtain ⟨e, -, he⟩ := h
  constructor
  · rintro ⟨y, hy, hyb⟩
    have h1 : e ⟨y, hy⟩ ∈ E.outCollar '' {p | p.1.1 0 = 0} := he ▸ mem_image_of_mem e hyb
    obtain ⟨p, -, -⟩ := h1
    exact ⟨p.2⟩
  · rintro ⟨m⟩
    have h1 : E.outCollar (Manifold.halfLineMk 0, m) ∈ e '' {y | f y = b} :=
      he ▸ mem_image_of_mem _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
    obtain ⟨y, hy, -⟩ := h1
    exact ⟨y, y.2, hy⟩

/-- Property. In an elementary cobordism the component of the form `E` meets the lower level
exactly when `E` has an incoming circle: it does for a cylinder, a disc with incoming boundary
and a pair of pants, and it does not for a disc with outgoing boundary. -/
theorem IsElementaryBetween.exists_apply_eq_left_iff {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} {x : W.carrier} {E : BordismB M' N'} (h : IsElementaryBetween W f a b x E) :
    (∃ y ∈ connectedComponentIn (f ⁻¹' Icc a b) x, f y = a) ↔ Nonempty M'.carrier :=
  HasFormBetween.exists_apply_eq_left_iff h.2.1

/-- Property. In an elementary cobordism the component of the form `E` meets the upper level
exactly when `E` has an outgoing circle. -/
theorem IsElementaryBetween.exists_apply_eq_right_iff {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} {x : W.carrier} {E : BordismB M' N'} (h : IsElementaryBetween W f a b x E) :
    (∃ y ∈ connectedComponentIn (f ⁻¹' Icc a b) x, f y = b) ↔ Nonempty N'.carrier :=
  HasFormBetween.exists_apply_eq_right_iff h.2.1

/-- If the whole bordism is connected and lies between the levels `a` and `b`, with its incoming
end at the level `a` and its outgoing end at the level `b`, it has its own form. -/
theorem hasFormBetween_self {W : BordismB M N} [ConnectedSpace W.carrier] {f : W.carrier → ℝ}
    {a b : ℝ} (hf : ∀ y, f y ∈ Icc a b) (ha : f ⁻¹' {a} = W.inCollar '' {p | p.1.1 0 = 0})
    (hb : f ⁻¹' {b} = W.outCollar '' {p | p.1.1 0 = 0}) (x : W.carrier) :
    HasFormBetween W f a b x W := by
  have hS : f ⁻¹' Icc a b = univ := eq_univ_of_forall hf
  have hK : connectedComponentIn (f ⁻¹' Icc a b) x = univ := by
    rw [hS, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  refine ⟨(Homeomorph.setCongr hK).trans (Homeomorph.Set.univ _), ?_, ?_⟩
  · rw [← ha]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hK ▸ mem_univ z⟩, hz, rfl⟩
  · rw [← hb]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hK ▸ mem_univ z⟩, hz, rfl⟩

/-- Example. A connected bordism that lies between the levels `a` and `b` of a function, with
its incoming end at the level `a` and its outgoing end at the level `b`, is elementary of its
own form: it has one component and no cylinder beside it. -/
theorem isElementaryBetween_self {W : BordismB M N} [ConnectedSpace W.carrier] {f : W.carrier → ℝ}
    {a b : ℝ} (hf : ∀ y, f y ∈ Icc a b) (ha : f ⁻¹' {a} = W.inCollar '' {p | p.1.1 0 = 0})
    (hb : f ⁻¹' {b} = W.outCollar '' {p | p.1.1 0 = 0}) (x : W.carrier) :
    IsElementaryBetween W f a b x W := by
  refine ⟨hf x, hasFormBetween_self hf ha hb x, fun y _ hy => ?_⟩
  have hS : f ⁻¹' Icc a b = univ := eq_univ_of_forall hf
  rw [hS, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at hy
  exact absurd (mem_univ y) hy

/-! ### Cylinders -/

/-- The cylinder over a connected manifold is connected. -/
theorem connectedSpace_cylinder (M : ClosedOrientedManifold 1) [ConnectedSpace M.carrier] :
    ConnectedSpace (cylinder M).carrier := by
  have : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  exact (cylinderDiffeomorph M).toHomeomorph.symm.surjective.connectedSpace
    (cylinderDiffeomorph M).toHomeomorph.symm.continuous

/-- Example. The cylinder over the circle, between the levels `0` and `1` of its height
function, is a trivial cobordism: it is elementary with the form of a cylinder at each of its
points, that is, a union of cylinders (here a single one). -/
theorem isElementaryBetween_cylinder (x : (cylinder circle).carrier) :
    IsElementaryBetween (cylinder circle) (cylinderHeight circle) 0 1 x (cylinder circle) := by
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (cylinder circle).carrier := connectedSpace_cylinder circle
  exact isElementaryBetween_self (cylinderHeight_mem_Icc circle)
    (cylinderHeight_preimage_zero circle) (cylinderHeight_preimage_one circle) x

/-- The part of the cylinder over a connected manifold between two levels is connected. -/
theorem isPreconnected_cylinderHeight_preimage_Icc (M : ClosedOrientedManifold 1)
    [ConnectedSpace M.carrier] (a b : ℝ) :
    IsPreconnected (cylinderHeight M ⁻¹' Icc a b) := by
  set D := (cylinderDiffeomorph M).toHomeomorph with hD
  have h : cylinderHeight M ⁻¹' Icc a b =
      D.symm '' ((Subtype.val ⁻¹' Icc a b : Set (Icc (0 : ℝ) 1)) ×ˢ (univ : Set M.carrier)) := by
    ext y
    constructor
    · intro hy
      refine ⟨D y, ⟨hy, mem_univ _⟩, D.symm_apply_apply y⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      have : cylinderHeight M (D.symm p) = p.1 := cylinderHeight_symm_apply M p.1 p.2
      rw [mem_preimage, this]
      exact hp
  rw [h]
  refine (IsPreconnected.prod ?_ isPreconnected_univ).image _ D.symm.continuous.continuousOn
  have hI : (Subtype.val ⁻¹' Icc a b : Set (Icc (0 : ℝ) 1)) =
      Subtype.val ⁻¹' (Icc a b ∩ Icc 0 1) := by
    ext t
    simp only [mem_preimage, mem_inter_iff, t.2, and_true]
  rw [hI]
  have hc : IsPreconnected (Icc a b ∩ Icc (0 : ℝ) 1) := by
    rw [Icc_inter_Icc]
    exact isPreconnected_Icc
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 inter_subset_right]

/-- **A cylinder cut between two levels is a cylinder.**  The part of the cylinder over a
connected manifold between the levels `a < b` of the height function is homeomorphic to the
whole cylinder, the level `a` going to the incoming end and the level `b` to the outgoing
end. -/
theorem hasFormBetween_cylinderHeight (M : ClosedOrientedManifold 1) [ConnectedSpace M.carrier]
    {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) {x : (cylinder M).carrier}
    (hx : cylinderHeight M x ∈ Icc a b) :
    HasFormBetween (cylinder M) (cylinderHeight M) a b x (cylinder M) := by
  set D := (cylinderDiffeomorph M).toHomeomorph with hD
  have hK : connectedComponentIn (cylinderHeight M ⁻¹' Icc a b) x =
      cylinderHeight M ⁻¹' Icc a b :=
    (isPreconnected_cylinderHeight_preimage_Icc M a b).connectedComponentIn hx
  have hba : 0 < b - a := sub_pos.2 hab
  have hmem : ∀ y : connectedComponentIn (cylinderHeight M ⁻¹' Icc a b) x,
      cylinderHeight M y ∈ Icc a b := fun y =>
    (connectedComponentIn_subset _ _ y.2 :
      (y : (cylinder M).carrier) ∈ cylinderHeight M ⁻¹' Icc a b)
  have hto : ∀ y : connectedComponentIn (cylinderHeight M ⁻¹' Icc a b) x,
      (cylinderHeight M y - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨div_nonneg (sub_nonneg.2 (hmem y).1) hba.le,
      (div_le_one hba).2 (sub_le_sub_right (hmem y).2 a)⟩
  have hinv : ∀ z : (cylinder M).carrier,
      (b - a) * cylinderHeight M z + a ∈ Icc (0 : ℝ) 1 := fun z => by
    have hz := cylinderHeight_mem_Icc M z
    constructor
    · nlinarith [hz.1]
    · nlinarith [hz.1, hz.2]
  have hheight : ∀ (t : Icc (0 : ℝ) 1) (w : M.carrier),
      cylinderHeight M (D.symm (t, w)) = t := fun t w => cylinderHeight_symm_apply M t w
  have hsnd : ∀ (t : Icc (0 : ℝ) 1) (w : M.carrier), (D (D.symm (t, w))).2 = w := fun t w => by
    rw [D.apply_symm_apply]
  have hfst : ∀ y : (cylinder M).carrier, ((D y).1 : ℝ) = cylinderHeight M y := fun y => rfl
  have hinv' : ∀ z : (cylinder M).carrier,
      D.symm (⟨(b - a) * cylinderHeight M z + a, hinv z⟩, (D z).2) ∈
        connectedComponentIn (cylinderHeight M ⁻¹' Icc a b) x := fun z => by
    rw [hK, mem_preimage, hheight]
    have hz := cylinderHeight_mem_Icc M z
    constructor
    · nlinarith [hz.1]
    · nlinarith [hz.1, hz.2]
  let e : connectedComponentIn (cylinderHeight M ⁻¹' Icc a b) x ≃ₜ (cylinder M).carrier :=
    { toFun := fun y => D.symm (⟨(cylinderHeight M y - a) / (b - a), hto y⟩, (D y).2)
      invFun := fun z => ⟨D.symm (⟨(b - a) * cylinderHeight M z + a, hinv z⟩, (D z).2), hinv' z⟩
      left_inv := fun y => by
        apply Subtype.ext
        simp only [hheight, hsnd]
        have e1 : (b - a) * ((cylinderHeight M y - a) / (b - a)) + a = cylinderHeight M y := by
          field_simp
          ring
        have e2 : (⟨(b - a) * ((cylinderHeight M y - a) / (b - a)) + a, by
            rw [e1]; exact cylinderHeight_mem_Icc M y⟩ : Icc (0 : ℝ) 1) = (D y).1 :=
          Subtype.ext e1
        rw [e2]
        exact D.symm_apply_apply y
      right_inv := fun z => by
        simp only [hheight, hsnd]
        have e1 : ((b - a) * cylinderHeight M z + a - a) / (b - a) = cylinderHeight M z := by
          field_simp
          ring
        have e2 : (⟨((b - a) * cylinderHeight M z + a - a) / (b - a), by
            rw [e1]; exact cylinderHeight_mem_Icc M z⟩ : Icc (0 : ℝ) 1) = (D z).1 :=
          Subtype.ext e1
        rw [e2]
        exact D.symm_apply_apply z
      continuous_toFun := by
        have hc : Continuous (cylinderHeight M) := (contMDiff_cylinderHeight M).continuous
        refine D.symm.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_)
        · exact ((hc.comp continuous_subtype_val).sub continuous_const).div_const _
        · exact (continuous_snd.comp D.continuous).comp continuous_subtype_val
      continuous_invFun := by
        have hc : Continuous (cylinderHeight M) := (contMDiff_cylinderHeight M).continuous
        refine Continuous.subtype_mk (D.symm.continuous.comp
          (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_)) _
        · exact (continuous_const.mul hc).add continuous_const
        · exact continuous_snd.comp D.continuous }
  have he : ∀ y, cylinderHeight M (e y) = (cylinderHeight M y - a) / (b - a) := fun y =>
    hheight _ _
  refine ⟨e, ?_, ?_⟩
  · rw [← cylinderHeight_preimage_zero]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : cylinderHeight M y = a := hy
      rw [mem_preimage, he, hy']
      simp
    · intro hz
      have hz' : cylinderHeight M z = 0 := hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have := he (e.symm z)
      rw [e.apply_symm_apply, hz'] at this
      have h3 : cylinderHeight M (e.symm z) - a = 0 := by
        rcases div_eq_zero_iff.1 this.symm with h | h
        · exact h
        · exact absurd h hba.ne'
      change cylinderHeight M (e.symm z) = a
      linarith
  · rw [← cylinderHeight_preimage_one]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : cylinderHeight M y = b := hy
      rw [mem_preimage, he, hy']
      exact div_self hba.ne'
    · intro hz
      have hz' : cylinderHeight M z = 1 := hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have := he (e.symm z)
      rw [e.apply_symm_apply, hz'] at this
      have h3 : cylinderHeight M (e.symm z) - a = b - a := by
        have := (eq_div_iff hba.ne').1 this
        linarith
      change cylinderHeight M (e.symm z) = b
      linarith

/-- Example. The part of the cylinder over the circle between two levels `a < b` of the height
function is again a union of cylinders: it is elementary with the form of a cylinder at each of
its points. -/
theorem isElementaryBetween_cylinder_slab {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1)
    {x : (cylinder circle).carrier} (hx : cylinderHeight circle x ∈ Icc a b) :
    IsElementaryBetween (cylinder circle) (cylinderHeight circle) a b x (cylinder circle) := by
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  refine ⟨hx, hasFormBetween_cylinderHeight circle h0 hab h1 hx, fun y hy hy' => ?_⟩
  rw [(isPreconnected_cylinderHeight_preimage_Icc circle a b).connectedComponentIn hx] at hy'
  exact absurd hy hy'

/-! ### Trivial cobordisms -/

/-- Property. A part of a bordism is a trivial cobordism exactly when it is elementary with the
form of a cylinder at each of its points: no component is exceptional. -/
theorem isTrivialBetween_iff_isElementaryBetween {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} :
    IsTrivialBetween W f a b ↔
      ∀ x, f x ∈ Icc a b → IsElementaryBetween W f a b x (cylinder circle) :=
  ⟨fun h x hx => ⟨hx, h x hx, fun y hy _ => h y hy⟩, fun h x hx => (h x hx).2.1⟩

/-- Property. In a trivial cobordism every component joins the two levels: it contains a point
of the lower level and a point of the upper level. -/
theorem IsTrivialBetween.exists_apply_eq {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsTrivialBetween W f a b) {x : W.carrier} (hx : f x ∈ Icc a b) :
    (∃ y ∈ connectedComponentIn (f ⁻¹' Icc a b) x, f y = a) ∧
      ∃ y ∈ connectedComponentIn (f ⁻¹' Icc a b) x, f y = b :=
  ⟨(HasFormBetween.exists_apply_eq_left_iff (h x hx)).2 ⟨(1 : Circle)⟩,
    (HasFormBetween.exists_apply_eq_right_iff (h x hx)).2 ⟨(1 : Circle)⟩⟩

/-- Example. The cylinder over the circle, between the levels `0` and `1` of its height
function, is a trivial cobordism. -/
theorem isTrivialBetween_cylinder :
    IsTrivialBetween (cylinder circle) (cylinderHeight circle) 0 1 :=
  fun x _ => (isElementaryBetween_cylinder x).2.1

/-- Example. The part of the cylinder over the circle between two levels `a < b` of the height
function is a trivial cobordism. -/
theorem isTrivialBetween_cylinder_slab {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) :
    IsTrivialBetween (cylinder circle) (cylinderHeight circle) a b :=
  fun _ hx => (isElementaryBetween_cylinder_slab h0 hab h1 hx).2.1

/-- Property. **The two levels of a trivial cobordism are different.**  If the part of a bordism
between the levels `a` and `b` is a trivial cobordism and is not empty, then `a < b`: on each
component the points of the lower level form the incoming circle of a cylinder and the points
of the upper level its outgoing circle, and these two circles are disjoint. -/
theorem IsTrivialBetween.lt {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsTrivialBetween W f a b) {x : W.carrier} (hx : f x ∈ Icc a b) : a < b := by
  refine lt_of_le_of_ne (hx.1.trans hx.2) ?_
  rintro rfl
  obtain ⟨e, he, he'⟩ := h x hx
  have h1 : (cylinder circle).inCollar (Manifold.halfLineMk 0, (1 : Circle)) ∈
      (cylinder circle).outCollar '' {p | p.1.1 0 = 0} := by
    rw [← he', he]
    exact mem_image_of_mem _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  obtain ⟨q, -, hq⟩ := h1
  exact Set.disjoint_left.1 (cylinder circle).disjoint_range ⟨_, rfl⟩ ⟨q, hq⟩

/-- Property. A part without points is a trivial cobordism, the union of no cylinder: if no point
of the bordism has its value in `[a, b]`, then the part between the levels `a` and `b` is a
trivial cobordism. -/
theorem isTrivialBetween_of_forall_notMem {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : ∀ x, f x ∉ Icc a b) : IsTrivialBetween W f a b :=
  fun x hx => absurd hx (h x)

/-- Property. Between a level `a` and a lower level `b < a` there is no point, so this part is a
trivial cobordism, the union of no cylinder; whereas a part that has a point and is a trivial
cobordism has `a < b` (`IsTrivialBetween.lt`). -/
theorem isTrivialBetween_of_lt {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ} (h : b < a) :
    IsTrivialBetween W f a b :=
  isTrivialBetween_of_forall_notMem fun _ hx => absurd (hx.1.trans hx.2) (not_le.2 h)

/-- Example. The cylinder over the circle has no point above the level `1` of its height
function: between two levels `1 < a` and `b` its part is empty, the union of no cylinder. -/
theorem isTrivialBetween_cylinder_of_one_lt {a b : ℝ} (ha : 1 < a) :
    IsTrivialBetween (cylinder circle) (cylinderHeight circle) a b :=
  isTrivialBetween_of_forall_notMem fun x hx =>
    absurd ((cylinderHeight_mem_Icc circle x).2) (not_le.2 (ha.trans_le hx.1))

/-- Non-example. The part of the cylinder over the circle between a level `a` of the height
function and the same level is a single circle, and it is not a trivial cobordism: it is not
empty, and the two levels of a trivial cobordism are different. -/
theorem not_isTrivialBetween_cylinder_level {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ¬ IsTrivialBetween (cylinder circle) (cylinderHeight circle) a a := by
  intro h
  obtain ⟨m⟩ : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  have hx : cylinderHeight circle ((cylinderDiffeomorph circle).symm (⟨a, ha⟩, m)) ∈
      Icc a a := by
    rw [cylinderHeight_symm_apply]
    exact ⟨le_rfl, le_rfl⟩
  exact lt_irrefl a (IsTrivialBetween.lt h hx)

/-- Non-example. The cylinder over the circle is not a trivial cobordism between the level `0`
and a level `b > 1` of its height function: no point of it lies on the level `b`, whereas every
component of a trivial cobordism reaches its upper level. -/
theorem not_isTrivialBetween_cylinder_of_one_lt {b : ℝ} (hb : 1 < b) :
    ¬ IsTrivialBetween (cylinder circle) (cylinderHeight circle) 0 b := by
  intro h
  obtain ⟨m⟩ : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  have hx : cylinderHeight circle ((cylinderDiffeomorph circle).symm (⟨0, by simp⟩, m)) ∈
      Icc 0 b := by
    rw [cylinderHeight_symm_apply]
    exact ⟨le_rfl, zero_le_one.trans hb.le⟩
  obtain ⟨-, y, -, hy⟩ := IsTrivialBetween.exists_apply_eq h hx
  have h1 := (cylinderHeight_mem_Icc circle y).2
  linarith

/-! ### Equivalent forms and reversal of time -/

/-- The form of a component only depends on the bordism `E` up to equivalence of bordisms. -/
theorem HasFormBetween.of_equiv {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} {E E' : BordismB M' N'} (h : HasFormBetween W f a b x E)
    (hE : E.Equiv E') : HasFormBetween W f a b x E' := by
  obtain ⟨e, he1, he2⟩ := h
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := hE
  refine ⟨e.trans ψ.toHomeomorph, ?_, ?_⟩
  · have h1 : (e.trans ψ.toHomeomorph) '' {y | f y = a} = ψ '' (e '' {y | f y = a}) :=
      (image_image ψ e _).symm
    rw [h1, he1, image_image]
    refine image_congr fun p hp => hin p ?_
    have hp' : p.1.1 0 = 0 := hp
    rw [hp']
    exact hε
  · have h1 : (e.trans ψ.toHomeomorph) '' {y | f y = b} = ψ '' (e '' {y | f y = b}) :=
      (image_image ψ e _).symm
    rw [h1, he2, image_image]
    refine image_congr fun p hp => hout p ?_
    have hp' : p.1.1 0 = 0 := hp
    rw [hp']
    exact hε'

/-- Property. The form of the exceptional component only depends on the bordism `E` up to
equivalence of bordisms. -/
theorem IsElementaryBetween.of_equiv {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} {E E' : BordismB M' N'} (h : IsElementaryBetween W f a b x E)
    (hE : E.Equiv E') : IsElementaryBetween W f a b x E' :=
  ⟨h.1, HasFormBetween.of_equiv h.2.1 hE, h.2.2⟩

/-- The cylinder has a homeomorphism onto itself that exchanges its two ends. -/
theorem exists_cylinder_flip (M : ClosedOrientedManifold 1) :
    ∃ φ : (cylinder M).carrier ≃ₜ (cylinder M).carrier,
      ∀ z, cylinderHeight M (φ z) = 1 - cylinderHeight M z := by
  set D := (cylinderDiffeomorph M).toHomeomorph with hD
  refine ⟨D.trans ((Homeomorph.prodCongr unitInterval.symmHomeomorph
    (Homeomorph.refl M.carrier)).trans D.symm), fun z => ?_⟩
  have h1 : cylinderHeight M (D.symm (unitInterval.symm (D z).1, (D z).2)) =
      unitInterval.symm (D z).1 := cylinderHeight_symm_apply M _ _
  exact h1.trans (unitInterval.coe_symm_eq _)

/-- Reversing the direction of time carries a component of the form `E` to a component of the
form of the reversed bordism. -/
theorem HasFormBetween.reverse {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ} {x : W.carrier}
    {E : BordismB M' N'} (h : HasFormBetween W f a b x E) (c : ℝ) :
    HasFormBetween W.reverse (fun y => c - f y) (c - b) (c - a) x E.reverse := by
  obtain ⟨e, he1, he2⟩ := h
  have hS : (fun y : W.carrier => c - f y) ⁻¹' Icc (c - b) (c - a) = f ⁻¹' Icc a b := by
    ext y
    simp only [mem_preimage, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hK : connectedComponentIn ((fun y : W.carrier => c - f y) ⁻¹' Icc (c - b) (c - a)) x =
      connectedComponentIn (f ⁻¹' Icc a b) x := by rw [hS]
  refine ⟨(Homeomorph.setCongr hK).trans e, ?_, ?_⟩
  · refine Eq.trans ?_ he2
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : c - f y.1 = c - b := hy
      exact ⟨⟨y.1, hK.subset y.2⟩, (by linarith : f y.1 = b), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : f y.1 = b := hy
      exact ⟨⟨y.1, hK.symm.subset y.2⟩, (by rw [hy'] : c - f y.1 = c - b), rfl⟩
  · refine Eq.trans ?_ he1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : c - f y.1 = c - a := hy
      exact ⟨⟨y.1, hK.subset y.2⟩, (by linarith : f y.1 = a), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : f y.1 = a := hy
      exact ⟨⟨y.1, hK.symm.subset y.2⟩, (by rw [hy'] : c - f y.1 = c - a), rfl⟩

/-- Reversing the direction of time carries a component of the form of a cylinder to a
component of the form of a cylinder: the cylinder is turned upside down. -/
theorem HasFormBetween.reverse_cylinder {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} (h : HasFormBetween W f a b x (cylinder circle)) (c : ℝ) :
    HasFormBetween W.reverse (fun y => c - f y) (c - b) (c - a) x (cylinder circle) := by
  obtain ⟨e, he1, he2⟩ := HasFormBetween.reverse h c
  obtain ⟨φ, hφ⟩ := exists_cylinder_flip circle
  have hflip : ∀ t : ℝ, φ '' (cylinderHeight circle ⁻¹' {t}) =
      cylinderHeight circle ⁻¹' {1 - t} := by
    intro t
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : cylinderHeight circle w = t := hw
      rw [mem_preimage, hφ, hw']
      rfl
    · intro hz
      have hz' : cylinderHeight circle z = 1 - t := hz
      refine ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
      have h1 := hφ (φ.symm z)
      rw [φ.apply_symm_apply, hz'] at h1
      change cylinderHeight circle (φ.symm z) = t
      linarith
  refine ⟨e.trans φ, ?_, ?_⟩
  · refine ((image_image φ e _).symm).trans ((congrArg (fun S => φ '' S) he1).trans ?_)
    change φ '' ((cylinder circle).outCollar '' {p | p.1.1 0 = 0}) = _
    rw [← cylinderHeight_preimage_one, hflip, ← cylinderHeight_preimage_zero, sub_self]
  · refine ((image_image φ e _).symm).trans ((congrArg (fun S => φ '' S) he2).trans ?_)
    change φ '' ((cylinder circle).inCollar '' {p | p.1.1 0 = 0}) = _
    rw [← cylinderHeight_preimage_zero, hflip, ← cylinderHeight_preimage_one, sub_zero]

/-- Property. **Reversing the direction of time.**  If the part of `W` between the levels `a`
and `b` of `f` is elementary with exceptional component of the form `E`, then the part of the
reversed bordism between the levels `c - b` and `c - a` of `c - f` is elementary with
exceptional component of the form of the reversed bordism `E`: a disc with outgoing boundary
becomes a disc with incoming boundary, and the two kinds of pairs of pants are exchanged. -/
theorem IsElementaryBetween.reverse {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} {E : BordismB M' N'} (h : IsElementaryBetween W f a b x E) (c : ℝ) :
    IsElementaryBetween W.reverse (fun y => c - f y) (c - b) (c - a) x E.reverse := by
  have hS : (fun y : W.carrier => c - f y) ⁻¹' Icc (c - b) (c - a) = f ⁻¹' Icc a b := by
    ext y
    simp only [mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, HasFormBetween.reverse h.2.1 c,
    fun y hy hy' => ?_⟩
  have hy1 : f y ∈ Icc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hy2 : y ∉ connectedComponentIn (f ⁻¹' Icc a b) x := fun hmem => hy' (hS ▸ hmem)
  exact HasFormBetween.reverse_cylinder (h.2.2 y hy1 hy2) c

/-- Property. **A trivial cobordism read backwards is a trivial cobordism.**  If the part of `W`
between the levels `a` and `b` of `f` is a trivial cobordism, then so is the part of the
reversed bordism between the levels `c - b` and `c - a` of `c - f`: each of its cylinders is
turned upside down. -/
theorem IsTrivialBetween.reverse {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsTrivialBetween W f a b) (c : ℝ) :
    IsTrivialBetween W.reverse (fun y => c - f y) (c - b) (c - a) := fun x hx =>
  HasFormBetween.reverse_cylinder (h x ⟨by linarith [hx.2], by linarith [hx.1]⟩) c

/-! ### Discs -/

section Disc

variable {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}

/-- Example. **The disc with outgoing boundary.**  A disc with the standard model `ι`, between
the levels `0` and `1` of its radial height function `(1 + ‖ι y‖²) / 2` (whose only critical
point, the centre, has index `0`), is elementary with the form of the disc. -/
theorem isElementaryBetween_disc (h : IsStandardDisc W ι) (x : W.carrier) :
    IsElementaryBetween W (fun y => (1 + ‖ι y‖ ^ 2) / 2) 0 1 x disc := by
  have : ConnectedSpace W.carrier := h.connectedSpace
  exact IsElementaryBetween.of_equiv (isElementaryBetween_self (half_norm_sq_mem_Icc h)
    (half_norm_sq_preimage_zero ι) (half_norm_sq_preimage_one h) x) h.equiv_disc

/-- Example. **The disc with incoming boundary.**  The reversed disc, between the levels `0`
and `1` of the reversed radial height function (whose critical point has index `2`), is
elementary with the form of the reversed disc. -/
theorem isElementaryBetween_cap (h : IsStandardDisc W ι) (x : W.carrier) :
    IsElementaryBetween W.reverse (fun y => 1 - (1 + ‖ι y‖ ^ 2) / 2) 0 1 x cap := by
  have h1 := IsElementaryBetween.reverse (isElementaryBetween_disc h x) 1
  rw [sub_self, sub_zero] at h1
  exact h1

/-- Non-example. The disc is not a union of cylinders: it is not elementary with the form of a
cylinder, because no point of it lies on the level `0`. -/
theorem not_isElementaryBetween_disc_cylinder (ι : W.carrier → ℂ) (x : W.carrier) :
    ¬ IsElementaryBetween W (fun y => (1 + ‖ι y‖ ^ 2) / 2) 0 1 x (cylinder circle) := by
  intro hc
  obtain ⟨y, -, hy⟩ := (IsElementaryBetween.exists_apply_eq_left_iff hc).2 ⟨(1 : Circle)⟩
  have hy' : (1 + ‖ι y‖ ^ 2) / 2 = 0 := hy
  nlinarith [sq_nonneg ‖ι y‖]

/-- Non-example. The disc, between the levels `0` and `1` of its radial height function, is not a
trivial cobordism: it is not empty, and none of its points lies on the level `0`. -/
theorem not_isTrivialBetween_disc (h : IsStandardDisc W ι) (x : W.carrier) :
    ¬ IsTrivialBetween W (fun y => (1 + ‖ι y‖ ^ 2) / 2) 0 1 := fun hc =>
  not_isElementaryBetween_disc_cylinder ι x
    (isTrivialBetween_iff_isElementaryBetween.1 hc x (half_norm_sq_mem_Icc h x))

end Disc

/-- Non-example. The cylinder over the circle has no component of the form of a disc with
outgoing boundary: each of its components meets the level `0`. -/
theorem not_isElementaryBetween_cylinder_disc (x : (cylinder circle).carrier) :
    ¬ IsElementaryBetween (cylinder circle) (cylinderHeight circle) 0 1 x disc := by
  intro hc
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (cylinder circle).carrier := connectedSpace_cylinder circle
  have hS : cylinderHeight circle ⁻¹' Icc (0 : ℝ) 1 = univ :=
    eq_univ_of_forall (cylinderHeight_mem_Icc circle)
  have hK : connectedComponentIn (cylinderHeight circle ⁻¹' Icc (0 : ℝ) 1) x = univ := by
    rw [hS, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have h1 : ∃ y ∈ connectedComponentIn (cylinderHeight circle ⁻¹' Icc (0 : ℝ) 1) x,
      cylinderHeight circle y = 0 :=
    ⟨(cylinderDiffeomorph circle).symm (⟨0, by simp⟩, (cylinderDiffeomorph circle x).2),
      hK ▸ mem_univ _, cylinderHeight_symm_apply circle _ _⟩
  obtain ⟨m⟩ := (IsElementaryBetween.exists_apply_eq_left_iff hc).1 h1
  exact isEmptyElim m

/-! ### A disc beside a cylinder -/

section Sum

variable {M₁ N₁ M₂ N₂ : ClosedOrientedManifold 1}

/-- In a disjoint union, the connected component of a point of a connected first summand is
that summand. -/
theorem connectedComponent_inl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] (x : X) : connectedComponent (Sum.inl x : X ⊕ Y) = range Sum.inl := by
  apply Subset.antisymm
  · exact isClopen_range_inl.connectedComponent_subset (mem_range_self x)
  · exact (isPreconnected_range continuous_inl).subset_connectedComponent (mem_range_self x)

/-- In a disjoint union, the connected component of a point of a connected second summand is
that summand. -/
theorem connectedComponent_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] (y : Y) : connectedComponent (Sum.inr y : X ⊕ Y) = range Sum.inr := by
  apply Subset.antisymm
  · exact isClopen_range_inr.connectedComponent_subset (mem_range_self y)
  · exact (isPreconnected_range continuous_inr).subset_connectedComponent (mem_range_self y)

/-- If two functions take their values in `[a, b]`, the component of a point of a connected
first summand in the part of the disjoint union between the levels `a` and `b` is that
summand. -/
theorem connectedComponentIn_elim_inl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] {f : X → ℝ} {g : Y → ℝ} {a b : ℝ} (hf : ∀ y, f y ∈ Icc a b)
    (hg : ∀ y, g y ∈ Icc a b) (x : X) :
    connectedComponentIn (Sum.elim f g ⁻¹' Icc a b) (Sum.inl x) = range Sum.inl := by
  have hS : Sum.elim f g ⁻¹' Icc a b = univ :=
    eq_univ_of_forall fun y => by
      rcases y with y | y
      · exact hf y
      · exact hg y
  rw [hS, connectedComponentIn_univ, connectedComponent_inl]

/-- If two functions take their values in `[a, b]`, the component of a point of a connected
second summand in the part of the disjoint union between the levels `a` and `b` is that
summand. -/
theorem connectedComponentIn_elim_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] {f : X → ℝ} {g : Y → ℝ} {a b : ℝ} (hf : ∀ y, f y ∈ Icc a b)
    (hg : ∀ y, g y ∈ Icc a b) (x : Y) :
    connectedComponentIn (Sum.elim f g ⁻¹' Icc a b) (Sum.inr x) = range Sum.inr := by
  have hS : Sum.elim f g ⁻¹' Icc a b = univ :=
    eq_univ_of_forall fun y => by
      rcases y with y | y
      · exact hf y
      · exact hg y
  rw [hS, connectedComponentIn_univ, connectedComponent_inr]

/-- A connected first summand of a disjoint union of bordisms, lying between the levels `a` and
`b` with its ends at these levels, is a component of its own form. -/
theorem hasFormBetween_sum_inl {W : BordismB M₁ N₁} {V : BordismB M₂ N₂} [ConnectedSpace W.carrier]
    {f : W.carrier → ℝ} {g : V.carrier → ℝ} {a b : ℝ} (hf : ∀ y, f y ∈ Icc a b)
    (hg : ∀ y, g y ∈ Icc a b) (ha : f ⁻¹' {a} = W.inCollar '' {p | p.1.1 0 = 0})
    (hb : f ⁻¹' {b} = W.outCollar '' {p | p.1.1 0 = 0}) (x : W.carrier) :
    HasFormBetween (W.sum V) (Sum.elim f g) a b (Sum.inl x) W := by
  have hK : connectedComponentIn ((Sum.elim f g : W.carrier ⊕ V.carrier → ℝ) ⁻¹' Icc a b)
      (Sum.inl x) = range Sum.inl := connectedComponentIn_elim_inl hf hg x
  have hemb : Topology.IsEmbedding (Sum.inl : W.carrier → W.carrier ⊕ V.carrier) :=
    Topology.IsEmbedding.inl
  have key : ∀ (c : ℝ), ((Homeomorph.setCongr hK).trans hemb.toHomeomorph.symm) ''
      {y | (Sum.elim f g : W.carrier ⊕ V.carrier → ℝ) y = c} = f ⁻¹' {c} := by
    intro c
    ext z
    constructor
    · rintro ⟨⟨y, hy⟩, hyc, rfl⟩
      obtain ⟨w, rfl⟩ : y ∈ range (Sum.inl : W.carrier → W.carrier ⊕ V.carrier) :=
        hK.subset hy
      have : ((Homeomorph.setCongr hK).trans hemb.toHomeomorph.symm) ⟨Sum.inl w, hy⟩ = w :=
        hemb.toHomeomorph_symm_apply w
      rw [this]
      exact hyc
    · intro hz
      exact ⟨⟨Sum.inl z, hK.symm.subset (mem_range_self z)⟩, hz,
        hemb.toHomeomorph_symm_apply z⟩
  exact ⟨(Homeomorph.setCongr hK).trans hemb.toHomeomorph.symm, (key a).trans ha,
    (key b).trans hb⟩

/-- A connected second summand of a disjoint union of bordisms, lying between the levels `a` and
`b` with its ends at these levels, is a component of its own form. -/
theorem hasFormBetween_sum_inr {W : BordismB M₁ N₁} {V : BordismB M₂ N₂} [ConnectedSpace V.carrier]
    {f : W.carrier → ℝ} {g : V.carrier → ℝ} {a b : ℝ} (hf : ∀ y, f y ∈ Icc a b)
    (hg : ∀ y, g y ∈ Icc a b) (ha : g ⁻¹' {a} = V.inCollar '' {p | p.1.1 0 = 0})
    (hb : g ⁻¹' {b} = V.outCollar '' {p | p.1.1 0 = 0}) (x : V.carrier) :
    HasFormBetween (W.sum V) (Sum.elim f g) a b (Sum.inr x) V := by
  have hK : connectedComponentIn ((Sum.elim f g : W.carrier ⊕ V.carrier → ℝ) ⁻¹' Icc a b)
      (Sum.inr x) = range Sum.inr := connectedComponentIn_elim_inr hf hg x
  have hemb : Topology.IsEmbedding (Sum.inr : V.carrier → W.carrier ⊕ V.carrier) :=
    Topology.IsEmbedding.inr
  have key : ∀ (c : ℝ), ((Homeomorph.setCongr hK).trans hemb.toHomeomorph.symm) ''
      {y | (Sum.elim f g : W.carrier ⊕ V.carrier → ℝ) y = c} = g ⁻¹' {c} := by
    intro c
    ext z
    constructor
    · rintro ⟨⟨y, hy⟩, hyc, rfl⟩
      obtain ⟨w, rfl⟩ : y ∈ range (Sum.inr : V.carrier → W.carrier ⊕ V.carrier) :=
        hK.subset hy
      have : ((Homeomorph.setCongr hK).trans hemb.toHomeomorph.symm) ⟨Sum.inr w, hy⟩ = w :=
        hemb.toHomeomorph_symm_apply w
      rw [this]
      exact hyc
    · intro hz
      exact ⟨⟨Sum.inr z, hK.symm.subset (mem_range_self z)⟩, hz,
        hemb.toHomeomorph_symm_apply z⟩
  exact ⟨(Homeomorph.setCongr hK).trans hemb.toHomeomorph.symm, (key a).trans ha,
    (key b).trans hb⟩

/-- Example. **A disc beside a cylinder.**  The disjoint union of a disc and the cylinder over
the circle, with the radial height function on the disc and the height function on the
cylinder, is an elementary cobordism between the levels `0` and `1`: a union of one cylinder
and one further component, the disc, of the form of the disc with outgoing boundary. -/
theorem isElementaryBetween_disc_sum_cylinder
    {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}
    (h : IsStandardDisc W ι) (x : W.carrier) :
    IsElementaryBetween (W.sum (cylinder circle))
      (Sum.elim (fun y => (1 + ‖ι y‖ ^ 2) / 2) (cylinderHeight circle)) 0 1 (Sum.inl x) disc := by
  have : ConnectedSpace W.carrier := h.connectedSpace
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (cylinder circle).carrier := connectedSpace_cylinder circle
  refine ⟨half_norm_sq_mem_Icc h x, HasFormBetween.of_equiv (hasFormBetween_sum_inl
    (half_norm_sq_mem_Icc h) (cylinderHeight_mem_Icc circle) (half_norm_sq_preimage_zero ι)
    (half_norm_sq_preimage_one h) x) h.equiv_disc, fun y _ hy => ?_⟩
  rcases y with y | c
  · exact absurd ((connectedComponentIn_elim_inl (half_norm_sq_mem_Icc h)
      (cylinderHeight_mem_Icc circle) x).symm.subset (mem_range_self y)) hy
  · exact hasFormBetween_sum_inr (half_norm_sq_mem_Icc h) (cylinderHeight_mem_Icc circle)
      (cylinderHeight_preimage_zero circle) (cylinderHeight_preimage_one circle) c

/-- Non-example. In the disjoint union of a disc and a cylinder the exceptional component is
the disc and not the cylinder: the union is not elementary with the form of a cylinder at a
point of the cylinder, because its other component, the disc, is not a cylinder. -/
theorem not_isElementaryBetween_disc_sum_cylinder
    {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}
    (h : IsStandardDisc W ι) (x : W.carrier) (c : (cylinder circle).carrier) :
    ¬ IsElementaryBetween (W.sum (cylinder circle))
      (Sum.elim (fun y => (1 + ‖ι y‖ ^ 2) / 2) (cylinderHeight circle)) 0 1 (Sum.inr c)
        (cylinder circle) := by
  intro hc
  have : ConnectedSpace W.carrier := h.connectedSpace
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (cylinder circle).carrier := connectedSpace_cylinder circle
  have hx : (Sum.inl x : W.carrier ⊕ (cylinder circle).carrier) ∉ connectedComponentIn
      ((Sum.elim (fun y => (1 + ‖ι y‖ ^ 2) / 2) (cylinderHeight circle) :
        W.carrier ⊕ (cylinder circle).carrier → ℝ) ⁻¹' Icc 0 1) (Sum.inr c) := by
    rw [connectedComponentIn_elim_inr (half_norm_sq_mem_Icc h) (cylinderHeight_mem_Icc circle) c]
    rintro ⟨z, hz⟩
    exact Sum.inr_ne_inl hz
  have h1 := hc.2.2 (Sum.inl x) (half_norm_sq_mem_Icc h x) hx
  obtain ⟨y, hy, hy0⟩ := (HasFormBetween.exists_apply_eq_left_iff h1).2 ⟨(1 : Circle)⟩
  obtain ⟨w, rfl⟩ := (connectedComponentIn_elim_inl (half_norm_sq_mem_Icc h)
    (cylinderHeight_mem_Icc circle) x).subset hy
  have hw : (1 + ‖ι w‖ ^ 2) / 2 = 0 := hy0
  nlinarith [sq_nonneg ‖ι w‖]

/-- Example. **Two cylinders side by side.**  The disjoint union of two cylinders over the
circle, each with its height function, is a trivial cobordism between the levels `0` and `1`:
it has two components, and each of them is a cylinder which joins a circle of the level `0` to
a circle of the level `1`. -/
theorem isTrivialBetween_cylinder_sum_cylinder :
    IsTrivialBetween ((cylinder circle).sum (cylinder circle))
      (Sum.elim (cylinderHeight circle) (cylinderHeight circle)) 0 1 := by
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (cylinder circle).carrier := connectedSpace_cylinder circle
  rintro (c | c) -
  · exact hasFormBetween_sum_inl (cylinderHeight_mem_Icc circle) (cylinderHeight_mem_Icc circle)
      (cylinderHeight_preimage_zero circle) (cylinderHeight_preimage_one circle) c
  · exact hasFormBetween_sum_inr (cylinderHeight_mem_Icc circle) (cylinderHeight_mem_Icc circle)
      (cylinderHeight_preimage_zero circle) (cylinderHeight_preimage_one circle) c

/-- Non-example. **A disc beside a cylinder is not a trivial cobordism.**  The disjoint union
of a disc and the cylinder over the circle, with the radial height function on the disc and the
height function on the cylinder, is not a trivial cobordism between the levels `0` and `1`: one
of its two components is the disc, which has no point on the level `0`. -/
theorem not_isTrivialBetween_disc_sum_cylinder
    {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}
    (h : IsStandardDisc W ι) (x : W.carrier) :
    ¬ IsTrivialBetween (W.sum (cylinder circle))
      (Sum.elim (fun y => (1 + ‖ι y‖ ^ 2) / 2) (cylinderHeight circle)) 0 1 := by
  intro hc
  have : ConnectedSpace W.carrier := h.connectedSpace
  obtain ⟨⟨y, hy, hy0⟩, -⟩ := IsTrivialBetween.exists_apply_eq hc (x := Sum.inl x)
    (half_norm_sq_mem_Icc h x)
  obtain ⟨w, rfl⟩ := (connectedComponentIn_elim_inl (half_norm_sq_mem_Icc h)
    (cylinderHeight_mem_Icc circle) x).subset hy
  have hw : (1 + ‖ι w‖ ^ 2) / 2 = 0 := hy0
  nlinarith [sq_nonneg ‖ι w‖]

end Sum

/-! ### Slabs of a slicing -/

section Slicing

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- Property. **A disc with outgoing boundary is a birth.**  In a slicing of a Morse function, if
a slab is elementary with exceptional component of the form of the disc with outgoing boundary,
then no circle of the lower level of the slab lies in that component; so the operator of the
slab has no tensor factor entering there, and it places the unit of the algebra on the circle
that is born. -/
theorem incoming_ne_of_isElementaryBetween_disc (s : f.Slicing oin oout) (i : Fin s.slabs)
    {x : W.carrier}
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x disc)
    (a : Fin (s.count i.castSucc)) :
    s.incoming i a ≠ connectedComponentIn (s.slab i) x := by
  intro heq
  obtain ⟨y, hy, hya⟩ : ∃ y, f.toFun y = s.level i.castSucc ∧ s.circle i.castSucc a =
      connectedComponentIn (f.toFun ⁻¹' {s.level i.castSucc}) y := by
    have hmem : s.circle i.castSucc a ∈ range (s.circle i.castSucc) := mem_range_self a
    rw [s.range_circle] at hmem
    exact hmem
  have hyc : y ∈ s.circle i.castSucc a := by
    rw [hya]
    exact mem_connectedComponentIn hy
  have hys : y ∈ s.slab i :=
    ⟨hy.ge, hy.le.trans (s.strictMono_level (Fin.castSucc_lt_succ (i := i))).le⟩
  have hyK : y ∈ connectedComponentIn (s.slab i) x := by
    rw [← heq]
    exact mem_iUnion₂.2 ⟨y, hyc, mem_connectedComponentIn hys⟩
  obtain ⟨m⟩ := (IsElementaryBetween.exists_apply_eq_left_iff h).1 ⟨y, hyK, hy⟩
  exact isEmptyElim m

/-- Property. **A disc with incoming boundary is a death.**  In a slicing of a Morse function, if
a slab is elementary with exceptional component of the form of the disc with incoming boundary,
then no circle of the upper level of the slab lies in that component; so the operator of the
slab applies the counit of the algebra to the tensor factor of the circle that dies. -/
theorem outgoing_ne_of_isElementaryBetween_cap (s : f.Slicing oin oout) (i : Fin s.slabs)
    {x : W.carrier}
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x cap)
    (b : Fin (s.count i.succ)) :
    s.outgoing i b ≠ connectedComponentIn (s.slab i) x := by
  intro heq
  obtain ⟨y, hy, hyb⟩ : ∃ y, f.toFun y = s.level i.succ ∧ s.circle i.succ b =
      connectedComponentIn (f.toFun ⁻¹' {s.level i.succ}) y := by
    have hmem : s.circle i.succ b ∈ range (s.circle i.succ) := mem_range_self b
    rw [s.range_circle] at hmem
    exact hmem
  have hyc : y ∈ s.circle i.succ b := by
    rw [hyb]
    exact mem_connectedComponentIn hy
  have hys : y ∈ s.slab i :=
    ⟨(s.strictMono_level (Fin.castSucc_lt_succ (i := i))).le.trans hy.ge, hy.le⟩
  have hyK : y ∈ connectedComponentIn (s.slab i) x := by
    rw [← heq]
    exact mem_iUnion₂.2 ⟨y, hyc, mem_connectedComponentIn hys⟩
  obtain ⟨m⟩ := (IsElementaryBetween.exists_apply_eq_right_iff h).1 ⟨y, hyK, hy⟩
  exact isEmptyElim m

end Slicing

/-! ### The form named by a number -/

section Kind

variable {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ} {x : W.carrier}

/-- Property. A part of the kind `0` is a union of cylinders and one disc with outgoing
boundary, the component of the marked point. -/
theorem isElementaryOfKind_zero_iff :
    IsElementaryOfKind W f a b x 0 ↔ IsElementaryBetween W f a b x disc := by
  simp [IsElementaryOfKind]

/-- Property. A part of the kind `2` is a union of cylinders and one disc with incoming
boundary, the component of the marked point. -/
theorem isElementaryOfKind_two_iff :
    IsElementaryOfKind W f a b x 2 ↔ IsElementaryBetween W f a b x cap := by
  simp [IsElementaryOfKind]

/-- Property. A part of the kind `1` is a union of cylinders and one pair of pants, the
component of the marked point, with two incoming circles and one outgoing circle or with one
incoming circle and two outgoing circles. -/
theorem isElementaryOfKind_one_iff :
    IsElementaryOfKind W f a b x 1 ↔
      (IsElementaryBetween W f a b x pants ∨ IsElementaryBetween W f a b x copants) := by
  simp [IsElementaryOfKind]

/-- Property. The only kinds are `0`, `1` and `2`. -/
theorem IsElementaryOfKind.le_two {k : ℕ} (h : IsElementaryOfKind W f a b x k) : k ≤ 2 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

/-- Property. The marked point of a part of the kind `k` lies between the two levels. -/
theorem IsElementaryOfKind.mem_Icc {k : ℕ} (h : IsElementaryOfKind W f a b x k) :
    f x ∈ Icc a b := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ <;> exact h.1

/-- Property. The exceptional component of a part of the kind `k` meets the lower level unless
`k = 0`: a disc with outgoing boundary is born above the lower level, the disc with incoming
boundary and the pairs of pants have incoming circles. -/
theorem IsElementaryOfKind.exists_apply_eq_left_iff {k : ℕ}
    (h : IsElementaryOfKind W f a b x k) :
    (∃ y ∈ connectedComponentIn (f ⁻¹' Icc a b) x, f y = a) ↔ k ≠ 0 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h | h⟩
  · rw [IsElementaryBetween.exists_apply_eq_left_iff h]
    exact ⟨fun ⟨m⟩ => isEmptyElim m, fun h0 => absurd rfl h0⟩
  · rw [IsElementaryBetween.exists_apply_eq_left_iff h]
    exact ⟨fun _ => by norm_num, fun _ => ⟨(1 : Circle)⟩⟩
  · rw [IsElementaryBetween.exists_apply_eq_left_iff h]
    exact ⟨fun _ => by norm_num, fun _ => ⟨Sum.inl (1 : Circle)⟩⟩
  · rw [IsElementaryBetween.exists_apply_eq_left_iff h]
    exact ⟨fun _ => by norm_num, fun _ => ⟨(1 : Circle)⟩⟩

/-- Property. The exceptional component of a part of the kind `k` meets the upper level unless
`k = 2`: a disc with incoming boundary ends below the upper level, the disc with outgoing
boundary and the pairs of pants have outgoing circles. -/
theorem IsElementaryOfKind.exists_apply_eq_right_iff {k : ℕ}
    (h : IsElementaryOfKind W f a b x k) :
    (∃ y ∈ connectedComponentIn (f ⁻¹' Icc a b) x, f y = b) ↔ k ≠ 2 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h | h⟩
  · rw [IsElementaryBetween.exists_apply_eq_right_iff h]
    exact ⟨fun _ => by norm_num, fun _ => ⟨(1 : Circle)⟩⟩
  · rw [IsElementaryBetween.exists_apply_eq_right_iff h]
    exact ⟨fun ⟨m⟩ => isEmptyElim m, fun h0 => absurd rfl h0⟩
  · rw [IsElementaryBetween.exists_apply_eq_right_iff h]
    exact ⟨fun _ => by norm_num, fun _ => ⟨(1 : Circle)⟩⟩
  · rw [IsElementaryBetween.exists_apply_eq_right_iff h]
    exact ⟨fun _ => by norm_num, fun _ => ⟨Sum.inl (1 : Circle)⟩⟩

variable {D : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : D.carrier → ℂ}

/-- Example. A disc, between the levels `0` and `1` of its radial height function, is of the
kind `0` at each of its points, and of no other kind. -/
theorem isElementaryOfKind_disc_iff (h : IsStandardDisc D ι) (x : D.carrier) {k : ℕ} :
    IsElementaryOfKind D (fun y => (1 + ‖ι y‖ ^ 2) / 2) 0 1 x k ↔ k = 0 := by
  constructor
  · intro hk
    by_contra h0
    obtain ⟨y, -, hy⟩ := (IsElementaryOfKind.exists_apply_eq_left_iff hk).2 h0
    have hy' : (1 + ‖ι y‖ ^ 2) / 2 = 0 := hy
    nlinarith [sq_nonneg ‖ι y‖]
  · rintro rfl
    exact isElementaryOfKind_zero_iff.2 (isElementaryBetween_disc h x)

/-- Example. The reversed disc, between the levels `0` and `1` of the reversed radial height
function, is of the kind `2` at each of its points, and of no other kind. -/
theorem isElementaryOfKind_cap_iff (h : IsStandardDisc D ι) (x : D.carrier) {k : ℕ} :
    IsElementaryOfKind D.reverse (fun y => 1 - (1 + ‖ι y‖ ^ 2) / 2) 0 1 x k ↔ k = 2 := by
  constructor
  · intro hk
    by_contra h2
    obtain ⟨y, -, hy⟩ := (IsElementaryOfKind.exists_apply_eq_right_iff hk).2 h2
    have hy' : 1 - (1 + ‖ι y‖ ^ 2) / 2 = 1 := hy
    nlinarith [sq_nonneg ‖ι y‖]
  · rintro rfl
    exact isElementaryOfKind_two_iff.2 (isElementaryBetween_cap h x)

/-- Example. The disjoint union of a disc and the cylinder over the circle is of the kind `0`
at each point of the disc. -/
theorem isElementaryOfKind_disc_sum_cylinder (h : IsStandardDisc D ι) (x : D.carrier) :
    IsElementaryOfKind (D.sum (cylinder circle))
      (Sum.elim (fun y => (1 + ‖ι y‖ ^ 2) / 2) (cylinderHeight circle)) 0 1 (Sum.inl x) 0 :=
  isElementaryOfKind_zero_iff.2 (isElementaryBetween_disc_sum_cylinder h x)

/-- Property. **The incoming circles are those of the form.**  If a connected bordism with
connected incoming end, lying between the levels `a` and `b` with its incoming end at the level
`a`, has the form of `E`, then the incoming end of `E` is connected: a component with one
incoming circle does not have the form of a bordism with two. -/
theorem HasFormBetween.isPreconnected_inCollar [ConnectedSpace W.carrier]
    [PreconnectedSpace M.carrier] {E : BordismB M' N'} (h : HasFormBetween W f a b x E)
    (hf : ∀ y, f y ∈ Icc a b) (ha : f ⁻¹' {a} = W.inCollar '' {p | p.1.1 0 = 0}) :
    IsPreconnected (E.inCollar '' {p | p.1.1 0 = 0}) := by
  obtain ⟨e, he, -⟩ := h
  rw [← he]
  refine IsPreconnected.image ?_ _ e.continuous.continuousOn
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have hS : f ⁻¹' Icc a b = univ := eq_univ_of_forall hf
  have hK : connectedComponentIn (f ⁻¹' Icc a b) x = univ := by
    rw [hS, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have himg : Subtype.val '' {y : connectedComponentIn (f ⁻¹' Icc a b) x | f y = a} =
      f ⁻¹' {a} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hK ▸ mem_univ z⟩, hz, rfl⟩
  rw [himg, ha]
  exact isPreconnected_inCollar_image W

/-- Property. **The outgoing circles are those of the form.**  If a connected bordism with
connected outgoing end, lying between the levels `a` and `b` with its outgoing end at the level
`b`, has the form of `E`, then the outgoing end of `E` is connected. -/
theorem HasFormBetween.isPreconnected_outCollar [ConnectedSpace W.carrier]
    [PreconnectedSpace N.carrier] {E : BordismB M' N'} (h : HasFormBetween W f a b x E)
    (hf : ∀ y, f y ∈ Icc a b) (hb : f ⁻¹' {b} = W.outCollar '' {p | p.1.1 0 = 0}) :
    IsPreconnected (E.outCollar '' {p | p.1.1 0 = 0}) := by
  obtain ⟨e, -, he⟩ := h
  rw [← he]
  refine IsPreconnected.image ?_ _ e.continuous.continuousOn
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have hS : f ⁻¹' Icc a b = univ := eq_univ_of_forall hf
  have hK : connectedComponentIn (f ⁻¹' Icc a b) x = univ := by
    rw [hS, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have himg : Subtype.val '' {y : connectedComponentIn (f ⁻¹' Icc a b) x | f y = b} =
      f ⁻¹' {b} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hK ▸ mem_univ z⟩, hz, rfl⟩
  rw [himg, hb]
  exact isPreconnected_outCollar_image W

/-- Non-example. **A trivial cobordism has no kind.**  The cylinder over the circle, between
the levels `0` and `1` of its height function, is not of any kind `k`: it is a single cylinder,
which joins the two levels, so it is not a disc, and each of its two ends is one circle, so it
is not a pair of pants. -/
theorem not_isElementaryOfKind_cylinder (c : (cylinder circle).carrier) (k : ℕ) :
    ¬ IsElementaryOfKind (cylinder circle) (cylinderHeight circle) 0 1 c k := by
  intro h
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (cylinder circle).carrier := connectedSpace_cylinder circle
  have : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  have hc := isElementaryBetween_cylinder c
  have hk0 : k ≠ 0 := (IsElementaryOfKind.exists_apply_eq_left_iff h).1
    ((IsElementaryBetween.exists_apply_eq_left_iff hc).2 ⟨(1 : Circle)⟩)
  have hk2 : k ≠ 2 := (IsElementaryOfKind.exists_apply_eq_right_iff h).1
    ((IsElementaryBetween.exists_apply_eq_right_iff hc).2 ⟨(1 : Circle)⟩)
  rcases h with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, h | h⟩
  · exact hk0 hk
  · exact hk2 hk
  · exact not_isPreconnected_inCollar_sum pants (HasFormBetween.isPreconnected_inCollar h.2.1
      (cylinderHeight_mem_Icc circle) (cylinderHeight_preimage_zero circle))
  · exact not_isPreconnected_outCollar_sum copants (HasFormBetween.isPreconnected_outCollar h.2.1
      (cylinderHeight_mem_Icc circle) (cylinderHeight_preimage_one circle))

/-- Example. The pair of pants with two incoming circles and one outgoing circle, between the
levels `0` and `1` of any Morse function adapted to it, is of the kind `1`, and of no other
kind: it meets both levels. -/
theorem isElementaryOfKind_pants_iff (g : AdaptedMorseFunction pants) (y : pants.carrier)
    {k : ℕ} : IsElementaryOfKind pants g.toFun 0 1 y k ↔ k = 1 := by
  have := connectedSpace_pants
  have hp : IsElementaryBetween pants g.toFun 0 1 y pants :=
    isElementaryBetween_self g.mem_Icc g.preimage_zero g.preimage_one y
  constructor
  · intro hk
    have h0 : k ≠ 0 := (IsElementaryOfKind.exists_apply_eq_left_iff hk).1
      ((IsElementaryBetween.exists_apply_eq_left_iff hp).2 ⟨Sum.inl (1 : Circle)⟩)
    have h2 : k ≠ 2 := (IsElementaryOfKind.exists_apply_eq_right_iff hk).1
      ((IsElementaryBetween.exists_apply_eq_right_iff hp).2 ⟨(1 : Circle)⟩)
    have := IsElementaryOfKind.le_two hk
    omega
  · rintro rfl
    exact isElementaryOfKind_one_iff.2 (Or.inl hp)

/-- Example. The reversed pair of pants, with one incoming circle and two outgoing circles,
between the levels `0` and `1` of any Morse function adapted to it, is of the kind `1`, and of
no other kind. -/
theorem isElementaryOfKind_copants_iff (g : AdaptedMorseFunction copants)
    (y : copants.carrier) {k : ℕ} : IsElementaryOfKind copants g.toFun 0 1 y k ↔ k = 1 := by
  have := connectedSpace_copants
  have hp : IsElementaryBetween copants g.toFun 0 1 y copants :=
    isElementaryBetween_self g.mem_Icc g.preimage_zero g.preimage_one y
  constructor
  · intro hk
    have h0 : k ≠ 0 := (IsElementaryOfKind.exists_apply_eq_left_iff hk).1
      ((IsElementaryBetween.exists_apply_eq_left_iff hp).2 ⟨(1 : Circle)⟩)
    have h2 : k ≠ 2 := (IsElementaryOfKind.exists_apply_eq_right_iff hk).1
      ((IsElementaryBetween.exists_apply_eq_right_iff hp).2 ⟨Sum.inl (1 : Circle)⟩)
    have := IsElementaryOfKind.le_two hk
    omega
  · rintro rfl
    exact isElementaryOfKind_one_iff.2 (Or.inr hp)

/-- Non-example. **The two pairs of pants are different forms.**  The reversed pair of pants,
cut by a Morse function adapted to it, does not have the form of the pair of pants with two
incoming circles: its incoming end is a single circle. -/
theorem not_isElementaryBetween_copants_pants (g : AdaptedMorseFunction copants)
    (y : copants.carrier) : ¬ IsElementaryBetween copants g.toFun 0 1 y pants := by
  intro h
  have := connectedSpace_copants
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  exact not_isPreconnected_inCollar_sum pants
    (HasFormBetween.isPreconnected_inCollar h.2.1 g.mem_Icc g.preimage_zero)

/-- Property. **A connected trivial cobordism has one incoming circle.**  If a connected bordism
lies between the levels `a` and `b` of a function, with its incoming end at the level `a`, and
is a trivial cobordism, then its incoming end is connected, as the incoming end of a cylinder
over the circle is. -/
theorem IsTrivialBetween.isPreconnected_inCollar [ConnectedSpace W.carrier]
    (h : IsTrivialBetween W f a b) (hf : ∀ y, f y ∈ Icc a b)
    (ha : f ⁻¹' {a} = W.inCollar '' {p | p.1.1 0 = 0}) :
    IsPreconnected (W.inCollar '' {p | p.1.1 0 = 0}) := by
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  obtain ⟨e, he, -⟩ := h x (hf x)
  have : PreconnectedSpace circle.carrier := connectedSpace_circle.toPreconnectedSpace
  have hS : f ⁻¹' Icc a b = univ := eq_univ_of_forall hf
  have hK : connectedComponentIn (f ⁻¹' Icc a b) x = univ := by
    rw [hS, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have himg : Subtype.val '' {y : connectedComponentIn (f ⁻¹' Icc a b) x | f y = a} =
      f ⁻¹' {a} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hK ▸ mem_univ z⟩, hz, rfl⟩
  have h1 : {y : connectedComponentIn (f ⁻¹' Icc a b) x | f y = a} =
      e.symm '' ((cylinder circle).inCollar '' {p | p.1.1 0 = 0}) := by
    rw [← he, ← image_comp, e.symm_comp_self, image_id]
  rw [← ha, ← himg, h1]
  exact ((isPreconnected_inCollar_image (cylinder circle)).image _
    e.symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn

/-- Non-example. **The pair of pants is not a trivial cobordism.**  The pair of pants with two
incoming circles and one outgoing circle, between the levels `0` and `1` of any Morse function
adapted to it, is not a trivial cobordism: it is connected, and its level `0` is two circles,
while a connected trivial cobordism has one circle at its lower level. -/
theorem not_isTrivialBetween_pants (g : AdaptedMorseFunction pants) :
    ¬ IsTrivialBetween pants g.toFun 0 1 := by
  intro h
  have := connectedSpace_pants
  have : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  exact not_isPreconnected_inCollar_sum pants
    (IsTrivialBetween.isPreconnected_inCollar h g.mem_Icc g.preimage_zero)

/-- Non-example. **Two discs.**  The disjoint union of two discs, with their radial height
functions, is not of any kind `k` between the levels `0` and `1`: beside the exceptional
component there is a second disc, which is not a cylinder. -/
theorem not_isElementaryOfKind_disc_sum_disc
    {D' : BordismB (ClosedOrientedManifold.empty 1) circle} {ι' : D'.carrier → ℂ}
    (h : IsStandardDisc D ι) (h' : IsStandardDisc D' ι') (z : (D.sum D').carrier) (k : ℕ) :
    ¬ IsElementaryOfKind (D.sum D')
      (Sum.elim (fun y => (1 + ‖ι y‖ ^ 2) / 2) (fun y => (1 + ‖ι' y‖ ^ 2) / 2)) 0 1 z k := by
  intro hk
  have : ConnectedSpace D.carrier := h.connectedSpace
  have : ConnectedSpace D'.carrier := h'.connectedSpace
  have hpos : ∀ w : D.carrier ⊕ D'.carrier,
      (Sum.elim (fun y => (1 + ‖ι y‖ ^ 2) / 2) (fun y => (1 + ‖ι' y‖ ^ 2) / 2) :
        D.carrier ⊕ D'.carrier → ℝ) w ≠ 0 := by
    rintro (w | w) hw
    · have hw' : (1 + ‖ι w‖ ^ 2) / 2 = 0 := hw
      nlinarith [sq_nonneg ‖ι w‖]
    · have hw' : (1 + ‖ι' w‖ ^ 2) / 2 = 0 := hw
      nlinarith [sq_nonneg ‖ι' w‖]
  have hk0 : k = 0 := by
    by_contra h0
    obtain ⟨y, -, hy⟩ := (IsElementaryOfKind.exists_apply_eq_left_iff hk).2 h0
    exact hpos y hy
  subst hk0
  have hd := isElementaryOfKind_zero_iff.1 hk
  obtain ⟨w, hw, hwK⟩ : ∃ w : D.carrier ⊕ D'.carrier,
      (Sum.elim (fun y => (1 + ‖ι y‖ ^ 2) / 2) (fun y => (1 + ‖ι' y‖ ^ 2) / 2) :
        D.carrier ⊕ D'.carrier → ℝ) w ∈ Icc (0 : ℝ) 1 ∧
      w ∉ connectedComponentIn ((Sum.elim (fun y => (1 + ‖ι y‖ ^ 2) / 2)
        (fun y => (1 + ‖ι' y‖ ^ 2) / 2) : D.carrier ⊕ D'.carrier → ℝ) ⁻¹' Icc 0 1) z := by
    rcases z with x | x
    · obtain ⟨y⟩ : Nonempty D'.carrier := inferInstance
      refine ⟨Sum.inr y, half_norm_sq_mem_Icc h' y, ?_⟩
      rw [connectedComponentIn_elim_inl (half_norm_sq_mem_Icc h) (half_norm_sq_mem_Icc h') x]
      rintro ⟨v, hv⟩
      exact Sum.inl_ne_inr hv
    · obtain ⟨y⟩ : Nonempty D.carrier := inferInstance
      refine ⟨Sum.inl y, half_norm_sq_mem_Icc h y, ?_⟩
      rw [connectedComponentIn_elim_inr (half_norm_sq_mem_Icc h) (half_norm_sq_mem_Icc h') x]
      rintro ⟨v, hv⟩
      exact Sum.inr_ne_inl hv
  obtain ⟨y, -, hy⟩ :=
    (HasFormBetween.exists_apply_eq_left_iff (hd.2.2 w hw hwK)).2 ⟨(1 : Circle)⟩
  exact hpos y hy

/-- Example. The disc with outgoing boundary, between the levels `0` and `1` of any Morse
function adapted to it, is of the kind `0` at each of its points, and of no other kind: it has
no point on the level `0`. -/
theorem isElementaryOfKind_disc_adapted_iff (g : AdaptedMorseFunction disc) (y : disc.carrier)
    {k : ℕ} : IsElementaryOfKind disc g.toFun 0 1 y k ↔ k = 0 := by
  obtain ⟨ι, hι⟩ := disc_spec
  have : ConnectedSpace disc.carrier := hι.connectedSpace
  have hd : IsElementaryBetween disc g.toFun 0 1 y disc :=
    isElementaryBetween_self g.mem_Icc g.preimage_zero g.preimage_one y
  constructor
  · intro hk
    by_contra h0
    obtain ⟨m⟩ := (IsElementaryBetween.exists_apply_eq_left_iff hd).1
      ((IsElementaryOfKind.exists_apply_eq_left_iff hk).2 h0)
    exact isEmptyElim m
  · rintro rfl
    exact isElementaryOfKind_zero_iff.2 hd

/-- Example. The disc with incoming boundary, between the levels `0` and `1` of any Morse
function adapted to it, is of the kind `2` at each of its points, and of no other kind: it has
no point on the level `1`. -/
theorem isElementaryOfKind_cap_adapted_iff (g : AdaptedMorseFunction cap) (y : cap.carrier)
    {k : ℕ} : IsElementaryOfKind cap g.toFun 0 1 y k ↔ k = 2 := by
  obtain ⟨ι, hι⟩ := disc_spec
  have : ConnectedSpace cap.carrier := hι.connectedSpace
  have hd : IsElementaryBetween cap g.toFun 0 1 y cap :=
    isElementaryBetween_self g.mem_Icc g.preimage_zero g.preimage_one y
  constructor
  · intro hk
    by_contra h2
    obtain ⟨m⟩ := (IsElementaryBetween.exists_apply_eq_right_iff hd).1
      ((IsElementaryOfKind.exists_apply_eq_right_iff hk).2 h2)
    exact isEmptyElim m
  · rintro rfl
    exact isElementaryOfKind_two_iff.2 hd

/-- Non-example. The cylinder over the circle, between the levels `0` and `1` of any Morse
function adapted to it, is not of any kind `k`: it is a single cylinder, which joins the two
levels, so it is not a disc, and each of its two ends is one circle, so it is not a pair of
pants. -/
theorem not_isElementaryOfKind_cylinder_adapted (g : AdaptedMorseFunction (cylinder circle))
    (c : (cylinder circle).carrier) (k : ℕ) :
    ¬ IsElementaryOfKind (cylinder circle) g.toFun 0 1 c k := by
  intro h
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (cylinder circle).carrier := connectedSpace_cylinder circle
  have : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  have hc : IsElementaryBetween (cylinder circle) g.toFun 0 1 c (cylinder circle) :=
    isElementaryBetween_self g.mem_Icc g.preimage_zero g.preimage_one c
  have hk0 : k ≠ 0 := (IsElementaryOfKind.exists_apply_eq_left_iff h).1
    ((IsElementaryBetween.exists_apply_eq_left_iff hc).2 ⟨(1 : Circle)⟩)
  have hk2 : k ≠ 2 := (IsElementaryOfKind.exists_apply_eq_right_iff h).1
    ((IsElementaryBetween.exists_apply_eq_right_iff hc).2 ⟨(1 : Circle)⟩)
  rcases h with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, h | h⟩
  · exact hk0 hk
  · exact hk2 hk
  · exact not_isPreconnected_inCollar_sum pants (HasFormBetween.isPreconnected_inCollar h.2.1
      g.mem_Icc g.preimage_zero)
  · exact not_isPreconnected_outCollar_sum copants (HasFormBetween.isPreconnected_outCollar h.2.1
      g.mem_Icc g.preimage_one)

/-- Non-example. The disjoint union of two discs, between the levels `0` and `1` of any Morse
function adapted to it, is not of any kind `k`: it has no point on the level `0`, and beside
the component of the marked point there is a second disc, which is not a cylinder. -/
theorem not_isElementaryOfKind_disc_sum_disc_adapted (g : AdaptedMorseFunction (disc.sum disc))
    (z : (disc.sum disc).carrier) (k : ℕ) :
    ¬ IsElementaryOfKind (disc.sum disc) g.toFun 0 1 z k := by
  intro hk
  obtain ⟨ι, hι⟩ := disc_spec
  have : ConnectedSpace disc.carrier := hι.connectedSpace
  have hS : g.toFun ⁻¹' Icc (0 : ℝ) 1 = univ := eq_univ_of_forall g.mem_Icc
  have hpos : ∀ w, g.toFun w ≠ 0 := by
    intro w hw
    have hw' : w ∈ g.toFun ⁻¹' {0} := hw
    rw [g.preimage_zero] at hw'
    obtain ⟨q, -, -⟩ := hw'
    rcases q.2 with e | e <;> exact isEmptyElim e
  have hk0 : k = 0 := by
    by_contra h0
    obtain ⟨y, -, hy⟩ := (IsElementaryOfKind.exists_apply_eq_left_iff hk).2 h0
    exact hpos y hy
  subst hk0
  have hd := isElementaryOfKind_zero_iff.1 hk
  obtain ⟨w, hwK⟩ : ∃ w : (disc.sum disc).carrier,
      w ∉ connectedComponentIn (g.toFun ⁻¹' Icc 0 1) z := by
    rw [hS, connectedComponentIn_univ]
    obtain ⟨y⟩ : Nonempty disc.carrier := inferInstance
    rcases z with x | x
    · refine ⟨Sum.inr y, fun hmem => ?_⟩
      obtain ⟨v, hv⟩ := (connectedComponent_inl (Y := disc.carrier) x).subset hmem
      exact Sum.inl_ne_inr hv
    · refine ⟨Sum.inl y, fun hmem => ?_⟩
      obtain ⟨v, hv⟩ := (connectedComponent_inr (X := disc.carrier) x).subset hmem
      exact Sum.inr_ne_inl hv
  obtain ⟨y, -, hy⟩ :=
    (HasFormBetween.exists_apply_eq_left_iff (hd.2.2 w (g.mem_Icc w) hwK)).2 ⟨(1 : Circle)⟩
  exact hpos y hy

/-- Property. Reversing the direction of time replaces the kind `k` by `2 - k`: the two discs
are exchanged, and so are the two pairs of pants. -/
theorem IsElementaryOfKind.reverse {k : ℕ} (h : IsElementaryOfKind W f a b x k) (c : ℝ) :
    IsElementaryOfKind W.reverse (fun y => c - f y) (c - b) (c - a) x (2 - k) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h | h⟩
  · exact Or.inr (Or.inl ⟨rfl, IsElementaryBetween.reverse h c⟩)
  · refine Or.inl ⟨rfl, ?_⟩
    have h1 := IsElementaryBetween.reverse h c
    rwa [cap, reverse_reverse] at h1
  · exact Or.inr (Or.inr ⟨rfl, Or.inr (IsElementaryBetween.reverse h c)⟩)
  · refine Or.inr (Or.inr ⟨rfl, Or.inl ?_⟩)
    have h1 := IsElementaryBetween.reverse h c
    rwa [copants, reverse_reverse] at h1

end Kind

/-! ### Elementary cobordisms by index -/

section Index

variable {W : BordismB M N} {f : AdaptedMorseFunction W} {a b : ℝ} {x : W.carrier}

/-- Property. The marked point of an elementary cobordism is a non-degenerate critical point of
the Morse function. -/
theorem IsElementaryOfIndex.isNondegenerateCriticalPoint {k : ℕ}
    (h : IsElementaryOfIndex f a b x k) :
    Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x :=
  f.nondegenerate x h.2.2.1

/-- Property. **The index is that of the critical point**: the number of negative eigenvalues
of the Hessian of the Morse function at the marked point. -/
theorem IsElementaryOfIndex.morseIndex_eq {k : ℕ} (h : IsElementaryOfIndex f a b x k) :
    Manifold.morseIndexB (𝓡∂ 2) f.toFun x = k :=
  h.2.2.2.2.2.1

/-- Property. An elementary cobordism of index `k` is a part of the kind `k`: a union of
cylinders and one further component, whose form the number `k` names. -/
theorem IsElementaryOfIndex.isElementaryOfKind {k : ℕ} (h : IsElementaryOfIndex f a b x k) :
    IsElementaryOfKind W f.toFun a b x k :=
  h.2.2.2.2.2.2

/-- Property. **The levels.**  The two levels of an elementary cobordism lie between `0` and
`1`, and the critical value lies strictly between them. -/
theorem IsElementaryOfIndex.levels {k : ℕ} (h : IsElementaryOfIndex f a b x k) :
    0 ≤ a ∧ a < f.toFun x ∧ f.toFun x < b ∧ b ≤ 1 :=
  ⟨h.1, h.2.2.2.1.1, h.2.2.2.1.2, h.2.1⟩

/-- Property. **One critical point.**  The marked point of an elementary cobordism is the only
critical point of the Morse function whose value lies between the two levels. -/
theorem IsElementaryOfIndex.setOf_isCriticalPoint_eq {k : ℕ}
    (h : IsElementaryOfIndex f a b x k) :
    {y | Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun y ∧ f.toFun y ∈ Icc a b} = {x} := by
  ext y
  constructor
  · intro hy
    exact h.2.2.2.2.1 y hy.1 hy.2
  · rintro rfl
    exact ⟨h.2.2.1, Ioo_subset_Icc_self h.2.2.2.1⟩

/-- Property. **The two levels are regular.**  No critical point of the Morse function lies on
either of the two levels of an elementary cobordism. -/
theorem IsElementaryOfIndex.not_isCriticalPoint_of_apply_eq {k : ℕ}
    (h : IsElementaryOfIndex f a b x k) {y : W.carrier} (hy : f.toFun y = a ∨ f.toFun y = b) :
    ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun y := by
  intro hc
  obtain ⟨-, ha, hb, -⟩ := IsElementaryOfIndex.levels h
  have hyI : f.toFun y ∈ Icc a b := by
    rcases hy with hy | hy
    · rw [hy]
      exact ⟨le_rfl, (ha.trans hb).le⟩
    · rw [hy]
      exact ⟨(ha.trans hb).le, le_rfl⟩
  obtain rfl : y = x := h.2.2.2.2.1 y hc hyI
  rcases hy with hy | hy
  · exact ha.ne' hy
  · exact hb.ne hy

/-- Property. **The critical point and the index are determined** by the Morse function and the
two levels. -/
theorem IsElementaryOfIndex.unique {k k' : ℕ} {x' : W.carrier}
    (h : IsElementaryOfIndex f a b x k) (h' : IsElementaryOfIndex f a b x' k') :
    x' = x ∧ k' = k := by
  obtain rfl : x' = x := h.2.2.2.2.1 x' h'.2.2.1 (Ioo_subset_Icc_self h'.2.2.2.1)
  exact ⟨rfl, (IsElementaryOfIndex.morseIndex_eq h').symm.trans (IsElementaryOfIndex.morseIndex_eq h)⟩

/-- Property. **Index `0`: a birth.**  An elementary cobordism of index `0` is a union of
cylinders and one disc with outgoing boundary, the component of the critical point. -/
theorem IsElementaryOfIndex.isElementaryBetween_disc (h : IsElementaryOfIndex f a b x 0) :
    IsElementaryBetween W f.toFun a b x disc :=
  isElementaryOfKind_zero_iff.1 (IsElementaryOfIndex.isElementaryOfKind h)

/-- Property. **Index `2`: a death.**  An elementary cobordism of index `2` is a union of
cylinders and one disc with incoming boundary, the component of the critical point. -/
theorem IsElementaryOfIndex.isElementaryBetween_cap (h : IsElementaryOfIndex f a b x 2) :
    IsElementaryBetween W f.toFun a b x cap :=
  isElementaryOfKind_two_iff.1 (IsElementaryOfIndex.isElementaryOfKind h)

/-- Property. **Index `1`: a merge or a split.**  An elementary cobordism of index `1` is a
union of cylinders and one pair of pants, the component of the critical point, with two incoming
circles and one outgoing circle or with one incoming circle and two outgoing circles. -/
theorem IsElementaryOfIndex.isElementaryBetween_pants_or_copants
    (h : IsElementaryOfIndex f a b x 1) :
    IsElementaryBetween W f.toFun a b x pants ∨ IsElementaryBetween W f.toFun a b x copants :=
  isElementaryOfKind_one_iff.1 (IsElementaryOfIndex.isElementaryOfKind h)

/-- Property. The only indices of elementary cobordisms are `0`, `1` and `2`. -/
theorem IsElementaryOfIndex.le_two {k : ℕ} (h : IsElementaryOfIndex f a b x k) : k ≤ 2 :=
  IsElementaryOfKind.le_two (IsElementaryOfIndex.isElementaryOfKind h)

/-- Property. **Births.**  The exceptional component of an elementary cobordism meets the lower
level unless the index is `0`: a disc with outgoing boundary is born above the lower level, the
disc with incoming boundary and the pairs of pants have incoming circles. -/
theorem IsElementaryOfIndex.exists_apply_eq_left_iff {k : ℕ}
    (h : IsElementaryOfIndex f a b x k) :
    (∃ y ∈ connectedComponentIn (f.toFun ⁻¹' Icc a b) x, f.toFun y = a) ↔ k ≠ 0 :=
  IsElementaryOfKind.exists_apply_eq_left_iff (IsElementaryOfIndex.isElementaryOfKind h)

/-- Property. **Deaths.**  The exceptional component of an elementary cobordism meets the upper
level unless the index is `2`: a disc with incoming boundary ends below the upper level, the
disc with outgoing boundary and the pairs of pants have outgoing circles. -/
theorem IsElementaryOfIndex.exists_apply_eq_right_iff {k : ℕ}
    (h : IsElementaryOfIndex f a b x k) :
    (∃ y ∈ connectedComponentIn (f.toFun ⁻¹' Icc a b) x, f.toFun y = b) ↔ k ≠ 2 :=
  IsElementaryOfKind.exists_apply_eq_right_iff (IsElementaryOfIndex.isElementaryOfKind h)

/-- Property. **Reversing the direction of time** replaces the index `k` by `2 - k`: read
with the Morse function `1 - f` on the reversed bordism, between the levels `1 - b` and `1 - a`,
an elementary cobordism of index `k` is one of index `2 - k`.  A minimum becomes a maximum,
births and deaths are exchanged, and so are the two pairs of pants. -/
theorem IsElementaryOfIndex.reverse {k : ℕ} (h : IsElementaryOfIndex f a b x k) :
    IsElementaryOfIndex (MorseSanity.reverseMorse f) (1 - b) (1 - a) x (2 - k) := by
  obtain ⟨h0, ha, hb, h1⟩ := IsElementaryOfIndex.levels h
  refine ⟨by linarith, by linarith, (MorseSanity.isCriticalPoint_reverseMorse_iff f x).2 h.2.2.1,
    ?_, fun y hy hyI => ?_, ?_, IsElementaryOfKind.reverse (IsElementaryOfIndex.isElementaryOfKind h) 1⟩
  · change 1 - f.toFun x ∈ Ioo (1 - b) (1 - a)
    exact ⟨by linarith, by linarith⟩
  · refine h.2.2.2.2.1 y ((MorseSanity.isCriticalPoint_reverseMorse_iff f y).1 hy) ?_
    have hyI' : 1 - f.toFun y ∈ Icc (1 - b) (1 - a) := hyI
    exact ⟨by linarith [hyI'.2], by linarith [hyI'.1]⟩
  · have h2 := Manifold.morseIndex_const_sub_add (f.isInteriorPoint x h.2.2.1)
      ((f.contMDiff_toFun x).of_le ENat.LEInfty.out) (IsElementaryOfIndex.isNondegenerateCriticalPoint h) 1
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    rw [hfin, IsElementaryOfIndex.morseIndex_eq h] at h2
    exact Nat.eq_sub_of_add_eq h2

/-- Property. **One critical point makes an elementary cobordism.**  If a Morse function
adapted to a two-dimensional bordism has exactly one critical point `p`, then the whole bordism,
between the levels `0` and `1`, is an elementary cobordism at `p`, of the index of `p`: a union
of cylinders and one further component, which is a disc or a pair of pants as the index of `p`
says. -/
theorem isElementaryOfIndex_of_forall_isCriticalPoint_eq (g : AdaptedMorseFunction W)
    {p : W.carrier} (hp : Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun p)
    (huniq : ∀ y, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun y → y = p) :
    IsElementaryOfIndex g 0 1 p (Manifold.morseIndexB (𝓡∂ 2) g.toFun p) := by
  obtain ⟨s⟩ := g.nonempty_slicing (Fintype.equivFin (ConnectedComponents M.carrier)).symm
    (Fintype.equivFin (ConnectedComponents N.carrier)).symm
  have h1 : s.slabs = 1 :=
    MorseSanity.slabs_eq_one_of_existsUnique_isCriticalPoint s ⟨p, hp, huniq⟩
  have hpos : 0 < s.slabs := by omega
  obtain ⟨x, hx⟩ := s.exists_isElementaryOfIndex ⟨p, hp⟩ ⟨0, hpos⟩
  obtain rfl : x = p := huniq x hx.2.2.1
  have h0 : s.level (Fin.castSucc ⟨0, hpos⟩) = 0 := s.level_zero
  have h1' : s.level (Fin.succ ⟨0, hpos⟩) = 1 := by
    rw [← s.level_last]
    congr 1
    ext
    simp [h1]
  rwa [h0, h1'] at hx


/-- Property. **Which bordisms are elementary cobordisms.**  The whole of a two-dimensional
bordism, between the levels `0` and `1` of a Morse function adapted to it, is an elementary
cobordism of index `k` at the point `y` exactly when `y` is the only critical point of the
function and `k` is its index. -/
theorem isElementaryOfIndex_zero_one_iff (g : AdaptedMorseFunction W) (y : W.carrier) {k : ℕ} :
    IsElementaryOfIndex g 0 1 y k ↔
      Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun y ∧
        (∀ z, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun z → z = y) ∧
        Manifold.morseIndexB (𝓡∂ 2) g.toFun y = k := by
  constructor
  · intro h
    exact ⟨h.2.2.1, fun z hz => h.2.2.2.2.1 z hz (g.mem_Icc z),
      IsElementaryOfIndex.morseIndex_eq h⟩
  · rintro ⟨hy, hu, rfl⟩
    exact isElementaryOfIndex_of_forall_isCriticalPoint_eq g hy hu

/-- Example. **Index `0`: the disc, cut by any Morse function with one critical point.**  The
disc with outgoing boundary, between the levels `0` and `1` of a Morse function adapted to it,
is an elementary cobordism of index `k` at the point `y` exactly when `k = 0` and `y` is the
only critical point of the function: the index of this point, the number of negative
eigenvalues of its Hessian, is then `0`, as the form of the disc requires. -/
theorem isElementaryOfIndex_disc_iff (g : AdaptedMorseFunction disc) (y : disc.carrier) {k : ℕ} :
    IsElementaryOfIndex g 0 1 y k ↔
      k = 0 ∧ Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun y ∧
        ∀ z, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun z → z = y := by
  constructor
  · intro h
    exact ⟨(isElementaryOfKind_disc_adapted_iff g y).1 (IsElementaryOfIndex.isElementaryOfKind h),
      h.2.2.1, fun z hz => h.2.2.2.2.1 z hz (g.mem_Icc z)⟩
  · rintro ⟨rfl, hy, hu⟩
    have h := isElementaryOfIndex_of_forall_isCriticalPoint_eq g hy hu
    rwa [(isElementaryOfKind_disc_adapted_iff g y).1 (IsElementaryOfIndex.isElementaryOfKind h)]
      at h

/-- Example. **Index `2`: the disc with incoming boundary, cut by any Morse function with one
critical point.**  The disc with incoming boundary, between the levels `0` and `1` of a Morse
function adapted to it, is an elementary cobordism of index `k` at the point `y` exactly when
`k = 2` and `y` is the only critical point of the function. -/
theorem isElementaryOfIndex_cap_iff (g : AdaptedMorseFunction cap) (y : cap.carrier) {k : ℕ} :
    IsElementaryOfIndex g 0 1 y k ↔
      k = 2 ∧ Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun y ∧
        ∀ z, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun z → z = y := by
  constructor
  · intro h
    exact ⟨(isElementaryOfKind_cap_adapted_iff g y).1 (IsElementaryOfIndex.isElementaryOfKind h),
      h.2.2.1, fun z hz => h.2.2.2.2.1 z hz (g.mem_Icc z)⟩
  · rintro ⟨rfl, hy, hu⟩
    have h := isElementaryOfIndex_of_forall_isCriticalPoint_eq g hy hu
    rwa [(isElementaryOfKind_cap_adapted_iff g y).1 (IsElementaryOfIndex.isElementaryOfKind h)]
      at h

/-- Example. **Index `1`: the pair of pants, cut by any Morse function with one critical
point.**  The pair of pants with two incoming circles and one outgoing circle, between the
levels `0` and `1` of a Morse function adapted to it, is an elementary cobordism of index `k`
at the point `y` exactly when `k = 1` and `y` is the only critical point of the function: this
point is then a saddle, of index `1`. -/
theorem isElementaryOfIndex_pants_iff (g : AdaptedMorseFunction pants) (y : pants.carrier)
    {k : ℕ} :
    IsElementaryOfIndex g 0 1 y k ↔
      k = 1 ∧ Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun y ∧
        ∀ z, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun z → z = y := by
  constructor
  · intro h
    exact ⟨(isElementaryOfKind_pants_iff g y).1 (IsElementaryOfIndex.isElementaryOfKind h),
      h.2.2.1, fun z hz => h.2.2.2.2.1 z hz (g.mem_Icc z)⟩
  · rintro ⟨rfl, hy, hu⟩
    have h := isElementaryOfIndex_of_forall_isCriticalPoint_eq g hy hu
    rwa [(isElementaryOfKind_pants_iff g y).1 (IsElementaryOfIndex.isElementaryOfKind h)] at h

/-- Example. **Index `1`: the reversed pair of pants, cut by any Morse function with one
critical point.**  The pair of pants with one incoming circle and two outgoing circles, between
the levels `0` and `1` of a Morse function adapted to it, is an elementary cobordism of index
`k` at the point `y` exactly when `k = 1` and `y` is the only critical point of the function:
the index `1` belongs to both pairs of pants. -/
theorem isElementaryOfIndex_copants_iff (g : AdaptedMorseFunction copants) (y : copants.carrier)
    {k : ℕ} :
    IsElementaryOfIndex g 0 1 y k ↔
      k = 1 ∧ Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun y ∧
        ∀ z, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun z → z = y := by
  constructor
  · intro h
    exact ⟨(isElementaryOfKind_copants_iff g y).1 (IsElementaryOfIndex.isElementaryOfKind h),
      h.2.2.1, fun z hz => h.2.2.2.2.1 z hz (g.mem_Icc z)⟩
  · rintro ⟨rfl, hy, hu⟩
    have h := isElementaryOfIndex_of_forall_isCriticalPoint_eq g hy hu
    rwa [(isElementaryOfKind_copants_iff g y).1 (IsElementaryOfIndex.isElementaryOfKind h)] at h

/-- Non-example. **A cylinder is not an elementary cobordism.**  The cylinder over the circle,
between the levels `0` and `1` of any Morse function adapted to it, is not an elementary
cobordism of any index at any point: it is a single cylinder, neither a disc nor a pair of
pants. -/
theorem not_isElementaryOfIndex_cylinder (g : AdaptedMorseFunction (cylinder circle))
    (c : (cylinder circle).carrier) (k : ℕ) : ¬ IsElementaryOfIndex g 0 1 c k :=
  fun h => not_isElementaryOfKind_cylinder_adapted g c k (IsElementaryOfIndex.isElementaryOfKind h)

/-- Property. No Morse function adapted to the cylinder over the circle has exactly one
critical point: with one critical point the cylinder would be an elementary cobordism. -/
theorem not_existsUnique_isCriticalPoint_cylinder (g : AdaptedMorseFunction (cylinder circle)) :
    ¬ ∃! c, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun c := by
  rintro ⟨c, hc, hu⟩
  exact not_isElementaryOfIndex_cylinder g c _
    (isElementaryOfIndex_of_forall_isCriticalPoint_eq g hc hu)

/-- Non-example. **Two discs.**  The disjoint union of two discs, between the levels `0` and
`1` of any Morse function adapted to it, is not an elementary cobordism of any index at any
point: beside the component of the point there is a second disc, which is not a cylinder. -/
theorem not_isElementaryOfIndex_disc_sum_disc (g : AdaptedMorseFunction (disc.sum disc))
    (z : (disc.sum disc).carrier) (k : ℕ) : ¬ IsElementaryOfIndex g 0 1 z k :=
  fun h => not_isElementaryOfKind_disc_sum_disc_adapted g z k
    (IsElementaryOfIndex.isElementaryOfKind h)

variable {D : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : D.carrier → ℂ}

/-- Example. **The radial height function of a disc.**  A disc, between the levels `0` and `1`
of its radial height function `(1 + ‖z‖²) / 2`, is an elementary cobordism at its centre, the
only critical point of the function, which is a minimum, and at no other point; its index is `0`
and no other number. -/
theorem isElementaryOfIndex_discMorse_iff (h : IsStandardDisc D ι) (x : D.carrier) {k : ℕ} :
    IsElementaryOfIndex (MorseSanity.discMorse h) 0 1 x k ↔ ι x = 0 ∧ k = 0 := by
  constructor
  · intro hk
    exact ⟨(isCriticalPoint_half_norm_sq_iff h x).1 hk.2.2.1,
      (isElementaryOfKind_disc_iff h x).1 (IsElementaryOfIndex.isElementaryOfKind hk)⟩
  · rintro ⟨h0, rfl⟩
    refine ⟨le_rfl, le_rfl, (isCriticalPoint_half_norm_sq_iff h x).2 h0, ?_, fun y hy _ => ?_,
      morseIndex_half_norm_sq_of_isStandardDisc h h0, (isElementaryOfKind_disc_iff h x).2 rfl⟩
    · change (1 + ‖ι x‖ ^ 2) / 2 ∈ Ioo (0 : ℝ) 1
      rw [h0]
      norm_num
    · exact h.1.1 (((isCriticalPoint_half_norm_sq_iff h y).1 hy).trans h0.symm)

/-- Non-example. **Away from the critical point.**  A disc, cut by its radial height function,
is not an elementary cobordism at a point other than its centre, whatever the index: such a
point is not a critical point of the function. -/
theorem not_isElementaryOfIndex_discMorse_of_ne (h : IsStandardDisc D ι) {x : D.carrier}
    (hx : ι x ≠ 0) (k : ℕ) : ¬ IsElementaryOfIndex (MorseSanity.discMorse h) 0 1 x k :=
  fun hk => hx ((isElementaryOfIndex_discMorse_iff h x).1 hk).1

/-- Example. **The reversed radial height function.**  The reversed disc, between the levels
`0` and `1` of the reversed radial height function `1 - (1 + ‖z‖²) / 2`, is an elementary
cobordism at its centre, the only critical point of the function, which is a maximum, and at no
other point; its index is `2` and no other number. -/
theorem isElementaryOfIndex_reverseMorse_discMorse_iff (h : IsStandardDisc D ι) (x : D.carrier)
    {k : ℕ} :
    IsElementaryOfIndex (MorseSanity.reverseMorse (MorseSanity.discMorse h)) 0 1 x k ↔
      ι x = 0 ∧ k = 2 := by
  constructor
  · intro hk
    exact ⟨(MorseSanity.isCriticalPoint_reverseMorse_discMorse_iff h x).1 hk.2.2.1,
      (isElementaryOfKind_cap_iff h x).1 (IsElementaryOfIndex.isElementaryOfKind hk)⟩
  · rintro ⟨h0, rfl⟩
    have h2 := IsElementaryOfIndex.reverse ((isElementaryOfIndex_discMorse_iff h x).2 ⟨h0, rfl⟩)
    rwa [sub_self, sub_zero] at h2

/-- Non-example. **A level that the critical value does not exceed.**  A disc, cut by its
radial height function, whose critical value is `1 / 2`, is not an elementary cobordism between
the levels `1 / 2` and `1`, at any point, of any index: the critical value has to lie strictly
between the two levels. -/
theorem not_isElementaryOfIndex_discMorse_half (h : IsStandardDisc D ι) (x : D.carrier) (k : ℕ) :
    ¬ IsElementaryOfIndex (MorseSanity.discMorse h) (1 / 2) 1 x k := by
  intro hk
  have h0 : ι x = 0 := (isCriticalPoint_half_norm_sq_iff h x).1 hk.2.2.1
  have hlt : (1 / 2 : ℝ) < (1 + ‖ι x‖ ^ 2) / 2 := hk.2.2.2.1.1
  rw [h0] at hlt
  norm_num at hlt

/-- A disc, between a level `a` beneath `1 / 2` and the level `1` of its radial height function,
whose least value is `1 / 2`, is a single disc with outgoing boundary. -/
theorem isElementaryBetween_discMorse_of_lt (h : IsStandardDisc D ι) {a : ℝ} (ha : a < 1 / 2)
    (x : D.carrier) : IsElementaryBetween D (MorseSanity.discMorse h).toFun a 1 x D := by
  have : ConnectedSpace D.carrier := h.connectedSpace
  have hval : ∀ y, (1 / 2 : ℝ) ≤ (MorseSanity.discMorse h).toFun y := fun y => by
    change (1 / 2 : ℝ) ≤ (1 + ‖ι y‖ ^ 2) / 2
    nlinarith [sq_nonneg ‖ι y‖]
  refine isElementaryBetween_self
    (fun y => ⟨by linarith [hval y], ((MorseSanity.discMorse h).mem_Icc y).2⟩) ?_
    (MorseSanity.discMorse h).preimage_one x
  rw [Set.eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 ×
    (ClosedOrientedManifold.empty 1).carrier | p.1.1 0 = 0}, Set.image_empty]
  refine Set.eq_empty_of_forall_notMem fun y hy => ?_
  have hy' : (MorseSanity.discMorse h).toFun y = a := hy
  linarith [hval y]

/-- Example. **Any lower level beneath the critical value.**  The disc with outgoing boundary
carries a Morse function with one critical point `p`, of value `1 / 2`, for which it is an
elementary cobordism of index `0` at `p` between the levels `a` and `1`, for every level `a`
with `0 ≤ a < 1 / 2`: the function takes no value beneath `1 / 2`, so that the part above the
level `a` is the whole disc. -/
theorem exists_forall_isElementaryOfIndex_disc :
    ∃ (g : AdaptedMorseFunction disc) (p : disc.carrier), g.toFun p = 1 / 2 ∧
      ∀ a : ℝ, 0 ≤ a → a < 1 / 2 → IsElementaryOfIndex g a 1 p 0 := by
  obtain ⟨ι, h⟩ := disc_spec
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ι x₀ = 0 := by
    have h0 : (0 : ℂ) ∈ Set.range ι := by
      rw [h.2.1]
      simp
    exact h0
  have hv : (MorseSanity.discMorse h).toFun x₀ = 1 / 2 := by
    change (1 + ‖ι x₀‖ ^ 2) / 2 = 1 / 2
    rw [hx₀]
    norm_num
  refine ⟨MorseSanity.discMorse h, x₀, hv, fun a ha0 ha => ?_⟩
  refine ⟨ha0, le_rfl, (isCriticalPoint_half_norm_sq_iff h x₀).2 hx₀, ?_, fun y hy _ => ?_,
    morseIndex_half_norm_sq_of_isStandardDisc h hx₀,
    isElementaryOfKind_zero_iff.2 (isElementaryBetween_discMorse_of_lt h ha x₀)⟩
  · rw [hv]
    exact ⟨ha, by norm_num⟩
  · exact h.1.1 (((isCriticalPoint_half_norm_sq_iff h y).1 hy).trans hx₀.symm)

/-- Non-example. **A level below `0`.**  The disc with outgoing boundary carries a Morse
function with one critical point `p` for which it is an elementary cobordism of index `0` at `p`
between the levels `0` and `1`, and of the kind `0` between the levels `-1` and `1`, the part
between these being again the whole disc; but it is not an elementary cobordism between the
levels `-1` and `1`: the levels of a Morse function adapted to a bordism lie between `0` and
`1`. -/
theorem exists_isElementaryOfKind_not_isElementaryOfIndex_neg_one :
    ∃ (g : AdaptedMorseFunction disc) (p : disc.carrier),
      IsElementaryOfIndex g 0 1 p 0 ∧ IsElementaryOfKind disc g.toFun (-1) 1 p 0 ∧
        ¬ IsElementaryOfIndex g (-1) 1 p 0 := by
  obtain ⟨ι, h⟩ := disc_spec
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ι x₀ = 0 := by
    have h0 : (0 : ℂ) ∈ Set.range ι := by
      rw [h.2.1]
      simp
    exact h0
  refine ⟨MorseSanity.discMorse h, x₀, (isElementaryOfIndex_discMorse_iff h x₀).2 ⟨hx₀, rfl⟩,
    isElementaryOfKind_zero_iff.2 (isElementaryBetween_discMorse_of_lt h (by norm_num) x₀),
    fun hk => ?_⟩
  have h0 : (0 : ℝ) ≤ -1 := hk.1
  norm_num at h0

/-- Example. **A birth beside a cylinder.**  The disjoint union of a disc and the cylinder
over the circle carries a Morse function with one critical point, a minimum `p` in the disc;
between the levels `0` and `1` of this function it is an elementary cobordism at `p` and at no
other point, of index `0` and of no other index: a union of one cylinder and one disc. -/
theorem exists_isElementaryOfIndex_disc_sum_cylinder :
    ∃ (g : AdaptedMorseFunction (disc.sum (cylinder circle))) (p : disc.carrier),
      ∀ (y : (disc.sum (cylinder circle)).carrier) (k : ℕ),
        IsElementaryOfIndex g 0 1 y k ↔ y = Sum.inl p ∧ k = 0 := by
  obtain ⟨Fd, p, hFd, hcd, -, hmin⟩ :=
    exists_isMorseOn_disc (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  obtain ⟨Fc, hFc, hcc⟩ := exists_isMorseOn_cylinder circle (a := 0) (t := 1) (by norm_num)
  have hsum : IsMorseOn (disc.sum (cylinder circle)) (Sum.elim Fd Fc) 0 1 := hFd.sum hFc
  have hcs : criticalSet (disc.sum (cylinder circle)) (Sum.elim Fd Fc) = {Sum.inl p} := by
    rw [criticalSet_sum hFd hFc, hcd, hcc, image_empty, union_empty, image_singleton]
    rfl
  obtain ⟨g, hg⟩ := hsum.exists_adaptedMorseFunction (by rw [hcs]; exact injOn_singleton _ _)
  have hcrit : ∀ y, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun y ↔ y = Sum.inl p := fun y => by
    rw [hg]
    exact Set.ext_iff.1 hcs y
  have hmin' : IsLocalMin (Sum.elim Fd Fc : disc.carrier ⊕ (cylinder circle).carrier → ℝ)
      (Sum.inl p) := by
    show ∀ᶠ x in nhds (Sum.inl p : disc.carrier ⊕ (cylinder circle).carrier), _
    rw [nhds_inl, Filter.eventually_map]
    exact hmin
  have hidx : Manifold.morseIndexB (𝓡∂ 2) g.toFun (Sum.inl p) = 0 := by
    rw [hg]
    exact hsum.morseIndex_eq_zero_of_isLocalMin (hcs ▸ mem_singleton _) hmin'
  refine ⟨g, p, fun y k => ?_⟩
  rw [isElementaryOfIndex_zero_one_iff]
  constructor
  · rintro ⟨hy, -, rfl⟩
    obtain rfl := (hcrit y).1 hy
    exact ⟨rfl, hidx⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(hcrit _).2 rfl, fun z hz => (hcrit z).1 hz, hidx⟩

/-- Example. **A merge and a split.**  Each of the two pairs of pants carries a Morse function
with one critical point, a saddle `p`, for which it is an elementary cobordism at `p` and at
no other point, of index `1` and of no other index. -/
theorem exists_isElementaryOfIndex_pants_and_copants :
    (∃ (g : AdaptedMorseFunction pants) (p : pants.carrier), ∀ (y : pants.carrier) (k : ℕ),
        IsElementaryOfIndex g 0 1 y k ↔ y = p ∧ k = 1) ∧
      ∃ (g : AdaptedMorseFunction copants) (p : copants.carrier), ∀ (y : copants.carrier)
        (k : ℕ), IsElementaryOfIndex g 0 1 y k ↔ y = p ∧ k = 1 := by
  constructor
  · obtain ⟨F, p, -, hF, hc, -⟩ :=
      exists_isMorseOn_pants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    obtain ⟨g, rfl⟩ := hF.exists_adaptedMorseFunction (by rw [hc]; exact injOn_singleton _ _)
    have hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun x ↔ x = p := Set.ext_iff.1 hc
    refine ⟨g, p, fun y k => ?_⟩
    rw [isElementaryOfIndex_pants_iff]
    constructor
    · rintro ⟨rfl, hy, -⟩
      exact ⟨(hcrit y).1 hy, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, (hcrit y).2 rfl, fun z hz => (hcrit z).1 hz⟩
  · obtain ⟨F, p, hF, hc, -⟩ :=
      exists_isMorseOn_copants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    obtain ⟨g, rfl⟩ := hF.exists_adaptedMorseFunction (by rw [hc]; exact injOn_singleton _ _)
    have hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun x ↔ x = p := Set.ext_iff.1 hc
    refine ⟨g, p, fun y k => ?_⟩
    rw [isElementaryOfIndex_copants_iff]
    constructor
    · rintro ⟨rfl, hy, -⟩
      exact ⟨(hcrit y).1 hy, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, (hcrit y).2 rfl, fun z hz => (hcrit z).1 hz⟩

/-- The form of a component does not depend on the way in which the incoming circles of the
form are labelled. -/
theorem HasFormBetween.of_relabelIn {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    {x : W.carrier} {M'' : ClosedOrientedManifold 1} {E : BordismB M' N'}
    {φ : M''.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier} {hφ : M''.orientation.Preserves M'.orientation φ}
    (h : HasFormBetween W f a b x (E.relabelIn φ hφ)) : HasFormBetween W f a b x E := by
  obtain ⟨e, he1, he2⟩ := h
  refine ⟨e, he1.trans ?_, he2⟩
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, φ p.2), hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, φ.symm p.2), hp, by simp [relabelIn]⟩

/-- Non-example. **Three critical points.**  There is a two-dimensional bordism with a Morse
function `g` adapted to it and a critical point `d` of `g`, of index `0`, such that the whole
bordism, between the levels `0` and `1`, is of the kind `0` at `d`, a union of one cylinder and
one disc, the component of `d`; but it is not an elementary cobordism at any point, of any
index.  The function has two further critical points, in the cylinder, where a circle is born
and then merged with the cylinder: an elementary cobordism contains one critical point. -/
theorem exists_isElementaryOfKind_forall_not_isElementaryOfIndex :
    ∃ (M N : ClosedOrientedManifold 1) (W : BordismB M N) (g : AdaptedMorseFunction W)
      (d : W.carrier), Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun d ∧
        Manifold.morseIndexB (𝓡∂ 2) g.toFun d = 0 ∧ IsElementaryOfKind W g.toFun 0 1 d 0 ∧
        ∀ y k, ¬ IsElementaryOfIndex g 0 1 y k := by
  obtain ⟨FV, p, q, hFV, hcV, hFp, hFq, -⟩ := exists_isMorseOn_birth_merge
  obtain ⟨Fd, d, hFd, hcd, hvd, hmin⟩ :=
    exists_isMorseOn_disc (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  have hsum := hFd.sum hFV
  have hcs : criticalSet (disc.sum _) (Sum.elim Fd FV) = {Sum.inl d, Sum.inr p, Sum.inr q} := by
    rw [criticalSet_sum hFd hFV, hcd, hcV, image_singleton, image_pair]
    rfl
  have hinj : InjOn (Sum.elim Fd FV) (criticalSet (disc.sum _) (Sum.elim Fd FV)) := by
    rw [hcs]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
      first
      | rfl
      | (simp only [Sum.elim_inl, Sum.elim_inr, hvd, hFp, hFq] at hxy; norm_num at hxy)
  obtain ⟨g, hg⟩ := hsum.exists_adaptedMorseFunction hinj
  have hcrit : ∀ y, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun y ↔
      y = Sum.inl d ∨ y = Sum.inr p ∨ y = Sum.inr q := fun y => by
    rw [hg]
    exact Set.ext_iff.1 hcs y
  have hmin' : IsLocalMin (Sum.elim Fd FV) (Sum.inl d) := by
    show ∀ᶠ x in nhds (Sum.inl d), _
    rw [nhds_inl, Filter.eventually_map]
    exact hmin
  obtain ⟨ι, hι⟩ := disc_spec
  have : ConnectedSpace disc.carrier := hι.connectedSpace
  have := MorseSanity.connectedSpace_birth_merge
  have hd0 : Fd ⁻¹' {0} = disc.inCollar '' {p | p.1.1 0 = 0} :=
    Subset.antisymm (fun y hy => hFd.mem_image_inCollar_of_apply_eq hy)
      (by rintro _ ⟨r, hr, rfl⟩; exact hFd.apply_inCollar_of_eq_zero hr)
  have hd1 : Fd ⁻¹' {1} = disc.outCollar '' {p | p.1.1 0 = 0} :=
    Subset.antisymm (fun y hy => hFd.mem_image_outCollar_of_apply_eq hy)
      (by rintro _ ⟨r, hr, rfl⟩; exact hFd.apply_outCollar_of_eq_zero hr)
  have hV0 : FV ⁻¹' {0} = BordismB.inCollar _ '' {p | p.1.1 0 = 0} :=
    Subset.antisymm (fun y hy => hFV.mem_image_inCollar_of_apply_eq hy)
      (by rintro _ ⟨r, hr, rfl⟩; exact hFV.apply_inCollar_of_eq_zero hr)
  have hV1 : FV ⁻¹' {1} = BordismB.outCollar _ '' {p | p.1.1 0 = 0} :=
    Subset.antisymm (fun y hy => hFV.mem_image_outCollar_of_apply_eq hy)
      (by rintro _ ⟨r, hr, rfl⟩; exact hFV.apply_outCollar_of_eq_zero hr)
  refine ⟨_, _, _, g, Sum.inl d, (hcrit _).2 (Or.inl rfl), ?_, ?_, fun y k h => ?_⟩
  · rw [hg]
    exact hsum.morseIndex_eq_zero_of_isLocalMin (hcs ▸ mem_insert _ _) hmin'
  · rw [hg]
    refine isElementaryOfKind_zero_iff.2 ⟨hsum.apply_mem_Icc _,
      hasFormBetween_sum_inl hFd.apply_mem_Icc hFV.apply_mem_Icc hd0 hd1 d, fun y _ hy => ?_⟩
    rcases y with y | v
    · exact absurd ((connectedComponentIn_elim_inl hFd.apply_mem_Icc hFV.apply_mem_Icc
        d).symm.subset (mem_range_self y)) hy
    · exact HasFormBetween.of_relabelIn
        (hasFormBetween_sum_inr hFd.apply_mem_Icc hFV.apply_mem_Icc hV0 hV1 v)
  · have hp := h.2.2.2.2.1 _ ((hcrit _).2 (Or.inr (Or.inl rfl))) (g.mem_Icc _)
    have hq := h.2.2.2.2.1 _ ((hcrit _).2 (Or.inr (Or.inr rfl))) (g.mem_Icc _)
    have hpq : p = q := Sum.inr_injective (hp.trans hq.symm)
    rw [hpq, hFq] at hFp
    norm_num at hFp

end Index

/-! ### Morse decompositions -/

section Morse

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- Property. **The slabs of a Morse decomposition are elementary cobordisms.**  For a Morse
function with a critical point on a two-dimensional bordism, cut by regular levels which
separate its critical values, each slab is an elementary cobordism at a critical point `x` of
the function, of the index of `x`, and it is an elementary cobordism at no other point and of
no other index. -/
theorem exists_isElementaryOfIndex_slab (s : f.Slicing oin oout)
    (hc : ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) (i : Fin s.slabs) :
    ∃ x, IsElementaryOfIndex f (s.level i.castSucc) (s.level i.succ) x
        (Manifold.morseIndexB (𝓡∂ 2) f.toFun x) ∧
      ∀ y k, IsElementaryOfIndex f (s.level i.castSucc) (s.level i.succ) y k →
        y = x ∧ k = Manifold.morseIndexB (𝓡∂ 2) f.toFun x := by
  obtain ⟨x, hx⟩ := s.exists_isElementaryOfIndex hc i
  exact ⟨x, hx, fun y k hy => IsElementaryOfIndex.unique hx hy⟩

/-- Non-example. **No critical point, no elementary cobordism.**  If a Morse function adapted
to a two-dimensional bordism has no critical point, no part of the bordism is an elementary
cobordism, at any point, of any index. -/
theorem not_isElementaryOfIndex_of_forall_not_isCriticalPoint (f : AdaptedMorseFunction W)
    (h : ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) (a b : ℝ) (x : W.carrier) (k : ℕ) :
    ¬ IsElementaryOfIndex f a b x k :=
  fun hk => h x hk.2.2.1

/-- Property. **An elementary cobordism changes the number of circles by one.**  In a slicing
of a Morse function, if the slab between two consecutive levels is an elementary cobordism of
index `k`, then the upper level has one circle more than the lower level if `k = 0`, one circle
less if `k = 2`, and one more or one less if `k = 1`. -/
theorem count_succ_of_isElementaryOfIndex (s : f.Slicing oin oout) (i : Fin s.slabs)
    {x : W.carrier} {k : ℕ}
    (h : IsElementaryOfIndex f (s.level i.castSucc) (s.level i.succ) x k) :
    (k = 0 → s.count i.succ = s.count i.castSucc + 1) ∧
      (k = 2 → s.count i.succ + 1 = s.count i.castSucc) ∧
      (s.count i.succ = s.count i.castSucc + 1 ∨ s.count i.succ + 1 = s.count i.castSucc) := by
  obtain ⟨hd, hc, hp, hq⟩ := s.count_succ_of_isElementaryBetween i x
  rcases IsElementaryOfIndex.isElementaryOfKind h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h' | h'⟩
  · exact ⟨fun _ => hd h', fun h2 => absurd h2 (by norm_num), Or.inl (hd h')⟩
  · exact ⟨fun h0 => absurd h0 (by norm_num), fun _ => hc h', Or.inr (hc h')⟩
  · exact ⟨fun h0 => absurd h0 (by norm_num), fun h2 => absurd h2 (by norm_num), Or.inr (hp h')⟩
  · exact ⟨fun h0 => absurd h0 (by norm_num), fun h2 => absurd h2 (by norm_num), Or.inl (hq h')⟩

/-- Example. **A torus, cut into four elementary cobordisms.**  The closed surface glued from
the disc, the reversed pair of pants, the pair of pants and the disc with incoming boundary, a
torus, carries a Morse function with four critical points `p 0`, `p 1`, `p 2`, `p 3`.  Every
slicing of it has four slabs, and the slab of number `j` is an elementary cobordism at the
point `p j` and at no other point, of index `0`, `1`, `1`, `2` for `j = 0`, `1`, `2`, `3` and
of no other index: a birth, two pairs of pants and a death. -/
theorem exists_isElementaryOfIndex_torus :
    ∃ (f : AdaptedMorseFunction (glue (glue disc (glue copants pants)) cap))
      (p : Fin 4 → (glue (glue disc (glue copants pants)) cap).carrier),
      ∀ oin oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier,
        Nonempty (f.Slicing oin oout) ∧ ∀ s : f.Slicing oin oout, s.slabs = 4 ∧
          ∀ (i : Fin s.slabs) (j : Fin 4), (i : ℕ) = j → ∀ (y) (k : ℕ),
            IsElementaryOfIndex f (s.level i.castSucc) (s.level i.succ) y k ↔
              y = p j ∧ k = ![0, 1, 1, 2] j := by
  obtain ⟨F, p₀, p₁, p₂, p₃, hF, hcrit, hF₀, hF₁, hF₂, hF₃, hmin₀, hmin₁, hmax₁, hmin₂, hmax₂,
    hmax₃⟩ := exists_isMorseOn_torus
  have hmem : ∀ x, x ∈ criticalSet (glue (glue disc (glue copants pants)) cap) F ↔
      x = p₀ ∨ x = p₁ ∨ x = p₂ ∨ x = p₃ := fun x => by
    rw [hcrit]
    rfl
  have hp₀ := (hmem p₀).2 (Or.inl rfl)
  have hp₁ := (hmem p₁).2 (Or.inr (Or.inl rfl))
  have hp₂ := (hmem p₂).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hp₃ := (hmem p₃).2 (Or.inr (Or.inr (Or.inr rfl)))
  have hval : ∀ x, x ∈ criticalSet (glue (glue disc (glue copants pants)) cap) F →
      (x = p₀ ∧ F x = 1 / 8) ∨ (x = p₁ ∧ F x = 3 / 8) ∨ (x = p₂ ∧ F x = 5 / 8) ∨
        (x = p₃ ∧ F x = 7 / 8) := fun x hx => by
    rcases (hmem x).1 hx with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, hF₀⟩
    · exact Or.inr (Or.inl ⟨rfl, hF₁⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hF₂⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hF₃⟩))
  have hinj : Set.InjOn F (criticalSet (glue (glue disc (glue copants pants)) cap) F) := by
    intro x hx y hy hxy
    rcases hval x hx with ⟨rfl, hvx⟩ | ⟨rfl, hvx⟩ | ⟨rfl, hvx⟩ | ⟨rfl, hvx⟩ <;>
      rcases hval y hy with ⟨rfl, hvy⟩ | ⟨rfl, hvy⟩ | ⟨rfl, hvy⟩ | ⟨rfl, hvy⟩ <;>
      first
        | rfl
        | (exfalso; rw [hvx, hvy] at hxy; norm_num at hxy)
  obtain ⟨f, rfl⟩ := hF.exists_adaptedMorseFunction hinj
  have hi₀ := hF.morseIndex_eq_zero_of_isLocalMin hp₀ hmin₀
  have hi₁ := hF.morseIndex_eq_one_of_not_isLocalMin hp₁ hmin₁ hmax₁
  have hi₂ := hF.morseIndex_eq_one_of_not_isLocalMin hp₂ hmin₂ hmax₂
  have hi₃ := hF.morseIndex_eq_two_of_isLocalMax hp₃ hmax₃
  refine ⟨f, ![p₀, p₁, p₂, p₃], fun oin oout => ⟨f.nonempty_slicing oin oout, fun s => ?_⟩⟩
  -- the slabs of the four critical points
  obtain ⟨i₀, hi₀'⟩ := MorseSanity.exists_slab_of_isCriticalPoint s hp₀
  obtain ⟨i₁, hi₁'⟩ := MorseSanity.exists_slab_of_isCriticalPoint s hp₁
  obtain ⟨i₂, hi₂'⟩ := MorseSanity.exists_slab_of_isCriticalPoint s hp₂
  obtain ⟨i₃, hi₃'⟩ := MorseSanity.exists_slab_of_isCriticalPoint s hp₃
  have hs₀ : p₀ ∈ s.slab i₀ := ⟨hi₀'.1.le, hi₀'.2.le⟩
  have hs₁ : p₁ ∈ s.slab i₁ := ⟨hi₁'.1.le, hi₁'.2.le⟩
  have hs₂ : p₂ ∈ s.slab i₂ := ⟨hi₂'.1.le, hi₂'.2.le⟩
  have hs₃ : p₃ ∈ s.slab i₃ := ⟨hi₃'.1.le, hi₃'.2.le⟩
  have h01 : (i₀ : ℕ) < i₁ :=
    MorseSanity.slab_lt_of_apply_lt s hp₀ hp₁ hs₀ hs₁ (by rw [hF₀, hF₁]; norm_num)
  have h12 : (i₁ : ℕ) < i₂ :=
    MorseSanity.slab_lt_of_apply_lt s hp₁ hp₂ hs₁ hs₂ (by rw [hF₁, hF₂]; norm_num)
  have h23 : (i₂ : ℕ) < i₃ :=
    MorseSanity.slab_lt_of_apply_lt s hp₂ hp₃ hs₂ hs₃ (by rw [hF₂, hF₃]; norm_num)
  have h3 := i₃.isLt
  -- four critical points, hence four slabs
  have hslabs : s.slabs = 4 := by
    have hle : s.slabs ≤ 4 := by
      rw [← MorseSanity.card_isCriticalPoint_eq_slabs s ⟨p₀, hp₀⟩]
      have h4 : Nat.card {x // Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} =
          Set.ncard (criticalSet _ f.toFun) := Nat.card_coe_set_eq _
      rw [h4, hcrit]
      exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
          (Nat.succ_le_succ (Set.ncard_singleton _).le)))))
    omega
  refine ⟨hslabs, fun i j hij y k => ?_⟩
  -- the slab is an elementary cobordism at its only critical point
  obtain ⟨x, hx⟩ := s.exists_isElementaryOfIndex ⟨p₀, hp₀⟩ i
  have hxs : x ∈ s.slab i := ⟨hx.2.2.2.1.1.le, hx.2.2.2.1.2.le⟩
  have huniq := MorseSanity.existsUnique_isCriticalPoint_slab s ⟨p₀, hp₀⟩ i
  have key : x = ![p₀, p₁, p₂, p₃] j ∧
      Manifold.morseIndexB (𝓡∂ 2) f.toFun x = ![0, 1, 1, 2] j := by
    fin_cases j
    · obtain rfl : i = i₀ := Fin.ext (by simp at hij; omega)
      obtain rfl : x = p₀ := huniq.unique ⟨hx.2.2.1, hxs⟩ ⟨hp₀, hs₀⟩
      exact ⟨rfl, hi₀⟩
    · obtain rfl : i = i₁ := Fin.ext (by simp at hij; omega)
      obtain rfl : x = p₁ := huniq.unique ⟨hx.2.2.1, hxs⟩ ⟨hp₁, hs₁⟩
      exact ⟨rfl, hi₁⟩
    · obtain rfl : i = i₂ := Fin.ext (by simp at hij; omega)
      obtain rfl : x = p₂ := huniq.unique ⟨hx.2.2.1, hxs⟩ ⟨hp₂, hs₂⟩
      exact ⟨rfl, hi₂⟩
    · obtain rfl : i = i₃ := Fin.ext (by simp at hij; omega)
      obtain rfl : x = p₃ := huniq.unique ⟨hx.2.2.1, hxs⟩ ⟨hp₃, hs₃⟩
      exact ⟨rfl, hi₃⟩
  constructor
  · intro hy
    obtain ⟨rfl, rfl⟩ := IsElementaryOfIndex.unique hx hy
    exact key
  · rintro ⟨rfl, rfl⟩
    rw [← key.1, ← key.2]
    exact hx

/-- Property. **Without critical points the bordism is a trivial cobordism.**  If a Morse
function on a two-dimensional bordism has no critical point, the whole bordism, between the
levels `0` and `1`, is a union of cylinders. -/
theorem isTrivialBetween_of_forall_not_isNondegenerateCriticalPoint (f : AdaptedMorseFunction W)
    (h : ∀ x, ¬ Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) :
    IsTrivialBetween W f.toFun 0 1 :=
  f.isTrivialBetween_of_forall_not_isNondegenerateCriticalPoint h

/-- Property. **The two levels of a trivial cobordism have the same number of circles.**  In a
slicing of a Morse function, if the slab between two consecutive levels is a trivial cobordism,
then these two levels have the same number of circles. -/
theorem count_succ_of_isTrivialBetween (s : f.Slicing oin oout) (i : Fin s.slabs)
    (h : IsTrivialBetween W f.toFun (s.level i.castSucc) (s.level i.succ)) :
    s.count i.succ = s.count i.castSucc := by
  by_cases hne : ∃ x, f.toFun x ∈ Icc (s.level i.castSucc) (s.level i.succ)
  · obtain ⟨x, hx⟩ := hne
    have h1 := s.count_succ_add_card i (isTrivialBetween_iff_isElementaryBetween.1 h x hx)
    omega
  · have hempty : ∀ j : Fin (s.slabs + 1), (j = i.castSucc ∨ j = i.succ) → s.count j = 0 := by
      intro j hj
      rw [s.count_eq_ncard]
      convert Set.ncard_empty (Set W.carrier)
      ext C
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro y hy
      refine absurd ⟨y, ?_⟩ hne
      have hlt := s.strictMono_level (Fin.castSucc_lt_succ (i := i))
      rcases hj with rfl | rfl
      · rw [hy]
        exact ⟨le_rfl, hlt.le⟩
      · rw [hy]
        exact ⟨hlt.le, le_rfl⟩
    rw [hempty _ (Or.inl rfl), hempty _ (Or.inr rfl)]

end Morse

/-! ### Operators of elementary cobordisms -/

section Operator

variable {M N M' N' : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- Property. If a connected bordism, between the levels `0` and `1` of a Morse function adapted
to it, has the form of a bordism `E`, then it has as many incoming circles and as many outgoing
circles as `E`. -/
theorem card_eq_of_isElementaryBetween_of_connected [ConnectedSpace W.carrier]
    (s : f.Slicing oin oout) {x : W.carrier} {E : BordismB M' N'}
    (h : IsElementaryBetween W f.toFun 0 1 x E) :
    p = Nat.card (ConnectedComponents M'.carrier) ∧
      q = Nat.card (ConnectedComponents N'.carrier) := by
  have hS : f.toFun ⁻¹' Icc (0 : ℝ) 1 = univ := eq_univ_of_forall f.mem_Icc
  have hK : ∀ y, connectedComponentIn (f.toFun ⁻¹' Icc (0 : ℝ) 1) y = univ := fun y => by
    rw [hS, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have hrest : ({K : Set W.carrier | ∃ y ∈ f.toFun ⁻¹' Icc (0 : ℝ) 1,
      K = connectedComponentIn (f.toFun ⁻¹' Icc (0 : ℝ) 1) y} \
        {connectedComponentIn (f.toFun ⁻¹' Icc (0 : ℝ) 1) x}).ncard = 0 := by
    convert Set.ncard_empty (Set W.carrier)
    ext K
    simp only [mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and, not_not]
    rintro ⟨y, -, rfl⟩
    rw [hK y, hK x]
  have h0 := s.count_eq_ncard 0
  have hA := s.range_circle 0 ▸ finite_range (s.circle 0)
  rw [s.level_zero] at h0 hA
  have hl := s.count_eq_ncard (Fin.last s.slabs)
  have hB := s.range_circle (Fin.last s.slabs) ▸ finite_range (s.circle (Fin.last s.slabs))
  rw [s.level_last] at hl hB
  constructor
  · rw [← s.count_zero, h0, h.ncard_left hA, hrest, add_zero]
  · rw [← s.count_last, hl, h.ncard_right hB, hrest, add_zero]

/-- Property. **The circles of a connected elementary cobordism.**  If a connected bordism,
between the levels `0` and `1` of a Morse function adapted to it, is an elementary cobordism of
index `k`, then it has no incoming circle and one outgoing circle if `k = 0`, one incoming
circle and no outgoing circle if `k = 2`, and, if `k = 1`, two incoming circles and one outgoing
circle or one incoming circle and two outgoing circles. -/
theorem card_of_isElementaryOfIndex_of_connected [ConnectedSpace W.carrier]
    (s : f.Slicing oin oout) {x : W.carrier} {k : ℕ}
    (h : IsElementaryOfIndex f 0 1 x k) :
    (k = 0 ∧ p = 0 ∧ q = 1) ∨ (k = 2 ∧ p = 1 ∧ q = 0) ∨
      (k = 1 ∧ ((p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2))) := by
  rcases IsElementaryOfIndex.isElementaryOfKind h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h' | h'⟩
  · obtain ⟨hp, hq⟩ := card_eq_of_isElementaryBetween_of_connected s h'
    rw [card_connectedComponents_empty] at hp
    rw [card_connectedComponents_circle] at hq
    exact Or.inl ⟨rfl, hp, hq⟩
  · obtain ⟨hp, hq⟩ := card_eq_of_isElementaryBetween_of_connected s h'
    rw [card_connectedComponents_circle] at hp
    rw [card_connectedComponents_empty] at hq
    exact Or.inr (Or.inl ⟨rfl, hp, hq⟩)
  · obtain ⟨hp, hq⟩ := card_eq_of_isElementaryBetween_of_connected s h'
    rw [card_connectedComponents_circle_sum_circle] at hp
    rw [card_connectedComponents_circle] at hq
    exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨hp, hq⟩⟩)
  · obtain ⟨hp, hq⟩ := card_eq_of_isElementaryBetween_of_connected s h'
    rw [card_connectedComponents_circle] at hp
    rw [card_connectedComponents_circle_sum_circle] at hq
    exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨hp, hq⟩⟩)

variable [ConnectedSpace W.carrier]
  (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
  [FrobeniusAlgebra k C]

/-- Value. **Index `0`: the unit.**  If a connected bordism, cut by a Morse function in a single
slab, is an elementary cobordism of index `0`, a birth, then its operator is the unit
`k → C` of the Frobenius algebra `C`: it sends `1` to `1`. -/
theorem morseOperator_of_isElementaryOfIndex_zero (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    {x : W.carrier} (h : IsElementaryOfIndex f 0 1 x 0) (v : Fin p → C) :
    morseOperator s k C (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k fun _ => 1 := by
  rcases card_of_isElementaryOfIndex_of_connected s h with ⟨-, rfl, rfl⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
  · exact MorseSanity.morseOperator_unit k C s h1 v
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)

/-- Value. **Index `2`: the counit.**  If a connected bordism, cut by a Morse function in a
single slab, is an elementary cobordism of index `2`, a death, then its operator is the counit
`C → k` of the Frobenius algebra `C`, the trace `θ`. -/
theorem morseOperator_of_isElementaryOfIndex_two (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    {x : W.carrier} (h : IsElementaryOfIndex f 0 1 x 2) (v : Fin p → C) :
    morseOperator s k C (PiTensorProduct.tprod k v) =
      Coalgebra.counit (R := k) (∏ a, v a) • PiTensorProduct.tprod k fun _ => 1 := by
  rcases card_of_isElementaryOfIndex_of_connected s h with ⟨h2, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h2, -⟩
  · exact absurd h2 (by norm_num)
  · rw [MorseSanity.morseOperator_counit k C s h1 v, Fin.prod_univ_one]
    exact congrArg _ (congrArg _ (funext fun b => b.elim0))
  · exact absurd h2 (by norm_num)

/-- Value. **Index `1`: the product or the coproduct.**  If a connected bordism, cut by a Morse
function in a single slab, is an elementary cobordism of index `1`, then either it has one
outgoing circle and its operator is the product `C ⊗ C → C`, or it has one incoming and two
outgoing circles and its operator is the coproduct `φ ↦ ∑ φ φᵢ ⊗ φⁱ` of the Frobenius algebra
`C`, read in the two tensor factors. -/
theorem morseOperator_of_isElementaryOfIndex_one (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    {x : W.carrier} (h : IsElementaryOfIndex f 0 1 x 1) (v : Fin p → C) :
    (p = 2 ∧ q = 1 ∧
        morseOperator s k C (PiTensorProduct.tprod k v) =
          PiTensorProduct.tprod k fun _ => ∏ a, v a) ∨
      (p = 1 ∧ ∃ hq : 2 = q,
        morseOperator s k C (PiTensorProduct.tprod k v) =
          PiTensorProduct.reindex k (fun _ => C) (finCongr hq)
            (Algebra.TensorProduct.productMap
              (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 0)
              (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 1)
              (Coalgebra.comul (R := k) (∏ a, v a)))) := by
  rcases card_of_isElementaryOfIndex_of_connected s h with
    ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    rw [MorseSanity.morseOperator_mul k C s h1 v, Fin.prod_univ_two]
  · refine Or.inr ⟨rfl, rfl, ?_⟩
    rw [MorseSanity.morseOperator_comul k C s h1 v, Fin.prod_univ_one]
    simp

/-- Example. **The disc, cut in one slab.**  The disc with its radial height function has a
slicing with a single slab, and is an elementary cobordism of index `0` at its centre: the
operator of this slicing is the unit of the Frobenius algebra. -/
theorem exists_slicing_isElementaryOfIndex_disc
    (oin : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier)
    (oout : Fin 1 ≃ ConnectedComponents circle.carrier) :
    ∃ (f : AdaptedMorseFunction disc) (s : f.Slicing oin oout) (x : disc.carrier),
      s.slabs = 1 ∧ IsElementaryOfIndex f 0 1 x 0 := by
  obtain ⟨ι, h⟩ := disc_spec
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ι x₀ = 0 := by
    have h0 : (0 : ℂ) ∈ Set.range ι := by
      rw [h.2.1]
      simp
    exact h0
  exact ⟨MorseSanity.discMorse h, MorseSanity.discSlicing h oin oout, x₀, rfl,
    (isElementaryOfIndex_discMorse_iff h x₀).2 ⟨hx₀, rfl⟩⟩

/-- Example. **The disc with incoming boundary, cut in one slab.**  The reversed disc with the
reversed radial height function has a slicing with a single slab, and is an elementary cobordism
of index `2` at its centre: the operator of this slicing is the counit of the Frobenius
algebra. -/
theorem exists_slicing_isElementaryOfIndex_cap
    (oin : Fin 1 ≃ ConnectedComponents circle.carrier)
    (oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :
    ∃ (f : AdaptedMorseFunction cap) (s : f.Slicing oin oout) (x : cap.carrier),
      s.slabs = 1 ∧ IsElementaryOfIndex f 0 1 x 2 := by
  obtain ⟨ι, h⟩ := disc_spec
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ι x₀ = 0 := by
    have h0 : (0 : ℂ) ∈ Set.range ι := by
      rw [h.2.1]
      simp
    exact h0
  exact ⟨MorseSanity.reverseMorse (MorseSanity.discMorse h), MorseSanity.capSlicing h oin oout,
    x₀, rfl, (isElementaryOfIndex_reverseMorse_discMorse_iff h x₀).2 ⟨hx₀, rfl⟩⟩

/-- Example. **The pair of pants, cut in one slab.**  The pair of pants with two incoming
circles and one outgoing circle has a Morse function with a slicing with a single slab, for
which it is an elementary cobordism of index `1`: the operator of this slicing is the product
of the Frobenius algebra. -/
theorem exists_slicing_isElementaryOfIndex_pants
    (oin : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier)
    (oout : Fin 1 ≃ ConnectedComponents circle.carrier) :
    ∃ (f : AdaptedMorseFunction pants) (s : f.Slicing oin oout) (x : pants.carrier),
      s.slabs = 1 ∧ IsElementaryOfIndex f 0 1 x 1 := by
  obtain ⟨f, x, hcrit, -, -, -, ⟨s⟩⟩ := MorseSanity.exists_adaptedMorseFunction_pants oin oout
  exact ⟨f, s, x, MorseSanity.slabs_eq_one_of_existsUnique_isCriticalPoint s
    ⟨x, (hcrit x).2 rfl, fun y hy => (hcrit y).1 hy⟩,
    (isElementaryOfIndex_pants_iff f x).2 ⟨rfl, (hcrit x).2 rfl, fun z hz => (hcrit z).1 hz⟩⟩

/-- Example. **The reversed pair of pants, cut in one slab.**  The pair of pants with one
incoming circle and two outgoing circles has a Morse function with a slicing with a single slab,
for which it is an elementary cobordism of index `1`: the operator of this slicing is the
coproduct of the Frobenius algebra. -/
theorem exists_slicing_isElementaryOfIndex_copants
    (oin : Fin 1 ≃ ConnectedComponents circle.carrier)
    (oout : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier) :
    ∃ (f : AdaptedMorseFunction copants) (s : f.Slicing oin oout) (x : copants.carrier),
      s.slabs = 1 ∧ IsElementaryOfIndex f 0 1 x 1 := by
  obtain ⟨f, x, hcrit, -, -, -, ⟨s⟩⟩ :=
    MorseSanity.exists_adaptedMorseFunction_copants oin oout
  exact ⟨f, s, x, MorseSanity.slabs_eq_one_of_existsUnique_isCriticalPoint s
    ⟨x, (hcrit x).2 rfl, fun y hy => (hcrit y).1 hy⟩,
    (isElementaryOfIndex_copants_iff f x).2 ⟨rfl, (hcrit x).2 rfl, fun z hz => (hcrit z).1 hz⟩⟩

end Operator

/-! ### Two discs -/

section TwoDiscs

variable {D D' : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : D.carrier → ℂ}
  {ι' : D'.carrier → ℂ}

/-- Non-example. **Two discs are not an elementary cobordism.**  In the disjoint union of two
discs the component beside that of any point is a disc, not a cylinder.  So, between the levels
`0` and `1`, the union is of no kind `k` at any point for the radial height functions of the two
discs, and it is not an elementary cobordism of any index at any point for any Morse function
adapted to it. -/
theorem not_isElementaryOfKind_and_not_isElementaryOfIndex_disc_sum_disc
    (h : IsStandardDisc D ι) (h' : IsStandardDisc D' ι') :
    (∀ (z : (D.sum D').carrier) (k : ℕ), ¬ IsElementaryOfKind (D.sum D')
        (Sum.elim (fun y => (1 + ‖ι y‖ ^ 2) / 2) (fun y => (1 + ‖ι' y‖ ^ 2) / 2)) 0 1 z k) ∧
      ∀ (g : AdaptedMorseFunction (disc.sum disc)) (z : (disc.sum disc).carrier) (k : ℕ),
        ¬ IsElementaryOfIndex g 0 1 z k :=
  ⟨not_isElementaryOfKind_disc_sum_disc h h', not_isElementaryOfIndex_disc_sum_disc⟩

end TwoDiscs

end ElementarySanity

end BordismB
