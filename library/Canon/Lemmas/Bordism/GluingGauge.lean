/-
The gauge transformations and the path transports of a gluing of two bordisms.
-/
import Canon.Lemmas.Bordism.GluingTransport
import Canon.Lemmas.FiniteGauge.GaugeAction

/-!
# Gauge transformations and path transports on a gluing of bordisms

Let `X` be a gluing of the bordisms `W₁` and `W₂` along `N`.  The gauge transformations of `X`
which are `1` on the outgoing end restrict onto those of `W₂`, and the kernel of the restriction
is the group of the gauge transformations of `W₁` which are `1` on `N`, extended by `1`.  A path
transport on `X` with a given restriction to `W₂` is the same as a path transport on `W₁` which
agrees with it on `N`.

## Main definitions and results

* `BordismB.IsGluing.gaugeRestrict`, `BordismB.IsGluing.gaugeExtend`: the two homomorphisms of
  gauge groups, with `gaugeRestrict_surjective`, `gaugeExtend_injective`, `range_gaugeExtend`.
* `BordismB.IsGluing.glue`: the path transport on a gluing with given restrictions to the
  pieces.
* `BordismB.IsGluing.glueEquiv`: the fibre of the restriction to the second piece.
-/

open Set Function Manifold Topology FiniteGauge

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {G : Type*} [Group G]

namespace IsGluing

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The two inclusions of the seam into a gluing agree. -/
theorem left_comp_outEnd (h : IsGluing W₁ W₂ X j₁ j₂) :
    h.left.comp W₁.outEnd = h.right.comp W₂.inEnd :=
  ContinuousMap.ext h.seam

/-- The outgoing end of a gluing is the outgoing end of the second piece. -/
theorem right_comp_outEnd (h : IsGluing W₁ W₂ X j₁ j₂) :
    h.right.comp W₂.outEnd = X.outEnd :=
  ContinuousMap.ext h.outCollar_zero

/-- Two functions on a gluing which agree on both pieces are equal. -/
theorem funext_of_left_of_right (h : IsGluing W₁ W₂ X j₁ j₂) {Y : Type*} {f g : X.carrier → Y}
    (h₁ : ∀ w, f (j₁ w) = g (j₁ w)) (h₂ : ∀ w, f (j₂ w) = g (j₂ w)) : f = g := by
  funext x
  have hx : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
  rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact h₁ w
  · exact h₂ w

section Groups

variable (h : IsGluing W₁ W₂ X j₁ j₂)

/-- The restriction to the second piece of the gauge transformations of a gluing which are `1`
on the outgoing end. -/
def gaugeRestrict : gaugeSubgroup G (Set.range X.outEnd) →* gaugeSubgroup G (Set.range W₂.outEnd)
    where
  toFun k := ⟨(k : X.carrier → G) ∘ j₂, by
    rintro _ ⟨z, rfl⟩
    exact k.2 _ ⟨z, (h.outCollar_zero z).symm⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The extension by `1` to a gluing of the gauge transformations of the first piece which are
`1` on the seam. -/
def gaugeExtend : gaugeSubgroup G (Set.range W₁.outEnd) →* gaugeSubgroup G (Set.range X.outEnd) :=
  MonoidHom.mk' (fun k => ⟨h.desc (k : W₁.carrier → G) fun _ => 1, by
    rintro _ ⟨z, rfl⟩
    have e : X.outEnd z = j₂ (W₂.outEnd z) := (h.outCollar_zero z).symm
    rw [e]
    exact h.desc_right (fun y => k.2 _ ⟨y, rfl⟩) _⟩) fun k k' => by
    refine Subtype.ext (h.funext_of_left_of_right (fun w => ?_) fun w => ?_)
    · change h.desc ((k : W₁.carrier → G) * (k' : W₁.carrier → G)) (fun _ => 1) (j₁ w) =
        h.desc (k : W₁.carrier → G) (fun _ => 1) (j₁ w) *
          h.desc (k' : W₁.carrier → G) (fun _ => 1) (j₁ w)
      rw [h.desc_left, h.desc_left, h.desc_left, Pi.mul_apply]
    · change h.desc ((k : W₁.carrier → G) * (k' : W₁.carrier → G)) (fun _ => 1) (j₂ w) =
        h.desc (k : W₁.carrier → G) (fun _ => 1) (j₂ w) *
          h.desc (k' : W₁.carrier → G) (fun _ => 1) (j₂ w)
      rw [h.desc_right (fun y => (k * k').2 _ ⟨y, rfl⟩), h.desc_right (fun y => k.2 _ ⟨y, rfl⟩),
        h.desc_right (fun y => k'.2 _ ⟨y, rfl⟩), one_mul]

/-- The extension by `1` of a gauge transformation of the first piece, as a function. -/
theorem coe_gaugeExtend (k : gaugeSubgroup G (Set.range W₁.outEnd)) :
    (h.gaugeExtend k : X.carrier → G) = h.desc (k : W₁.carrier → G) fun _ => 1 := rfl

/-- The extension by `1`, on the first piece. -/
theorem gaugeExtend_left (k : gaugeSubgroup G (Set.range W₁.outEnd)) (w : W₁.carrier) :
    (h.gaugeExtend k : X.carrier → G) (j₁ w) = (k : W₁.carrier → G) w := by
  rw [coe_gaugeExtend, h.desc_left]

/-- The extension by `1`, on the second piece. -/
theorem gaugeExtend_right (k : gaugeSubgroup G (Set.range W₁.outEnd)) (w : W₂.carrier) :
    (h.gaugeExtend k : X.carrier → G) (j₂ w) = 1 := by
  rw [coe_gaugeExtend, h.desc_right (fun y => k.2 _ ⟨y, rfl⟩)]

/-- The extension by `1` is injective. -/
theorem gaugeExtend_injective : Injective (h.gaugeExtend (G := G)) := fun k k' hk =>
  Subtype.ext (funext fun w => by
    rw [← h.gaugeExtend_left k w, ← h.gaugeExtend_left k' w, hk])

/-- Every gauge transformation of the second piece which is `1` on the outgoing end is the
restriction of one of the gluing. -/
theorem gaugeRestrict_surjective : Surjective (h.gaugeRestrict (G := G)) := by
  classical
  intro k₂
  let k₁ : W₁.carrier → G := fun w =>
    if hw : w ∈ Set.range W₁.outEnd then (k₂ : W₂.carrier → G) (W₂.inEnd hw.choose) else 1
  have hk₁ : ∀ y, k₁ (W₁.outCollar (halfLineMk 0, y)) =
      (k₂ : W₂.carrier → G) (W₂.inCollar (halfLineMk 0, y)) := by
    intro y
    have hw : W₁.outCollar (halfLineMk 0, y) ∈ Set.range W₁.outEnd := ⟨y, rfl⟩
    have e : hw.choose = y := by
      have h1 : W₁.outCollar (halfLineMk 0, hw.choose) = W₁.outCollar (halfLineMk 0, y) :=
        hw.choose_spec
      exact (Prod.ext_iff.1 (W₁.injective_outCollar h1)).2
    change dite _ _ _ = _
    rw [dif_pos hw, e]
    rfl
  refine ⟨⟨h.desc k₁ (k₂ : W₂.carrier → G), ?_⟩, Subtype.ext (funext fun w => ?_)⟩
  · rintro _ ⟨z, rfl⟩
    have e : X.outEnd z = j₂ (W₂.outEnd z) := (h.outCollar_zero z).symm
    rw [e, h.desc_right hk₁]
    exact k₂.2 _ ⟨z, rfl⟩
  · exact h.desc_right hk₁ w

/-- The gauge transformations of a gluing which are `1` on the second piece are the extensions
by `1` of those of the first piece which are `1` on the seam. -/
theorem range_gaugeExtend : (h.gaugeExtend (G := G)).range = (h.gaugeRestrict (G := G)).ker := by
  ext k
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨k₁, rfl⟩
    exact Subtype.ext (funext fun w => h.gaugeExtend_right k₁ w)
  · intro hk
    have hk₂ : ∀ w, (k : X.carrier → G) (j₂ w) = 1 := fun w =>
      congrFun (congrArg Subtype.val hk) w
    refine ⟨⟨(k : X.carrier → G) ∘ j₁, ?_⟩, Subtype.ext (h.funext_of_left_of_right ?_ ?_)⟩
    · rintro _ ⟨y, rfl⟩
      change (k : X.carrier → G) (j₁ (W₁.outCollar (halfLineMk 0, y))) = 1
      rw [h.seam y]
      exact hk₂ _
    · intro w
      exact h.gaugeExtend_left _ w
    · intro w
      rw [h.gaugeExtend_right, hk₂]

end Groups

section Glue

variable (h : IsGluing W₁ W₂ X j₁ j₂)

/-- The path transport on a gluing with given restrictions to the two pieces, which agree on
the seam. -/
def glue (ρ₁ : PathTransport W₁.carrier G) (ρ₂ : PathTransport W₂.carrier G)
    (h₁₂ : ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd) : PathTransport X.carrier G :=
  (h.existsUnique_pathTransport ρ₁ ρ₂ h₁₂).choose

/-- The glued path transport restricts to the given one on the first piece. -/
theorem glue_comap_left (ρ₁ : PathTransport W₁.carrier G) (ρ₂ : PathTransport W₂.carrier G)
    (h₁₂ : ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd) : (h.glue ρ₁ ρ₂ h₁₂).comap h.left = ρ₁ :=
  (h.existsUnique_pathTransport ρ₁ ρ₂ h₁₂).choose_spec.1.1

/-- The glued path transport restricts to the given one on the second piece. -/
theorem glue_comap_right (ρ₁ : PathTransport W₁.carrier G) (ρ₂ : PathTransport W₂.carrier G)
    (h₁₂ : ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd) : (h.glue ρ₁ ρ₂ h₁₂).comap h.right = ρ₂ :=
  (h.existsUnique_pathTransport ρ₁ ρ₂ h₁₂).choose_spec.1.2

/-- A path transport on a gluing is the glued one of its restrictions. -/
theorem eq_glue {ρ : PathTransport X.carrier G} {ρ₁ : PathTransport W₁.carrier G}
    {ρ₂ : PathTransport W₂.carrier G} (h₁ : ρ.comap h.left = ρ₁) (h₂ : ρ.comap h.right = ρ₂)
    (h₁₂ : ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd) : ρ = h.glue ρ₁ ρ₂ h₁₂ :=
  (h.existsUnique_pathTransport ρ₁ ρ₂ h₁₂).choose_spec.2 ρ ⟨h₁, h₂⟩

/-- The restrictions of a path transport on a gluing to the two pieces agree on the seam. -/
theorem comap_left_comap_outEnd (ρ : PathTransport X.carrier G) :
    (ρ.comap h.left).comap W₁.outEnd = (ρ.comap h.right).comap W₂.inEnd := by
  rw [← PathTransport.comap_comp, h.left_comp_outEnd, PathTransport.comap_comp]

/-- The restriction to the outgoing end of a path transport on a gluing is that of its
restriction to the second piece. -/
theorem comap_right_comap_outEnd (ρ : PathTransport X.carrier G) :
    (ρ.comap h.right).comap W₂.outEnd = ρ.comap X.outEnd := by
  rw [← PathTransport.comap_comp, h.right_comp_outEnd]

variable (τ : PathTransport P.carrier G)

/-- The restriction to the second piece of a path transport on a gluing with a given
restriction to the outgoing end. -/
def restrictRight (ρ : {ρ : PathTransport X.carrier G | ρ.comap X.outEnd = τ}) :
    {ρ₂ : PathTransport W₂.carrier G | ρ₂.comap W₂.outEnd = τ} :=
  ⟨ρ.1.comap h.right, (h.comap_right_comap_outEnd ρ.1).trans ρ.2⟩

/-- The path transports on a gluing with a given restriction `b` to the second piece are the
path transports on the first piece which agree with `b` on the seam. -/
def glueEquiv (b : {ρ₂ : PathTransport W₂.carrier G | ρ₂.comap W₂.outEnd = τ}) :
    {ρ₁ : PathTransport W₁.carrier G | ρ₁.comap W₁.outEnd = b.1.comap W₂.inEnd} ≃
      {a : {ρ : PathTransport X.carrier G | ρ.comap X.outEnd = τ} //
        h.restrictRight τ a = b} where
  toFun ρ₁ := ⟨⟨h.glue ρ₁.1 b.1 ρ₁.2, by
      change (h.glue ρ₁.1 b.1 ρ₁.2).comap X.outEnd = τ
      rw [← h.comap_right_comap_outEnd, h.glue_comap_right]
      exact b.2⟩, Subtype.ext (h.glue_comap_right ρ₁.1 b.1 ρ₁.2)⟩
  invFun a := ⟨a.1.1.comap h.left, (h.comap_left_comap_outEnd a.1.1).trans
    (congrArg (fun σ : PathTransport W₂.carrier G => σ.comap W₂.inEnd)
      (congrArg Subtype.val a.2))⟩
  left_inv ρ₁ := Subtype.ext (h.glue_comap_left ρ₁.1 b.1 ρ₁.2)
  right_inv a := Subtype.ext (Subtype.ext
    (h.eq_glue rfl (congrArg Subtype.val a.2) ((h.comap_left_comap_outEnd a.1.1).trans
      (congrArg (fun σ : PathTransport W₂.carrier G => σ.comap W₂.inEnd)
        (congrArg Subtype.val a.2)))).symm)

end Glue

end IsGluing

end BordismB
