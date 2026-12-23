/-
The circles of all levels of a slicing of a connected surface are joined through the slabs.
-/
import Canon.Lemmas.Bordism.ElementarySlab
import Canon.Lemmas.Bordism.TrivialCobordism

/-!
# Slicings of connected surfaces

Let `s` be a slicing of a Morse function adapted to a two-dimensional bordism `W`.  Each slab is
an elementary cobordism: its connected components are cylinders, except for the component of the
critical point, which is a disc, a cap or a pair of pants.  This file reads off which circles of
the two levels of a slab lie in one component, and concludes that on a connected surface all
circles of all levels are joined to each other through the slabs.

## Main results

* `BordismB.AdaptedMorseFunction.Slicing.incoming_eq_connectedComponentIn`,
  `BordismB.AdaptedMorseFunction.Slicing.outgoing_eq_connectedComponentIn`: the component of a slab
  that contains a circle is the connected component of any point of the circle.
* `BordismB.AdaptedMorseFunction.Slicing.exists_hasFormBetween`: every component of a slab has one
  of the five forms, and one of its two ends is connected while the other is not empty.
* `BordismB.AdaptedMorseFunction.Slicing.exists_forall_eq_of_relation`: a choice of circles which
  is respected by relations between the circles of consecutive levels, each circle having a
  partner in its slab unless it bounds the cap or the disc of the slab, is constant on the
  circles of every component of every slab.
* `BordismB.AdaptedMorseFunction.Slicing.eq_of_relation`: on a connected surface such a choice
  is constant.
* `BordismB.AdaptedMorseFunction.Slicing.eq_false_of_relation`: on a connected surface with
  non-empty incoming end, such a choice which chooses no circle of the first level chooses
  nothing.
* `BordismB.connectedSpace_cylinder_circle`: the cylinder over the circle is connected.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The union of the connected components of `S` that meet a preconnected subset `A` of `S` is
the connected component of any point of `A`. -/
theorem morseOperator.componentsMeeting_eq_connectedComponentIn {X : Type*} [TopologicalSpace X]
    {S A : Set X} (hA : IsPreconnected A) (hAS : A ⊆ S) {x : X} (hx : x ∈ A) :
    morseOperator.componentsMeeting S A = connectedComponentIn S x := by
  unfold morseOperator.componentsMeeting
  refine Subset.antisymm (iUnion₂_subset fun y hy => ?_) (subset_biUnion_of_mem hx)
  rw [connectedComponentIn_eq (hA.subset_connectedComponentIn hx hAS hy)]

variable {M N M' N' : ClosedOrientedManifold 1} {W : BordismB M N}

/-- The form of the component of a point in a part `f⁻¹ [a, b]` is the form of the component of
any other of its points. -/
theorem HasFormBetween.of_mem {f : W.carrier → ℝ} {a b : ℝ} {x y : W.carrier}
    {E : BordismB M' N'} (h : HasFormBetween W f a b x E)
    (hy : y ∈ connectedComponentIn (f ⁻¹' Icc a b) x) : HasFormBetween W f a b y E := by
  unfold HasFormBetween at h ⊢
  rw [← connectedComponentIn_eq hy]
  exact h

/-- The cylinder over the circle is connected. -/
instance connectedSpace_cylinder_circle : ConnectedSpace (cylinder circle).carrier := by
  have hcirc : ConnectedSpace circle.carrier := connectedSpace_circle
  exact (cylinderDiffeomorph circle).toHomeomorph.symm.surjective.connectedSpace
    (cylinderDiffeomorph circle).toHomeomorph.symm.continuous

namespace AdaptedMorseFunction.Slicing

variable {f : AdaptedMorseFunction W} {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

/-! ### The circles of a level -/

/-- The levels of a slicing lie in `[0, 1]`. -/
theorem level_mem_Icc (j : Fin (s.slabs + 1)) : s.level j ∈ Icc (0 : ℝ) 1 :=
  ⟨s.level_zero ▸ s.strictMono_level.monotone (Fin.zero_le j),
    s.level_last ▸ s.strictMono_level.monotone (Fin.le_last j)⟩

/-- Every point of a level lies on a circle of the level. -/
theorem exists_mem_circle (j : Fin (s.slabs + 1)) {z : W.carrier}
    (hz : f.toFun z = s.level j) : ∃ d, z ∈ s.circle j d := by
  have h : connectedComponentIn (f.toFun ⁻¹' {s.level j}) z ∈ range (s.circle j) := by
    rw [s.range_circle j]
    exact ⟨z, hz, rfl⟩
  obtain ⟨d, hd⟩ := h
  exact ⟨d, hd ▸ mem_connectedComponentIn hz⟩

/-- A circle of a level is the connected component of any of its points in the level set. -/
theorem circle_eq_connectedComponentIn (j : Fin (s.slabs + 1)) (d : Fin (s.count j))
    {z : W.carrier} (hz : z ∈ s.circle j d) :
    s.circle j d = connectedComponentIn (f.toFun ⁻¹' {s.level j}) z := by
  have h : s.circle j d ∈ range (s.circle j) := mem_range_self d
  rw [s.range_circle j] at h
  obtain ⟨x, -, hx⟩ := h
  rw [hx] at hz ⊢
  exact connectedComponentIn_eq hz

/-- A circle of a level is not empty. -/
theorem nonempty_circle (j : Fin (s.slabs + 1)) (d : Fin (s.count j)) :
    (s.circle j d).Nonempty := by
  have h : s.circle j d ∈ range (s.circle j) := mem_range_self d
  rw [s.range_circle j] at h
  obtain ⟨x, hx0, hx⟩ := h
  exact ⟨x, hx ▸ mem_connectedComponentIn hx0⟩

/-- A circle of a level is preconnected. -/
theorem isPreconnected_circle (j : Fin (s.slabs + 1)) (d : Fin (s.count j)) :
    IsPreconnected (s.circle j d) := by
  obtain ⟨z, hz⟩ := s.nonempty_circle j d
  rw [s.circle_eq_connectedComponentIn j d hz]
  exact isPreconnected_connectedComponentIn

/-- A circle of a level lies in the level set. -/
theorem circle_subset_preimage (j : Fin (s.slabs + 1)) (d : Fin (s.count j)) :
    s.circle j d ⊆ f.toFun ⁻¹' {s.level j} := by
  obtain ⟨z, hz⟩ := s.nonempty_circle j d
  rw [s.circle_eq_connectedComponentIn j d hz]
  exact connectedComponentIn_subset _ _

/-- Two circles of a level with a common point are equal. -/
theorem eq_of_mem_circle {j : Fin (s.slabs + 1)} {d d' : Fin (s.count j)} {z : W.carrier}
    (hz : z ∈ s.circle j d) (hz' : z ∈ s.circle j d') : d = d' :=
  s.injective_circle j ((s.circle_eq_connectedComponentIn j d hz).trans
    (s.circle_eq_connectedComponentIn j d' hz').symm)

/-- The component of a slab that contains a circle of its lower level is the connected component
of any point of the circle. -/
theorem incoming_eq_connectedComponentIn (i : Fin s.slabs) (d : Fin (s.count i.castSucc))
    {x : W.carrier} (hx : x ∈ s.circle i.castSucc d) :
    s.incoming i d = connectedComponentIn (s.slab i) x := by
  refine morseOperator.componentsMeeting_eq_connectedComponentIn (s.isPreconnected_circle _ d)
    (fun y hy => ?_) hx
  have hy' : f.toFun y = s.level i.castSucc := s.circle_subset_preimage _ d hy
  show f.toFun y ∈ Icc (s.level i.castSucc) (s.level i.succ)
  rw [hy']
  exact ⟨le_rfl, (s.strictMono_level i.castSucc_lt_succ).le⟩

/-- The component of a slab that contains a circle of its upper level is the connected component
of any point of the circle. -/
theorem outgoing_eq_connectedComponentIn (i : Fin s.slabs) (d : Fin (s.count i.succ))
    {x : W.carrier} (hx : x ∈ s.circle i.succ d) :
    s.outgoing i d = connectedComponentIn (s.slab i) x := by
  refine morseOperator.componentsMeeting_eq_connectedComponentIn (s.isPreconnected_circle _ d)
    (fun y hy => ?_) hx
  have hy' : f.toFun y = s.level i.succ := s.circle_subset_preimage _ d hy
  show f.toFun y ∈ Icc (s.level i.castSucc) (s.level i.succ)
  rw [hy']
  exact ⟨(s.strictMono_level i.castSucc_lt_succ).le, le_rfl⟩

/-- A circle of the lower level of a slab lies in its component of the slab. -/
theorem circle_subset_incoming (i : Fin s.slabs) (d : Fin (s.count i.castSucc)) :
    s.circle i.castSucc d ⊆ s.incoming i d := fun z hz => by
  rw [s.incoming_eq_connectedComponentIn i d hz]
  refine mem_connectedComponentIn ?_
  have hz' : f.toFun z = s.level i.castSucc := s.circle_subset_preimage _ d hz
  show f.toFun z ∈ Icc (s.level i.castSucc) (s.level i.succ)
  rw [hz']
  exact ⟨le_rfl, (s.strictMono_level i.castSucc_lt_succ).le⟩

/-- A circle of the upper level of a slab lies in its component of the slab. -/
theorem circle_subset_outgoing (i : Fin s.slabs) (d : Fin (s.count i.succ)) :
    s.circle i.succ d ⊆ s.outgoing i d := fun z hz => by
  rw [s.outgoing_eq_connectedComponentIn i d hz]
  refine mem_connectedComponentIn ?_
  have hz' : f.toFun z = s.level i.succ := s.circle_subset_preimage _ d hz
  show f.toFun z ∈ Icc (s.level i.castSucc) (s.level i.succ)
  rw [hz']
  exact ⟨(s.strictMono_level i.castSucc_lt_succ).le, le_rfl⟩

/-! ### The circles in a component of a slab -/

section Form

variable {s} {E : BordismB M' N'} {i : Fin s.slabs} {y : W.carrier}

/-- A component of a slab whose form has a non-empty incoming end contains a circle of the lower
level. -/
theorem exists_incoming_eq [Nonempty M'.carrier]
    (h : HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y E) :
    ∃ d, s.incoming i d = connectedComponentIn (s.slab i) y := by
  obtain ⟨j, -, -, hj⟩ := h.exists_isInducing_left
  obtain ⟨m⟩ := ‹Nonempty M'.carrier›
  have hz : j m ∈ f.toFun ⁻¹' {s.level i.castSucc} ∩
      connectedComponentIn (f.toFun ⁻¹' Icc (s.level i.castSucc) (s.level i.succ)) y :=
    hj ▸ mem_range_self m
  obtain ⟨d, hd⟩ := s.exists_mem_circle i.castSucc hz.1
  exact ⟨d, (s.incoming_eq_connectedComponentIn i d hd).trans (connectedComponentIn_eq hz.2).symm⟩

/-- A component of a slab whose form has a preconnected incoming end contains at most one circle
of the lower level. -/
theorem incoming_injOn [PreconnectedSpace M'.carrier]
    (h : HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y E)
    {d d' : Fin (s.count i.castSucc)} (hd : s.incoming i d = connectedComponentIn (s.slab i) y)
    (hd' : s.incoming i d' = connectedComponentIn (s.slab i) y) : d = d' := by
  obtain ⟨j, hji, -, hj⟩ := h.exists_isInducing_left
  obtain ⟨z, hz⟩ := s.nonempty_circle i.castSucc d
  obtain ⟨z', hz'⟩ := s.nonempty_circle i.castSucc d'
  have hzr : z ∈ range j := by
    rw [hj]
    exact ⟨s.circle_subset_preimage _ d hz, hd ▸ s.circle_subset_incoming i d hz⟩
  have hzr' : z' ∈ range j := by
    rw [hj]
    exact ⟨s.circle_subset_preimage _ d' hz', hd' ▸ s.circle_subset_incoming i d' hz'⟩
  have hsub : range j ⊆ f.toFun ⁻¹' {s.level i.castSucc} := hj ▸ inter_subset_left
  have h1 : z' ∈ connectedComponentIn (f.toFun ⁻¹' {s.level i.castSucc}) z :=
    (isPreconnected_range hji.continuous).subset_connectedComponentIn hzr hsub hzr'
  rw [← s.circle_eq_connectedComponentIn _ d hz] at h1
  exact s.eq_of_mem_circle h1 hz'

/-- A component of a slab whose form has an empty incoming end contains no circle of the lower
level. -/
theorem incoming_ne [IsEmpty M'.carrier]
    (h : HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y E)
    (d : Fin (s.count i.castSucc)) : s.incoming i d ≠ connectedComponentIn (s.slab i) y := by
  intro hd
  obtain ⟨j, -, -, hj⟩ := h.exists_isInducing_left
  obtain ⟨z, hz⟩ := s.nonempty_circle i.castSucc d
  have hzr : z ∈ range j := by
    rw [hj]
    exact ⟨s.circle_subset_preimage _ d hz, hd ▸ s.circle_subset_incoming i d hz⟩
  obtain ⟨m, -⟩ := hzr
  exact isEmptyElim m

/-- A component of a slab whose form has a non-empty outgoing end contains a circle of the upper
level. -/
theorem exists_outgoing_eq [Nonempty N'.carrier]
    (h : HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y E) :
    ∃ d, s.outgoing i d = connectedComponentIn (s.slab i) y := by
  obtain ⟨j, -, -, hj⟩ := h.exists_isInducing_right
  obtain ⟨m⟩ := ‹Nonempty N'.carrier›
  have hz : j m ∈ f.toFun ⁻¹' {s.level i.succ} ∩
      connectedComponentIn (f.toFun ⁻¹' Icc (s.level i.castSucc) (s.level i.succ)) y :=
    hj ▸ mem_range_self m
  obtain ⟨d, hd⟩ := s.exists_mem_circle i.succ hz.1
  exact ⟨d, (s.outgoing_eq_connectedComponentIn i d hd).trans (connectedComponentIn_eq hz.2).symm⟩

/-- A component of a slab whose form has a preconnected outgoing end contains at most one circle
of the upper level. -/
theorem outgoing_injOn [PreconnectedSpace N'.carrier]
    (h : HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y E)
    {d d' : Fin (s.count i.succ)} (hd : s.outgoing i d = connectedComponentIn (s.slab i) y)
    (hd' : s.outgoing i d' = connectedComponentIn (s.slab i) y) : d = d' := by
  obtain ⟨j, hji, -, hj⟩ := h.exists_isInducing_right
  obtain ⟨z, hz⟩ := s.nonempty_circle i.succ d
  obtain ⟨z', hz'⟩ := s.nonempty_circle i.succ d'
  have hzr : z ∈ range j := by
    rw [hj]
    exact ⟨s.circle_subset_preimage _ d hz, hd ▸ s.circle_subset_outgoing i d hz⟩
  have hzr' : z' ∈ range j := by
    rw [hj]
    exact ⟨s.circle_subset_preimage _ d' hz', hd' ▸ s.circle_subset_outgoing i d' hz'⟩
  have hsub : range j ⊆ f.toFun ⁻¹' {s.level i.succ} := hj ▸ inter_subset_left
  have h1 : z' ∈ connectedComponentIn (f.toFun ⁻¹' {s.level i.succ}) z :=
    (isPreconnected_range hji.continuous).subset_connectedComponentIn hzr hsub hzr'
  rw [← s.circle_eq_connectedComponentIn _ d hz] at h1
  exact s.eq_of_mem_circle h1 hz'

/-- A component of a slab whose form has an empty outgoing end contains no circle of the upper
level. -/
theorem outgoing_ne [IsEmpty N'.carrier]
    (h : HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y E)
    (d : Fin (s.count i.succ)) : s.outgoing i d ≠ connectedComponentIn (s.slab i) y := by
  intro hd
  obtain ⟨j, -, -, hj⟩ := h.exists_isInducing_right
  obtain ⟨z, hz⟩ := s.nonempty_circle i.succ d
  have hzr : z ∈ range j := by
    rw [hj]
    exact ⟨s.circle_subset_preimage _ d hz, hd ▸ s.circle_subset_outgoing i d hz⟩
  obtain ⟨m, -⟩ := hzr
  exact isEmptyElim m

end Form

/-! ### The forms of the components of a slab -/

/-- A slab contains at most one critical point. -/
theorem eq_of_isCriticalPoint_of_mem_slab (i : Fin s.slabs) {x x' : W.carrier}
    (hx : IsCriticalPoint (𝓡∂ 2) f.toFun x) (hx' : IsCriticalPoint (𝓡∂ 2) f.toFun x')
    (hxs : x ∈ s.slab i) (hxs' : x' ∈ s.slab i) : x = x' := by
  have hI : ∀ z, IsCriticalPoint (𝓡∂ 2) f.toFun z → z ∈ s.slab i →
      f.toFun z ∈ Ioo (s.level i.castSucc) (s.level i.succ) := fun z hz hzs =>
    ⟨lt_of_le_of_ne hzs.1 (s.regular z hz _).symm, lt_of_le_of_ne hzs.2 (s.regular z hz _)⟩
  rcases s.existsUnique_critical i with ⟨x₀, -, huniq⟩ | ⟨-, hno⟩
  · rw [huniq x ⟨hx, hI x hx hxs⟩, huniq x' ⟨hx', hI x' hx' hxs'⟩]
  · exact absurd hx (hno x)

/-- **The components of a slab.**  Every connected component of a slab of a slicing has the form
of a bordism one of whose ends is preconnected while the other is not empty: a cylinder, a
disc, a cap or a pair of pants. -/
theorem exists_hasFormBetween (i : Fin s.slabs) {y : W.carrier} (hy : y ∈ s.slab i) :
    ∃ (M' N' : ClosedOrientedManifold 1) (E : BordismB M' N'),
      HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y E ∧
        ((PreconnectedSpace M'.carrier ∧ Nonempty N'.carrier) ∨
          (Nonempty M'.carrier ∧ PreconnectedSpace N'.carrier)) := by
  have hcirc : ConnectedSpace BordismB.circle.carrier := connectedSpace_circle
  have hsum : Nonempty (BordismB.circle.sum BordismB.circle).carrier := ⟨Sum.inl (1 : Circle)⟩
  have hempty : PreconnectedSpace (ClosedOrientedManifold.empty 1).carrier := inferInstance
  by_cases hc : ∃ x, IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x
  · obtain ⟨x, -, hx⟩ := s.exists_isElementaryBetween hc i
    have key : ∀ {M' N' : ClosedOrientedManifold 1} (E : BordismB M' N'),
        IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E →
        ((PreconnectedSpace M'.carrier ∧ Nonempty N'.carrier) ∨
          (Nonempty M'.carrier ∧ PreconnectedSpace N'.carrier)) →
        ∃ (M' N' : ClosedOrientedManifold 1) (E : BordismB M' N'),
          HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y E ∧
            ((PreconnectedSpace M'.carrier ∧ Nonempty N'.carrier) ∨
              (Nonempty M'.carrier ∧ PreconnectedSpace N'.carrier)) := by
      intro M' N' E hE hgood
      by_cases hyx : y ∈ connectedComponentIn
          (f.toFun ⁻¹' Icc (s.level i.castSucc) (s.level i.succ)) x
      · exact ⟨_, _, E, hE.2.1.of_mem hyx, hgood⟩
      · exact ⟨_, _, cylinder BordismB.circle, hE.2.2 y hy hyx,
          Or.inl ⟨inferInstance, inferInstance⟩⟩
    rcases hx with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩
    · exact key disc h (Or.inl ⟨hempty, inferInstance⟩)
    · exact key cap h (Or.inr ⟨inferInstance, hempty⟩)
    · exact key pants h (Or.inr ⟨hsum, inferInstance⟩)
    · exact key copants h (Or.inl ⟨inferInstance, hsum⟩)
  · have hno : ∀ x, ¬ IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x := fun x hx => hc ⟨x, hx⟩
    have htriv := f.isTrivialBetween_of_forall_not_isNondegenerateCriticalPoint hno
    have h1 : s.slabs = 1 := by
      rcases s.existsUnique_critical i with ⟨x, ⟨hx, -⟩, -⟩ | ⟨h, -⟩
      · exact absurd (f.nondegenerate x hx) (hno x)
      · exact h
    have hi0 : i.castSucc = 0 := by
      ext
      have := i.isLt
      simp only [Fin.val_castSucc, Fin.val_zero]
      omega
    have hi1 : i.succ = Fin.last s.slabs := by
      ext
      have := i.isLt
      simp only [Fin.val_succ, Fin.val_last]
      omega
    have hy' : f.toFun y ∈ Icc (s.level i.castSucc) (s.level i.succ) := hy
    rw [hi0, hi1, s.level_zero, s.level_last] at hy' ⊢
    exact ⟨_, _, cylinder BordismB.circle, htriv y hy', Or.inl ⟨inferInstance, inferInstance⟩⟩

/-- The component of a critical point of index `2` in its slab is a cap. -/
theorem hasFormBetween_cap (i : Fin s.slabs) {x : W.carrier}
    (hx : IsCriticalPoint (𝓡∂ 2) f.toFun x) (hxs : x ∈ s.slab i)
    (hidx : morseIndexB (𝓡∂ 2) f.toFun x = 2) :
    HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x cap := by
  obtain ⟨x₁, hx₁, h⟩ := s.exists_isElementaryBetween ⟨x, f.nondegenerate x hx⟩ i
  have hx₁s : x₁ ∈ s.slab i := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ <;> exact h.1
  obtain rfl := s.eq_of_isCriticalPoint_of_mem_slab i hx
    hx₁.2.1 hxs hx₁s
  rcases h with ⟨h0, -⟩ | ⟨-, h⟩ | ⟨h1, -⟩
  · omega
  · exact h.2.1
  · omega

/-- The component of a critical point of index `0` in its slab is a disc. -/
theorem hasFormBetween_disc (i : Fin s.slabs) {x : W.carrier}
    (hx : IsCriticalPoint (𝓡∂ 2) f.toFun x) (hxs : x ∈ s.slab i)
    (hidx : morseIndexB (𝓡∂ 2) f.toFun x = 0) :
    HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x disc := by
  obtain ⟨x₁, hx₁, h⟩ := s.exists_isElementaryBetween ⟨x, f.nondegenerate x hx⟩ i
  have hx₁s : x₁ ∈ s.slab i := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ <;> exact h.1
  obtain rfl := s.eq_of_isCriticalPoint_of_mem_slab i hx
    hx₁.2.1 hxs hx₁s
  rcases h with ⟨-, h⟩ | ⟨h2, -⟩ | ⟨h1, -⟩
  · exact h.2.1
  · omega
  · omega

/-! ### Circles joined through the slabs -/

/-- A slicing has at least one slab. -/
theorem slabs_pos : 0 < s.slabs := by
  rcases Nat.eq_zero_or_pos s.slabs with h | h
  · have h1 : (0 : Fin (s.slabs + 1)) = Fin.last s.slabs := by
      ext
      simp [h]
    have h2 := s.level_zero
    rw [h1, s.level_last] at h2
    exact absurd h2 one_ne_zero
  · exact h

/-- Every point of the bordism lies in a slab. -/
theorem exists_mem_slab (y : W.carrier) : ∃ i : Fin s.slabs, y ∈ s.slab i := by
  classical
  have hy := f.mem_Icc y
  have hne : (Finset.univ.filter fun j : Fin (s.slabs + 1) => s.level j ≤ f.toFun y).Nonempty :=
    ⟨0, by simp [s.level_zero, hy.1]⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ = (Finset.univ.filter
      fun j : Fin (s.slabs + 1) => s.level j ≤ f.toFun y).max' hne := ⟨_, rfl⟩
  have hj₀le : s.level j₀ ≤ f.toFun y := by
    have := Finset.max'_mem _ hne
    rw [← hj₀] at this
    exact (Finset.mem_filter.1 this).2
  have hmax : ∀ j, s.level j ≤ f.toFun y → j ≤ j₀ := fun j hj => by
    rw [hj₀]
    exact Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  have hpos := s.slabs_pos
  by_cases hlast : j₀ = Fin.last s.slabs
  · refine ⟨⟨s.slabs - 1, by omega⟩, ?_, ?_⟩
    · exact (s.strictMono_level.monotone (hlast ▸ Fin.le_last _)).trans hj₀le
    · have h1 : Fin.succ (⟨s.slabs - 1, by omega⟩ : Fin s.slabs) = Fin.last s.slabs := by
        ext
        simp only [Fin.val_succ, Fin.val_last]
        omega
      rw [h1, s.level_last]
      exact hy.2
  · have hlt : j₀.val < s.slabs :=
      lt_of_le_of_ne (Nat.lt_succ_iff.1 j₀.isLt) fun h => hlast (Fin.ext h)
    refine ⟨⟨j₀.val, hlt⟩, ?_, ?_⟩
    · have h1 : Fin.castSucc (⟨j₀.val, hlt⟩ : Fin s.slabs) = j₀ := Fin.ext rfl
      rw [h1]
      exact hj₀le
    · by_contra hgt
      have h1 := hmax _ (not_le.1 hgt).le
      have h2 : (Fin.succ (⟨j₀.val, hlt⟩ : Fin s.slabs)).val ≤ j₀.val := h1
      simp only [Fin.val_succ] at h2
      omega

variable (R : ∀ i : Fin s.slabs, Fin (s.count i.castSucc) → Fin (s.count i.succ) → Prop)
  (S : ∀ j, Fin (s.count j) → Bool)

/-- **The circles of a slab component are chosen together.**  Let relations `R i` between the
circles of consecutive levels hold only between circles of one component of the slab, and let
every circle have a partner in its slab unless its component contains a critical point of index
`2` (for a circle of the lower level) or `0` (for a circle of the upper level).  Then a choice
`S` of circles that is respected by the relations is constant on the circles of every component
of every slab, and every component contains a circle. -/
theorem exists_forall_eq_of_relation
    (hR : ∀ i a b, R i a b → s.incoming i a = s.outgoing i b)
    (hleft : ∀ i a, (∃ b, R i a b) ∨ ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
      morseIndexB (𝓡∂ 2) f.toFun x = 2 ∧ x ∈ s.incoming i a)
    (hright : ∀ i b, (∃ a, R i a b) ∨ ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
      morseIndexB (𝓡∂ 2) f.toFun x = 0 ∧ x ∈ s.outgoing i b)
    (hS : ∀ i a b, R i a b → S i.castSucc a = S i.succ b) (i : Fin s.slabs) {y : W.carrier}
    (hy : y ∈ s.slab i) :
    ∃ v : Bool, (∀ d, s.incoming i d = connectedComponentIn (s.slab i) y → S i.castSucc d = v) ∧
      (∀ d, s.outgoing i d = connectedComponentIn (s.slab i) y → S i.succ d = v) ∧
      ((∃ d, s.incoming i d = connectedComponentIn (s.slab i) y) ∨
        ∃ d, s.outgoing i d = connectedComponentIn (s.slab i) y) := by
  have hcirc : ConnectedSpace BordismB.circle.carrier := connectedSpace_circle
  -- a critical point of index `2`: no circle of the upper level, one of the lower level
  have hC2 : (∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧ morseIndexB (𝓡∂ 2) f.toFun x = 2 ∧
      x ∈ connectedComponentIn (s.slab i) y) →
      (∀ d, s.outgoing i d ≠ connectedComponentIn (s.slab i) y) ∧
        ∀ d d', s.incoming i d = connectedComponentIn (s.slab i) y →
          s.incoming i d' = connectedComponentIn (s.slab i) y → d = d' := by
    rintro ⟨x, hx, hidx, hxK⟩
    have hform := s.hasFormBetween_cap i hx (connectedComponentIn_subset _ _ hxK) hidx
    rw [connectedComponentIn_eq hxK]
    exact ⟨fun d => outgoing_ne hform d, fun d d' hd hd' => incoming_injOn hform hd hd'⟩
  -- a critical point of index `0`: no circle of the lower level, one of the upper level
  have hC0 : (∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧ morseIndexB (𝓡∂ 2) f.toFun x = 0 ∧
      x ∈ connectedComponentIn (s.slab i) y) →
      (∀ d, s.incoming i d ≠ connectedComponentIn (s.slab i) y) ∧
        ∀ d d', s.outgoing i d = connectedComponentIn (s.slab i) y →
          s.outgoing i d' = connectedComponentIn (s.slab i) y → d = d' := by
    rintro ⟨x, hx, hidx, hxK⟩
    have hform := s.hasFormBetween_disc i hx (connectedComponentIn_subset _ _ hxK) hidx
    rw [connectedComponentIn_eq hxK]
    exact ⟨fun d => incoming_ne hform d, fun d d' hd hd' => outgoing_injOn hform hd hd'⟩
  obtain ⟨M', N', E, hE, ⟨hM', hN'⟩ | ⟨hM', hN'⟩⟩ := s.exists_hasFormBetween i hy
  · -- at most one circle of the lower level, and a circle of the upper level
    obtain ⟨b₀, hb₀⟩ := exists_outgoing_eq hE
    by_cases h0 : ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧ morseIndexB (𝓡∂ 2) f.toFun x = 0 ∧
        x ∈ connectedComponentIn (s.slab i) y
    · obtain ⟨hA, hB⟩ := hC0 h0
      exact ⟨S i.succ b₀, fun d hd => absurd hd (hA d), fun d hd => by rw [hB d b₀ hd hb₀],
        Or.inr ⟨b₀, hb₀⟩⟩
    · have hpartner : ∀ b, s.outgoing i b = connectedComponentIn (s.slab i) y →
          ∃ a, R i a b ∧ s.incoming i a = connectedComponentIn (s.slab i) y := by
        intro b hb
        rcases hright i b with ⟨a, hab⟩ | ⟨x, hx, hidx, hxb⟩
        · exact ⟨a, hab, (hR i a b hab).trans hb⟩
        · exact absurd ⟨x, hx, hidx, hb ▸ hxb⟩ h0
      obtain ⟨a₀, ha₀, ha₀K⟩ := hpartner b₀ hb₀
      refine ⟨S i.succ b₀, fun d hd => ?_, fun d hd => ?_, Or.inr ⟨b₀, hb₀⟩⟩
      · rw [incoming_injOn hE hd ha₀K]
        exact hS i a₀ b₀ ha₀
      · obtain ⟨a, ha, haK⟩ := hpartner d hd
        rw [← hS i a d ha, incoming_injOn hE haK ha₀K]
        exact hS i a₀ b₀ ha₀
  · -- a circle of the lower level, and at most one circle of the upper level
    obtain ⟨a₀, ha₀⟩ := exists_incoming_eq hE
    by_cases h2 : ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧ morseIndexB (𝓡∂ 2) f.toFun x = 2 ∧
        x ∈ connectedComponentIn (s.slab i) y
    · obtain ⟨hB, hA⟩ := hC2 h2
      exact ⟨S i.castSucc a₀, fun d hd => by rw [hA d a₀ hd ha₀], fun d hd => absurd hd (hB d),
        Or.inl ⟨a₀, ha₀⟩⟩
    · have hpartner : ∀ a, s.incoming i a = connectedComponentIn (s.slab i) y →
          ∃ b, R i a b ∧ s.outgoing i b = connectedComponentIn (s.slab i) y := by
        intro a ha
        rcases hleft i a with ⟨b, hab⟩ | ⟨x, hx, hidx, hxa⟩
        · exact ⟨b, hab, (hR i a b hab).symm.trans ha⟩
        · exact absurd ⟨x, hx, hidx, ha ▸ hxa⟩ h2
      obtain ⟨b₀, hb₀, hb₀K⟩ := hpartner a₀ ha₀
      refine ⟨S i.castSucc a₀, fun d hd => ?_, fun d hd => ?_, Or.inl ⟨a₀, ha₀⟩⟩
      · obtain ⟨b, hb, hbK⟩ := hpartner d hd
        rw [hS i d b hb, outgoing_injOn hE hbK hb₀K]
        exact (hS i a₀ b₀ hb₀).symm
      · rw [outgoing_injOn hE hd hb₀K]
        exact (hS i a₀ b₀ hb₀).symm

/-- A component of a slab is closed. -/
theorem isClosed_connectedComponentIn_slab (i : Fin s.slabs) (y : W.carrier) :
    IsClosed (connectedComponentIn (s.slab i) y) := by
  have hcl : IsClosed (s.slab i) := isClosed_Icc.preimage f.contMDiff_toFun.continuous
  by_cases hy : y ∈ s.slab i
  · rw [connectedComponentIn_eq_image hy]
    exact hcl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hy]
    exact isClosed_empty

/-- **The circles of a slicing of a connected surface are joined through the slabs.**  Let `s`
be a slicing of a Morse function adapted to a connected two-dimensional bordism.  Let relations
`R i` between the circles of consecutive levels hold only between circles of one component of
the slab, and let every circle have a partner in its slab unless its component contains a
critical point of index `2` (for a circle of the lower level) or `0` (for a circle of the upper
level).  Then a choice `S` of circles of all levels that is respected by the relations is
constant. -/
theorem eq_of_relation [ConnectedSpace W.carrier] (s : f.Slicing oin oout)
    (R : ∀ i : Fin s.slabs, Fin (s.count i.castSucc) → Fin (s.count i.succ) → Prop)
    (hR : ∀ i a b, R i a b → s.incoming i a = s.outgoing i b)
    (hleft : ∀ i a, (∃ b, R i a b) ∨ ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
      morseIndexB (𝓡∂ 2) f.toFun x = 2 ∧ x ∈ s.incoming i a)
    (hright : ∀ i b, (∃ a, R i a b) ∨ ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
      morseIndexB (𝓡∂ 2) f.toFun x = 0 ∧ x ∈ s.outgoing i b)
    (S : ∀ j, Fin (s.count j) → Bool)
    (hS : ∀ i a b, R i a b → S i.castSucc a = S i.succ b) :
    ∀ j a j' a', S j a = S j' a' := by
  classical
  -- `T y`: the point `y` lies on a chosen circle
  obtain ⟨T, hT⟩ : ∃ T : W.carrier → Prop, ∀ y, T y ↔ ∃ j d, y ∈ s.circle j d ∧ S j d = true :=
    ⟨_, fun _ => Iff.rfl⟩
  have hT1 : ∀ {j : Fin (s.slabs + 1)} {d : Fin (s.count j)} {y : W.carrier},
      y ∈ s.circle j d → (T y ↔ S j d = true) := by
    intro j d y hy
    rw [hT]
    refine ⟨?_, fun h => ⟨j, d, hy, h⟩⟩
    rintro ⟨j', d', hy', hS'⟩
    have hj : j' = j := s.strictMono_level.injective
      ((s.circle_subset_preimage j' d' hy').symm.trans (s.circle_subset_preimage j d hy))
    subst hj
    rw [s.eq_of_mem_circle hy hy']
    exact hS'
  -- `V i y v`: the component of `y` in the `i`-th slab has the value `v`
  obtain ⟨V, hV⟩ : ∃ V : Fin s.slabs → W.carrier → Bool → Prop, ∀ i y v, V i y v ↔
      (y ∈ s.slab i ∧
        (∀ d, s.incoming i d = connectedComponentIn (s.slab i) y → S i.castSucc d = v) ∧
        (∀ d, s.outgoing i d = connectedComponentIn (s.slab i) y → S i.succ d = v) ∧
        ((∃ d, s.incoming i d = connectedComponentIn (s.slab i) y) ∨
          ∃ d, s.outgoing i d = connectedComponentIn (s.slab i) y)) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have hVex : ∀ i y, y ∈ s.slab i → ∃ v, V i y v := by
    intro i y hy
    obtain ⟨v, h1, h2, h3⟩ := s.exists_forall_eq_of_relation R S hR hleft hright hS i hy
    exact ⟨v, (hV i y v).2 ⟨hy, h1, h2, h3⟩⟩
  have hVuniq : ∀ i y v v', V i y v → V i y v' → v = v' := by
    intro i y v v' h h'
    obtain ⟨-, h1, h2, h3⟩ := (hV i y v).1 h
    obtain ⟨-, h1', h2', -⟩ := (hV i y v').1 h'
    rcases h3 with ⟨d, hd⟩ | ⟨d, hd⟩
    · rw [← h1 d hd, ← h1' d hd]
    · rw [← h2 d hd, ← h2' d hd]
  -- on the points of the levels, `T` is the value of the component
  have hlevel : ∀ i y v, V i y v → ∀ j, f.toFun y = s.level j → (T y ↔ v = true) := by
    intro i y v h j hj
    obtain ⟨hy, h1, h2, -⟩ := (hV i y v).1 h
    have hj' : j = i.castSucc ∨ j = i.succ := by
      have h3 : i.castSucc ≤ j := s.strictMono_level.le_iff_le.1 (hj ▸ hy.1)
      have h4 : j ≤ i.succ := s.strictMono_level.le_iff_le.1 (hj ▸ hy.2)
      rcases h3.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm h4 (Fin.castSucc_lt_iff_succ_le.1 h))
    rcases hj' with rfl | rfl
    · obtain ⟨d, hd⟩ := s.exists_mem_circle _ hj
      rw [hT1 hd, h1 d (s.incoming_eq_connectedComponentIn i d hd)]
    · obtain ⟨d, hd⟩ := s.exists_mem_circle _ hj
      rw [hT1 hd, h2 d (s.outgoing_eq_connectedComponentIn i d hd)]
  -- a point of two slabs lies on a level
  have hcross : ∀ i i' y v v', V i y v → V i' y v' → v = v' := by
    intro i i' y v v' h h'
    have hy : y ∈ s.slab i := ((hV i y v).1 h).1
    have hy' : y ∈ s.slab i' := ((hV i' y v').1 h').1
    have key : ∀ i₁ i₂ : Fin s.slabs, i₁ < i₂ → y ∈ s.slab i₁ → y ∈ s.slab i₂ →
        f.toFun y = s.level i₁.succ := by
      intro i₁ i₂ hlt h₁ h₂
      refine le_antisymm h₁.2 (le_trans (s.strictMono_level.monotone ?_) h₂.1)
      exact Fin.succ_le_castSucc_iff.2 hlt
    rcases lt_trichotomy i i' with hlt | rfl | hlt
    · have hj := key i i' hlt hy hy'
      exact Bool.eq_iff_iff.2 ((hlevel i y v h _ hj).symm.trans (hlevel i' y v' h' _ hj))
    · exact hVuniq i y v v' h h'
    · have hj := key i' i hlt hy' hy
      exact Bool.eq_iff_iff.2 ((hlevel i y v h _ hj).symm.trans (hlevel i' y v' h' _ hj))
  -- the union of the components with the value `v`
  obtain ⟨X, hX⟩ : ∃ X : Bool → Set W.carrier, ∀ v, X v = ⋃ i : Fin s.slabs,
      (⋃ d ∈ {d | S i.castSucc d = v}, s.incoming i d) ∪
        ⋃ d ∈ {d | S i.succ d = v}, s.outgoing i d := ⟨_, fun _ => rfl⟩
  have hin : ∀ i d, ∃ z, s.incoming i d = connectedComponentIn (s.slab i) z := fun i d => by
    obtain ⟨z, hz⟩ := s.nonempty_circle i.castSucc d
    exact ⟨z, s.incoming_eq_connectedComponentIn i d hz⟩
  have hout : ∀ i d, ∃ z, s.outgoing i d = connectedComponentIn (s.slab i) z := fun i d => by
    obtain ⟨z, hz⟩ := s.nonempty_circle i.succ d
    exact ⟨z, s.outgoing_eq_connectedComponentIn i d hz⟩
  have hclosed : ∀ v, IsClosed (X v) := by
    intro v
    rw [hX]
    refine isClosed_iUnion_of_finite fun i => IsClosed.union ?_ ?_
    · refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun d _ => ?_
      obtain ⟨z, hz⟩ := hin i d
      rw [hz]
      exact s.isClosed_connectedComponentIn_slab i z
    · refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun d _ => ?_
      obtain ⟨z, hz⟩ := hout i d
      rw [hz]
      exact s.isClosed_connectedComponentIn_slab i z
  have hXiff : ∀ v y, y ∈ X v ↔ ∃ i, V i y v := by
    intro v y
    rw [hX]
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨i, ⟨d, hd, hyd⟩ | ⟨d, hd, hyd⟩⟩
      · obtain ⟨z, hz⟩ := hin i d
        rw [hz] at hyd
        obtain ⟨v', hv'⟩ := hVex i y (connectedComponentIn_subset _ _ hyd)
        have h1 := ((hV i y v').1 hv').2.1 d (hz.trans (connectedComponentIn_eq hyd))
        exact ⟨i, by rwa [← hd, h1]⟩
      · obtain ⟨z, hz⟩ := hout i d
        rw [hz] at hyd
        obtain ⟨v', hv'⟩ := hVex i y (connectedComponentIn_subset _ _ hyd)
        have h1 := ((hV i y v').1 hv').2.2.1 d (hz.trans (connectedComponentIn_eq hyd))
        exact ⟨i, by rwa [← hd, h1]⟩
    · rintro ⟨i, hi⟩
      obtain ⟨hy, h1, h2, h3⟩ := (hV i y v).1 hi
      rcases h3 with ⟨d, hd⟩ | ⟨d, hd⟩
      · exact ⟨i, Or.inl ⟨d, h1 d hd, hd ▸ mem_connectedComponentIn hy⟩⟩
      · exact ⟨i, Or.inr ⟨d, h2 d hd, hd ▸ mem_connectedComponentIn hy⟩⟩
  -- a point of a circle lies in the union for the value of the circle
  have hmem : ∀ (j : Fin (s.slabs + 1)) (d : Fin (s.count j)) (z : W.carrier),
      z ∈ s.circle j d → z ∈ X (S j d) := by
    intro j d z hz
    obtain ⟨i, hi⟩ := s.exists_mem_slab z
    obtain ⟨v, hv⟩ := hVex i z hi
    have h1 := hlevel i z v hv j (s.circle_subset_preimage j d hz)
    rw [hT1 hz] at h1
    have h2 : S j d = v := Bool.eq_iff_iff.2 h1
    rw [h2]
    exact (hXiff v z).2 ⟨i, hv⟩
  have hcover : (univ : Set W.carrier) ⊆ X false ∪ X true := by
    intro y _
    obtain ⟨i, hi⟩ := s.exists_mem_slab y
    obtain ⟨v, hv⟩ := hVex i y hi
    cases v
    · exact Or.inl ((hXiff false y).2 ⟨i, hv⟩)
    · exact Or.inr ((hXiff true y).2 ⟨i, hv⟩)
  -- a circle with the value `false` and a circle with the value `true` cannot both exist
  have hcon : ∀ j a j' a', S j a = false → S j' a' = true → False := by
    intro j a j' a' h0 h1
    obtain ⟨z₀, hz₀⟩ := s.nonempty_circle j a
    obtain ⟨z, hz⟩ := s.nonempty_circle j' a'
    have h1' : z ∈ X true := h1 ▸ hmem j' a' z hz
    have h0' : z₀ ∈ X false := h0 ▸ hmem j a z₀ hz₀
    obtain ⟨y, -, hy0, hy1⟩ := isPreconnected_closed_iff.1 isPreconnected_univ (X false) (X true)
      (hclosed false) (hclosed true) hcover ⟨z₀, mem_univ _, h0'⟩ ⟨z, mem_univ _, h1'⟩
    obtain ⟨i, hi⟩ := (hXiff false y).1 hy0
    obtain ⟨i', hi'⟩ := (hXiff true y).1 hy1
    exact absurd (hcross i i' y false true hi hi') (by simp)
  intro j a j' a'
  cases h : S j a <;> cases h' : S j' a'
  · rfl
  · exact (hcon _ _ _ _ h h').elim
  · exact (hcon _ _ _ _ h' h).elim
  · rfl

/-- On a connected surface with non-empty incoming end, a choice of circles of all levels that
is respected by such relations and chooses no circle of the first level chooses nothing. -/
theorem eq_false_of_relation [ConnectedSpace W.carrier] (hp : 0 < p) (s : f.Slicing oin oout)
    (R : ∀ i : Fin s.slabs, Fin (s.count i.castSucc) → Fin (s.count i.succ) → Prop)
    (hR : ∀ i a b, R i a b → s.incoming i a = s.outgoing i b)
    (hleft : ∀ i a, (∃ b, R i a b) ∨ ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
      morseIndexB (𝓡∂ 2) f.toFun x = 2 ∧ x ∈ s.incoming i a)
    (hright : ∀ i b, (∃ a, R i a b) ∨ ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
      morseIndexB (𝓡∂ 2) f.toFun x = 0 ∧ x ∈ s.outgoing i b)
    (S : ∀ j, Fin (s.count j) → Bool)
    (hS : ∀ i a b, R i a b → S i.castSucc a = S i.succ b) (h0 : ∀ a, S 0 a = false) :
    ∀ j a, S j a = false := by
  intro j a
  rw [s.eq_of_relation R hR hleft hright S hS j a 0 (Fin.cast s.count_zero.symm ⟨0, hp⟩), h0]

end AdaptedMorseFunction.Slicing

end BordismB
