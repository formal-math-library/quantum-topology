/-
The cylinder with the caps of each pair identified on top.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcPairs
import Canon.Lemmas.Surface.ClosedTypes.Gluing

/-!
# The cylinder with caps identified on top

The quotient of the cylinder over a surface in which, on top, the mirror points of the two caps of
each pair are identified.

## Main definitions

* `DefectTQFT.FRS.ArcPairs.Glued P`: the quotient.
* `DefectTQFT.FRS.ArcPairs.glued`: the projection.
-/

open CategoryTheory DGGPR Set

noncomputable section

universe v u

namespace DefectTQFT.FRS

theorem flipZ_flipZ (p : ℝ × ℝ × ℝ) : flipZ (flipZ p) = p := by
  simp [flipZ]

theorem flipZ_mem_hemisphere {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere b) :
    flipZ p ∈ hemisphere (!b) := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨?_, ?_⟩
  · have h1' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := h1
    show p.1 ^ 2 + p.2.1 ^ 2 + (-p.2.2) ^ 2 = 1
    rw [neg_sq, h1']
  · cases b <;> simpa [flipZ] using h2

theorem isCompact_hemisphere (b : Bool) : IsCompact (hemisphere b) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (f := fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)
      (by fun_prop) continuous_const).inter (isClosed_le (g := fun p : ℝ × ℝ × ℝ => (if b then 1 else -1) * p.2.2) continuous_const
        (by fun_prop))
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ)) (r := 1)).subset fun p hp => ?_
    have h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ (max_le ?_ ?_) <;>
      exact abs_le_one_iff_mul_self_le_one.2 (by
        nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2])

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} (P : ArcPairs S)

namespace ArcPairs

variable {P}

theorem Identified.symm {x y : S.surface.carrier} (h : P.Identified x y) : P.Identified y x := by
  obtain ⟨i, p, hp, h⟩ := h
  exact ⟨i, p, hp, h.symm⟩

/-- The point identified with a point of the top is unique. -/
theorem Identified.right_unique {x y z : S.surface.carrier} (h : P.Identified x y)
    (h' : P.Identified x z) : y = z := by
  obtain ⟨i, p, hp, h⟩ := h
  obtain ⟨j, q, hq, h'⟩ := h'
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> rcases h' with ⟨hx', hz⟩ | ⟨hz, hx'⟩
  · obtain ⟨rfl, -, rfl⟩ := P.cap_injective _ _ _ _ _ _ hp hq (hx.symm.trans hx')
    exact hy.trans hz.symm
  · obtain ⟨-, e, -⟩ := P.cap_injective _ _ _ _ _ _ hp (flipZ_mem_hemisphere hq)
      (hx.symm.trans hx')
    simp at e
  · obtain ⟨-, e, -⟩ := P.cap_injective _ _ _ _ _ _ (flipZ_mem_hemisphere hp) hq
      (hx.symm.trans hx')
    simp at e
  · obtain ⟨rfl, -, e⟩ := P.cap_injective _ _ _ _ _ _ (flipZ_mem_hemisphere hp)
      (flipZ_mem_hemisphere hq) (hx.symm.trans hx')
    have e' : p = q := by rw [← flipZ_flipZ p, e, flipZ_flipZ]
    rw [hy, hz, e']

variable (P)

/-- The identifications on the cylinder. -/
def capSetoid : Setoid (Icc (0 : ℝ) 1 × S.surface.carrier) where
  r a b := a = b ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧ P.Identified a.2 b.2)
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨h1, h2, h3⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1, h3.symm⟩
    · rintro a b c (rfl | ⟨h1, h2, h3⟩) (rfl | ⟨h4, h5, h6⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h4, h5, h6⟩
      · exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inl (Prod.ext (Subtype.ext (h1.trans h5.symm)) (h3.symm.right_unique h6))

/-- The glued cylinder. -/
abbrev Glued : Type := Quotient P.capSetoid

/-- The projection of the cylinder onto the glued cylinder. -/
def glued (a : Icc (0 : ℝ) 1 × S.surface.carrier) : P.Glued :=
  Quotient.mk P.capSetoid a

theorem continuous_glued : Continuous P.glued :=
  continuous_quotient_mk'

theorem surjective_glued : Function.Surjective P.glued :=
  Quotient.mk_surjective

theorem glued_eq_iff {a b : Icc (0 : ℝ) 1 × S.surface.carrier} :
    P.glued a = P.glued b ↔
      a = b ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧ P.Identified a.2 b.2) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem continuousOn_cap (i : Fin P.num) (b : Bool) :
    ContinuousOn (P.cap i b) (hemisphere b) := by
  obtain ⟨O, -, hO, h⟩ := P.contMDiffOn_cap i b
  exact h.continuousOn.mono hO

theorem continuousOn_cap_flipZ (i : Fin P.num) (b : Bool) :
    ContinuousOn (P.cap i b ∘ flipZ) (hemisphere (!b)) :=
  (P.continuousOn_cap i b).comp (by unfold flipZ; fun_prop) fun p hp => by
    simpa using flipZ_mem_hemisphere hp

/-- The pairs of identified points form a closed set. -/
theorem isClosed_setOf_identified :
    IsClosed {x : S.surface.carrier × S.surface.carrier | P.Identified x.1 x.2} := by
  have e : {x : S.surface.carrier × S.surface.carrier | P.Identified x.1 x.2} =
      ⋃ i, ((fun p => (P.cap i true p, P.cap i false (flipZ p))) '' hemisphere true ∪
        (fun p => (P.cap i false (flipZ p), P.cap i true p)) '' hemisphere true) := by
    ext ⟨x, y⟩
    simp only [Identified, mem_ofPred_eq, mem_iUnion, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨i, p, hp, h | h⟩
      · exact ⟨i, Or.inl ⟨p, hp, h.1.symm, h.2.symm⟩⟩
      · exact ⟨i, Or.inr ⟨p, hp, h.2.symm, h.1.symm⟩⟩
    · rintro ⟨i, ⟨p, hp, h⟩ | ⟨p, hp, h⟩⟩
      · exact ⟨i, p, hp, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
      · exact ⟨i, p, hp, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
  rw [e]
  refine (isCompact_iUnion fun i => ?_).isClosed
  have h1 := P.continuousOn_cap i true
  have h2 := P.continuousOn_cap_flipZ i false
  exact ((isCompact_hemisphere true).image_of_continuousOn (h1.prodMk h2)).union
    ((isCompact_hemisphere true).image_of_continuousOn (h2.prodMk h1))

instance t2Space_glued : T2Space P.Glued := by
  refine Surface.t2Space_quotient_of_isClosed_setOf _ ?_
  exact (isClosed_eq continuous_fst continuous_snd).union
    ((isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      continuous_const).inter
    ((isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      continuous_const).inter
    (P.isClosed_setOf_identified.preimage
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))))

/-- The images of open sets which are unions of fibres are open. -/
theorem isOpen_image_glued {U : Set P.Glued} (hU : IsOpen (P.glued ⁻¹' U)) : IsOpen U :=
  isQuotientMap_quotient_mk'.isOpen_preimage.1 hU

end ArcPairs

end DefectTQFT.FRS

end
