/-
The shape of a cell followed by a cell inserted at a seam of its target.
-/
import Canon.Lemmas.BordismPresentation.Model.ShapeGlue
import Canon.Lemmas.BordismPresentation.Model.ShapeReverseSum

/-!
# Shapes of stacked cells

Let `a` end at the gluing of `S` and `S'` and let `b` start at the cylinder over the seam.  The
cylinder is inserted at the beginning of `S'` by the inverse left unitor, and `b`, whiskered by
`S` and `S'`, is stacked on `a`.  A space covered by the shapes of `a` and `b` and by the two
slabs `[0, 1] × S` and `[0, 1] × S'` is a shape of the composite as soon as the pieces meet as
they must.

## Main results

* `BordismPresentation.Model.HasShape.stack`: the shape of the composite.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {M N P P' : ClosedOrientedManifold m} {R : BordismB M P}
  {S : BordismB M N} {S' : BordismB N P} {T : BordismB N N}

/-- **Stacking.**  The space of `Q` is covered by the shapes `Qa` of `a` and `Qb` of `b` and by
the two slabs; the slabs meet `Qb` exactly along its sides and miss each other, the upper three
meet `Qa` only in its target, where the half `S'` is split by the left unitor. -/
theorem HasShape.stack {a : Class R (glue S S')} {b : Class (cylinder N) T}
    {Qa : CellShape R (glue S S')} {Qb : CellShape (cylinder N) T} (ha : HasShape a Qa)
    (hb : HasShape b Qb) (Q : CellShape R (glue S (glue T S'))) [T2Space Q.carrier]
    (w : Qa.carrier → Q.carrier) (jS : Icc (0 : ℝ) 1 × S.carrier → Q.carrier)
    (k : Qb.carrier → Q.carrier) (k' : Icc (0 : ℝ) 1 × S'.carrier → Q.carrier)
    (hwc : Continuous w) (hjc : Continuous jS) (hkc : Continuous k) (hkc' : Continuous k')
    (hwi : Injective w) (hji : Injective jS) (hki : Injective k) (hki' : Injective k')
    (hcover : range w ∪ (range jS ∪ (range k ∪ range k')) = univ)
    (hin : ∀ u p x, jS (u, p) = k x ↔
      ∃ y, p = S.outCollar (halfLineMk 0, y) ∧ x = Qb.inSide (u, y))
    (hout : ∀ x u p, k x = k' (u, p) ↔
      ∃ y, x = Qb.outSide (u, y) ∧ p = S'.inCollar (halfLineMk 0, y))
    (hne : ∀ c c', jS c ≠ k' c')
    (hlow : ∀ z, w z ∈ range jS ∪ (range k ∪ range k') → z ∈ range Qa.tgt)
    (hleft : ∀ p, w (Qa.tgt (glueL S S' p)) = jS (⟨0, left_mem_Icc.2 zero_le_one⟩, p))
    (hmid : ∀ c, w (Qa.tgt (glueR S S' (leftUnitDiffeo S' 1 one_pos
      (glueL (cylinder N) S' c)))) = k (Qb.src c))
    (hright : ∀ p, w (Qa.tgt (glueR S S' (leftUnitDiffeo S' 1 one_pos
      (glueR (cylinder N) S' p)))) = k' (⟨0, left_mem_Icc.2 zero_le_one⟩, p))
    (hsrc : ∀ p, Q.src p = w (Qa.src p))
    (htgtS : ∀ p, Q.tgt (glueL S (glue T S') p) = jS (⟨1, right_mem_Icc.2 zero_le_one⟩, p))
    (htgtT : ∀ q, Q.tgt (glueR S (glue T S') (glueL T S' q)) = k (Qb.tgt q))
    (htgtS' : ∀ p, Q.tgt (glueR S (glue T S') (glueR T S' p)) =
      k' (⟨1, right_mem_Icc.2 zero_le_one⟩, p))
    (hin₁ : ∀ u x, Q.inSide (lowerHalf u, x) = w (Qa.inSide (u, x)))
    (hin₂ : ∀ u x, Q.inSide (upperHalf u, x) = jS (u, S.inCollar (halfLineMk 0, x)))
    (hout₁ : ∀ u x, Q.outSide (lowerHalf u, x) = w (Qa.outSide (u, x)))
    (hout₂ : ∀ u x, Q.outSide (upperHalf u, x) = k' (u, S'.outCollar (halfLineMk 0, x))) :
    HasShape (Class.vcomp a (Class.hglue (Class.id S) (Class.vcomp
      (Class.ofDiffeo (leftUnitDiffeo S' 1 one_pos).symm) (Class.hglue b (Class.id S'))))) Q := by
  let A : Set Q.carrier := range k ∪ range k'
  let B : Set Q.carrier := range jS ∪ (range k ∪ range k')
  -- the inserted cell, whiskered on the right
  let QA : CellShape (glue (cylinder N) S') (glue T S') :=
    { carrier := A
      src := fun c => ⟨w (Qa.tgt (glueR S S' (leftUnitDiffeo S' 1 one_pos c))), by
        rcases glue_cases (cylinder N) S' c with ⟨d, rfl⟩ | ⟨d, rfl⟩
        exacts [Or.inl ⟨_, (hmid d).symm⟩, Or.inr ⟨_, (hright d).symm⟩]⟩
      tgt := fun c => ⟨Q.tgt (glueR S (glue T S') c), by
        rcases glue_cases T S' c with ⟨d, rfl⟩ | ⟨d, rfl⟩
        exacts [Or.inl ⟨_, (htgtT d).symm⟩, Or.inr ⟨_, (htgtS' d).symm⟩]⟩
      inSide := fun c => ⟨k (Qb.inSide c), Or.inl (mem_range_self _)⟩
      outSide := fun c => ⟨k' (c.1, S'.outCollar (halfLineMk 0, c.2)),
        Or.inr (mem_range_self _)⟩ }
  have : T2Space QA.carrier := inferInstanceAs (T2Space A)
  have hA : HasShape (Class.hglue b (Class.id S')) QA := by
    refine hb.hglue (hasShape_id S') QA (fun x => ⟨k x, Or.inl (mem_range_self x)⟩)
      (fun c => ⟨k' c, Or.inr (mem_range_self c)⟩) (hkc.subtype_mk _) (hkc'.subtype_mk _)
      (fun x y h => hki (congrArg Subtype.val h)) (fun x y h => hki' (congrArg Subtype.val h))
      (eq_univ_of_forall fun ⟨z, hz⟩ => ?_) (fun x c => ?_) (fun c => ?_) (fun c => ?_)
      (fun c => ?_) (fun c => ?_) (fun c => rfl) (fun c => rfl)
    · rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
    · obtain ⟨u, p⟩ := c
      refine Subtype.ext_iff.trans ((hout x u p).trans ?_)
      exact ⟨fun ⟨y, h1, h2⟩ => ⟨(u, y), h1, Prod.ext rfl h2⟩,
        fun ⟨(v, y), h1, h2⟩ => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          exact ⟨y, h1, rfl⟩⟩
    · exact Subtype.ext (hmid c)
    · exact Subtype.ext (hright c)
    · exact Subtype.ext (htgtT c)
    · exact Subtype.ext (htgtS' c)
  -- whiskered on the left
  let QB : CellShape (glue S S') (glue S (glue T S')) :=
    { carrier := B
      src := fun t => ⟨w (Qa.tgt t), by
        rcases glue_cases S S' t with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · exact Or.inl ⟨_, (hleft p).symm⟩
        · obtain ⟨c, rfl⟩ := (leftUnitDiffeo S' 1 one_pos).toDiffeomorph.surjective p
          rcases glue_cases (cylinder N) S' c with ⟨d, rfl⟩ | ⟨d, rfl⟩
          exacts [Or.inr (Or.inl ⟨_, (hmid d).symm⟩), Or.inr (Or.inr ⟨_, (hright d).symm⟩)]⟩
      tgt := fun c => ⟨Q.tgt c, by
        rcases glue_cases S (glue T S') c with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · exact Or.inl ⟨_, (htgtS p).symm⟩
        · exact Or.inr (QA.tgt p).2⟩
      inSide := fun c => ⟨jS (c.1, S.inCollar (halfLineMk 0, c.2)), Or.inl (mem_range_self _)⟩
      outSide := fun c => ⟨k' (c.1, S'.outCollar (halfLineMk 0, c.2)),
        Or.inr (Or.inr (mem_range_self _))⟩ }
  have : T2Space QB.carrier := inferInstanceAs (T2Space B)
  have hB : HasShape (Class.hglue (Class.id S) (Class.vcomp
      (Class.ofDiffeo (leftUnitDiffeo S' 1 one_pos).symm) (Class.hglue b (Class.id S')))) QB := by
    refine (hasShape_id S).hglue (hA.ofDiffeo_vcomp _) QB
      (fun c => ⟨jS c, Or.inl (mem_range_self c)⟩) (fun z : A => ⟨z.1, Or.inr z.2⟩)
      (hjc.subtype_mk _) (continuous_subtype_val.subtype_mk _)
      (fun x y h => hji (congrArg Subtype.val h))
      (fun (x y : A) h => Subtype.ext (congrArg (fun e : B => e.1) h))
      (eq_univ_of_forall fun ⟨z, hz⟩ => ?_) (fun c z => ?_) (fun p => ?_) (fun p => ?_)
      (fun p => ?_) (fun p => ?_) (fun c => rfl) (fun c => rfl)
    · rcases hz with ⟨x, rfl⟩ | hz
      exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨⟨z, hz⟩, rfl⟩]
    · obtain ⟨u, p⟩ := c
      obtain ⟨z, hz⟩ := (z : A)
      refine Subtype.ext_iff.trans ⟨fun h => ?_, ?_⟩
      · rcases hz with ⟨x, rfl⟩ | ⟨c', rfl⟩
        · obtain ⟨y, rfl, rfl⟩ := (hin u p x).1 h
          exact ⟨(u, y), rfl, rfl⟩
        · exact absurd h (hne _ _)
      · rintro ⟨⟨v, y⟩, h1, h2⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        have h3 : z = k (Qb.inSide (u, y)) := congrArg (fun e : A => e.1) h2
        exact ((hin u _ _).2 ⟨y, rfl, rfl⟩).trans h3.symm
    · exact Subtype.ext (hleft p)
    · refine Subtype.ext (congrArg (fun r => w (Qa.tgt (glueR S S' r))) ?_)
      exact ((leftUnitDiffeo S' 1 one_pos).toDiffeomorph.apply_symm_apply p).symm
    · exact Subtype.ext (htgtS p)
    · rfl
  refine ha.vcomp hB Q w (fun z : B => z.1) hwc continuous_subtype_val hwi
    (fun (x y : B) h => Subtype.ext h) ?_ (fun z (e : B) => ?_) hsrc (fun q => rfl) hin₁ hin₂
    hout₁ hout₂
  · exact Subtype.range_coe.symm ▸ hcover
  · constructor
    · intro h
      obtain ⟨t, rfl⟩ := hlow z (h ▸ e.2)
      exact ⟨t, rfl, Subtype.ext h.symm⟩
    · rintro ⟨t, rfl, rfl⟩
      rfl

end BordismPresentation.Model
