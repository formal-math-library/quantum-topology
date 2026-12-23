/-
A local picture set beside a product.
-/
import Canon.ClarkMorrisonWalker.Surface

/-!
# A local picture beside a product

A picture `P` from the curves `M` on the boundary of a ball to nothing gives, next to the product
on the rest of the curves `T`, a surface from `T` and `M` together to `T`.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.insertPicture`.
-/

namespace ClarkMorrisonWalker

open Sum

variable (T : DisorientedSmoothing) {M : DisorientedSmoothing}
  (P : DisorientedSurface M DisorientedSmoothing.empty)

namespace DisorientedSurface

/-- The seam at a mark of a picture beside a product. -/
def insertSeamOf : EndMark (T.disjointUnion M) T → T.Mark ⊕ P.Seam
  | inl (inl (inl m)) => inl (inl m)
  | inl (inl (inr m)) => inr (P.seamOf (inl (inl m)))
  | inl (inr (inl m)) => inl (inr m)
  | inl (inr (inr m)) => inr (P.seamOf (inl (inr m)))
  | inr m => inl m

/-- The region at a piece of boundary of a picture beside a product. -/
def insertRegionOf : BoundaryPiece (T.disjointUnion M) T (T.Mark ⊕ P.Seam) →
    (product T).Region ⊕ P.Region
  | inl (inl c) => inl (inl c)
  | inl (inr c) => inr (P.regionOf (inl c))
  | inr (inl c) => inl (inl c)
  | inr (inr (inl m, b)) => inl ((product T).regionOf (inr (inr (m, b))))
  | inr (inr (inr z, b)) => inr (P.regionOf (inr (inr (z, b))))

/-- A piece of boundary of the product, in the picture beside it. -/
def fromProduct : BoundaryPiece T T T.Mark → BoundaryPiece (T.disjointUnion M) T (T.Mark ⊕ P.Seam)
  | inl c => inl (inl c)
  | inr (inl c) => inr (inl c)
  | inr (inr (m, b)) => inr (inr (inl m, b))

/-- A piece of boundary of the picture, beside the product. -/
def fromPicture : BoundaryPiece M DisorientedSmoothing.empty P.Seam →
    BoundaryPiece (T.disjointUnion M) T (T.Mark ⊕ P.Seam)
  | inl c => inl (inr c)
  | inr (inl c) => c.elim
  | inr (inr (z, b)) => inr (inr (inr z, b))

theorem fromProduct_injective : Function.Injective (fromProduct T P) := by
  rintro (c | c | ⟨m, b⟩) (c' | c' | ⟨m', b'⟩) h <;> cases h <;> rfl

theorem fromPicture_injective : Function.Injective (fromPicture T P) := by
  rintro (c | c | ⟨z, b⟩) (c' | c' | ⟨z', b'⟩) h
  all_goals first | exact c.elim | exact c'.elim | (cases h <;> rfl)

/-- The two ends of an interval lie on one region of a picture beside a product. -/
theorem insertRegionOf_step (p q : BoundaryPiece (T.disjointUnion M) T (T.Mark ⊕ P.Seam))
    (h : IntervalStep (insertSeamOf T P) p q) : insertRegionOf T P p = insertRegionOf T P q := by
  rcases h with ⟨⟨s | s, b⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact congrArg inl ((product T).regionOf_step _ _ (.inl ⟨(s, b), rfl, rfl⟩))
  · exact congrArg inr (P.regionOf_step _ _ (.inl ⟨(s, b), rfl, rfl⟩))
  · exact congrArg inl ((product T).regionOf_step _ _ (.inr ⟨x, rfl, rfl⟩))

/-- A picture beside a product has the boundary curves of the product. -/
theorem natCard_boundaryCurve_insert_inl (r : (product T).Region) :
    Nat.card (BoundaryCurveOf (insertSeamOf T P) (insertRegionOf T P) (inl r)) =
      Nat.card ((product T).BoundaryCurve r) := by
  let e : {p // (product T).regionOf p = r} ≃
      {p // insertRegionOf T P p = inl r} :=
    Equiv.ofBijective (fun p => ⟨fromProduct T P p.1, by
        obtain ⟨c | c | ⟨m, b⟩, rfl⟩ := p <;> rfl⟩)
      ⟨fun p q h => Subtype.ext (fromProduct_injective T P (congrArg Subtype.val h)), by
        rintro ⟨(c | c) | c | ⟨m | z, b⟩, h⟩
        · exact ⟨⟨inl c, inl.inj h⟩, rfl⟩
        · cases h
        · exact ⟨⟨inr (inl c), inl.inj h⟩, rfl⟩
        · exact ⟨⟨inr (inr (m, b)), inl.inj h⟩, rfl⟩
        · cases h⟩
  refine Nat.card_congr (Quot.congr e fun p q => ⟨?_, ?_⟩).symm
  · rintro (⟨x, hp, hq⟩ | ⟨x, hp, hq⟩)
    · refine .inl ⟨(inl x.1, x.2), ?_, ?_⟩
      · show fromProduct T P p.1 = _; rw [hp]; rfl
      · show fromProduct T P q.1 = _; rw [hq]; rfl
    · refine .inr ⟨x, ?_, ?_⟩
      · show fromProduct T P p.1 = _; rw [hp]; rfl
      · show fromProduct T P q.1 = _; rw [hq]; rfl
  · rintro (⟨⟨s | s, b⟩, hp, hq⟩ | ⟨x, hp, hq⟩)
    · exact .inl ⟨(s, b), fromProduct_injective T P (hp.trans rfl),
        fromProduct_injective T P (hq.trans rfl)⟩
    · have hp' : fromProduct T P p.1 = inr (inr (inr (P.seamOf (inl (inl s))), b)) := hp
      revert hp'
      generalize p.1 = y
      intro hp'
      rcases y with c | c | ⟨m, i⟩ <;> cases hp'
    · exact .inr ⟨x, fromProduct_injective T P (hp.trans rfl),
        fromProduct_injective T P (hq.trans rfl)⟩

/-- A picture beside a product has its own boundary curves. -/
theorem natCard_boundaryCurve_insert_inr (r : P.Region) :
    Nat.card (BoundaryCurveOf (insertSeamOf T P) (insertRegionOf T P) (inr r)) =
      Nat.card (P.BoundaryCurve r) := by
  let e : {p // P.regionOf p = r} ≃ {p // insertRegionOf T P p = inr r} :=
    Equiv.ofBijective (fun p => ⟨fromPicture T P p.1, by
        obtain ⟨c | c | ⟨z, b⟩, rfl⟩ := p
        exacts [rfl, c.elim, rfl]⟩)
      ⟨fun p q h => Subtype.ext (fromPicture_injective T P (congrArg Subtype.val h)), by
        rintro ⟨(c | c) | c | ⟨m | z, b⟩, h⟩
        · cases h
        · exact ⟨⟨inl c, inr.inj h⟩, rfl⟩
        · cases h
        · cases h
        · exact ⟨⟨inr (inr (z, b)), inr.inj h⟩, rfl⟩⟩
  refine Nat.card_congr (Quot.congr e fun p q => ⟨?_, ?_⟩).symm
  · rintro (⟨x, hp, hq⟩ | ⟨x, -, -⟩)
    · refine .inl ⟨(inr x.1, x.2), ?_, ?_⟩
      · show fromPicture T P p.1 = _; rw [hp]; rfl
      · show fromPicture T P q.1 = _; rw [hq]; rfl
    · exact x.1.elim
  · rintro (⟨⟨s | s, b⟩, hp, hq⟩ | ⟨x, hp, hq⟩)
    · have hp' : fromPicture T P p.1 = inr (inr (inl (inl s), b)) := hp
      revert hp'
      generalize p.1 = y
      intro hp'
      rcases y with c | c | ⟨m, i⟩
      · cases hp'
      · exact c.elim
      · cases hp'
    · exact .inl ⟨(s, b), fromPicture_injective T P (hp.trans rfl),
        fromPicture_injective T P (hq.trans rfl)⟩
    · have hp' : fromPicture T P p.1 = inr (inr (inl (inl x.1), x.2)) := hp
      revert hp'
      generalize p.1 = y
      intro hp'
      rcases y with c | c | ⟨m, i⟩
      · cases hp'
      · exact c.elim
      · cases hp'

/-- A local picture, beside the product on the rest of the curves: a surface from the rest and the
boundary of the picture to the rest.

See more: clark-morrison-walker-functoriality p.9 ; clark-morrison-walker-functoriality p.12 -/
noncomputable def insertPicture : DisorientedSurface (T.disjointUnion M) T where
  Seam := T.Mark ⊕ P.Seam
  Region := (product T).Region ⊕ P.Region
  seamOf := insertSeamOf T P
  regionOf := insertRegionOf T P
  regionOf_step := insertRegionOf_step T P
  euler := Sum.elim (product T).euler P.euler
  dots := Sum.elim (product T).dots P.dots
  seam_ends z := by
    rcases z with m | z
    · rcases m with s | t
      · refine .inr ⟨inr (inl s), inl (inl (inl s)), rfl, rfl, fun m => ?_⟩
        rcases m with ((x | x) | (x | x)) | (x | x) <;>
          simp [insertSeamOf, DisorientedSmoothing.disjointUnion]
      · refine .inr ⟨inl (inr (inl t)), inr (inr t), rfl, rfl, fun m => ?_⟩
        rcases m with ((x | x) | (x | x)) | (x | x) <;>
          simp [insertSeamOf, DisorientedSmoothing.disjointUnion]
    · rcases P.seam_ends z with h | ⟨a, b, ha, hb, h⟩
      · refine .inl fun m => ?_
        rcases m with ((x | x) | (x | x)) | (x | x) <;>
          simp [insertSeamOf, h]
      · rcases a with (a | a) | a
        · exact absurd ha (by simp [EndMark.isEntry])
        · rcases b with (b | b) | b
          · refine .inr ⟨inl (inr (inr a)), inl (inl (inr b)), rfl, rfl, fun m => ?_⟩
            rcases m with ((x | x) | (x | x)) | (x | x) <;>
              simp [insertSeamOf, h, DisorientedSmoothing.disjointUnion]
          · exact absurd hb (by simp [EndMark.isEntry])
          · exact b.elim PEmpty.elim PEmpty.elim
        · exact a.elim PEmpty.elim PEmpty.elim
  exists_genus r := by
    rcases r with r | r
    · rw [natCard_boundaryCurve_insert_inl]
      exact (DisorientedSurface.product T).exists_genus r
    · rw [natCard_boundaryCurve_insert_inr]
      exact P.exists_genus r

end DisorientedSurface

end ClarkMorrisonWalker
