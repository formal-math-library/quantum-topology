/-
Abstract disoriented surfaces between disoriented smoothings.
-/
import Canon.ClarkMorrisonWalker.Smoothing
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finite.Sigma

/-!
# Disoriented surfaces

A disoriented surface between two smoothings consists of oriented regions glued along seams, with a
fringe along each seam.  Up to homeomorphism relative to the boundary it is determined by: the
seams and the marks at which they end; the regions, with the boundary circles and seam sides that
each of them contains; and the genus of each region, which is recorded through its Euler
characteristic.  Regions may carry dots.

A seam side is a pair `(z, b)`, with `b = true` for the side to which the fringe of `z` points.
Orientations of regions need not be recorded: on a region that meets an end the orientation is
that of the end, and the two regions along a seam have to induce one direction on it, which is what
it means that they are oriented against each other.  So the orientations are fixed, or free up to a
homeomorphism that reverses every region of a closed component.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface`: disoriented surfaces with dots.
* `ClarkMorrisonWalker.DisorientedSurface.eulerChar`, `DisorientedSurface.degree`.
* `ClarkMorrisonWalker.DisorientedSurface.IsHomeomorphic`: homeomorphism relative to the boundary.
* `ClarkMorrisonWalker.DisorientedSurface.product`: the product of a smoothing with an interval.
-/

namespace ClarkMorrisonWalker

open Sum

variable {S T : DisorientedSmoothing}

variable (S T) in
/-- The marks on the boundary of a surface from `S` to `T`. -/
abbrev EndMark : Type := S.Mark ⊕ T.Mark

variable (S T) in
/-- What a region of a surface from `S` to `T` with seams `Z` can have on its boundary: circles
without marks of either end, and sides of seams, `(z, true)` being the side of the fringe. -/
abbrev BoundaryPiece (Z : Type) : Type := S.Circle ⊕ T.Circle ⊕ Z × Bool

/-- Whether a seam, directed as on the boundary of the regions next to it, ends at the mark, the
boundary going on from there into an interval of an end: the target is on the boundary of a surface
with its orientation and the source with the opposite one, so these are the sinks of the source and
the sources of the target, the entries into the ends. -/
def EndMark.isEntry : EndMark S T → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun _ => true) fun _ => false)

/-- The side of a seam at the side of a mark. -/
def sidePiece {Z : Type} (seamOf : EndMark S T → Z) (m : EndMark S T) (b : Bool) :
    BoundaryPiece S T Z :=
  inr (inr (seamOf m, b))

/-- An interval of either end leads from the first seam side to the second. -/
def IntervalStep {Z : Type} (seamOf : EndMark S T → Z) (p q : BoundaryPiece S T Z) : Prop :=
  (∃ x : S.Source × Bool, p = sidePiece seamOf (inl (inl x.1)) x.2 ∧
      q = sidePiece seamOf (inl (inr (S.interval x).1)) (S.interval x).2) ∨
    ∃ x : T.Source × Bool, p = sidePiece seamOf (inr (inl x.1)) x.2 ∧
      q = sidePiece seamOf (inr (inr (T.interval x).1)) (T.interval x).2

/-- The boundary curves of the region `r` for given seams and regions: its circles and seam sides,
those joined by intervals of the ends counting as one curve. -/
def BoundaryCurveOf {Z R : Type} (seamOf : EndMark S T → Z) (regionOf : BoundaryPiece S T Z → R)
    (r : R) : Type :=
  Quot fun p q : {p // regionOf p = r} => IntervalStep seamOf p.1 q.1

variable (S) in
/-- The region of a piece of boundary in the product of a smoothing with an interval: the annulus
over a circle, the strip over an interval, named by its source side. -/
def productRegionOf : BoundaryPiece S S S.Mark → S.Circle ⊕ S.Source × Bool
  | inl c => inl c
  | inr (inl c) => inl c
  | inr (inr (inl s, b)) => inr (s, b)
  | inr (inr (inr t, b)) => inr (S.interval.symm (t, b))

/-- The two ends of an interval lie on one strip of a product. -/
theorem productRegionOf_step (p q : BoundaryPiece S S S.Mark)
    (h : IntervalStep (Sum.elim id id) p q) : productRegionOf S p = productRegionOf S q := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;> simp [sidePiece, productRegionOf]

/-- An annulus of a product has two boundary circles. -/
theorem natCard_boundaryCurve_annulus (S : DisorientedSmoothing) (c : S.Circle) :
    Nat.card (BoundaryCurveOf (Sum.elim id id) (productRegionOf S) (inl c)) = 2 := by
  let f : BoundaryCurveOf (Sum.elim id id) (productRegionOf S) (inl c) → Bool :=
    Quot.lift (fun p => p.1.isLeft) fun p q h => by
      rcases h with ⟨x, hp, hq⟩ | ⟨x, hp, hq⟩ <;> simp [hp, hq, sidePiece]
  suffices h : Function.Bijective f by rw [Nat.card_eq_of_bijective f h]; simp
  refine ⟨?_, fun b => ?_⟩
  · rintro ⟨⟨p, hp⟩⟩ ⟨⟨q, hq⟩⟩ h
    replace h : p.isLeft = q.isLeft := h
    rcases p with p | p | ⟨p | p, i⟩ <;> rcases q with q | q | ⟨q | q, j⟩ <;>
      simp [productRegionOf] at hp hq h ⊢
    all_goals subst hp hq; rfl
  · cases b
    · exact ⟨Quot.mk _ ⟨inr (inl c), rfl⟩, rfl⟩
    · exact ⟨Quot.mk _ ⟨inl c, rfl⟩, rfl⟩

/-- A strip of a product has one boundary curve. -/
theorem natCard_boundaryCurve_strip (S : DisorientedSmoothing) (x : S.Source × Bool) :
    Nat.card (BoundaryCurveOf (Sum.elim id id) (productRegionOf S) (inr x)) = 1 := by
  let a : {p // productRegionOf S p = inr x} := ⟨inr (inr (inl x.1, x.2)), rfl⟩
  have h : ∀ p : {p // productRegionOf S p = inr x},
      (Quot.mk _ p : BoundaryCurveOf (Sum.elim id id) (productRegionOf S) (inr x)) =
        Quot.mk _ a := by
    rintro ⟨p, hp⟩
    rcases p with p | p | ⟨p | p, i⟩ <;> simp [productRegionOf] at hp
    · subst hp; rfl
    · refine (Quot.sound ?_).symm
      have hx : S.interval x = (_, _) := S.interval.symm_apply_eq.1 hp |>.symm
      refine .inl ⟨x, rfl, ?_⟩
      rw [hx]
      rfl
  refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ a, fun q => ?_⟩
  induction q using Quot.ind with
  | mk p => exact h p

variable (S T) in
/-- A **disoriented surface** from the closed smoothing `S` to the closed smoothing `T`, as a type:
these are exactly the types of compact smooth surfaces bounded by the two ends, with seams, fringes
and dots, and they classify these surfaces up to homeomorphism relative to the boundary:
`ClarkMorrisonWalker.DisorientedSurface.smoothCobordism_classification`.  Surfaces glued along an
end have the composite type: `ClarkMorrisonWalker.SmoothCobordism.HasType.comp`.  The seams cut the
surface into connected oriented regions, and those on the two sides of a seam are oriented against
each other.

* A seam is closed or an arc from an entry to an exit mark, its fringe into the side `(z, true)`;
  at a mark the side `b` of the seam is at the side `b` of the mark.
* Both sides of a seam induce one direction on it, from exit to entry, and an interval of an end
  leads from an entry to an exit, so each boundary curve of a region is coherently directed.
* Each markless circle and seam side is in one region, as are the seam sides at an interval's ends.
* A region has Euler characteristic `2 - 2g` less the number of its boundary curves.

See more: clark-morrison-walker-functoriality p.8 ; clark-morrison-walker-functoriality p.11 ; clark-morrison-walker-functoriality p.15 ; clark-morrison-walker-functoriality p.61
Convention: morphisms of DisAb_0 (p.61), abstract (p.11), by combinatorial type: orientations, opposite across seams (p.8), are forced up to homeomorphism, so unstored; Möbius bands and Klein bottles with seams occur, Lemma 2.1(4) being false for p.8; side `true` is the fringe; dots (Bar-Natan §11.2). -/
structure DisorientedSurface where
  /-- The seams. -/
  Seam : Type
  /-- The regions. -/
  Region : Type
  [finite_seam : Finite Seam]
  [finite_region : Finite Region]
  /-- The seam that ends at a mark. -/
  seamOf : EndMark S T → Seam
  /-- The region on whose boundary a circle or a side of a seam lies. -/
  regionOf : BoundaryPiece S T Seam → Region
  /-- The two ends of an interval of an end lie in one region. -/
  regionOf_step : ∀ p q, IntervalStep seamOf p q → regionOf p = regionOf q
  /-- The Euler characteristic of a region, cut open along the seams. -/
  euler : Region → ℤ
  /-- The number of dots on a region. -/
  dots : Region → ℕ
  /-- A seam has no ends, or one entry and one exit. -/
  seam_ends : ∀ z, (∀ m, seamOf m ≠ z) ∨ ∃ a b : EndMark S T,
    a.isEntry = true ∧ b.isEntry = false ∧ ∀ m, seamOf m = z ↔ m = a ∨ m = b
  /-- A region is a connected oriented surface of some genus. -/
  exists_genus : ∀ r, ∃ g : ℕ,
    euler r = 2 - 2 * (g : ℤ) - Nat.card (BoundaryCurveOf seamOf regionOf r)

namespace DisorientedSurface

variable (Y : DisorientedSurface S T)

instance : Finite Y.Seam := Y.finite_seam

instance : Finite Y.Region := Y.finite_region

/-- The boundary curves of a region: its circles and seam sides, those joined by intervals of the
ends counting as one curve. -/
abbrev BoundaryCurve (r : Y.Region) : Type := BoundaryCurveOf Y.seamOf Y.regionOf r

/-- The Euler characteristic: the sum over the regions, less one for each seam arc, along which
two sides of regions are glued; a seam without ends takes nothing away.  It is the Euler
characteristic of the smooth disoriented surfaces of this type
(`ClarkMorrisonWalker.SmoothCobordism.HasType.eulerChar_eq`), and each type is that of such a
surface (`ClarkMorrisonWalker.SmoothCobordism.exists_smoothCobordism`).

See more: clark-morrison-walker-functoriality p.14 -/
noncomputable def eulerChar : ℤ :=
  ∑ᶠ r, Y.euler r - Nat.card {m : EndMark S T // m.isEntry = true}

/-- The degree of a dotted surface without end points: its Euler characteristic less two for each
dot. It is that of the smooth dotted surfaces of this type:
`ClarkMorrisonWalker.SmoothCobordism.HasType.degree_eq`. The degrees of two surfaces add when these
are glued (`ClarkMorrisonWalker.Discs.degree_comp`).

See more: bar-natan-tangles-cobordisms p.26 ; bar-natan-tangles-cobordisms p.51 ; clark-morrison-walker-functoriality p.14
Convention: the case without end points, of links, so no boundary correction; a dot, half a handle, has degree minus two; the ends are unshifted, the shifts of source and target being added by `IsHomogeneous`. -/
noncomputable def degree : ℤ :=
  Y.eulerChar - 2 * ∑ᶠ r, (Y.dots r : ℤ)

/-- Two surfaces are homeomorphic as dotted disoriented surfaces, relative to the boundary: there is
a homeomorphism between smooth surfaces of these types which fixes the boundary and carries seams to
seams, fringes to fringes and dots to dots
(`ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_iff_exists_homeomorph`).  On combinatorial
types these are bijections of the seams and of the regions that respect the ends, the boundaries,
the Euler characteristics and the dots.  Two disorientations of one surface need not be homeomorphic
in this sense.

See more: clark-morrison-walker-functoriality p.8 ; clark-morrison-walker-functoriality p.15
Convention: fixes the boundary and keeps seams, fringes (side `true`) and dots, so bare surfaces are not compared; read on combinatorial types: bijections of seams and regions keep ends, genus and dots; region orientations then agree or are all reversed on a closed component, by a homeomorphism either way. -/
def IsHomeomorphic (Y' : DisorientedSurface S T) : Prop :=
  ∃ (eZ : Y.Seam ≃ Y'.Seam) (eR : Y.Region ≃ Y'.Region), (∀ m, eZ (Y.seamOf m) = Y'.seamOf m) ∧
    (∀ p, eR (Y.regionOf p) = Y'.regionOf (Sum.map id (Sum.map id (Prod.map eZ id)) p)) ∧
    (∀ r, Y'.euler (eR r) = Y.euler r) ∧ ∀ r, Y'.dots (eR r) = Y.dots r

theorem IsHomeomorphic.rfl' : Y.IsHomeomorphic Y :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun p => by rcases p with c | c | ⟨z, b⟩ <;> rfl,
    fun _ => rfl, fun _ => rfl⟩

variable {Y} {Y' Y'' : DisorientedSurface S T}

theorem IsHomeomorphic.symm (h : Y.IsHomeomorphic Y') : Y'.IsHomeomorphic Y := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  refine ⟨eZ.symm, eR.symm, fun m => by rw [← hz, Equiv.symm_apply_apply], fun p => ?_,
    fun r => by rw [← he (eR.symm r), Equiv.apply_symm_apply],
    fun r => by rw [← hd (eR.symm r), Equiv.apply_symm_apply]⟩
  rw [Equiv.symm_apply_eq, hp]
  rcases p with c | c | ⟨z, b⟩ <;> simp

theorem IsHomeomorphic.trans (h : Y.IsHomeomorphic Y') (h' : Y'.IsHomeomorphic Y'') :
    Y.IsHomeomorphic Y'' := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  obtain ⟨eZ', eR', hz', hp', he', hd'⟩ := h'
  refine ⟨eZ.trans eZ', eR.trans eR', fun m => by simp [hz, hz'], fun p => ?_,
    fun r => by simp [he, he'], fun r => by simp [hd, hd']⟩
  rw [Equiv.trans_apply, hp, hp']
  rcases p with c | c | ⟨z, b⟩ <;> rfl

/-- The Euler characteristic is a homeomorphism invariant. -/
theorem IsHomeomorphic.eulerChar_eq (h : Y.IsHomeomorphic Y') : Y.eulerChar = Y'.eulerChar := by
  obtain ⟨-, eR, -, -, he, -⟩ := h
  rw [eulerChar, eulerChar, ← finsum_comp_equiv eR (f := Y'.euler)]
  simp only [he]

/-- The degree is a homeomorphism invariant. -/
theorem IsHomeomorphic.degree_eq (h : Y.IsHomeomorphic Y') : Y.degree = Y'.degree := by
  rw [degree, degree, h.eulerChar_eq]
  obtain ⟨-, eR, -, -, -, hd⟩ := h
  rw [← finsum_comp_equiv eR (f := fun r => (Y'.dots r : ℤ))]
  simp only [hd]

variable (S) in
/-- The product of a smoothing with an interval: a seam over each mark, an annulus over each circle
without marks, a strip over each interval. The smooth surfaces of this type are those that change no
surface when glued on it (`ClarkMorrisonWalker.SmoothCobordism.hasType_product_iff`).

See more: clark-morrison-walker-functoriality p.15 -/
def product : DisorientedSurface S S where
  Seam := S.Mark
  Region := S.Circle ⊕ S.Source × Bool
  seamOf := Sum.elim id id
  regionOf := productRegionOf S
  regionOf_step := productRegionOf_step
  euler := Sum.elim (fun _ => 0) fun _ => 1
  dots _ := 0
  seam_ends z := by
    rcases z with s | t
    · refine .inr ⟨inr (inl s), inl (inl s), rfl, rfl, fun m => ?_⟩
      rcases m with m | m <;> simp
    · refine .inr ⟨inl (inr t), inr (inr t), rfl, rfl, fun m => ?_⟩
      rcases m with m | m <;> simp
  exists_genus r := by
    refine ⟨0, ?_⟩
    rcases r with c | x
    · rw [natCard_boundaryCurve_annulus S c]
      rfl
    · rw [natCard_boundaryCurve_strip S x]
      rfl

end DisorientedSurface

end ClarkMorrisonWalker
