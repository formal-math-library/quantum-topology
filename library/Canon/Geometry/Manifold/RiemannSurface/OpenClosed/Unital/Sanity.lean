import Canon.Geometry.Manifold.RiemannSurface.OpenClosed.Unital
import Canon.Lemmas.RiemannSurface.BoundaryCoordinatesSumSurface
import Canon.Lemmas.RiemannSurface.SphereDiscs
import Canon.Models.RiemannSphereOnePoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Topology Filter CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace CappedOpenClosedSurface

variable {cIn cOut oIn oOut : ℕ}

/-- The degenerate locus (free discs and annuli) is empty when every boundary circle is closed. -/
theorem degenerateLocus_eq_empty (S : CappedOpenClosedSurface cIn cOut oIn oOut)
    (h : Function.Surjective S.closed) : S.degenerateLocus = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨-, hcard, hfree⟩
  have h0 : Nat.card {i // S.coords.point i ∈ connectedComponent x} ≠ 0 := by
    intro h0
    rw [h0] at hcard
    simp at hcard
  obtain ⟨⟨i, hi⟩⟩ := (Nat.card_ne_zero.mp h0).1
  exact (hfree i hi).1 (h i)

/-- A cap (one incoming closed boundary and nothing else) is not an identity shape. -/
theorem not_isIdentityShape_cap (S : CappedOpenClosedSurface 1 0 0 0) : ¬ OpenClosedRiemannSurface.IsIdentityShape S := by
  simp [OpenClosedRiemannSurface.IsIdentityShape]

/-- A closed `1 → 1` identity shape is an annulus: it has exactly two boundary circles. -/
theorem holes_eq_two_of_isIdentityShape (S : CappedOpenClosedSurface 1 1 0 0)
    (h : OpenClosedRiemannSurface.IsIdentityShape S) : S.holes = 2 := by
  obtain ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ := h
  · exact h
  · simp at h

end CappedOpenClosedSurface

namespace CappedDBraneSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- Elements of `Diff⁺(S¹)` preserve orientation: they have a strictly increasing lift. -/
theorem _root_.CircleDiffeoPlus.exists_strictMono_lift (f : CircleDiffeoPlus) :
    ∃ F : ℝ → ℝ, StrictMono F ∧ ∀ t, f.1 (Circle.exp t) = Circle.exp (F t) := by
  obtain ⟨F, -, hF', hF⟩ := f.2.1
  exact ⟨F, strictMono_of_deriv_pos hF', hF⟩

/-- Orientation: the inversion `z ↦ z⁻¹` of the circle runs around it backwards, so it has no
lift with positive derivative and is no element of `Diff⁺(S¹)`. -/
theorem _root_.Circle.not_hasPositiveLift_inv :
    ¬ Circle.HasPositiveLift fun z : Circle => z⁻¹ := by
  rintro ⟨F, hF, hF', h⟩
  have hG : ∀ t, ∃ m : ℤ, F t + t = m * (2 * Real.pi) := by
    intro t
    have h1 : Circle.exp (-t) = Circle.exp (F t) := by
      rw [Circle.exp_neg]
      exact h t
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨-m, by push_cast; linarith⟩
  have hmono : StrictMono F := strictMono_of_deriv_pos hF'
  obtain ⟨m0, h0⟩ := hG 0
  obtain ⟨m1, h1⟩ := hG 1
  have hlt : F 0 < F 1 := hmono zero_lt_one
  have hm : m0 < m1 := by
    have h2 : (m0 : ℝ) * (2 * Real.pi) < m1 * (2 * Real.pi) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right h2 (by positivity)
  have hm' : (m0 : ℝ) + 1 ≤ m1 := by exact_mod_cast hm
  have hmem : (m0 : ℝ) * (2 * Real.pi) + Real.pi ∈ Icc (F 0 + 0) (F 1 + 1) := by
    rw [h0, h1]
    constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one
    ((hF.continuous.add continuous_id).continuousOn) hmem
  obtain ⟨m, hmt⟩ := hG t
  have h3 : (m : ℝ) * (2 * Real.pi) = m0 * (2 * Real.pi) + Real.pi := by
    rw [← hmt]
    exact ht
  have h4 : (2 * (m - m0) : ℝ) = 1 := by
    have hpi := Real.pi_pos
    have h5 : (2 * (m - m0) - 1 : ℝ) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · linarith
    · exact absurd h6 hpi.ne'
  have h7 : (2 * (m - m0) : ℤ) = 1 := by exact_mod_cast h4
  omega

end CappedDBraneSurface

/-! ### Identity shapes on the Riemann sphere

The two kinds of identity shape of the source, built in the Riemann sphere: the annulus left by
the unit discs around `0` and `3`, with one incoming and one outgoing closed boundary, and the
disc left by the unit disc around `6`, with one incoming and one outgoing open boundary on its
circle.  Next to them are surfaces with the same closed or open boundaries that are no identity
shapes, because they have further boundary circles.  An identity shape is connected and planar
and has no component of the free kind; a closed one has no free boundary at all, an open one has
some.
-/

namespace CappedOpenClosedSurface

open SphereFourDiscs

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

/-- The annulus: the Riemann sphere minus the open unit discs around `0` and `3`.  The circle
around `0` is an incoming closed boundary and the circle around `3` an outgoing one. -/
def annulus : CappedOpenClosedSurface 1 1 0 0 where
  carrier := OnePoint ℂ
  holes := 2
  coords := twoDiscs
  closed := ⟨Sum.elim (fun _ => 0) fun _ => 1, by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
    · exact absurd (show (1 : Fin 2) = 0 from h) (by decide)
    · exact congrArg Sum.inr (Subsingleton.elim a b)⟩
  openHole o := isEmptyElim o
  openStart _ := 1
  openLength _ := Real.pi
  openLength_mem _ := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  openHole_not_mem o := isEmptyElim o
  disjoint_open o := isEmptyElim o
  standing x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, Or.inl ⟨0, rfl⟩⟩

/-- The disc: the Riemann sphere minus the open unit disc around `6`.  In the parameter `ζ` of
its circle the incoming open boundary runs from `1` to `i` and the outgoing one from `-i` to
`-1`; the two quarter circles between them are free. -/
def strip : CappedOpenClosedSurface 0 0 1 1 where
  carrier := OnePoint ℂ
  holes := 1
  coords := oneDisc
  closed := Function.Embedding.ofIsEmpty
  openHole _ := 0
  openStart := quarterStart
  openLength _ := Real.pi / 2
  openLength_mem _ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  openHole_not_mem _ := fun ⟨c, _⟩ => isEmptyElim c
  disjoint_open := by
    rintro (o | o) (o' | o') hne _ t ht t' ht'
    · exact absurd (congrArg Sum.inl (Subsingleton.elim o o')) hne
    · exact quarterPoint_inl_ne_quarterPoint_inr ht ht' o o'
    · exact (quarterPoint_inl_ne_quarterPoint_inr ht' ht o' o).symm
    · exact absurd (congrArg Sum.inr (Subsingleton.elim o o')) hne
  standing x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,
      Or.inr ⟨Circle.exp (3 * Real.pi / 4), fun ⟨c, _⟩ => isEmptyElim c, fun o t ht _ =>
        quarterPoint_ne_exp (Or.inr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) o
          ht⟩⟩

/-- The sphere minus four discs with one incoming and one outgoing closed boundary and two free
circles. -/
def annulusTwoFree : CappedOpenClosedSurface 1 1 0 0 where
  carrier := OnePoint ℂ
  holes := 4
  coords := fourDiscs
  closed := closedTwo
  openHole o := isEmptyElim o
  openStart _ := 1
  openLength _ := Real.pi
  openLength_mem _ := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  openHole_not_mem o := isEmptyElim o
  disjoint_open o := isEmptyElim o
  standing x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, Or.inl ⟨0, rfl⟩⟩

/-- The sphere minus the discs around `0` and `3`, with one incoming and one outgoing open
boundary on the circle around `0` and the circle around `3` free. -/
def stripOneFree : CappedOpenClosedSurface 0 0 1 1 where
  carrier := OnePoint ℂ
  holes := 2
  coords := twoDiscs
  closed := Function.Embedding.ofIsEmpty
  openHole _ := 0
  openStart := quarterStart
  openLength _ := Real.pi / 2
  openLength_mem _ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  openHole_not_mem _ := fun ⟨c, _⟩ => isEmptyElim c
  disjoint_open := by
    rintro (o | o) (o' | o') hne _ t ht t' ht'
    · exact absurd (congrArg Sum.inl (Subsingleton.elim o o')) hne
    · exact quarterPoint_inl_ne_quarterPoint_inr ht ht' o o'
    · exact (quarterPoint_inl_ne_quarterPoint_inr ht' ht o' o).symm
    · exact absurd (congrArg Sum.inr (Subsingleton.elim o o')) hne
  standing x :=
    ⟨1, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,
      Or.inr ⟨1, fun ⟨c, _⟩ => isEmptyElim c, fun _ _ _ h => absurd h (by decide)⟩⟩

/-- The two boundary circles of the annulus are the unit circles around `0` (incoming) and around
`3` (outgoing), parametrised by `ζ ↦ ζ⁻¹` and `ζ ↦ 3 + ζ⁻¹`. -/
theorem annulus_boundaryParam (ζ : Circle) :
    annulus.coords.boundaryParam (annulus.closed (Sum.inl 0)) ζ =
        (((ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) ∧
      annulus.coords.boundaryParam (annulus.closed (Sum.inr 0)) ζ =
        ((3 + (ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) :=
  twoDiscs_boundaryParam ζ

/-- The open boundaries of the disc lie on the unit circle around `6`: the incoming one is
`t ↦ 6 + e^{-iπt/2}`, from `7` to `6 - i`, and the outgoing one is `t ↦ 6 + e^{iπ(1+t)/2}`, from
`6 + i` to `5`. -/
theorem strip_arcParam (t : ℝ) :
    strip.arcParam (Sum.inl 0) t =
        ((6 + (Circle.exp (-(Real.pi / 2 * t)) : ℂ) : ℂ) : OnePoint ℂ) ∧
      strip.arcParam (Sum.inr 0) t =
        ((6 + (Circle.exp (Real.pi / 2 + Real.pi / 2 * t) : ℂ) : ℂ) : OnePoint ℂ) := by
  have key : ∀ o : Fin 1 ⊕ Fin 1, strip.arcParam o t =
      ((6 + (Circle.exp (-quarterAngle o t) : ℂ) : ℂ) : OnePoint ℂ) := fun o => by
    refine (oneDisc_boundaryParam 0 _).trans ?_
    show ((6 + ((quarterPoint o t : Circle) : ℂ)⁻¹ : ℂ) : OnePoint ℂ) = _
    rw [quarterPoint_eq_exp, ← Circle.coe_inv, ← Circle.exp_neg]
  refine ⟨key (Sum.inl 0), (key (Sum.inr 0)).trans ?_⟩
  show ((6 + (Circle.exp (-(-(Real.pi / 2) - Real.pi / 2 * t)) : ℂ) : ℂ) : OnePoint ℂ) = _
  rw [neg_sub, sub_neg_eq_add, add_comm (Real.pi / 2 * t)]

/-- The annulus with one incoming and one outgoing closed boundary is an identity shape. -/
theorem isIdentityShape_annulus : OpenClosedRiemannSurface.IsIdentityShape annulus :=
  ⟨Canon.Models.RiemannSphereOnePoint.hasGenus_sphere, Or.inl ⟨rfl, rfl⟩⟩

/-- The disc with one incoming and one outgoing open boundary is an identity shape. -/
theorem isIdentityShape_strip : OpenClosedRiemannSurface.IsIdentityShape strip :=
  ⟨Canon.Models.RiemannSphereOnePoint.hasGenus_sphere, Or.inr ⟨rfl, rfl⟩⟩

/-- A sphere with four holes is no identity shape, although its closed boundaries are those of
an annulus: it has two further boundary circles. -/
theorem not_isIdentityShape_annulusTwoFree : ¬ OpenClosedRiemannSurface.IsIdentityShape annulusTwoFree := by
  rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- An annulus with one incoming and one outgoing open boundary on one of its circles is no
identity shape: it is not a disc. -/
theorem not_isIdentityShape_stripOneFree : ¬ OpenClosedRiemannSurface.IsIdentityShape stripOneFree := by
  rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In a closed identity shape both boundary circles are closed boundaries. -/
theorem _root_.OpenClosedRiemannSurface.IsIdentityShape.surjective_closed {S : CappedOpenClosedSurface 1 1 0 0}
    (h : OpenClosedRiemannSurface.IsIdentityShape S) : Function.Surjective S.closed := by
  obtain ⟨-, ⟨-, h2⟩ | ⟨habs, -⟩⟩ := h
  · have hcard : Fintype.card (Fin S.holes) ≤ Fintype.card (Fin 1 ⊕ Fin 1) := by
      rw [Fintype.card_fin, h2, Fintype.card_sum, Fintype.card_fin]
    exact (Function.Injective.bijective_of_nat_card_le S.closed.injective
      (by simpa [Nat.card_eq_fintype_card] using hcard)).2
  · exact absurd habs (by decide)

/-- A closed identity shape has no free boundary: its boundary is the two closed circles. -/
theorem _root_.OpenClosedRiemannSurface.IsIdentityShape.freeBoundary_eq_empty {S : CappedOpenClosedSurface 1 1 0 0}
    (h : OpenClosedRiemannSurface.IsIdentityShape S) : S.freeBoundary = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨i, ζ, ⟨hi, -⟩, -⟩
  exact hi (h.surjective_closed i)

/-- An open identity shape has one boundary circle, which carries both open boundaries. -/
theorem _root_.OpenClosedRiemannSurface.IsIdentityShape.openHole_eq {S : CappedOpenClosedSurface 0 0 1 1}
    (h : OpenClosedRiemannSurface.IsIdentityShape S) (o o' : Fin 1 ⊕ Fin 1) : S.openHole o = S.openHole o' := by
  obtain ⟨-, ⟨habs, -⟩ | ⟨-, h1⟩⟩ := h
  · exact absurd habs (by decide)
  · have : Subsingleton (Fin S.holes) := by rw [h1]; infer_instance
    exact Subsingleton.elim _ _

/-- An open identity shape has free boundary. -/
theorem _root_.OpenClosedRiemannSurface.IsIdentityShape.freeBoundary_nonempty {S : CappedOpenClosedSurface 0 0 1 1}
    (_h : OpenClosedRiemannSurface.IsIdentityShape S) : S.freeBoundary.Nonempty := by
  obtain ⟨i, -, ⟨c, -⟩ | ⟨ζ, hi, hζ⟩⟩ := S.standing (S.coords.point (S.openHole (Sum.inl 0)))
  · exact isEmptyElim c
  · exact ⟨_, i, ζ, ⟨hi, fun o t ht ho => hζ o t ht ho⟩, rfl⟩

/-- An identity shape is connected. -/
theorem _root_.OpenClosedRiemannSurface.IsIdentityShape.connectedComponent_eq {cIn cOut oIn oOut : ℕ}
    {S : CappedOpenClosedSurface cIn cOut oIn oOut} (h : OpenClosedRiemannSurface.IsIdentityShape S) (x y : S.carrier) :
    connectedComponent x = connectedComponent y := by
  have key : ∃ i, ∀ z : S.carrier, S.coords.point i ∈ connectedComponent z := by
    obtain ⟨hg, ⟨ht, h2⟩ | ⟨ht, h1⟩⟩ := h
    · simp only [Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
      have hs : Function.Surjective S.closed :=
        OpenClosedRiemannSurface.IsIdentityShape.surjective_closed ⟨hg, Or.inl ⟨rfl, h2⟩⟩
      refine ⟨S.closed (Sum.inl 0), fun z => ?_⟩
      obtain ⟨i, hi, ⟨c, rfl⟩ | ⟨ζ, hni, -⟩⟩ := S.standing z
      · rwa [Subsingleton.elim c 0] at hi
      · exact absurd (hs i) hni
    · have : Subsingleton (Fin S.holes) := by rw [h1]; infer_instance
      have i0 : Fin S.holes := ⟨0, by rw [h1]; exact Nat.one_pos⟩
      refine ⟨i0, fun z => ?_⟩
      obtain ⟨i, hi, -⟩ := S.standing z
      rwa [Subsingleton.elim i i0] at hi
  obtain ⟨i, hi⟩ := key
  exact (_root_.connectedComponent_eq (hi x)).trans (_root_.connectedComponent_eq (hi y)).symm

/-- An identity shape has no component of the free kind, a disc or an annulus with free boundary
only: the two substitutions of the source do not meet. -/
theorem _root_.OpenClosedRiemannSurface.IsIdentityShape.degenerateLocus_eq_empty {cIn cOut oIn oOut : ℕ}
    {S : CappedOpenClosedSurface cIn cOut oIn oOut} (h : OpenClosedRiemannSurface.IsIdentityShape S) :
    S.degenerateLocus = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨-, hcard, hfree⟩
  have h0 : Nat.card {i // S.coords.point i ∈ connectedComponent x} ≠ 0 := by
    intro h0
    rw [h0] at hcard
    simp at hcard
  obtain ⟨⟨i, hi⟩⟩ := (Nat.card_ne_zero.mp h0).1
  obtain ⟨hg, ⟨ht, h2⟩ | ⟨ht, h1⟩⟩ := h
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
    exact (hfree i hi).1 (OpenClosedRiemannSurface.IsIdentityShape.surjective_closed ⟨hg, Or.inl ⟨rfl, h2⟩⟩ i)
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
    have : Subsingleton (Fin S.holes) := by rw [h1]; infer_instance
    exact (hfree i hi).2 (Sum.inl 0) (Subsingleton.elim _ _)

/-- A surface of genus `0` is planar: it embeds in the Riemann sphere, since the polygon model of
genus `0` is the sphere. -/
theorem _root_.Surface.HasGenus.exists_isEmbedding_sphere {X : Type*} [TopologicalSpace X]
    (h : Surface.HasGenus X 0) : ∃ f : X → OnePoint ℂ, IsEmbedding f := by
  obtain ⟨⟨g, n, hole, h1, h2⟩, rfl, ⟨e⟩⟩ := h
  exact ⟨fun x => Canon.Models.RiemannSphereOnePoint.surfaceZeroHomeomorph (e x).1,
    Canon.Models.RiemannSphereOnePoint.surfaceZeroHomeomorph.isEmbedding.comp
      (IsEmbedding.subtypeVal.comp e.isEmbedding)⟩

/-- The genus clause at work: a surface of identity shape is planar, its closed surface embeds
in the Riemann sphere. -/
theorem _root_.OpenClosedRiemannSurface.IsIdentityShape.exists_isEmbedding {cIn cOut oIn oOut : ℕ}
    {S : CappedOpenClosedSurface cIn cOut oIn oOut} (h : OpenClosedRiemannSurface.IsIdentityShape S) :
    ∃ f : S.carrier → OnePoint ℂ, IsEmbedding f :=
  h.1.exists_isEmbedding_sphere

/-- The genus clause of the free kind at work: a component of the free kind is planar, it embeds
in the Riemann sphere. -/
theorem exists_isEmbedding_of_mem_degenerateLocus {cIn cOut oIn oOut : ℕ}
    (S : CappedOpenClosedSurface cIn cOut oIn oOut) {x : S.carrier}
    (hx : x ∈ S.degenerateLocus) :
    ∃ f : connectedComponent x → OnePoint ℂ, IsEmbedding f :=
  hx.1.exists_isEmbedding_sphere

/-! ### A component of the free kind beside another component

The components of the free kind are found one by one: in a surface with two components, a cap
with a closed boundary and an annulus with free boundary alone, the locus of the free kind is
the annulus.
-/

/-- A cap beside a free annulus: two copies of the Riemann sphere, the first minus the unit
discs around `0` and `3`, the second minus two of the four unit discs.  The circle around `0`
of the first copy is an incoming closed boundary; the other three circles are free. -/
def capBesideFree (e : Fin 2 ↪ Fin 4) : CappedOpenClosedSurface 1 0 0 0 where
  carrier := OnePoint ℂ ⊕ OnePoint ℂ
  holes := 2 + 2
  coords := twoDiscs.sum (fourDiscs.comapEmbedding e)
  closed := ⟨Sum.elim (fun _ => 0) fun c => c.elim0, by
    rintro (a | a) (b | b) _
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact b.elim0
    · exact a.elim0
    · exact a.elim0⟩
  openHole o := isEmptyElim o
  openStart _ := 1
  openLength _ := Real.pi
  openLength_mem _ := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  openHole_not_mem o := isEmptyElim o
  disjoint_open o := isEmptyElim o
  standing x := by
    rcases x with x | x
    · refine ⟨0, ?_, Or.inl ⟨0, rfl⟩⟩
      rw [connectedComponent_inl]
      exact (BoundaryCoordinates.sum_point_mem_range_inl_iff _ _ _).2 (by decide)
    · refine ⟨2, ?_, Or.inr ⟨1, ?_, fun o => isEmptyElim o⟩⟩
      · rw [connectedComponent_inr]
        exact (BoundaryCoordinates.sum_point_mem_range_inr_iff _ _ _).2 (by decide)
      · rintro ⟨c | c, hc⟩
        · exact absurd (show (0 : Fin (2 + 2)) = 2 from hc) (by decide)
        · exact c.elim0

/-- The collapsed locus is found component by component: beside the cap, which has a closed
boundary and is kept, the free annulus is collapsed, so the collapsed locus of `capBesideFree`
is its second sphere. -/
theorem degenerateLocus_capBesideFree (e : Fin 2 ↪ Fin 4) :
    (capBesideFree e).degenerateLocus = range Sum.inr := by
  ext x
  rcases x with x | x
  · refine iff_of_false (fun hx => ?_) fun ⟨y, hy⟩ => Sum.inr_ne_inl hy
    have h0 : (twoDiscs.sum (fourDiscs.comapEmbedding e)).point (0 : Fin (2 + 2)) ∈
        connectedComponent (Sum.inl x : OnePoint ℂ ⊕ OnePoint ℂ) := by
      rw [connectedComponent_inl]
      exact (BoundaryCoordinates.sum_point_mem_range_inl_iff _ _ _).2 (by decide)
    exact (hx.2.2 (0 : Fin (2 + 2)) h0).1 ⟨Sum.inl 0, rfl⟩
  · have hcc : connectedComponent (Sum.inr x : OnePoint ℂ ⊕ OnePoint ℂ) = range Sum.inr :=
      connectedComponent_inr x
    have hiff : ∀ i : Fin (2 + 2), (twoDiscs.sum (fourDiscs.comapEmbedding e)).point i ∈
        connectedComponent (Sum.inr x : OnePoint ℂ ⊕ OnePoint ℂ) ↔ 2 ≤ (i : ℕ) := fun i => by
      rw [hcc]
      exact BoundaryCoordinates.sum_point_mem_range_inr_iff _ _ i
    refine iff_of_true ⟨?_, Or.inr ?_, fun i hi => ⟨?_, fun o => isEmptyElim o⟩⟩
      (mem_range_self x)
    · exact Canon.Models.RiemannSphereOnePoint.hasGenus_zero_of_homeomorph
        ((Homeomorph.setCongr hcc).trans (IsEmbedding.inr.toHomeomorph).symm)
    · refine (Nat.card_congr (Equiv.subtypeEquivRight hiff)).trans ?_
      rw [Nat.card_eq_fintype_card]
      rfl
    · rintro ⟨c | c, hc⟩
      · have hi0 : i = (0 : Fin (2 + 2)) := hc.symm
        have h2 := (hiff i).1 hi
        rw [hi0] at h2
        exact absurd h2 (by decide)
      · exact c.elim0

end CappedOpenClosedSurface
