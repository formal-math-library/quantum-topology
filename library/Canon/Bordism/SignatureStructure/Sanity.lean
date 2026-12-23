/-
Tests for signature structures on bordisms of dimensions one, two and three.
-/
import Canon.Bordism.SignatureStructure
import Canon.Bordism.ComponentwiseStructure
import Canon.Bordism.Signature.Sanity

/-!
# Tests for `Canon.Bordism.SignatureStructure`

1-manifolds: the signature structures on a closed oriented 1-manifold are exactly its bounding
surfaces; the disc is a structure on the circle, the annulus is one on two circles, and a torus
is one on the empty 1-manifold; the boundary of the bounding surface is a copy of the
1-manifold, oriented with the outward normal first, so a surface with boundary points is no
structure on the empty 1-manifold and a closed surface is none on a 1-manifold with points.

Surfaces: the solid torus is a structure on a torus, and a 3-torus is one on the empty surface;
the bounding 3-manifold of a structure on a surface `S` bounds the closed surface made of `S`
and of the bounding surfaces of its two ends, which is covered by these three pieces, included
injectively, and is the surface `S` glued to them; for the cylinder over the circle between
two discs it is the sphere made of two discs.

3-dimensional bordisms: `S¹ × (S¹ × D²)` is a structure on a 3-torus, and a 4-torus is one on
the empty 3-manifold; it is also a structure on a connected bordism with boundary from the empty
surface to the torus bounded by the solid torus, whose closed-up 3-manifold is the 3-torus made
of the bordism and the solid torus.  The bounding 4-manifold of a structure on a bordism `X`
bounds a closed 3-manifold covered by `X`, the bounding 3-manifolds of its two surfaces and the
cylinders over the bounding surfaces of its ends, included injectively, the bounding 3-manifold
of the target with its orientation reversed; it is `X` itself when these have no points.

Componentwise signature structures are the signature structures whose bounding manifold has
one connected component for each component of what it bounds.
-/

noncomputable section

namespace BordismB.SignatureStructureSanity

open scoped Manifold ContDiff Topology
open Set Function BordismB.SignatureSanity
open ClosedOrientedManifold (empty)

/-! ### 1-manifolds -/

section Curve

/-- Every compact oriented surface with boundary `Y` is a signature structure on the closed
oriented 1-manifold `Y`, and a signature structure on `Y` is determined by its surface: the
signature structures on `Y` are exactly the bounding surfaces of `Y`. -/
theorem existsUnique_structureOn_curve (Y : ClosedOrientedManifold 1)
    (F : BordismB (empty 1) Y) :
    ∃! s : Sig.StructureOn (.curve Y),
      (⟨s.1.manifold, s.1.bounding⟩ : Σ Y, BordismB (empty 1) Y) = ⟨Y, F⟩ := by
  refine ⟨⟨⟨Y, F⟩, rfl⟩, rfl, ?_⟩
  rintro ⟨⟨Y', F'⟩, hY⟩ h
  change Y' = Y at hY
  subst hY
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  rfl

/-- The disc is a signature structure on the circle. -/
theorem exists_structureOn_circle :
    ∃ s : Sig.StructureOn (.curve circle),
      (⟨s.1.manifold, s.1.bounding⟩ : Σ Y, BordismB (empty 1) Y) = ⟨circle, disc⟩ :=
  (existsUnique_structureOn_curve circle disc).exists

/-- The annulus is a signature structure on two circles, one bounding surface for both of them:
it is not a componentwise bounding surface. -/
theorem exists_structureOn_annulus :
    ∃ s : Sig.StructureOn (.curve (circle.sum circle.reverse)),
      (⟨s.1.manifold, s.1.bounding⟩ : Σ Y, BordismB (empty 1) Y) =
          ⟨circle.sum circle.reverse, bendIn (cylinder circle)⟩ ∧
        ¬ IsComponentwise s.1.bounding.outEnd :=
  ⟨⟨⟨_, bendIn (cylinder circle)⟩, rfl⟩, rfl, not_isComponentwise_bendIn_cylinder_circle⟩

/-- A closed surface with points is a signature structure on the empty 1-manifold: the torus
`S¹ × S¹` is one. -/
theorem exists_structureOn_empty_torus :
    ∃ s : Sig.StructureOn (.curve (empty 1)),
      Nonempty (s.1.bounding.carrier ≃ₜ Circle × Circle) :=
  ⟨⟨⟨_, torusHom.bordism⟩, rfl⟩, torusHom_spec.1⟩

/-- The boundary of the bounding surface of a signature structure on `Y` is a copy of `Y`: the
inclusion of `Y` is a homeomorphism onto the boundary of the surface. -/
theorem exists_homeomorph_boundary_curve (Y : ClosedOrientedManifold 1)
    (s : Sig.StructureOn (.curve Y)) :
    ∃ e : s.1.manifold.carrier ≃ₜ (𝓡∂ (1 + 1)).boundary s.1.bounding.carrier,
      ∀ y, (e y : s.1.bounding.carrier) = s.1.bounding.outEnd y :=
  ⟨(Homeomorph.emptySum s.1.manifold.carrier (empty 1).carrier).symm.trans
    s.1.bounding.boundaryHomeomorph, fun _ => rfl⟩

/-- The bounding surface of a signature structure on the empty 1-manifold has no boundary
points: a surface with boundary points, such as the disc, is no signature structure on it. -/
theorem boundary_eq_empty_curve (s : Sig.StructureOn (.curve (empty 1))) :
    (𝓡∂ (1 + 1)).boundary s.1.bounding.carrier = ∅ := by
  obtain ⟨A, hA⟩ := s
  have : IsEmpty A.manifold.carrier := hA ▸ (inferInstance : IsEmpty (empty 1).carrier)
  rw [← A.bounding.range_boundaryMap]
  exact range_eq_empty _

/-- The bounding surface of a signature structure on a 1-manifold with a point has a boundary
point: a closed surface is no signature structure on the circle. -/
theorem nonempty_boundary_curve (Y : ClosedOrientedManifold 1) [Nonempty Y.carrier]
    (s : Sig.StructureOn (.curve Y)) :
    ((𝓡∂ (1 + 1)).boundary s.1.bounding.carrier).Nonempty := by
  obtain ⟨A, rfl⟩ := s
  obtain ⟨y⟩ := ‹Nonempty A.manifold.carrier›
  exact ⟨A.bounding.boundaryMap (.inr y), A.bounding.range_boundaryMap ▸ mem_range_self _⟩

/-- The boundary of the bounding surface of a signature structure on `Y`, oriented with the
outward normal first, is `Y`: the collar of the boundary reverses the product orientation of
`[0, ∞) × Y`, and it does not preserve it when `Y` has a point. -/
theorem reverses_outCollar_curve (Y : ClosedOrientedManifold 1)
    (s : Sig.StructureOn (.curve Y)) :
    (BordismB.halfLine.prod s.1.manifold.orientation).Reverses s.1.bounding.orientation
        s.1.bounding.outCollar ∧
      (Nonempty Y.carrier → ¬ (BordismB.halfLine.prod s.1.manifold.orientation).Preserves
        s.1.bounding.orientation s.1.bounding.outCollar) := by
  obtain ⟨A, rfl⟩ := s
  refine ⟨A.bounding.reverses_outCollar, fun ⟨y⟩ h => ?_⟩
  exact (h (Manifold.halfLineMk 0, y)).not_neg
    (A.bounding.reverses_outCollar (Manifold.halfLineMk 0, y))

/-- A closed oriented 1-manifold with a componentwise bounding surface is a 1-manifold with a
bounding surface. -/
def ofObj (A : CSig.Obj) : Sig.Obj :=
  ⟨A.manifold, A.bounding⟩

/-- The componentwise signature structures on a closed oriented 1-manifold are the signature
structures on it whose bounding surface is componentwise: a signature structure comes from a
componentwise one exactly when every connected component of its surface contains exactly one
component of the 1-manifold. -/
theorem exists_componentwise_curve_iff (Y : ClosedOrientedManifold 1)
    (s : Sig.StructureOn (.curve Y)) :
    (∃ c : CSig.StructureOn (.curve Y), ofObj c.1 = s.1) ↔
      IsComponentwise s.1.bounding.outEnd := by
  constructor
  · rintro ⟨c, h⟩
    rw [← h]
    exact c.1.componentwise
  · intro h
    obtain ⟨A, rfl⟩ := s
    exact ⟨⟨⟨A.manifold, A.bounding, h⟩, rfl⟩, rfl⟩

end Curve

/-! ### Surfaces -/

section Surface

variable {A B : Sig.Obj}

/-- A surface with a componentwise bounding 3-manifold is a surface with a bounding
3-manifold. -/
def ofHom {A B : CSig.Obj} (f : CSig.Hom A B) : Sig.Hom (ofObj A) (ofObj B) where
  bordism := f.bordism
  closed := f.closed
  inclIn := f.inclIn
  inclBordism := f.inclBordism
  inclOut := f.inclOut
  isClosedUp := f.isClosedUp
  bounding := f.bounding

/-- The solid torus `S¹ × D²` is a signature structure on a torus `S¹ × S¹`, taken as a surface
between empty 1-manifolds. -/
theorem exists_structureOn_torus :
    ∃ (A B : Sig.Obj) (S : BordismB A.manifold B.manifold) (s : Sig.StructureOn (.surface S)),
      Nonempty (S.carrier ≃ₜ Circle × Circle) ∧
        Nonempty (s.1.bounding.carrier ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) :=
  ⟨ofObj emptyObj, ofObj emptyObj, torusHom.bordism, ⟨ofHom torusHom, rfl⟩, torusHom_spec.1,
    torusHom_spec.2.2⟩

/-- A closed 3-manifold with points is a signature structure on the empty surface between
empty 1-manifolds with empty bounding surfaces: the 3-torus `S¹ × (S¹ × S¹)` is one. -/
theorem exists_structureOn_empty_threeTorus :
    ∃ (A B : Sig.Obj) (S : BordismB A.manifold B.manifold) (s : Sig.StructureOn (.surface S)),
      IsEmpty A.bounding.carrier ∧ IsEmpty B.bounding.carrier ∧ IsEmpty S.carrier ∧
        Nonempty (s.1.bounding.carrier ≃ₜ Circle × (Circle × Circle)) :=
  ⟨ofObj emptyObj, ofObj emptyObj, emptyHom.bordism,
    ⟨{ ofHom emptyHom with
        bounding := TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1)) emptyHom.closed
          SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation }, rfl⟩,
    inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty),
    inferInstanceAs (IsEmpty Empty), threeTorusTwoHom_spec.1⟩

/-- The closed surface of a signature structure on a surface `S` is the surface closed up by
the bounding surfaces of its two ends: it is covered by `S` and these two surfaces, and it is
the surface `S` glued to the bounding surface of its source and to the reversed bounding
surface of its target. -/
theorem closed_equiv_glue_surface (S : BordismB A.manifold B.manifold)
    (s : Sig.StructureOn (.surface S)) :
    range s.1.inclIn ∪ range s.1.inclBordism ∪ range s.1.inclOut = univ ∧
      s.1.closed.Equiv (glue (glue A.bounding S) B.bounding.reverse) := by
  obtain ⟨f, rfl⟩ := s
  exact ⟨range_union_of_isClosedUpSurface f.isClosedUp,
    equiv_of_isClosedUpSurface f.isClosedUp (isClosedUpSurface_glue _ _ _)⟩

/-- The surface and the bounding surfaces of its two ends are included injectively in the
closed surface of a signature structure. -/
theorem injective_incl_surface (S : BordismB A.manifold B.manifold)
    (s : Sig.StructureOn (.surface S)) :
    Injective s.1.inclIn ∧ Injective s.1.inclBordism ∧ Injective s.1.inclOut :=
  injective_of_isClosedUpSurface s.1.isClosedUp

/-- For the disc as the bounding surface of the circle, the closed surface of a signature
structure on the cylinder over the circle is the sphere made of two discs. -/
theorem closed_equiv_glue_disc
    (s : Sig.StructureOn (.surface (A := ⟨circle, disc⟩) (B := ⟨circle, disc⟩)
      (cylinder circle))) :
    s.1.closed.Equiv (glue disc disc.reverse) := by
  obtain ⟨⟨S, C, iIn, iS, iOut, h, V⟩, hS⟩ := s
  change S = cylinder circle at hS
  subst hS
  exact equiv_glue_disc_of_isClosedUpSurface h

/-- The bounding 3-manifold of a signature structure on a surface is a bounding manifold of the
closed-up surface: a compact oriented 3-manifold with a collar of its boundary, which is the
closed-up surface when it is oriented with the outward normal first. -/
theorem exists_bounding_surface (S : BordismB A.manifold B.manifold)
    (s : Sig.StructureOn (.surface S)) :
    ∃ (W : Bounding (𝓡∂ (1 + 1)) s.1.closed.carrier s.1.closed.orientation)
      (h : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
        s.1.bounding.carrier),
      W.orientation.Preserves s.1.bounding.orientation h ∧
        ∀ p, h (W.collar p) = s.1.bounding.targetCollar p :=
  exists_bounding_of_twoBordism s.1.bounding

/-- The bounding 3-manifold of a signature structure on a surface with points has points: the
empty 3-manifold is no signature structure on the torus. -/
theorem nonempty_bounding_surface (S : BordismB A.manifold B.manifold) [Nonempty S.carrier]
    (s : Sig.StructureOn (.surface S)) : Nonempty s.1.bounding.carrier := by
  obtain ⟨f, rfl⟩ := s
  exact (‹Nonempty f.bordism.carrier›).map fun p =>
    f.bounding.targetCollar (Manifold.halfLineMk 0, f.inclBordism p)

/-- The componentwise signature structures on a surface are the signature structures on it
whose bounding 3-manifold is componentwise: a signature structure comes from a componentwise
one exactly when every connected component of its 3-manifold contains exactly one component of
the closed-up surface. -/
theorem exists_componentwise_surface_iff {A B : CSig.Obj} (S : BordismB A.manifold B.manifold)
    (s : Sig.StructureOn (.surface (A := ofObj A) (B := ofObj B) S)) :
    (∃ c : CSig.StructureOn (.surface S), ofHom c.1 = s.1) ↔
      IsComponentwise fun p : s.1.closed.carrier =>
        s.1.bounding.targetCollar (Manifold.halfLineMk 0, p) := by
  constructor
  · rintro ⟨c, h⟩
    rw [← h]
    exact c.1.componentwise
  · intro h
    obtain ⟨f, rfl⟩ := s
    exact ⟨⟨⟨f.bordism, f.closed, f.inclIn, f.inclBordism, f.inclOut, f.isClosedUp,
      f.bounding, h⟩, rfl⟩, rfl⟩

end Surface

/-! ### 3-dimensional bordisms -/

section Threefold

section ClosedUp

variable {A B : Sig.Obj} {f g : Sig.Hom A B} {X : TwoBordism f.bordism g.bordism}
  {C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
  {iS : f.bounding.carrier → C.carrier}
  {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
  {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
  {iT : g.bounding.carrier → C.carrier}

/-- The five pieces cover the closed-up 3-manifold. -/
theorem range_union_of_isClosedUp (h : Sig.IsClosedUpBordism X C iS iIn iX iOut iT) :
    range iS ∪ range iIn ∪ range iX ∪ range iOut ∪ range iT = univ := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
    rfl, rfl, rfl, rfl⟩ := h
  have hj : range j₁ ∪ range j₂ = univ := hP.2.2.1.2.2.1.1
  have hk : range k₁ ∪ range k₂ = univ := hQ.2.2.1.2.2.1.1
  have hl : range l₁ ∪ range l₂ = univ := hR.1.2.2.1.1
  have hn : range n ∪ range iT = univ := hC.2.2.1.1
  refine eq_univ_of_forall fun x => ?_
  rcases (hn ▸ mem_univ x : x ∈ range n ∪ range iT) with ⟨r, rfl⟩ | hx
  · rcases (hl ▸ mem_univ r : r ∈ range l₁ ∪ range l₂) with ⟨s, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨s, rfl⟩)))
    · rcases (hk ▸ mem_univ q : q ∈ range k₁ ∪ range k₂) with ⟨p, rfl⟩ | ⟨s, rfl⟩
      · rcases (hj ▸ mem_univ p : p ∈ range j₁ ∪ range j₂) with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, rfl⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨s, rfl⟩))
      · exact Or.inl (Or.inr ⟨s, rfl⟩)
  · exact Or.inr hx

/-- The five inclusions of the pieces of a closed-up 3-manifold are injective. -/
theorem injective_of_isClosedUp (h : Sig.IsClosedUpBordism X C iS iIn iX iOut iT) :
    Injective iS ∧ Injective iIn ∧ Injective iX ∧ Injective iOut ∧ Injective iT := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
    rfl, rfl, rfl, rfl⟩ := h
  have hj := hP.2.2.1.2.1
  have hk := hQ.2.2.1.2.1
  have hl := hR.1.2.1
  have hn := hC.2.1
  exact ⟨hn.1.comp hl.1, hn.1.comp (hl.2.comp (hk.1.comp hj.1)),
    hn.1.comp (hl.2.comp (hk.1.comp hj.2)), hn.1.comp (hl.2.comp hk.2), hn.2⟩

/-- If the four bounding manifolds of the boundary pieces have no points, the closed-up
3-manifold of a bordism `X` is `X` itself: the inclusion of `X` is a bijective local
diffeomorphism which preserves orientation. -/
theorem bijective_of_isClosedUp_of_isEmpty (h : Sig.IsClosedUpBordism X C iS iIn iX iOut iT)
    [IsEmpty A.bounding.carrier] [IsEmpty B.bounding.carrier] [IsEmpty f.bounding.carrier]
    [IsEmpty g.bounding.carrier] :
    Bijective iX ∧ ∀ p,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ iX p ∧
        X.orientation.PreservesAt C.orientation iX p := by
  have hcov := range_union_of_isClosedUp h
  have hinj := (injective_of_isClosedUp h).2.2.1
  have hA : IsEmpty (TwoBordism.cylinder A.bounding).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × A.bounding.carrier))
  have hB : IsEmpty (TwoBordism.cylinder B.bounding.reverse).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × B.bounding.carrier))
  have hA' : IsEmpty A.manifold.carrier :=
    ⟨fun x => isEmptyElim (A.bounding.outCollar (Manifold.halfLineMk 0, x))⟩
  have hB' : IsEmpty B.manifold.carrier :=
    ⟨fun x => isEmptyElim (B.bounding.outCollar (Manifold.halfLineMk 0, x))⟩
  have hf : IsEmpty f.closed.carrier :=
    ⟨fun x => isEmptyElim (f.bounding.targetCollar (Manifold.halfLineMk 0, x))⟩
  have hg : IsEmpty g.closed.carrier :=
    ⟨fun x => isEmptyElim (g.bounding.targetCollar (Manifold.halfLineMk 0, x))⟩
  have hcA := isEmpty_cylinder_carrier A.manifold
  have hcB := isEmpty_cylinder_carrier B.manifold
  refine ⟨⟨hinj, fun y => ?_⟩, fun p => ?_⟩
  · rcases (hcov ▸ mem_univ y : y ∈ range iS ∪ range iIn ∪ range iX ∪ range iOut ∪ range iT)
      with (((⟨q, -⟩ | ⟨q, -⟩) | hy) | ⟨q, -⟩) | ⟨q, -⟩
    · exact isEmptyElim q
    · exact isEmptyElim q
    · exact hy
    · exact isEmptyElim q
    · exact isEmptyElim q
  · obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
      rfl, rfl, rfl, rfl⟩ := h
    have h1 := hP.2.2.1.2.2.2.2.1 p (by rintro ⟨q, -, -⟩; exact isEmptyElim q.2)
    have h2 := hQ.2.2.1.2.2.2.1 (j₂ p) (by rintro ⟨q, -, -⟩; exact isEmptyElim q.2)
    have h3 := hR.1.2.2.2.2.1 (k₁ (j₂ p)) (by rintro ⟨q, -, -⟩; exact isEmptyElim q.2)
    have h4 := hC.2.2.2.1 (l₂ (k₁ (j₂ p))) (by rintro ⟨q, -, -⟩; exact isEmptyElim q.2)
    have h12 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
        (k₁ ∘ j₂) p ∧ X.orientation.PreservesAt Q.orientation (k₁ ∘ j₂) p :=
      ⟨h1.1.comp _ _ h2.1, h2.2.comp h1.2 (h2.1.mdifferentiableAt (by simp))
        (h1.1.mdifferentiableAt (by simp))⟩
    have h123 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
        (l₂ ∘ k₁ ∘ j₂) p ∧ X.orientation.PreservesAt R.orientation (l₂ ∘ k₁ ∘ j₂) p :=
      ⟨h12.1.comp _ _ h3.1, Manifold.Orientation.PreservesAt.comp (f := k₁ ∘ j₂) (x := p) h3.2
        h12.2 (h3.1.mdifferentiableAt (by simp)) (h12.1.mdifferentiableAt (by simp))⟩
    exact ⟨h123.1.comp _ _ h4.1, Manifold.Orientation.PreservesAt.comp (f := l₂ ∘ k₁ ∘ j₂)
      (x := p) h4.2 h123.2 (h4.1.mdifferentiableAt (by simp))
      (h123.1.mdifferentiableAt (by simp))⟩

end ClosedUp

/-- Between surfaces with componentwise bounding 3-manifolds, the closed-up 3-manifolds of a
bordism for the signature structures and for the componentwise signature structures are the
same. -/
theorem isClosedUpBordism_ofHom_iff {A B : CSig.Obj} {f g : CSig.Hom A B}
    (X : TwoBordism f.bordism g.bordism)
    (C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)))
    (iS : f.bounding.carrier → C.carrier)
    (iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier) (iX : X.carrier → C.carrier)
    (iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier)
    (iT : g.bounding.carrier → C.carrier) :
    Sig.IsClosedUpBordism (f := ofHom f) (g := ofHom g) X C iS iIn iX iOut iT ↔
      CSig.IsClosedUpBordism X C iS iIn iX iOut iT :=
  Iff.rfl

/-- A 3-dimensional bordism with a componentwise bounding 4-manifold is a 3-dimensional bordism
with a bounding 4-manifold. -/
def ofTwoHom {A B : CSig.Obj} {f g : CSig.Hom A B} (x : CSig.TwoHom f g) :
    Sig.TwoHom (ofHom f) (ofHom g) where
  bordism := x.bordism
  closed := x.closed
  inclSource := x.inclSource
  inclIn := x.inclIn
  inclBordism := x.inclBordism
  inclOut := x.inclOut
  inclTarget := x.inclTarget
  isClosedUp := x.isClosedUp
  bounding := x.bounding

variable {A B : Sig.Obj} {f g : Sig.Hom A B}

/-- The 4-manifold `S¹ × (S¹ × D²)` is a signature structure on a 3-torus `S¹ × (S¹ × S¹)`,
taken as a 3-dimensional bordism between empty surfaces. -/
theorem exists_structureOn_threeTorus :
    ∃ (A B : Sig.Obj) (f g : Sig.Hom A B) (X : TwoBordism f.bordism g.bordism)
      (s : Sig.StructureOn (.threefold X)),
      Nonempty (X.carrier ≃ₜ Circle × (Circle × Circle)) ∧
        Nonempty (s.1.bounding.carrier ≃ₜ
          Circle × (Circle × Metric.closedBall (0 : ℂ) 1)) :=
  ⟨ofObj emptyObj, ofObj emptyObj, ofHom emptyHom, ofHom emptyHom, threeTorusTwoHom.bordism,
    ⟨ofTwoHom threeTorusTwoHom, rfl⟩, threeTorusTwoHom_spec.1, threeTorusTwoHom_spec.2.2⟩

section ClosedBounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [IsEmpty P]
  (o : Manifold.Orientation I P) (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) Z] [IsManifold ((𝓡∂ 1).prod I) ∞ Z]
  [BoundarylessManifold ((𝓡∂ 1).prod I) Z] (oZ : Manifold.Orientation ((𝓡∂ 1).prod I) Z)

/-- A compact oriented manifold `Z` without boundary, as a bounding manifold of a manifold
without points. -/
def closedBounding : Bounding I P o where
  carrier := Z
  orientation := oZ
  collar := fun p => isEmptyElim p.2
  isLocalDiffeomorph_collar := fun p => isEmptyElim p.2
  injective_collar := fun p => isEmptyElim p.2
  reverses_collar := fun p => isEmptyElim p.2
  boundary_eq := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact (image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)).symm

end ClosedBounding

/-- A closed 4-manifold with points is a signature structure on the empty 3-dimensional bordism
between empty surfaces, whose boundary pieces have empty bounding manifolds: the 4-torus
`S¹ × (S¹ × (S¹ × S¹))` is one. -/
theorem exists_structureOn_empty_fourTorus :
    ∃ (A B : Sig.Obj) (f g : Sig.Hom A B) (X : TwoBordism f.bordism g.bordism)
      (s : Sig.StructureOn (.threefold X)),
      IsEmpty A.bounding.carrier ∧ IsEmpty B.bounding.carrier ∧ IsEmpty f.bounding.carrier ∧
        IsEmpty g.bounding.carrier ∧ IsEmpty X.carrier ∧
        Nonempty (s.1.bounding.carrier ≃ₜ Circle × (Circle × (Circle × Circle))) := by
  have e : SolidTorus.Core ≃ₜ Circle :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.symm
  have : IsEmpty emptyTwoHom.closed.carrier := inferInstanceAs (IsEmpty Empty)
  exact ⟨ofObj emptyObj, ofObj emptyObj, ofHom emptyHom, ofHom emptyHom, emptyTwoHom.bordism,
    ⟨{ ofTwoHom emptyTwoHom with
        bounding := closedBounding emptyTwoHom.closed.orientation
          (SolidTorus.Core × SolidTorus.ThreeTorus)
          (SolidTorus.coreOrientation.prod SolidTorus.threeTorusOrientation) }, rfl⟩,
    inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty),
    inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty),
    inferInstanceAs (IsEmpty Empty),
    ⟨e.prodCongr (e.prodCongr Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.symm)⟩⟩

/-- A signature structure on a 3-dimensional bordism with boundary.  The bordism `X` goes from
the empty surface to the torus `S¹ × S¹`, whose bounding 3-manifold is the solid torus
`S¹ × D²`; it is connected and its boundary has points.  Its closed-up 3-manifold, made of `X`
and of the solid torus, is the 3-torus `S¹ × (S¹ × S¹)`: the two pieces cover it and neither
does alone.  The 4-manifold `S¹ × (S¹ × D²)` is a signature structure on `X`. -/
theorem exists_structureOn_threefold_boundary :
    ∃ (A B : Sig.Obj) (f g : Sig.Hom A B) (X : TwoBordism f.bordism g.bordism)
      (s : Sig.StructureOn (.threefold X)),
      ConnectedSpace X.carrier ∧
        (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary X.carrier).Nonempty ∧
        Nonempty (g.closed.carrier ≃ₜ Circle × Circle) ∧
        Nonempty (g.bounding.carrier ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) ∧
        Nonempty (s.1.closed.carrier ≃ₜ Circle × (Circle × Circle)) ∧
        range s.1.inclBordism ∪ range s.1.inclTarget = univ ∧ ¬ Surjective s.1.inclBordism ∧
        ¬ Surjective s.1.inclTarget ∧
        Nonempty (s.1.bounding.carrier ≃ₜ Circle × (Circle × Metric.closedBall (0 : ℂ) 1)) := by
  obtain ⟨x, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_twoHom_emptyHom_torusHom
  have hT : Nonempty (torusHom.closed.carrier ≃ₜ Circle × Circle) := by
    rw [torusHom_spec.2.1]
    exact torusHom_spec.1
  exact ⟨ofObj emptyObj, ofObj emptyObj, ofHom emptyHom, ofHom torusHom, x.bordism,
    ⟨ofTwoHom x, rfl⟩, h₁, h₂, hT, torusHom_spec.2.2, h₃, h₄, h₅, h₆, h₇⟩

/-- In the closed 3-manifold of a signature structure on a 3-dimensional bordism, the bounding
3-manifold of the target surface carries the opposite orientation: off its boundary, its
inclusion is a local diffeomorphism which preserves orientation for the opposite of the
orientation of the bounding 3-manifold, so it reverses the orientation. -/
theorem reverses_inclTarget_threefold (X : TwoBordism f.bordism g.bordism)
    (s : Sig.StructureOn (.threefold X)) (b : g.bounding.carrier)
    (hb : b ∉ g.bounding.targetCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
        s.1.inclTarget b ∧
      (-g.bounding.orientation).PreservesAt s.1.closed.orientation s.1.inclTarget b ∧
      ¬ g.bounding.orientation.PreservesAt s.1.closed.orientation s.1.inclTarget b := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
    -, -, -, -⟩ := s.1.isClosedUp
  have h := hC.2.2.2.2.1 b hb
  exact ⟨h.1, h.2, fun h' => h'.not_neg h.2.of_neg_left⟩

/-- The closed 3-manifold of a signature structure on a 3-dimensional bordism `X` is covered by
`X`, the bounding 3-manifolds of its two surfaces and the cylinders over the bounding surfaces
of its two ends. -/
theorem range_union_threefold (X : TwoBordism f.bordism g.bordism)
    (s : Sig.StructureOn (.threefold X)) :
    range s.1.inclSource ∪ range s.1.inclIn ∪ range s.1.inclBordism ∪ range s.1.inclOut ∪
      range s.1.inclTarget = univ :=
  range_union_of_isClosedUp s.1.isClosedUp

/-- The bordism and the bounding manifolds of its boundary pieces are included injectively in
the closed 3-manifold of a signature structure. -/
theorem injective_incl_threefold (X : TwoBordism f.bordism g.bordism)
    (s : Sig.StructureOn (.threefold X)) :
    Injective s.1.inclSource ∧ Injective s.1.inclIn ∧ Injective s.1.inclBordism ∧
      Injective s.1.inclOut ∧ Injective s.1.inclTarget :=
  injective_of_isClosedUp s.1.isClosedUp

/-- If the bounding manifolds of the boundary pieces have no points, the closed 3-manifold of a
signature structure on a bordism `X` is `X` itself: the inclusion of `X` is a bijective local
diffeomorphism which preserves orientation. -/
theorem bijective_inclBordism_threefold [IsEmpty A.bounding.carrier]
    [IsEmpty B.bounding.carrier] [IsEmpty f.bounding.carrier] [IsEmpty g.bounding.carrier]
    (X : TwoBordism f.bordism g.bordism) (s : Sig.StructureOn (.threefold X)) :
    Bijective s.1.inclBordism ∧ ∀ p,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
          s.1.inclBordism p ∧
        s.1.bordism.orientation.PreservesAt s.1.closed.orientation s.1.inclBordism p :=
  bijective_of_isClosedUp_of_isEmpty s.1.isClosedUp

/-- The boundary of the bounding 4-manifold of a signature structure on a 3-dimensional bordism
is a copy of the closed-up 3-manifold: the closed-up 3-manifold is embedded as a closed subset,
and its image is the boundary of the 4-manifold. -/
theorem isClosedEmbedding_collar_threefold (X : TwoBordism f.bordism g.bordism)
    (s : Sig.StructureOn (.threefold X)) :
    Topology.IsClosedEmbedding
        (fun p : s.1.closed.carrier => s.1.bounding.collar (Manifold.halfLineMk 0, p)) ∧
      range (fun p : s.1.closed.carrier => s.1.bounding.collar (Manifold.halfLineMk 0, p)) =
        ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))).boundary s.1.bounding.carrier :=
  isClosedEmbedding_collar_zero s.1.bounding

/-- The bounding 4-manifold of a signature structure on a 3-dimensional bordism with points has
points: the empty 4-manifold is no signature structure on the 3-torus. -/
theorem nonempty_bounding_threefold (X : TwoBordism f.bordism g.bordism) [Nonempty X.carrier]
    (s : Sig.StructureOn (.threefold X)) : Nonempty s.1.bounding.carrier := by
  obtain ⟨x, rfl⟩ := s
  exact (‹Nonempty x.bordism.carrier›).map fun p =>
    x.bounding.collar (Manifold.halfLineMk 0, x.inclBordism p)

/-- The componentwise signature structures on a 3-dimensional bordism are the signature
structures on it whose bounding 4-manifold is componentwise: a signature structure comes from a
componentwise one exactly when every connected component of its 4-manifold contains exactly one
component of the closed-up 3-manifold. -/
theorem exists_componentwise_threefold_iff {A B : CSig.Obj} {f g : CSig.Hom A B}
    (X : TwoBordism f.bordism g.bordism)
    (s : Sig.StructureOn (.threefold (f := ofHom f) (g := ofHom g) X)) :
    (∃ c : CSig.StructureOn (.threefold X), ofTwoHom c.1 = s.1) ↔
      IsComponentwise fun p : s.1.closed.carrier =>
        s.1.bounding.collar (Manifold.halfLineMk 0, p) := by
  constructor
  · rintro ⟨c, h⟩
    rw [← h]
    exact c.1.componentwise
  · intro h
    obtain ⟨x, rfl⟩ := s
    exact ⟨⟨⟨x.bordism, x.closed, x.inclSource, x.inclIn, x.inclBordism, x.inclOut,
      x.inclTarget, x.isClosedUp, x.bounding, h⟩, rfl⟩, rfl⟩

end Threefold

end BordismB.SignatureStructureSanity

end
