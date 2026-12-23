/-
Tests of the bicategory of manifolds with corners.
-/
import Canon.Bordism.CornerBicategory
import Canon.Bordism.BordismBicat
import Canon.Bordism.CobBicat.Sanity
import Canon.Lemmas.BordismPresentation.Model.CofoldExists
import Canon.Lemmas.BordismPresentation.Model.Fold.ZigzagCells
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Exists

/-!
# Tests of the bicategory of manifolds with corners

Cells.  Objects, 1-cells and 2-cells are manifolds, cobordisms and classes of cobordisms with
corners, and two cobordisms with corners give one 2-cell exactly when they are equivalent.

Compositions.  The cobordisms equivalent to a composite are the gluings of the two factors;
identities are cylinders; vertical and horizontal composites are the classes of the gluings; the
associator is the class of the mapping cylinder of the diffeomorphism respecting the three
pieces.

Biadjoints.  For a cobordism `f` and the same one read backwards, `g`, multiplying `f` by the
segment, contracting one end and fanning out the other gives cobordisms with corners from an
identity to `f ≫ g` and from `g ≫ f` to an identity.  Both triangles of these two 2-cells hold up to
a homeomorphism which is the identity on the boundary; as `g` read backwards is `f`, so do those
of the other adjunction.

Link.  Forgetting the disjoint union of the oriented bordism bicategory leaves this bicategory.

Degenerate cases and failures.  The endomorphisms of the empty manifold are the closed manifolds
and the 2-cells between them their cobordisms.  The circle is not the empty object; no cobordism
runs from the positive to the negative point; some 2-cell has no inverse and some 1-cell has
none up to 2-isomorphism, so MC_n is neither locally discrete nor a (2,1)-category.
-/

namespace BordismB.CornerBicatSanity

open CategoryTheory Bicategory
open Manifold (halfLineMk)
open Oriented (CobBicat)
open scoped Manifold ContDiff

variable {m : ℕ}

/-- A closed oriented manifold as an object of MC_n. -/
abbrev ofManifold (M : ClosedOrientedManifold m) : (CornerBicat m).α :=
  M

/-- The 1-cells between two manifolds are the cobordisms between them, the identity is the
cylinder and the composite is the gluing. -/
theorem cells_eq (M N : ClosedOrientedManifold m) :
    (ofManifold M ⟶ ofManifold N) = BordismB M N ∧ 𝟙 (ofManifold M) = cylinder M ∧
      ∀ (P : ClosedOrientedManifold m) (f : ofManifold M ⟶ ofManifold N)
        (g : ofManifold N ⟶ ofManifold P),
          f ≫ g = glue (M := M) (N := N) (P := P) f g :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- A cobordism is equivalent to a composite exactly when it is a gluing of the two factors, the
first one at the source. -/
theorem equiv_comp_iff {M N P : ClosedOrientedManifold m} (f : ofManifold M ⟶ ofManifold N)
    (g : ofManifold N ⟶ ofManifold P) (W : BordismB M P) :
    W.Equiv (f ≫ g) ↔
      ∃ (j₁ : BordismB.carrier (M := M) (N := N) f → W.carrier)
        (j₂ : BordismB.carrier (M := N) (N := P) g → W.carrier),
          IsGluing (M := M) (N := N) (P := P) f g W j₁ j₂ :=
  Oriented.CobBicat.Sanity.equiv_comp_iff (X := CobBicat.of M) (Y := CobBicat.of N)
    (Z := CobBicat.of P) f g W

/-- The 2-cells are the classes of cobordisms with corners: each is represented, and two
cobordisms with corners give the same 2-cell exactly when they are equivalent. -/
theorem hom₂_classes {M N : ClosedOrientedManifold m} {f g : ofManifold M ⟶ ofManifold N} :
    (∀ η : f ⟶ g, ∃ W : TwoBordism (M := M) (N := N) f g,
        (TwoBordism.Class.mk W : f ⟶ g) = η) ∧
      ∀ W W' : TwoBordism (M := M) (N := N) f g,
        (TwoBordism.Class.mk W : f ⟶ g) = TwoBordism.Class.mk W' ↔ W.Equiv W' :=
  ⟨fun η => TwoBordism.Class.exists_rep (M := M) (N := N) η,
    fun _ _ => TwoBordism.Class.mk_eq_mk_iff⟩

/-- The identity 2-cell of a cobordism is the class of the cylinder over it. -/
theorem id₂_eq {M N : ClosedOrientedManifold m} (f : ofManifold M ⟶ ofManifold N) :
    (TwoBordism.Class.mk (TwoBordism.cylinder (M := M) (N := N) f) : f ⟶ f) = 𝟙 f :=
  rfl

/-- Vertical composites are the classes of the vertical gluings. -/
theorem isVComp_iff {X Y : (CornerBicat m).α} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h)
    (c : f ⟶ h) : TwoBordism.Class.IsVComp (M := CobBicat.as X) (N := CobBicat.as Y) η θ c ↔
      c = η ≫ θ :=
  Oriented.CobBicat.Sanity.isVComp_iff η θ c

/-- The associator is the class of the mapping cylinder of the diffeomorphism which carries each
of the three cobordisms to itself. -/
theorem associator_eq {W X Y Z : (CornerBicat m).α} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    ∃ a : CollarDiffeo (M := CobBicat.as W) (N := CobBicat.as Z) ((f ≫ g) ≫ h) (f ≫ g ≫ h),
      (α_ f g h).hom = TwoBordism.Class.ofDiffeo a ∧
        ∀ w, a (glueR (M := CobBicat.as W) (N := CobBicat.as Y) (P := CobBicat.as Z) (f ≫ g) h w) =
          glueR (M := CobBicat.as W) (N := CobBicat.as X) (P := CobBicat.as Z) f (g ≫ h)
            (glueR (M := CobBicat.as X) (N := CobBicat.as Y) (P := CobBicat.as Z) g h w) :=
  let ⟨a, h₁, h₂, h₃⟩ := Oriented.CobBicat.Sanity.exists_associator_eq f g h
  ⟨a, congrArg Iso.hom (Oriented.CobBicat.Sanity.associator_eq f g h a h₁ h₂ h₃), h₃⟩

/-! ### The biadjoint of a cobordism -/

/-- A cobordism as a 1-cell of MC_n. -/
abbrev ofCobordism {M N : ClosedOrientedManifold m} (f : BordismB M N) :
    ofManifold M ⟶ ofManifold N :=
  f

/-- The two 2-cells are the classes of cobordisms with corners which are homeomorphic by a map that
is the identity on the four faces. -/
def AreHomeomorphic {M N : ClosedOrientedManifold m} {f g : ofManifold M ⟶ ofManifold N}
    (η θ : f ⟶ g) : Prop :=
  ∃ W W' : TwoBordism (M := M) (N := N) f g,
    (TwoBordism.Class.mk W : f ⟶ g) = η ∧ (TwoBordism.Class.mk W' : f ⟶ g) = θ ∧
      ∃ h : W.carrier ≃ₜ W'.carrier,
        (∀ p, h (W.sourceCollar (halfLineMk 0, p)) = W'.sourceCollar (halfLineMk 0, p)) ∧
        (∀ p, h (W.targetCollar (halfLineMk 0, p)) = W'.targetCollar (halfLineMk 0, p)) ∧
        (∀ p, h (W.inCollar (halfLineMk 0, p)) = W'.inCollar (halfLineMk 0, p)) ∧
        ∀ p, h (W.outCollar (halfLineMk 0, p)) = W'.outCollar (halfLineMk 0, p)

/-- Two 2-cells with one shape are homeomorphic. -/
theorem AreHomeomorphic.of_hasShape {M N : ClosedOrientedManifold m}
    {f g : ofManifold M ⟶ ofManifold N} {η θ : f ⟶ g}
    {Q : BordismPresentation.Model.CellShape (M := M) (N := N) f g}
    (h : BordismPresentation.Model.HasShape (M := M) (N := N) η Q ∧
      BordismPresentation.Model.HasShape (M := M) (N := N) θ Q) : AreHomeomorphic η θ := by
  obtain ⟨⟨W, rfl, e, h₁, h₂, h₃, h₄⟩, W', rfl, e', h₁', h₂', h₃', h₄'⟩ := h
  have key : ∀ {x y}, e x = e' y → (e.trans e'.symm) x = y := fun h =>
    e'.injective ((e'.apply_symm_apply _).trans h)
  refine ⟨W, W', rfl, rfl, e.trans e'.symm, fun p => key ((h₁ p).trans (h₁' p).symm),
    fun p => key ((h₂ p).trans (h₂' p).symm), fun p => key ?_, fun p => key ?_⟩
  · simpa using (h₃ (cylinderDiffeomorph M p)).trans (h₃' (cylinderDiffeomorph M p)).symm
  · simpa using (h₄ (cylinderDiffeomorph N p)).trans (h₄' (cylinderDiffeomorph N p)).symm

/-- **A cobordism read backwards is its adjoint.**  Let `f` be a cobordism from `M` to `N` with an
end that is not empty, and `g` the same read from `N` to `M`.  There are cobordisms with corners `W`
from the cylinder over `M` to `f ≫ g` and `W'` from `g ≫ f` to the cylinder over `N`, both obtained
from `[0, 1] × f`: in `W` the segments over `N` are contracted and those over `M` are fanned out
over the source and the two sides, in `W'` the segments over `M` are contracted.  The two zigzags of
their classes are homeomorphic to the composites of unitors in the triangle identities. -/
theorem exists_unit_counit {M N : ClosedOrientedManifold m} (f : BordismB M N)
    (h : Nonempty (M.carrier ⊕ N.carrier)) :
    ∃ (W : TwoBordism (cylinder M) (glue f f.reverse))
      (W' : TwoBordism (glue f.reverse f) (cylinder N)),
      (∃ q : Set.Icc (0 : ℝ) 1 × f.carrier → W.carrier, Continuous q ∧ Function.Surjective q ∧
        (∀ a b, q a = q b ↔ a = b ∨
          ∃ y, a.2 = f.outCollar (halfLineMk 0, y) ∧ b.2 = f.outCollar (halfLineMk 0, y)) ∧
        (∀ p, q (⟨0, by simp⟩, p) = W.targetCollar (halfLineMk 0, glueL f f.reverse p)) ∧
        ∀ p, q (⟨1, by simp⟩, p) = W.targetCollar (halfLineMk 0, glueR f f.reverse p)) ∧
      (∃ q : Set.Icc (0 : ℝ) 1 × f.carrier → W'.carrier, Continuous q ∧ Function.Surjective q ∧
        (∀ a b, q a = q b ↔ a = b ∨
          ∃ x, a.2 = f.inCollar (halfLineMk 0, x) ∧ b.2 = f.inCollar (halfLineMk 0, x)) ∧
        (∀ p, q (⟨0, by simp⟩, p) = W'.sourceCollar (halfLineMk 0, glueL f.reverse f p)) ∧
        ∀ p, q (⟨1, by simp⟩, p) = W'.sourceCollar (halfLineMk 0, glueR f.reverse f p)) ∧
      ∃ (η : 𝟙 (ofManifold M) ⟶ ofCobordism f ≫ ofCobordism f.reverse)
        (ε : ofCobordism f.reverse ≫ ofCobordism f ⟶ 𝟙 (ofManifold N)),
        TwoBordism.Class.mk W = η ∧ TwoBordism.Class.mk W' = ε ∧
          AreHomeomorphic (leftZigzag η ε)
            ((λ_ (ofCobordism f)).hom ≫ (ρ_ (ofCobordism f)).inv) ∧
          AreHomeomorphic (rightZigzag η ε)
            ((ρ_ (ofCobordism f.reverse)).hom ≫ (λ_ (ofCobordism f.reverse)).inv) := by
  obtain ⟨W, q, hq⟩ := BordismPresentation.Fold.exists_isFoldMap f
  have h' : Nonempty (N.carrier ⊕ M.carrier) := h.map Sum.swap
  obtain ⟨W', q', hq'⟩ := BordismPresentation.Model.exists_isCofoldMap_of_reverse f
    (BordismPresentation.Fold.exists_isFoldMap f.reverse)
  exact ⟨W, W', ⟨q, hq.continuous, hq.surjective, hq.eq_iff, hq.target_left, hq.target_right⟩,
    ⟨q', hq'.continuous, hq'.surjective, hq'.eq_iff, hq'.source_left, hq'.source_right⟩, _, _, rfl,
    rfl, .of_hasShape (BordismPresentation.Fold.hasShape_leftZigzag (X := CobBicat.of M)
      (Y := CobBicat.of N) (f := f) (g := f.reverse) _ Function.surjective_id ⟨W, q, rfl, hq⟩
      ⟨W', q', rfl, hq'⟩),
    .of_hasShape (BordismPresentation.Fold.hasShape_rightZigzag (X := CobBicat.of M)
      (Y := CobBicat.of N) (f := f) (g := f.reverse) (Homeomorph.refl f.carrier) (fun _ => rfl)
      (fun _ => rfl) ⟨W, q, rfl, hq⟩ ⟨W', q', rfl, hq'⟩)⟩

/-- The same cobordism read backwards twice is the cobordism, so the adjunction holds on both
sides. -/
theorem reverse_reverse {M N : ClosedOrientedManifold m} (f : BordismB M N) :
    ofCobordism f.reverse.reverse = ofCobordism f :=
  BordismB.reverse_reverse f

/-- Forgetting the disjoint union, the oriented bordism bicategory is MC_n: the same cells and
the same bicategory. -/
theorem bordismBicat_eq (m : ℕ) :
    (BordismBicat m).carrier = (CornerBicat m).α ∧
      HEq (inferInstance : Bicategory (BordismBicat m).carrier) (CornerBicat m).str :=
  ⟨rfl, HEq.rfl⟩

/-- A 1-cell from the empty manifold to itself is a closed manifold. -/
theorem boundary_end_empty (f : ofManifold (ClosedOrientedManifold.empty m) ⟶
      ofManifold (ClosedOrientedManifold.empty m)) :
    (𝓡∂ (m + 1)).boundary
      (BordismB.carrier (M := ClosedOrientedManifold.empty m)
        (N := ClosedOrientedManifold.empty m) f) = ∅ :=
  Oriented.CobBicat.Sanity.boundary_end_empty f

/-- Every closed oriented manifold of dimension `m + 1` is a 1-cell from the empty manifold to
itself. -/
theorem exists_end_empty_of_closed (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    [BoundarylessManifold (𝓡∂ (m + 1)) X] (o : Manifold.Orientation (𝓡∂ (m + 1)) X) :
    ∃ f : ofManifold (ClosedOrientedManifold.empty m) ⟶
        ofManifold (ClosedOrientedManifold.empty m),
      ∃ e : X ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier (M := ClosedOrientedManifold.empty m)
          (N := ClosedOrientedManifold.empty m) f,
        o.Preserves (BordismB.orientation (M := ClosedOrientedManifold.empty m)
          (N := ClosedOrientedManifold.empty m) f) e :=
  Oriented.CobBicat.Sanity.exists_end_empty_of_closed X o

/-- In dimension one the circle is an object other than the empty manifold. -/
theorem circle_ne_empty :
    ofManifold circle ≠ ofManifold (ClosedOrientedManifold.empty 1) := fun h =>
  (inferInstance : IsEmpty (ClosedOrientedManifold.empty 1).carrier).elim
    (cast (congrArg ClosedOrientedManifold.carrier h) (1 : Circle))

/-- Orientations count: no cobordism runs from the positive point to the negative point. -/
theorem isEmpty_hom_point : IsEmpty (ofManifold point ⟶ ofManifold negPoint) :=
  Oriented.CobBicat.Sanity.isEmpty_hom_point.1

/-- Some 2-cell has no inverse. -/
theorem exists_not_isIso (m : ℕ) :
    ∃ (X : (CornerBicat m).α) (f : X ⟶ X) (η : f ⟶ f), ¬ IsIso η :=
  Oriented.CobBicat.Sanity.exists_not_isIso m

/-- Some 1-cell has no inverse up to 2-isomorphism. -/
theorem exists_not_invertible (m : ℕ) :
    ∃ (X : (CornerBicat m).α) (f : X ⟶ X), ∀ g : X ⟶ X, IsEmpty (f ≫ g ≅ 𝟙 X) :=
  Oriented.CobBicat.Sanity.exists_not_invertible m

end BordismB.CornerBicatSanity
