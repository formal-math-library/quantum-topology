/-
Tests of the cells of the oriented bordism bicategory.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.Bordism.CellLaws
import Canon.Lemmas.Bordism.ProductCollar
import Canon.Lemmas.Bordism.Cylinder
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.PositivePoint
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Oriented.CylinderTwist
import Canon.Lemmas.FurtherTheory.Bordism.TwoIntervals

/-!
# Tests of the cells of the oriented bordism bicategory

In dimension zero a bordism composed with another keeps its length: two intervals of length one
make one of length two, with the seam in its middle.  A diffeomorphism promoted to a bordism is the
product read through it, the same as the identity only if the diffeomorphism is the identity; the
identity of `M` is `M × I`, the identity of a bordism `W` is `[0, 1] × W`, and some twist of the
cylinder over the circle is a class other than the identity.

The two pieces cover a composite and meet in the middle manifold.  The bordism of the braiding
exchanges the summands at its outgoing end, and of a nonempty manifold with itself it is not a
product over the identity; the naturality 2-cell of the braiding exchanges the summands too.  The
endomorphisms of the empty manifold are the closed manifolds of one dimension more, composed by
disjoint union.  The laws of a strict symmetric monoidal homomorphism force the inclusions of the
summands, and those of the pieces up to a unique isomorphism of the composite.
-/

namespace BordismB.BordismBicatCellsSanity

open CategoryTheory Bicategory Oriented BordismBicat
open scoped Manifold ContDiff

noncomputable section

variable {m : ℕ}

/-- A bordism is a product over one map only. -/
theorem isProduct_map_unique {M N : ClosedOrientedManifold m} {S : BordismB M N}
    {f f' : M.carrier → N.carrier}
    {c c' : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    (h : IsProduct S f c) (h' : IsProduct S f' c') : f = f' :=
  (productChart_unique h.collars_eq.1 h.collars_eq.2 h'.collars_eq.1 h'.collars_eq.2).1

/-- The inclusions of the pieces are the maps into the gluing. -/
theorem inl_inr_eq {X Y Z : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (monoidalCells m).inl f g = glueL f g ∧ (monoidalCells m).inr f g = glueR f g :=
  ⟨rfl, rfl⟩

/-- The inclusions of the summands are those of a sum type, first factor on the left. -/
theorem sumInl_sumInr_eq {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y') :
    (monoidalCells m).sumInl f g = Sum.inl ∧ (monoidalCells m).sumInr f g = Sum.inr :=
  ⟨rfl, rfl⟩

/-- The two pieces cover the composite. -/
theorem pieces_cover {X Y Z : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range ((monoidalCells m).inl f g) ∪ Set.range ((monoidalCells m).inr f g) = Set.univ :=
  ((monoidalCells m).isGluing f g).range_union

/-- The braiding of a nonempty manifold with itself is a product over the exchange, hence not
one over the identity. -/
theorem not_isProductOver_id_braiding (M : ClosedOrientedManifold m) [Nonempty M.carrier] :
    ¬ IsProductOver (M := M.sum M) (N := M.sum M)
      ((BordismBicat m).symmetric.braiding.bApp
        (CobBicat.of M : (BordismBicat m).carrier) (CobBicat.of M))
      (id : M.carrier ⊕ M.carrier → M.carrier ⊕ M.carrier) := by
  rintro ⟨f, c, hf, hc⟩
  obtain ⟨f', c', hf', hc'⟩ := ((monoidalCells m).hom_braiding (CobBicat.of M) (CobBicat.of M)).1
  have h := isProduct_map_unique hc hc'
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  have := congrFun (((eq_of_heq hf).symm.trans h).trans (eq_of_heq hf')) (Sum.inl x)
  simp at this

/-- The braiding of two manifolds is a product over the exchange of the summands. -/
theorem isProductOver_braiding (M N : ClosedOrientedManifold m) :
    IsProductOver (M := M.sum N) (N := N.sum M)
      ((BordismBicat m).symmetric.braiding.bApp
        (CobBicat.of M : (BordismBicat m).carrier) (CobBicat.of N))
      (Equiv.sumComm M.carrier N.carrier) :=
  ((monoidalCells m).hom_braiding (CobBicat.of M) (CobBicat.of N)).1

/-- Two intervals compose to one bordism in which the first meets the second in exactly one
point, the outgoing end of the first at the incoming end of the second. -/
theorem interval_comp_meet (x : point.carrier) (p q : interval.carrier) :
    (monoidalCells 0).inl (a := CobBicat.of point) (b := CobBicat.of point) (c := CobBicat.of point)
        interval interval p =
      (monoidalCells 0).inr (a := CobBicat.of point) (b := CobBicat.of point)
        (c := CobBicat.of point) interval interval q ↔
      p = interval.outCollar (Manifold.halfLineMk 0, x) ∧
        q = interval.inCollar (Manifold.halfLineMk 0, x) := by
  refine (glueInl_eq_glueInr_iff interval interval p q).trans
    ⟨fun ⟨y, hp, hq⟩ => ?_, fun h => ⟨x, h.1, h.2⟩⟩
  have hy : y = x := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  subst hy
  exact ⟨hp, hq⟩

/-- The far end of the second of two composed intervals does not lie in the first: composition
follows the first by the second. -/
theorem interval_comp_outgoing_not_mem_range_inl (x : point.carrier) :
    (monoidalCells 0).inr (a := CobBicat.of point) (b := CobBicat.of point) (c := CobBicat.of point)
        interval interval (interval.outCollar (Manifold.halfLineMk 0, x)) ∉
      Set.range ((monoidalCells 0).inl (a := CobBicat.of point) (b := CobBicat.of point)
        (c := CobBicat.of point) interval interval) := by
  rintro ⟨p, hp⟩
  exact Set.disjoint_left.1 interval.disjoint_range ⟨_, ((interval_comp_meet x p _).1 hp).2.symm⟩
    ⟨_, rfl⟩

/-- Two intervals of length one compose to one of length two, with the seam in the middle: the
distance from its incoming end is continuous and runs from `0` to `2` once, from `0` to `1` in the
first interval and from `1` to `2` in the second. -/
theorem interval_comp_distance :
    Continuous FurtherTheory.distanceFromStart ∧
      Set.BijOn FurtherTheory.distanceFromStart Set.univ (Set.Icc 0 2) ∧ ∀ s : Set.Icc (0 : ℝ) 1,
      FurtherTheory.distanceFromStart ((monoidalCells 0).inl (a := CobBicat.of point)
          (b := CobBicat.of point) (c := CobBicat.of point) interval interval s) = s ∧
        FurtherTheory.distanceFromStart ((monoidalCells 0).inr (a := CobBicat.of point)
          (b := CobBicat.of point) (c := CobBicat.of point) interval interval s) = 1 + s :=
  ⟨FurtherTheory.continuous_distanceFromStart, FurtherTheory.bijOn_distanceFromStart,
    fun _ => ⟨rfl, rfl⟩⟩

/-- The bordism of a product is split by the two inclusions, and its collars are those of the
factors, first factor on the left. -/
theorem sum_split {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y') :
    Function.Bijective (Sum.elim ((monoidalCells m).sumInl f g) ((monoidalCells m).sumInr f g)) ∧
      (∀ (t : EuclideanHalfSpace 1) (x : X.as.carrier),
        (BordismB.sum f g).inCollar (t, Sum.inl x) =
          (monoidalCells m).sumInl f g (f.inCollar (t, x))) ∧
      ∀ (t : EuclideanHalfSpace 1) (y : Y'.as.carrier),
        (BordismB.sum f g).outCollar (t, Sum.inr y) =
          (monoidalCells m).sumInr f g (g.outCollar (t, y)) :=
  ⟨(congrArg Function.Bijective (Sum.elim_inl_inr)).mpr Function.bijective_id,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- The empty manifold is neutral: a bordism times the identity of the unit has exactly the
points of the bordism. -/
theorem bijective_sumInl_id_unit {X X' : CobBicat m} (f : X ⟶ X') :
    Function.Bijective ((monoidalCells m).sumInl f
      (𝟙 (BordismBicat m).monoidal.tensorUnit.unit)) := by
  refine ⟨Sum.inl_injective, ?_⟩
  rintro (p | ⟨_, e⟩)
  · exact ⟨p, rfl⟩
  · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) e

/-- Two intervals side by side, as a product, are disconnected: each has points outside the
other. -/
theorem interval_sum_not_mem_range (q : interval.carrier) :
    (monoidalCells 0).sumInr (a := CobBicat.of point) (b := CobBicat.of point)
        (a' := CobBicat.of point) (b' := CobBicat.of point) interval interval q ∉
      Set.range ((monoidalCells 0).sumInl (a := CobBicat.of point) (b := CobBicat.of point)
        (a' := CobBicat.of point) (b' := CobBicat.of point) interval interval) :=
  fun ⟨_, h⟩ => Sum.inl_ne_inr h

/-- The composite of two cylinders has the incoming collar in the first piece and the outgoing one
in the second. -/
theorem cylinder_comp_collars (X : CobBicat m) (t : EuclideanHalfSpace 1) (x : X.as.carrier) :
    (glue (cylinder X.as) (cylinder X.as)).inCollar (t, x) =
        (monoidalCells m).inl (𝟙 X) (𝟙 X) ((cylinder X.as).inCollar (t, x)) ∧
      (glue (cylinder X.as) (cylinder X.as)).outCollar (t, x) =
        (monoidalCells m).inr (𝟙 X) (𝟙 X) ((cylinder X.as).outCollar (t, x)) :=
  ⟨rfl, rfl⟩

/-- The identity of a manifold is the product bordism over the identity map. -/
theorem isProductOver_id (M : ClosedOrientedManifold m) :
    IsProductOver (M := M) (N := M)
      (𝟙 (CobBicat.of M : (BordismBicat m).carrier)) (id : M.carrier → M.carrier) :=
  have ⟨c, hc⟩ := (monoidalCells m).hom_id (CobBicat.of M)
  ⟨id, c, HEq.rfl, hc⟩

/-- The endomorphisms of the unit, that is, of the empty manifold. -/
abbrev Closed (m : ℕ) : Type 1 :=
  (BordismBicat m).monoidal.tensorUnit.unit ⟶ (BordismBicat m).monoidal.tensorUnit.unit

/-- Among the endomorphisms of the unit the identity is the empty closed manifold, and it is
neutral for gluing: a composite with it has exactly the points of the other factor. -/
theorem end_unit_id (S : Closed m) :
    IsEmpty (BordismB.carrier (𝟙 _ : Closed m)) ∧
      Function.Surjective ((monoidalCells m).inl S (𝟙 _ : Closed m)) := by
  have h : IsEmpty (BordismB.carrier (𝟙 _ : Closed m)) :=
    inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × (ClosedOrientedManifold.empty m).carrier))
  refine ⟨h, fun w => ?_⟩
  have hw := (pieces_cover S (𝟙 _)).ge (Set.mem_univ w)
  rcases hw with hw | ⟨q, -⟩
  · exact hw
  · exact h.elim q

/-- The endomorphisms of the empty manifold are the closed manifolds of one dimension more: the
bordism of one has no boundary, every closed oriented manifold is one, and their composition is
disjoint union, each point of a composite lying in exactly one of the two pieces. -/
theorem end_unit_closed (S T : Closed m) :
    (let S' : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m) := S
     (𝓡∂ (m + 1)).boundary S'.carrier = ∅) ∧
      Function.Bijective (Sum.elim ((monoidalCells m).inl S T) ((monoidalCells m).inr S T)) ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
        [BoundarylessManifold (𝓡∂ (m + 1)) X] (o : Manifold.Orientation (𝓡∂ (m + 1)) X),
        ∃ R : Closed m, R = BordismB.ofClosed (M := ClosedOrientedManifold.empty m)
          (N := ClosedOrientedManifold.empty m) X o := by
  have hmeet : ∀ p q, (monoidalCells m).inl S T p ≠ (monoidalCells m).inr S T q := fun p q h => by
    obtain ⟨y, -⟩ := ((monoidalCells m).isGluing S T).2.2.1.2 p q |>.1 h
    exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) y
  refine ⟨?_, ⟨?_, fun w => ?_⟩, fun X _ _ _ _ _ _ o => ⟨_, rfl⟩⟩
  · intro S'
    rw [BordismB.boundary_eq]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;>
      exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) p.2
  · exact (((monoidalCells m).isGluing S T).2.1.1).sumElim
      (((monoidalCells m).isGluing S T).2.1.2) hmeet
  · rcases (pieces_cover S T).ge (Set.mem_univ w) with ⟨p, hp⟩ | ⟨q, hq⟩
    · exact ⟨Sum.inl p, hp⟩
    · exact ⟨Sum.inr q, hq⟩

/-- The identity 2-cell of a bordism `W` is `W × I` with both ends parametrized by the identity,
and an isomorphism of bordisms gives the 2-cell that is its mapping cylinder. -/
theorem isMappingCylinder_id_ofDiffeo {X Y : CobBicat m} {f g : X ⟶ Y}
    (p : CollarDiffeo (M := X.as) (N := Y.as) f g) :
    (show TwoBordism.Class (M := X.as) (N := Y.as) f f from 𝟙 f).IsMappingCylinder id ∧
      (TwoBordism.Class.ofDiffeo p).IsMappingCylinder p :=
  ⟨(congrArg (TwoBordism.Class.IsMappingCylinder · _) ((monoidalCells m).hom₂_id f)).mpr
    ⟨Diffeomorph.refl _ _ _, fun x => Manifold.Orientation.preservesAt_id _ x,
      ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩, fun _ => rfl, rfl⟩,
    ⟨p.toDiffeomorph, p.preserves, p.inCollar, p.outCollar, fun _ => rfl, rfl⟩⟩

/-- The inclusions of the summands are forced: all data with these laws have the same ones, so no
other inclusions of the summands satisfy the laws. -/
theorem sumInl_sumInr_unique (K : MonoidalCells m (BordismBicat m) (fun X => X) (fun f => f)
      (fun η => η)) {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y') :
    K.sumInl f g = (monoidalCells m).sumInl f g ∧ K.sumInr f g = (monoidalCells m).sumInr f g :=
  ⟨eq_of_heq (K.hom_monoidal f g).2.1, eq_of_heq (K.hom_monoidal f g).2.2⟩

/-- The inclusions of the pieces are forced up to one diffeomorphism: all data with these laws
differ from the maps into the gluing by a unique isomorphism of the composite. -/
theorem existsUnique_inl_inr (K : MonoidalCells m (BordismBicat m) (fun X => X) (fun f => f)
      (fun η => η)) {X Y Z : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃! p : CollarDiffeo (glue (M := X.as) (N := Y.as) (P := Z.as) f g)
        (glue (M := X.as) (N := Y.as) (P := Z.as) f g),
      (∀ w, p (glueL f g w) = K.inl f g w) ∧ ∀ w, p (glueR f g w) = K.inr f g w := by
  obtain ⟨p, hl, hr⟩ := (isGluing_glueL_glueR f g).exists_collarDiffeo (K.isGluing f g)
    (CollarDiffeo.refl _) (CollarDiffeo.refl _)
  refine ⟨p, ⟨hl, hr⟩, fun q hq => (isGluing_glueL_glueR f g).collarDiffeo_ext
    (fun w => ?_) fun w => ?_⟩
  · exact (hq.1 w).trans (hl w).symm
  · exact (hq.2 w).trans (hr w).symm

/-- The promotion remembers the diffeomorphism: it is a product over the identity only when the
diffeomorphism is the identity. -/
theorem isProductOver_promoted_id_iff {M : ClosedOrientedManifold m}
    (φ : CobBicat.Tight (CobBicat.of M) (CobBicat.of M)) :
    IsProductOver (M := M) (N := M)
      (CobBicat.companion φ : (CobBicat.of M : (BordismBicat m).carrier) ⟶ CobBicat.of M)
      (id : M.carrier → M.carrier) ↔ ∀ x, φ.1 x = x := by
  constructor
  · rintro ⟨f, c, hf, hc⟩
    obtain ⟨f', c', hf', hc'⟩ := CobBicat.isProductOver_companion φ
    have h := isProduct_map_unique hc hc'
    exact fun x => (congrFun (((eq_of_heq hf).symm.trans h).trans (eq_of_heq hf')) x).symm
  · intro h
    obtain ⟨f, c, hf, hc⟩ := CobBicat.isProductOver_companion φ
    exact ⟨f, c, heq_of_eq ((eq_of_heq hf).trans (funext h)), hc⟩

/-- The identity 1-cell of `M` is `M × I`: a chart of it by `[0, 1] × M` has the two ends at the
heights `0` and `1` over every point. -/
theorem id_eq_interval_times (M : ClosedOrientedManifold m) :
    ∃ c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯
        (BordismB.carrier (M := M) (N := M) (𝟙 (CobBicat.of M : (BordismBicat m).carrier))),
      IsProduct (M := M) (N := M) (𝟙 (CobBicat.of M : (BordismBicat m).carrier)) id c ∧
        ∀ x, c (⟨0, le_rfl, zero_le_one⟩, x) ≠ c (⟨1, zero_le_one, le_rfl⟩, x) :=
  have ⟨c, hc⟩ := (monoidalCells m).hom_id (CobBicat.of M)
  ⟨c, hc, fun _ h => zero_ne_one (congrArg (fun p => (p.1 : ℝ)) (c.injective h))⟩

/-- The disjoint union of `f` and `g`, followed by the braiding. -/
abbrev unionBraid (f g : Closed m) :=
  (BordismBicat m).monoidal.tensorHom f g ≫ (BordismBicat m).symmetric.braiding.bApp _ _

/-- The braiding, followed by the disjoint union of `g` and `f`. -/
abbrev braidUnion (f g : Closed m) :=
  (BordismBicat m).symmetric.braiding.bApp _ _ ≫ (BordismBicat m).monoidal.tensorHom g f

/-- A point of the first summand `f`, in the union of `f` and `g` followed by the braiding. -/
abbrev fstBefore (f g : Closed m) (p : BordismB.carrier f) : BordismB.carrier (unionBraid f g) :=
  (monoidalCells m).inl _ _ ((monoidalCells m).sumInl f g p)

/-- A point of the second summand `g`, in the union of `f` and `g` followed by the braiding. -/
abbrev sndBefore (f g : Closed m) (q : BordismB.carrier g) : BordismB.carrier (unionBraid f g) :=
  (monoidalCells m).inl _ _ ((monoidalCells m).sumInr f g q)

/-- A point of the first summand `g`, in the braiding followed by the union of `g` and `f`. -/
abbrev fstAfter (f g : Closed m) (q : BordismB.carrier g) : BordismB.carrier (braidUnion f g) :=
  (monoidalCells m).inr _ _ ((monoidalCells m).sumInl g f q)

/-- A point of the second summand `f`, in the braiding followed by the union of `g` and `f`. -/
abbrev sndAfter (f g : Closed m) (p : BordismB.carrier f) : BordismB.carrier (braidUnion f g) :=
  (monoidalCells m).inr _ _ ((monoidalCells m).sumInr g f p)

/-- The naturality 2-cell of the braiding at `f` and `g` is the mapping cylinder of `Θ`. -/
def IsExchange (f g : Closed m)
    (Θ : BordismB.carrier (unionBraid f g) → BordismB.carrier (braidUnion f g)) : Prop :=
  let E := (ClosedOrientedManifold.empty m).sum (ClosedOrientedManifold.empty m)
  TwoBordism.Class.IsMappingCylinder (M := E) (N := E)
    ((BordismBicat m).symmetric.braiding.bNat f g).hom Θ

/-- The naturality 2-cell of the braiding exchanges the summands: for two closed manifolds `f` and
`g` it is the mapping cylinder of a map which carries `f` from the first summand to the second, and
`g` from the second to the first. -/
theorem braidingNat_exchanges (f g : Closed m) :
    ∃ Θ, IsExchange f g Θ ∧ (∀ p, Θ (fstBefore f g p) = sndAfter f g p) ∧
      (∀ q, Θ (sndBefore f g q) = fstAfter f g q) ∧
      ∀ p q, Θ (fstBefore f g p) ≠ fstAfter f g q := by
  obtain ⟨⟨Θ, hc, hl⟩, ⟨_, _, h⟩, ⟨_, _, h'⟩⟩ := (monoidalCells m).braidingNat f g
  have hf : ∀ p, Θ (fstBefore f g p) = sndAfter f g p := fun p =>
    h p (fun ⟨q, _, _⟩ => isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) q.2)
      fun ⟨q, _, _⟩ => isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) q.2
  refine ⟨Θ, hc, hf, fun q => h' q
    (fun ⟨r, _, _⟩ => isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) r.2)
    (fun ⟨r, _, _⟩ => isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) r.2),
    fun p q e => ?_⟩
  rw [hf p] at e
  exact Sum.inr_ne_inl (((monoidalCells m).isGluing _ _).2.1.2 e)

/-- For two round spheres side by side, the naturality 2-cell of the braiding is thus not the
cylinder of a map which keeps each summand: a point of the first sphere is carried off the first
summand. -/
theorem braidingNat_spheres_moves :
    let S : Closed 1 := BordismB.sphere 1
    ∃ Θ, IsExchange S S Θ ∧ ∃ p, ∀ q, Θ (fstBefore S S p) ≠ fstAfter S S q := by
  intro S
  obtain ⟨Θ, hc, -, -, h⟩ := braidingNat_exchanges S S
  have : Nonempty (BordismB.sphere 1).carrier := BordismB.nonempty_sphere_carrier 1
  exact ⟨Θ, hc, this.some, h _⟩

/-- A diffeomorphism promoted to a 1-cell stands for the product `[0, 1] × M` read at one end
through the identity and at the other through the diffeomorphism. -/
theorem promoted_isProduct {M N : ClosedOrientedManifold m}
    (φ : CobBicat.Tight (CobBicat.of M) (CobBicat.of N)) :
    IsProductOver (M := M) (N := N) (CobBicat.companion φ) φ.1 :=
  CobBicat.isProductOver_companion φ

/-- Two promoted diffeomorphisms one after the other are the promotion of the composite: a
mapping cylinder of a diffeomorphism from the glued products carries the two ends to the two ends
of the product over the composite, point by point. -/
theorem promoted_comp {X Y Z : CobBicat m} (φ : CobBicat.Tight X Y) (ψ : CobBicat.Tight Y Z) :
    ∃ Θ, TwoBordism.Class.IsMappingCylinder (M := X.as) (N := Z.as)
        (CobBicat.companionComp φ ψ).hom Θ ∧
      (∀ x, Θ ((monoidalCells m).inl _ _
          ((CobBicat.companion φ).inCollar (Manifold.halfLineMk 0, x))) =
        (CobBicat.companion (φ.trans ψ)).inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ z, Θ ((monoidalCells m).inr _ _
          ((CobBicat.companion ψ).outCollar (Manifold.halfLineMk 0, z))) =
        (CobBicat.companion (φ.trans ψ)).outCollar (Manifold.halfLineMk 0, z) := by
  have h : ∀ p : CollarDiffeo (glue (M := X.as) (N := Y.as) (P := Z.as) (CobBicat.companion φ)
      (CobBicat.companion ψ)) (CobBicat.companion (φ.trans ψ)),
      ∀ q : EuclideanHalfSpace 1 × X.as.carrier, q.1.1 0 = 0 →
        p (glueL _ _ ((CobBicat.companion φ).inCollar q)) =
          (CobBicat.companion (φ.trans ψ)).inCollar q := fun p q hq => by
    obtain ⟨δ, hδ, h⟩ := p.inCollar
    exact h q (hq.trans_lt hδ)
  refine ⟨_, CobBicat.isMappingCylinder_ofDiffeo _, fun x => h _ _ ?_, fun z => ?_⟩
  · exact Manifold.halfLineCoord_mk_of_nonneg le_rfl
  · obtain ⟨δ, hδ, h'⟩ := (Classical.choose
      (⟨_, CobBicat.isCompanionComp_squeeze φ ψ⟩ : ∃ p, CobBicat.IsCompanionComp φ ψ p)).outCollar
    exact h' _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hδ)

/-- The identity 2-cell of a bordism `W` is `[0, 1] × W`, with `W` at height `0` as its source and
`W` at height `1` as its target. -/
theorem id_two_eq_interval_times {X Y : CobBicat m} (W : X ⟶ Y) :
    ∃ V : TwoBordism (M := X.as) (N := Y.as) W W,
      𝟙 W = TwoBordism.Class.mk V ∧
      ∃ e : V.carrier ≃ₜ Set.Icc (0 : ℝ) 1 × BordismB.carrier (M := X.as) (N := Y.as) W, ∀ p,
        e (V.sourceCollar (Manifold.halfLineMk 0, p)) = (⟨0, le_rfl, zero_le_one⟩, p) ∧
        e (V.targetCollar (Manifold.halfLineMk 0, p)) = (⟨1, zero_le_one, le_rfl⟩, p) := by
  refine ⟨TwoBordism.cylinder W, (monoidalCells m).hom₂_id W, Homeomorph.refl _,
    fun p => ⟨Prod.ext (Subtype.ext ?_) rfl, Prod.ext (Subtype.ext ?_) rfl⟩⟩
  · exact (cylinderInCollar_fst_eq_zero_iff _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  · exact (cylinderOutCollar_fst_eq_one_iff _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)

/-- Mapping cylinders remember their diffeomorphism: some twist of the cylinder over the circle
gives a 2-cell other than the identity. -/
theorem exists_twist_ne_id :
    ∃ p : CollarDiffeo (cylinder circle) (cylinder circle),
      TwoBordism.Class.ofDiffeo p ≠ 𝟙 (𝟙 (CobBicat.of circle : (BordismBicat 1).carrier)) :=
  exists_collarDiffeo_circle_ne_id.1

end

end BordismB.BordismBicatCellsSanity
