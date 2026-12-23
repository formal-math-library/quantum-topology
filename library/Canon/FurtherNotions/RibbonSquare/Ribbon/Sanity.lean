/-
Tests of the braiding, the duals and the twist of the category of coloured ribbon diagrams over the
square (Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.FurtherNotions.RibbonSquare.Ribbon
import Canon.Lemmas.RibbonGraph.Cylinder.SquareLink
import Canon.Lemmas.RibbonGraph.RibbonLaw
import Canon.Lemmas.RibbonGraph.StructureUnique
import Canon.Lemmas.FurtherNotions.RibbonSquare.Scalars
import Canon.RibbonGraph.Monoidal.Sanity

/-!
# Tests of the ribbon structure of ribbon diagrams over the square

The tests show that the braiding, the caps and cups and the twist are the classes of all diagrams
with the figures that the source describes, for every admissible push of the arcs, and that with
them the category is a ribbon category. They fix the senses: the first factor of a braiding crosses
in front, so does the later of two crossing arcs of a cap or a cup, and the twist goes from the
first coordinate direction towards the second. The scalars of the evaluation functor show that
nothing is trivial: a double crossing is not the identity, and a full turn is neither the identity
nor its own inverse. The last part compares the structure with the conditions of the library on a
ribbon structure, the one for the square, which it alone satisfies, and the one for the cylinder
over a 1-manifold.
-/

namespace FurtherNotions.RibbonSquare.RibbonSanity

open CategoryTheory MonoidalCategory Set _root_.RibbonGraphB

universe w v u

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-! ### The conditions of the library -/

/-- The structure satisfies the condition of the library for the square: juxtaposition, crossings,
caps and cups, and full turns. -/
theorem isCrossingTwist : RibbonCat.IsCrossingTwist (k := k) (C := C) monoidalCategory
    braidedCategory rightRigidCategory (twist k C) :=
  RibbonCat.isCrossingTwist k C

/-- No other structure satisfies the condition. -/
theorem eq_of_isCrossingTwist (M : MonoidalCategory (RibbonCat k C))
    (Br : @BraidedCategory (RibbonCat k C) _ M) (Rg : @RightRigidCategory (RibbonCat k C) _ M)
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ) :
    M = monoidalCategory ∧ HEq Br (@braidedCategory k _ C _ _ _) ∧
      HEq Rg (@rightRigidCategory k _ C _ _ _) ∧ ϑ = twist k C :=
  RibbonCat.isCrossingTwist_eq h (isCrossingTwist k)

/-- With the braiding, the duals and the twist the category is a ribbon category. -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist k C) :=
  RibbonCat.isRibbon_twistIso k C

/-- The square among the cylinders of the source: a ribbon structure over the cylinder over the open
unit interval, in the sense that is defined for every 1-manifold, has the same duals, and its braidings
and its twists are the morphisms of the diagrams which give those over the square. -/
theorem exists_diagram_of_isCylinderRibbon
    [N : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)]
    [Rg : RightRigidCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)]
    {Br : HasIntervalComponents unitIntervalOpens →
      BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    {ϑ : HasIntervalComponents unitIntervalOpens →
      (𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) ≅
        𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C))}
    (h : SurfaceRibbonCat.IsCylinderRibbon unitIntervalOpens N Rg Br ϑ)
    (hJ : HasIntervalComponents unitIntervalOpens) :
    (∀ A : RibbonCat k C, (RibbonCat.toCylinder A)ᘁ = RibbonCat.toCylinder Aᘁ) ∧
    (∀ A B : RibbonCat k C, ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
      Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) ∧
        Arrow.mk ((Br hJ).braiding (RibbonCat.toCylinder A) (RibbonCat.toCylinder B)).hom =
          Arrow.mk (E.cylinderHom k)) ∧
    ∀ A : RibbonCat k C, ∃ E : Diagram A A, Arrow.mk ((twist k C).hom.app A) = Arrow.mk (E.hom k) ∧
      Arrow.mk ((ϑ hJ).hom.app (RibbonCat.toCylinder A)) = Arrow.mk (E.cylinderHom k) :=
  RibbonCat.exists_diagram_of_isCrossingTwist (isCrossingTwist k) h hJ

/-! ### The braiding -/

/-- The braiding is the class of every diagram in which the ribbons over the first factor pass in
front of the ribbons over the second. -/
theorem braiding_hom_eq (A B : RibbonCat k C) (E : Diagram (Boundary.tensor A B)
    (Boundary.tensor B A)) (hE : E.figure = Boundary.braidFigure A B) :
    (β_ A B).hom = E.hom k :=
  RibbonCat.braidHom_eq k A B hE

/-- The first factor crosses in front. The braiding of an object with one point directed by `+` and
an object with one point directed by `-` is the class of a diagram in which, wherever a point of the
upward ribbon and a point of the downward ribbon lie on a line parallel to the first coordinate
axis, the point of the upward ribbon has the larger first coordinate. -/
theorem exists_braiding_front {p q : ℝ × ℝ} (hp : p ∈ openSquare) (hq : q ∈ openSquare) (X Y : C)
    (P Q : RibbonCat k C) (hP : P = Boundary.point p hp X true)
    (hQ : Q = Boundary.point q hq Y false) :
    ∃ E : Diagram (Boundary.tensor P Q) (Boundary.tensor Q P), (β_ P Q).hom = E.hom k ∧
      ∀ z ∈ E.figure.1, ∀ z' ∈ E.figure.1, 0 < z.2.1.2.2 → z'.2.1.2.2 < 0 →
        z.1.2 = z'.1.2 → z'.1.1 < z.1.1 := by
  obtain ⟨M, Br, Rg, ϑ, hC, h⟩ := exists_isCrossingTwist_front k C
  obtain ⟨rfl, hBr, -, -⟩ := eq_of_isCrossingTwist k M Br Rg ϑ hC
  obtain rfl := eq_of_heq hBr
  obtain ⟨E, -, e, hE⟩ := h p q hp hq X Y P Q hP hQ
  exact ⟨E, Arrow.mk_injective _ _ e, hE⟩

/-- The crossing of two points of degrees `(a, b)` and `(c, d)` followed by the crossing back has the
scalar `2 ^ (a d) * 2 ^ (c b)`. -/
theorem scalar_braiding_comp_braiding (a b c d : ℤ) :
    scalar ((β_ (dot a b) (dot c d)).hom ≫ (β_ (dot c d) (dot a b)).hom) =
      2 ^ (a * d) * 2 ^ (c * b) :=
  scalar_braidHom_comp a b c d

/-- The braiding is not symmetric. -/
theorem braiding_comp_braiding_ne_id :
    (β_ (dot 1 0) (dot 0 1)).hom ≫ (β_ (dot 0 1) (dot 1 0)).hom ≠ 𝟙 (dot 1 0 ⊗ dot 0 1) := by
  intro h
  have h1 := scalar_braiding_comp_braiding 1 0 0 1
  rw [h, scalar_id] at h1
  norm_num at h1

/-! ### The duals -/

/-- The dual of an object has the same points with the opposite directions. -/
theorem mem_pts_rightDual (A : RibbonCat k C) (p v : ℝ × ℝ) (X : C) (d : Bool) :
    (p, v, X, d) ∈ Boundary.pts (Aᘁ : RibbonCat k C) ↔ (p, v, X, !d) ∈ Boundary.pts A :=
  mem_dual_pts A p v X d

/-- The unit of the duality of an object is the class of every diagram of the arcs over its points
with both ends on the top face, pushed apart by an admissible number. -/
theorem coevaluation_eq (P : RibbonCat k C) {c : ℝ} (hc : Boundary.IsPush P c)
    (E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)))
    (hE : E.figure = Boundary.arcsFigure true c P) : η_ P Pᘁ = E.hom k :=
  RibbonCat.capHom_eq k P hc hE

/-- The counit of the duality of an object is the class of every diagram of the arcs over its points
with both ends on the bottom face, pushed apart by an admissible number. -/
theorem evaluation_eq (P : RibbonCat k C) {c : ℝ} (hc : Boundary.IsPush P c)
    (E : Diagram (Boundary.tensor (Boundary.dual P) P) Boundary.empty)
    (hE : E.figure = Boundary.arcsFigure false c P) : ε_ P Pᘁ = E.hom k :=
  RibbonCat.cupHom_eq k P hc hE

/-- Where the arcs over two points cross, seen along the first coordinate, the arc of the later point
has the larger first coordinate, if it is pushed further. -/
theorem arc_fst_lt_of_snd_eq (top : Bool) {c : ℝ} {p q : ℝ × ℝ} (hp : p ∈ openSquare)
    (hq : q ∈ openSquare) (hpq : p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2)
    (hc : p.1 + c * p.2 < q.1 + c * q.2) {s s' : ℝ} (h : (arc top c p s).2 = (arc top c q s').2) :
    (arc top c p s).1 < (arc top c q s').1 := by
  simp only [openSquare, mem_prod, mem_Ioo] at hp hq
  have h1 : p.2 / 2 + smoothStep (1 / 3) (2 / 3) s / 2 =
      q.2 / 2 + smoothStep (1 / 3) (2 / 3) s' / 2 := congrArg Prod.fst h
  have h2 : level top - outward top * arcHeight s = level top - outward top * arcHeight s' :=
    congrArg Prod.snd h
  have h3 : arcHeight s = arcHeight s' := by
    cases top <;> simp only [outward_true, outward_false] at h2 <;> linarith
  change p.1 + c * p.2 * arcBump s < q.1 + c * q.2 * arcBump s'
  rcases eq_or_eq_one_sub_of_arcHeight_eq h3 with rfl | rfl
  · have e : p.2 = q.2 := by linarith
    have hx : p.1 < q.1 := hpq.elim id fun h => absurd e h.2.ne
    rw [e]
    linarith
  · rw [smoothStep_third_one_sub] at h1
    have hs1 : 1 / 3 < s := by
      by_contra hle
      rw [smoothStep_of_le (by norm_num) (not_lt.1 hle)] at h1
      linarith
    have hs2 : s < 2 / 3 := by
      by_contra hle
      rw [smoothStep_of_ge (by norm_num) (not_lt.1 hle)] at h1
      linarith
    rw [arcBump_of_mem ⟨hs1.le, hs2.le⟩, arcBump_of_mem ⟨by linarith, by linarith⟩]
    linarith

/-- Of two crossing arcs over an object with two points `a` and `b` of different colours, pushed apart
by an admissible number, the arc over the later point `b` is in front. -/
theorem arcsFigure_front (top : Bool) {P : RibbonCat k C} {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (hP : Boundary.pts P = {a, b}) (hX : a.2.2.1 ≠ b.2.2.1)
    (hab : a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 ∧ a.1.2 < b.1.2) {c : ℝ} (hc : Boundary.IsPush P c) :
    ∀ z ∈ (Boundary.arcsFigure top c P).1, ∀ z' ∈ (Boundary.arcsFigure top c P).1,
      z.2.2.2 = a.2.2.1 → z'.2.2.2 = b.2.2.1 → z.1.2 = z'.1.2 → z.1.1 < z'.1.1 := by
  have ha : a ∈ Boundary.pts P := hP ▸ Or.inl rfl
  have hb : b ∈ Boundary.pts P := hP ▸ Or.inr rfl
  intro z hz z' hz' hza hzb hyt
  simp only [Boundary.arcsFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz hz'
  obtain ⟨a', ha', s, -, x, -, y, -, u, rfl⟩ := hz
  obtain ⟨b', hb', s', -, x', -, y', -, u', rfl⟩ := hz'
  rw [hP] at ha' hb'
  obtain rfl : a' = a := ha'.resolve_right fun h => hX (by rw [← hza, h])
  obtain rfl : b' = b := hb'.resolve_left fun h => hX (by rw [← hzb, h])
  exact arc_fst_lt_of_snd_eq top (P.mem_openSquare a' ha) (P.mem_openSquare b' hb) hab
    (hc.2.2 a' ha b' hb hab) hyt

/-- Of two crossing arcs of a cap the later one is in front. The unit of the duality of an object with
two points `a` and `b` of different colours, `a` before `b` in the order by first and then by second
coordinates, is the class of a diagram in which, wherever a point of the arc over `a` and a point of
the arc over `b` lie on a line parallel to the first coordinate axis, the point of the arc over `b`
has the larger first coordinate. -/
theorem exists_coevaluation_front (P : RibbonCat k C) {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (hP : Boundary.pts P = {a, b}) (hX : a.2.2.1 ≠ b.2.2.1)
    (hab : a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 ∧ a.1.2 < b.1.2) :
    ∃ E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)), η_ P Pᘁ = E.hom k ∧
      ∀ z ∈ E.figure.1, ∀ z' ∈ E.figure.1, z.2.2.2 = a.2.2.1 → z'.2.2.2 = b.2.2.1 →
        z.1.2 = z'.1.2 → z.1.1 < z'.1.1 := by
  obtain ⟨c, hc⟩ := Boundary.exists_isPush P
  obtain ⟨E, hE⟩ := exists_diagram_arcs true P hc Boundary.empty
    (Boundary.tensor P (Boundary.dual P)) rfl rfl
  exact ⟨E, coevaluation_eq k P hc E hE, hE ▸ arcsFigure_front k true hP hX hab hc⟩

/-- Of two crossing arcs of a cup, too, the later one is in front. -/
theorem exists_evaluation_front (P : RibbonCat k C) {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (hP : Boundary.pts P = {a, b}) (hX : a.2.2.1 ≠ b.2.2.1)
    (hab : a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 ∧ a.1.2 < b.1.2) :
    ∃ E : Diagram (Boundary.tensor (Boundary.dual P) P) Boundary.empty, ε_ P Pᘁ = E.hom k ∧
      ∀ z ∈ E.figure.1, ∀ z' ∈ E.figure.1, z.2.2.2 = a.2.2.1 → z'.2.2.2 = b.2.2.1 →
        z.1.2 = z'.1.2 → z.1.1 < z'.1.1 := by
  obtain ⟨c, hc⟩ := Boundary.exists_isPush P
  obtain ⟨E, hE⟩ := exists_diagram_arcs false P hc (Boundary.tensor (Boundary.dual P) P)
    Boundary.empty rfl rfl
  exact ⟨E, evaluation_eq k P hc E hE, hE ▸ arcsFigure_front k false hP hX hab hc⟩

/-! ### The twist -/

/-- The twist of an object is the class of every diagram in which the object makes one full turn. -/
theorem twist_hom_app_eq (A : RibbonCat k C) (E : Diagram A A)
    (hE : E.figure = Boundary.tubeFigure A Block.fullTurn) : (twist k C).hom.app A = E.hom k :=
  RibbonCat.twistHom_eq k A hE

/-- The sense of the twist. The twist of an object with one point `p` on the line `y = 1 / 2`, at
`x > 1 / 2`, is the class of a diagram whose ribbon is in the half `y ≥ 1 / 2` up to the height
`1 / 2` and in the half `y ≤ 1 / 2` from the height `1 / 2` on. -/
theorem exists_twist_turn {p : ℝ × ℝ} (hp : p ∈ openSquare) (hp2 : p.2 = 1 / 2) (hp1 : 1 / 2 < p.1)
    (X : C) (d : Bool) (P : RibbonCat k C) (hP : P = Boundary.point p hp X d) :
    ∃ E : Diagram P P, (twist k C).hom.app P = E.hom k ∧
      ∀ z ∈ E.figure.1, (z.1.2.2 ≤ 1 / 2 → 1 / 2 ≤ z.1.2.1) ∧
        (1 / 2 ≤ z.1.2.2 → z.1.2.1 ≤ 1 / 2) := by
  obtain ⟨M, Br, Rg, ϑ, hC, h⟩ := exists_isCrossingTwist_turn k C
  obtain ⟨rfl, -, -, rfl⟩ := eq_of_isCrossingTwist k M Br Rg ϑ hC
  obtain ⟨E, -, e, hE⟩ := h p hp hp2 hp1 X d P hP
  exact ⟨E, Arrow.mk_injective _ _ e, hE⟩

/-- The full turn of one point of degree `(a, b)` has the scalar `2 ^ (a b)`. -/
theorem scalar_twist (a b : ℤ) : scalar ((twist ℚ Degrees).hom.app (dot a b)) = 2 ^ (a * b) :=
  scalar_twistHom a b

/-- The twist is neither the identity nor its own inverse. -/
theorem twist_ne_refl_and_ne_symm :
    twist ℚ Degrees ≠ Iso.refl _ ∧ twist ℚ Degrees ≠ (twist ℚ Degrees).symm := by
  have h := scalar_twist 1 1
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e] at h
    have h1 := (scalar_id (dot 1 1)).symm.trans h
    norm_num at h1
  · have h1 := scalar_comp ((twist ℚ Degrees).hom.app (dot 1 1)) ((twist ℚ Degrees).inv.app (dot 1 1))
    have h2 : (twist ℚ Degrees).inv.app (dot 1 1) = (twist ℚ Degrees).hom.app (dot 1 1) :=
      congrArg (fun t : 𝟭 (RibbonCat ℚ Degrees) ≅ 𝟭 (RibbonCat ℚ Degrees) => t.inv.app (dot 1 1)) e
    rw [Iso.hom_inv_id_app, h2, h] at h1
    have h3 := (scalar_id (dot 1 1)).symm.trans h1
    norm_num at h3

end FurtherNotions.RibbonSquare.RibbonSanity
