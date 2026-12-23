/-
Tests for the planar algebra of the morphisms of the cobordism categories.
-/
import Canon.BarNatan.MorphismAlgebra
import Canon.BarNatan.PlanarAlgebra
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Coherence
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Exchange
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.BarNatan.RegionExists

/-!
# Tests for the planar algebra of the morphisms of `Cob³/l`

The elements are the morphisms themselves: the identity of two circles is not their exchange, and
the identity minus the exchange is not its negative.

Planar algebras on the morphisms: in each of them a radial diagram sends identities to identities,
commutes with composition, is additive and sends only zero to zero.  So their operations are not all
zero.

The planar algebra of the morphisms: its operations glue cobordisms as surfaces, send identities to
identities, commute with composition and are additive in each hole; the empty disk gives the
identity of a smoothing without loops; the cobordisms of the cube of a tangle diagram are values of
the operations.  The renamings of loops in its laws are unique, up to the numbering of the closed
arcs of a diagram.  On the morphisms up to invertible cobordisms at their two ends the operations
form a planar algebra in the strict sense.
-/

namespace BarNatan

namespace MorphismAlgebraSanity

open CategoryTheory ComplementaryLemmas.PlanarMorphisms
open Cob3l (Mor)

variable {k : ℕ}

/-! ### The morphisms -/

/-- The identity of two circles and the two cylinders that exchange them are different elements. -/
theorem mk_id_ne_mk_exchange :
    (Arrow.mk (𝟙 (Cob3l.of (Smoothing.circles 2))) : Mor 0) ≠
      Arrow.mk (renameLoops exchange).hom :=
  fun h => exchange_ne_id (Arrow.mk_injective _ _ h).symm

/-- The identity of two circles minus their exchange and the negative of this morphism are different
elements, although an exchange of the circles at the top carries one to the other. -/
theorem mk_antisymmetric_ne_mk_neg :
    (Arrow.mk antisymmetric : Mor 0) ≠ Arrow.mk (-antisymmetric) :=
  fun h => antisymmetric_ne_neg (Arrow.mk_injective _ _ h)

/-! ### Planar algebras on the morphisms -/

section Laws

variable (A : MorphismAlgebra)

/-- The morphism that a planar arc diagram makes out of morphisms for its holes. -/
noncomputable abbrev value {d : ℕ} {ks : Fin d → ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) : A.obj D X ⟶ A.obj D Y :=
  A.op D fun i => Arrow.mk (f i)

variable {D : PlanarArcDiagram (Fin 1) (fun _ => k) k}

/-- In every planar algebra on the morphisms a radial diagram acts through isomorphisms between the
smoothings that it makes and the smoothings in its hole: one isomorphism for every smoothing. -/
theorem exists_value_radial_eq (hD : D.toArcDiagram = ArcDiagram.radial k) :
    ∃ e : ∀ X : Cob3l k, (A.obj D fun _ => X) ≅ X, ∀ {X Y : Cob3l k} (f : X ⟶ Y),
      value A D (fun _ => f) = (e X).hom ≫ f ≫ (e Y).inv := by
  obtain ⟨a, ha⟩ := A.op_radial k D hD
  exact ⟨fun X => renameLoops (a X), fun {X Y} f =>
    ((Iso.eq_comp_inv _).2 (ha (Arrow.mk f))).trans (Category.assoc _ _ _)⟩

/-- In every planar algebra on the morphisms a radial diagram sends identities to identities. -/
theorem value_radial_id (hD : D.toArcDiagram = ArcDiagram.radial k) (X : Cob3l k) :
    value A D (fun _ => 𝟙 X) = 𝟙 _ := by
  obtain ⟨e, he⟩ := exists_value_radial_eq A hD
  simp [he]

/-- In every planar algebra on the morphisms a radial diagram commutes with composition. -/
theorem value_radial_comp (hD : D.toArcDiagram = ArcDiagram.radial k) {X Y Z : Cob3l k}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    value A D (fun _ => f ≫ g) = value A D (fun _ => f) ≫ value A D fun _ => g := by
  obtain ⟨e, he⟩ := exists_value_radial_eq A hD
  simp [he]

/-- In every planar algebra on the morphisms a radial diagram is additive. -/
theorem value_radial_add (hD : D.toArcDiagram = ArcDiagram.radial k) {X Y : Cob3l k}
    (f g : X ⟶ Y) :
    value A D (fun _ => f + g) = value A D (fun _ => f) + value A D fun _ => g := by
  obtain ⟨e, he⟩ := exists_value_radial_eq A hD
  simp [he]

/-- In every planar algebra on the morphisms a radial diagram sends only zero to zero. -/
theorem value_radial_eq_zero_iff (hD : D.toArcDiagram = ArcDiagram.radial k) {X Y : Cob3l k}
    (f : X ⟶ Y) : value A D (fun _ => f) = 0 ↔ f = 0 := by
  obtain ⟨e, he⟩ := exists_value_radial_eq A hD
  simp [he]

/-- No planar algebra on the morphisms has only zero operations. -/
theorem exists_op_ne_zero :
    ∃ (D : PlanarArcDiagram (Fin 1) (fun _ => 0) 0) (f : Fin 1 → Mor 0), A.op D f ≠ 0 := by
  obtain ⟨R, hR⟩ := (ArcDiagram.isDrawable_radial 0).exists_planarArcCode
  refine ⟨PlanarArcDiagram.mk R, fun _ => Arrow.mk (𝟙 (Cob3l.of (Smoothing.circles 2))),
    fun h => ?_⟩
  exact one_ne_zero ((Cob3l.zsmul_id_eq_zero_iff (Smoothing.circles 2) 1).1
    ((one_smul ℤ _).trans ((value_radial_eq_zero_iff A (D := PlanarArcDiagram.mk R) hR _).1 h)))

end Laws

/-! ### The planar algebra of the morphisms -/

section Values

variable {d : ℕ} {ks : Fin d → ℕ} (D : PlanarArcDiagram (Fin d) ks k)

/-- On cobordisms the operation of a planar arc diagram is the gluing of surfaces: the cobordisms
are placed into the cylinders over the holes and joined by the curtains over the arcs. -/
theorem value_homMk {P P' : ∀ i, Smoothing (ks i)} (C : ∀ i, Cobordism (P i) (P' i)) :
    value Mor.planarAlgebra D (fun i => Cob3l.homMk (C i)) = Cob3l.homMk (D.toArcDiagram.map C) :=
  D.toArcDiagram.coblOp_map D.planar C

/-- The operation of a planar arc diagram sends the identities of smoothings to the identity of the
smoothing obtained by placing them into the holes. -/
theorem value_id (X : ∀ i, Cob3l (ks i)) : value Mor.planarAlgebra D (fun i => 𝟙 (X i)) = 𝟙 _ :=
  D.toArcDiagram.coblMap_id D.planar X

/-- The operation of a planar arc diagram commutes with composition. -/
theorem value_comp {X Y Z : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    value Mor.planarAlgebra D (fun i => f i ≫ g i) =
      value Mor.planarAlgebra D f ≫ value Mor.planarAlgebra D g :=
  D.toArcDiagram.coblMap_comp D.planar f g

/-- A zero morphism in one hole gives a zero morphism. -/
theorem value_update_zero {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) (i₀ : Fin d) :
    value Mor.planarAlgebra D (Function.update f i₀ 0) = 0 :=
  (D.toArcDiagram.isSlotAdditive_coblOp D.planar).map_update_zero f i₀

/-- The operation of a planar arc diagram is additive in the morphism placed into one hole. -/
theorem value_update_add {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) (i₀ : Fin d)
    (g h : X i₀ ⟶ Y i₀) :
    value Mor.planarAlgebra D (Function.update f i₀ (g + h)) =
      value Mor.planarAlgebra D (Function.update f i₀ g) +
        value Mor.planarAlgebra D (Function.update f i₀ h) :=
  D.toArcDiagram.isSlotAdditive_coblOp D.planar X Y f i₀ g h

/-- The cobordism that labels an edge of the cube of a tangle diagram, or joins any two of its
states, is a value of the planar algebra of morphisms: the saddles and the product cobordisms at the
crossings are placed into the holes of the planar arc diagram that the tangle diagram is outside
small disks around its crossings. -/
theorem value_cubeCob (T : TangleDiagram k) (s s' : T.State) :
    value Mor.planarAlgebra (PlanarArcDiagram.mk
        (PlanarArcCode.mk T.arcs T.regions T.region T.base T.sides T.isRegions))
      (fun c => Cob3l.homMk (crossingCob (T.oddOver c) (s c) (s' c))) =
      Cob3l.homMk (T.cubeCob s s') :=
  value_homMk _ _

end Values

/-- The disk without holes, without marked points and without arcs. -/
def emptyDisk : PlanarArcCode (Fin 0) (fun i => i.elim0) 0 :=
  .mk { pair := id, loops := 0 } 1 (fun _ => 0) (fun _ => 0) Fin.elim0

/-- The disk without holes and without arcs makes a smoothing without loops, and the only morphism
that it makes is the identity of this smoothing. -/
theorem value_emptyDisk (X : ∀ i : Fin 0, Cob3l (i.elim0 : ℕ)) (f : ∀ i, X i ⟶ X i) :
    IsEmpty (Mor.planarAlgebra.obj (PlanarArcDiagram.mk emptyDisk) X).smoothing.Loop ∧
      value Mor.planarAlgebra (PlanarArcDiagram.mk emptyDisk) f = 𝟙 _ := by
  refine ⟨⟨fun l => ?_⟩, ?_⟩
  · rcases l with l | ⟨i, -⟩ | ⟨c, -⟩
    · exact l.elim0
    · exact i.elim0
    · induction c using Quotient.inductionOn with
      | _ z =>
        rcases z with (q | ⟨i, -⟩) | ⟨i, -⟩
        · exact q.elim0
        · exact i.elim0
        · exact i.elim0
  · obtain rfl : (fun i => 𝟙 (X i)) = f := funext fun i => i.elim0
    exact value_id _ X

/-! ### The renamings of loops -/

/-- **The renamings of loops in the unit law are unique**: there is only one family of renamings of
loops through which a radial diagram acts on the morphisms as the identity. -/
theorem eq_of_value_radial {D : PlanarArcDiagram (Fin 1) (fun _ => k) k}
    (hD : D.toArcDiagram = ArcDiagram.radial k)
    {a b : ∀ X : Cob3l k, (Mor.planarAlgebra.obj D fun _ => X).smoothing.Iso X.smoothing}
    (ha : ∀ {X Y : Cob3l k} (f : X ⟶ Y), value Mor.planarAlgebra D (fun _ => f) ≫
      (renameLoops (a Y)).hom = (renameLoops (a X)).hom ≫ f)
    (hb : ∀ {X Y : Cob3l k} (f : X ⟶ Y), value Mor.planarAlgebra D (fun _ => f) ≫
      (renameLoops (b Y)).hom = (renameLoops (b X)).hom ≫ f) : a = b := by
  have := full_pi_fin_one (Cob3l k)
  let toNatIso (c : ∀ X : Cob3l k,
      (Mor.planarAlgebra.obj D fun _ => X).smoothing.Iso X.smoothing)
      (hc : ∀ {X Y : Cob3l k} (f : X ⟶ Y), value Mor.planarAlgebra D (fun _ => f) ≫
        (renameLoops (c Y)).hom = (renameLoops (c X)).hom ≫ f) :
      (Functor.pi' fun _ : Fin 1 => 𝟭 (Cob3l k)) ⋙ D.toArcDiagram.coblOp D.planar ≅ 𝟭 (Cob3l k) :=
    NatIso.ofComponents (fun X => renameLoops (c X)) fun f => hc f
  refine funext fun X => Smoothing.Iso.ext (Equiv.ext fun m => ?_)
  rcases (m : D.toArcDiagram.SmoothingLoop _) with l | l
  · exact (Fin.cast (hD ▸ rfl) l : Fin 0).elim0
  · exact loop_eq_of_natural (toNatIso a ha) (toNatIso b hb) X rfl rfl l

/-- **The renamings of loops in the law of associativity are unique** up to the numbering of the
closed arcs: two families of renamings of loops that carry placing morphisms in one step to placing
them in two steps agree on all loops but the closed arcs of the diagram `F` that is obtained by
placing the diagrams `E i` into the holes of `D`. -/
theorem loop_eq_of_value_subst {d : ℕ} {ks : Fin d → ℕ} {D : PlanarArcDiagram (Fin d) ks k}
    {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ} {E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i)}
    {F : PlanarArcDiagram (Fin (∑ i, e i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k}
    {a b : ∀ X : ∀ x : Σ i, Fin (e i), Cob3l (ls x.1 x.2),
      (Mor.planarAlgebra.obj F fun c => X (finSigmaFinEquiv.symm c)).smoothing.Iso
        (Mor.planarAlgebra.obj D fun i =>
          Mor.planarAlgebra.obj (E i) fun j => X ⟨i, j⟩).smoothing}
    (ha : ∀ {X Y : ∀ x : Σ i, Fin (e i), Cob3l (ls x.1 x.2)} (f : ∀ x, X x ⟶ Y x),
      value Mor.planarAlgebra F (fun c => f (finSigmaFinEquiv.symm c)) ≫ (renameLoops (a Y)).hom =
        (renameLoops (a X)).hom ≫ value Mor.planarAlgebra D fun i =>
          value Mor.planarAlgebra (E i) fun j => f ⟨i, j⟩)
    (hb : ∀ {X Y : ∀ x : Σ i, Fin (e i), Cob3l (ls x.1 x.2)} (f : ∀ x, X x ⟶ Y x),
      value Mor.planarAlgebra F (fun c => f (finSigmaFinEquiv.symm c)) ≫ (renameLoops (b Y)).hom =
        (renameLoops (b X)).hom ≫ value Mor.planarAlgebra D fun i =>
          value Mor.planarAlgebra (E i) fun j => f ⟨i, j⟩)
    (X : ∀ x : Σ i, Fin (e i), Cob3l (ls x.1 x.2))
    (l : (Σ c, (X (finSigmaFinEquiv.symm c)).smoothing.Loop) ⊕
      F.toArcDiagram.SubstLoop fun c => (X (finSigmaFinEquiv.symm c)).smoothing.toArcDiagram) :
    (a X).loop (Sum.inr l : F.toArcDiagram.SmoothingLoop _) =
      (b X).loop (Sum.inr l : F.toArcDiagram.SmoothingLoop _) := by
  have := full_pi_eval finSigmaFinEquiv fun x : Σ i, Fin (e i) => Cob3l (ls x.1 x.2)
  let G := Functor.pi' fun c => Pi.eval (fun x : Σ i, Fin (e i) => Cob3l (ls x.1 x.2))
    (finSigmaFinEquiv.symm c)
  let N := D.toArcDiagram.coblNested D.planar (fun i => (E i).toArcDiagram) fun i => (E i).planar
  let α : G ⋙ F.toArcDiagram.coblOp F.planar ≅ N :=
    NatIso.ofComponents (fun X => renameLoops (a X)) fun f => ha f
  let β : G ⋙ F.toArcDiagram.coblOp F.planar ≅ N :=
    NatIso.ofComponents (fun X => renameLoops (b X)) fun f => hb f
  exact loop_eq_of_natural α β X rfl rfl l

/-! ### Morphisms up to invertible cobordisms -/

/-- **The strict form**: on the morphisms up to invertible cobordisms at their two ends the
operations form a planar algebra whose laws are equations. -/
theorem exists_planarAlgebraB :
    ∃ B : PlanarAlgebraB fun k => Quotient ⟨_, Cob3l.endIso_equivalence k⟩,
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (f : ∀ i, Mor (ks i)), B.op D (fun i => Quotient.mk _ (f i)) =
          Quotient.mk _ (Arrow.mk (Mor.planarAlgebra.op D f)) := by
  let r (k : ℕ) : Setoid (Arrow (Cob3l k)) := ⟨_, Cob3l.endIso_equivalence k⟩
  have hiso {k : ℕ} {X Y X' Y' : Cob3l k} (f : X ⟶ Y) (g : X' ⟶ Y')
      (a : Cob3.of X.smoothing ≅ Cob3.of X'.smoothing)
      (b : Cob3.of Y.smoothing ≅ Cob3.of Y'.smoothing)
      (h : f ≫ Cob3l.homMk (Cob3.cob b.hom) = Cob3l.homMk (Cob3.cob a.hom) ≫ g) :
      (r k).r (Arrow.mk f) (Arrow.mk g) := ⟨a, b, h⟩
  have hmap {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
      {X Y X' Y' : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, X' i ⟶ Y' i)
      (h : ∀ i, (r (ks i)).r (Arrow.mk (f i)) (Arrow.mk (g i))) :
      (r k).r (Arrow.mk (D.coblMap hD f)) (Arrow.mk (D.coblMap hD g)) := by
    choose a b h using h
    exact Cob3l.exists_iso_coblMap D hD f g a b h
  exact ⟨(Cob3l.quotientWiringAlgebra r hiso hmap).toPlanarAlgebraB, fun D f =>
    Cob3l.quotientWiringAlgebra_op r hiso hmap D.toArcDiagram D.planar fun i => (f i).hom⟩

end MorphismAlgebraSanity

end BarNatan
