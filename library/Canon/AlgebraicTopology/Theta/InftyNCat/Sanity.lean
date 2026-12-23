import Canon.AlgebraicTopology.Theta.InftyNCat
import Canon.AlgebraicTopology.Theta.SegalSheaf.Sanity
import Canon.Lemmas.AlgebraicTopology.Theta.LevelComponents
import Canon.Lemmas.CategoryTheory.HammockRelation

/-!
# Tests for the ∞-category of (∞,n)-categories

Objects.  The objects of `Cat_n` are the univalent Segal sheaves: the nerve of the monoid of
natural numbers, the constant presheaves and the representable presheaves are objects; the nerve
of a category with two isomorphic objects, a Segal sheaf that is not univalent, and the presheaf
of binary relations, which is not a Segal sheaf, are not.

Mapping spaces.  A natural transformation is a vertex of the mapping space, compatibly with
identities and composition.  A levelwise weak homotopy equivalence has an inverse up to
homotopy, so the point and the unit interval, which are not isomorphic, are equivalent in
`Cat_n`.  The mapping spaces are not discrete: an edge joins the identity of the unit interval
to a different vertex.  A vertex of a mapping space acts on the path components of every
level, and the vertices of an equivalence act by bijections: nothing maps from a presheaf with
a nonempty level to one whose level is empty, while the empty presheaf maps to the point, and
the two-point discrete space is not equivalent to the point.  The action is the same at the two
ends of an edge, so it depends only on the path component of the vertex, and the two points of
the two-point space give vertices in different path components of its mapping space from the
point.

Segal sheaves and flagged (∞,n)-categories.  The same tests are run on the two larger
∞-categories: their objects, vertices from strict maps, inverses up to homotopy of objectwise
weak equivalences, and empty mapping spaces; the (∞,n)-categories form a full subcategory of the
Segal sheaves.
-/

namespace CategoryTheory.Theta.InftyNCatSanity

universe u

open CategoryTheory Opposite Simplicial
open Canon.Models.NatDeloopingTheta

variable {n : ℕ}

/-- Identities are levelwise weak homotopy equivalences. -/
instance : (levelwiseWeakEquivalences.{u} n).ContainsIdentities :=
  levelwiseWeakEquivalences_containsIdentities

/-! ### Objects -/

/-- A presheaf of spaces on `Θ_n` underlies an object of `Cat_n` exactly when it is a univalent
Segal sheaf. -/
theorem exists_obj_eq_iff (F : (Theta n)ᵒᵖ ⥤ TopCat.{u}) :
    (∃ C : inftyNCat.{u} n, C.obj = F) ↔ IsUnivalentSegalSheaf F :=
  ⟨fun ⟨C, h⟩ => h ▸ C.property, fun h => ⟨⟨F, h⟩, rfl⟩⟩

/-- The nerve of the monoid of natural numbers is an (∞,1)-category. -/
theorem exists_obj_eq_natNerve : ∃ C : inftyNCat.{0} 1, C.obj = natNerve :=
  ⟨⟨natNerve, SegalSheafSanity.isUnivalentSegalSheaf_natNerve⟩, rfl⟩

/-- The constant presheaf at a space is an (∞,n)-category, for every `n`. -/
theorem exists_obj_eq_const (X : TopCat.{u}) :
    ∃ C : inftyNCat.{u} n, C.obj = (Functor.const (Theta n)ᵒᵖ).obj X :=
  ⟨⟨_, SegalSheafSanity.isUnivalentSegalSheaf_const X⟩, rfl⟩

/-- The presheaf represented by an object of `Θ_n` is an (∞,n)-category. -/
theorem exists_obj_eq_representable (T : Theta n) :
    ∃ C : inftyNCat.{u} n, C.obj = yoneda.obj T ⋙ discreteULift.{u} :=
  ⟨⟨_, SegalSheafSanity.isUnivalentSegalSheaf_representable T⟩, rfl⟩

/-- The nerve of the category with two objects and one isomorphism between them is not an
object of `Cat_1`: it is not univalent. -/
theorem not_exists_obj_eq_colourNerve : ¬ ∃ C : inftyNCat.{0} 1, C.obj = colourNerve Bool :=
  fun ⟨C, h⟩ => SegalSheafSanity.not_isUnivalentSegalSheaf_colourNerve (h ▸ C.property)

/-- The presheaf of binary relations on the vertices is not an object of `Cat_1`: it is not a
Segal sheaf. -/
theorem not_exists_obj_eq_relationNerve : ¬ ∃ C : inftyNCat.{0} 1, C.obj = relationNerve :=
  fun ⟨C, h⟩ => SegalSheafSanity.not_isSegalSheaf_relationNerve (h ▸ C.property).1

/-- Some Segal sheaf on `Θ_1` is not an object of `Cat_1`. -/
theorem exists_isSegalSheaf_not_obj :
    ∃ F : (Theta 1)ᵒᵖ ⥤ TopCat.{0}, IsSegalSheaf F ∧ ¬ ∃ C : inftyNCat.{0} 1, C.obj = F :=
  ⟨colourNerve Bool, SegalSheafSanity.isSegalSheaf_colourNerve Bool, not_exists_obj_eq_colourNerve⟩

/-! ### Natural transformations as vertices of the mapping spaces -/

/-- The vertex of the mapping space of `Cat_n` given by a natural transformation: the zigzag
with one forward map. -/
def ofHom {F G : inftyNCat.{u} n} (α : F.obj ⟶ G.obj) : (F ⟶[SSet.{u + 1}] G) _⦋0⦌ :=
  (levelwiseWeakEquivalences.{u} n).hammockOfHom α

/-- The identity of an object of `Cat_n` is the vertex of the identity transformation. -/
theorem eId_eq_ofHom_id (F : inftyNCat.{u} n) :
    (eId SSet.{u + 1} F).app (op ⦋0⦌) PUnit.unit = ofHom (𝟙 F.obj) :=
  ((levelwiseWeakEquivalences.{u} n).hammockOfHom_id F.obj).symm

/-- The composite in `Cat_n` of the vertices of two natural transformations is the vertex of
their composite. -/
theorem eComp_ofHom {F G H : inftyNCat.{u} n} (α : F.obj ⟶ G.obj) (β : G.obj ⟶ H.obj) :
    (eComp SSet.{u + 1} F G H).app (op ⦋0⦌) (ofHom α, ofHom β) = ofHom (α ≫ β) :=
  (levelwiseWeakEquivalences.{u} n).hammockComp_hammockOfHom α β

/-! ### Equivalences -/

/-- Two vertices of opposite mapping spaces of `Cat_n` are inverse to each other up to homotopy:
each composite lies in the path component of the identity. -/
def IsHomotopyInverse {F G : inftyNCat.{u} n} (a : (F ⟶[SSet.{u + 1}] G) _⦋0⦌)
    (b : (G ⟶[SSet.{u + 1}] F) _⦋0⦌) : Prop :=
  SSet.π₀.mk ((eComp SSet.{u + 1} F G F).app (op ⦋0⦌) (a, b)) =
      SSet.π₀.mk ((eId SSet.{u + 1} F).app (op ⦋0⦌) PUnit.unit) ∧
    SSet.π₀.mk ((eComp SSet.{u + 1} G F G).app (op ⦋0⦌) (b, a)) =
      SSet.π₀.mk ((eId SSet.{u + 1} G).app (op ⦋0⦌) PUnit.unit)

/-- A natural transformation of (∞,n)-categories that is a weak homotopy equivalence at every
object of `Θ_n` has an inverse up to homotopy in `Cat_n`. -/
theorem exists_isHomotopyInverse_ofHom {F G : inftyNCat.{u} n} (α : F.obj ⟶ G.obj)
    (hα : ∀ T : (Theta n)ᵒᵖ,
      DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (α.app T))) :
    ∃ b : (G ⟶[SSet.{u + 1}] F) _⦋0⦌, IsHomotopyInverse (ofHom α) b :=
  ⟨(levelwiseWeakEquivalences.{u} n).hammockOfInv α hα,
    MorphismProperty.π₀_mk_hammockOfHom_comp_hammockOfInv α hα,
    MorphismProperty.π₀_mk_hammockOfInv_comp_hammockOfHom α hα⟩

/-- The constant presheaf at a space, an (∞,n)-category. -/
def constObj (n : ℕ) (X : TopCat.{u}) : inftyNCat.{u} n :=
  ⟨(Functor.const (Theta n)ᵒᵖ).obj X, SegalSheafSanity.isUnivalentSegalSheaf_const X⟩

/-- The inclusion of the point `0` of the unit interval. -/
def zeroMap : C(PUnit.{1}, unitInterval) :=
  ⟨fun _ => 0, continuous_const⟩

/-- The inclusion of `0` in the unit interval is a weak homotopy equivalence: the interval
contracts to `0`. -/
theorem weq_zeroMap :
    DeltaGenerated.weakHomotopyEquivalences
      (TopCat.toDeltaGenerated.map (TopCat.ofHom zeroMap)) :=
  DeloopingFurtherChecks.weq_of_deformationRetract zeroMap ⟨fun _ => PUnit.unit, continuous_const⟩
    (fun _ => rfl)
    ⟨fun p => unitInterval.symm p.1 * p.2,
      (unitInterval.continuous_symm.comp continuous_fst).mul continuous_snd⟩
    (fun b => by
      change unitInterval.symm 0 * b = b
      rw [unitInterval.symm_zero, one_mul])
    (fun b => by
      change unitInterval.symm 1 * b = 0
      rw [unitInterval.symm_one, zero_mul])
    (fun t _ => by
      change unitInterval.symm t * 0 = 0
      rw [mul_zero])

/-- Equivalent objects of `Cat_n` need not be isomorphic presheaves: the constant presheaves at
the point and at the unit interval have vertices in the two mapping spaces between them whose
composites lie in the path components of the identities, and no isomorphism of presheaves. -/
theorem exists_equivalent_not_iso (n : ℕ) :
    ∃ (F G : inftyNCat.{0} n) (a : (F ⟶[SSet.{1}] G) _⦋0⦌) (b : (G ⟶[SSet.{1}] F) _⦋0⦌),
      SSet.π₀.mk ((eComp SSet.{1} F G F).app (op ⦋0⦌) (a, b)) =
          SSet.π₀.mk ((eId SSet.{1} F).app (op ⦋0⦌) PUnit.unit) ∧
        SSet.π₀.mk ((eComp SSet.{1} G F G).app (op ⦋0⦌) (b, a)) =
          SSet.π₀.mk ((eId SSet.{1} G).app (op ⦋0⦌) PUnit.unit) ∧
        IsEmpty (F.obj ≅ G.obj) := by
  let F : inftyNCat.{0} n := constObj n (TopCat.of PUnit)
  let G : inftyNCat.{0} n := constObj n (TopCat.of unitInterval)
  let α : F.obj ⟶ G.obj := (Functor.const (Theta n)ᵒᵖ).map (TopCat.ofHom zeroMap)
  obtain ⟨b, hb⟩ := exists_isHomotopyInverse_ofHom (F := F) (G := G) α fun _ => weq_zeroMap
  refine ⟨F, G, ofHom α, b, hb.1, hb.2, ⟨fun e => ?_⟩⟩
  have h := ConcreteCategory.congr_hom (e.app (op (cell n 0 (Nat.zero_le n)))).inv_hom_id
  have h0 := h (0 : unitInterval)
  have h1 := h (1 : unitInterval)
  exact zero_ne_one (α := unitInterval) (h0.symm.trans h1)

/-! ### Edges of the mapping spaces -/

/-- The mapping spaces of `Cat_n` are not discrete: some edge of a mapping space ends at the
identity and starts at another vertex. In the mapping space from the constant presheaf at the
unit interval to itself, the formal inverse of the inclusion of the point `0` followed by that
inclusion is a vertex different from the identity, and a hammock of width one joins the two. -/
theorem exists_edge_δ_zero_eq_eId_and_δ_one_ne (n : ℕ) :
    ∃ (F : inftyNCat.{0} n) (e : (F ⟶[SSet.{1}] F) _⦋1⦌),
      (F ⟶[SSet.{1}] F).δ 0 e = (eId SSet.{1} F).app (op ⦋0⦌) PUnit.unit ∧
        (F ⟶[SSet.{1}] F).δ 1 e ≠ (eId SSet.{1} F).app (op ⦋0⦌) PUnit.unit := by
  let F : inftyNCat.{0} n := constObj n (TopCat.of unitInterval)
  let α : (constObj n (TopCat.of PUnit)).obj ⟶ F.obj :=
    (Functor.const (Theta n)ᵒᵖ).map (TopCat.ofHom zeroMap)
  have hα : levelwiseWeakEquivalences.{0} n α := fun _ => weq_zeroMap
  refine ⟨F, MorphismProperty.hammockInvHomEdge α hα,
    MorphismProperty.hammockInvHomEdge_δ_zero α hα, ?_⟩
  exact MorphismProperty.hammockInvHomEdge_δ_one_ne
    ((evaluation (Theta n)ᵒᵖ TopCat.{0}).obj (op (cell n 0 (Nat.zero_le n))) ⋙ forget TopCat)
    α hα (1 : unitInterval) fun _ => zero_ne_one (α := unitInterval)

/-! ### The action on path components -/

/-- The action of a vertex of a mapping space of `Cat_n` on the path components of the level
`T`: forward maps act by the induced maps, backward maps by the inverses of the induced
bijections. -/
noncomputable def action {F G : inftyNCat.{u} n} (a : (F ⟶[SSet.{u + 1}] G) _⦋0⦌)
    (T : (Theta n)ᵒᵖ) :
    ZerothHomotopy (TopCat.toDeltaGenerated.obj (F.obj.obj T)) →
      ZerothHomotopy (TopCat.toDeltaGenerated.obj (G.obj.obj T)) :=
  MorphismProperty.hammockVertexValue (levelComponents_isInvertedBy n T) a

/-- The vertex of a natural transformation acts on path components as the transformation. -/
theorem action_ofHom {F G : inftyNCat.{u} n} (α : F.obj ⟶ G.obj) (T : (Theta n)ᵒᵖ)
    (x : F.obj.obj T) :
    action (ofHom α) T (levelComponent x) = levelComponent ((α.app T).hom x) :=
  congrArg (fun f => f (levelComponent x))
    (MorphismProperty.hammockVertexValue_ofHom (levelComponents_isInvertedBy n T) α)

/-- If the composite of two vertices lies in the path component of the identity, the action of
the second is a left inverse of the action of the first. -/
theorem action_leftInverse {F G : inftyNCat.{u} n} {a : (F ⟶[SSet.{u + 1}] G) _⦋0⦌}
    {b : (G ⟶[SSet.{u + 1}] F) _⦋0⦌}
    (h : SSet.π₀.mk ((eComp SSet.{u + 1} F G F).app (op ⦋0⦌) (a, b)) =
      SSet.π₀.mk ((eId SSet.{u + 1} F).app (op ⦋0⦌) PUnit.unit)) (T : (Theta n)ᵒᵖ) :
    Function.LeftInverse (action b T) (action a T) := fun c => by
  have e := congrArg (MorphismProperty.hammockComponentValue (levelComponents_isInvertedBy n T)) h
  have e' : MorphismProperty.hammockVertexValue (levelComponents_isInvertedBy n T) a ≫
      MorphismProperty.hammockVertexValue (levelComponents_isInvertedBy n T) b = 𝟙 _ :=
    (MorphismProperty.hammockVertexValue_comp _ a b).symm.trans
      (e.trans (MorphismProperty.hammockVertexValue_id _ _))
  exact congrArg (fun f => f c) e'

/-- An equivalence of `Cat_n` acts by a bijection on the path components of every level. -/
theorem bijective_action_of_isHomotopyInverse {F G : inftyNCat.{u} n}
    {a : (F ⟶[SSet.{u + 1}] G) _⦋0⦌} {b : (G ⟶[SSet.{u + 1}] F) _⦋0⦌}
    (h : IsHomotopyInverse a b) (T : (Theta n)ᵒᵖ) : Function.Bijective (action a T) :=
  ⟨(action_leftInverse h.1 T).injective, (action_leftInverse h.2 T).surjective⟩

/-- The mapping space from an (∞,n)-category with a nonempty level to one whose level is empty
has no vertex. -/
theorem isEmpty_hom_of_isEmpty (F G : inftyNCat.{u} n) (T : (Theta n)ᵒᵖ)
    (hF : Nonempty (F.obj.obj T)) (hG : IsEmpty (G.obj.obj T)) :
    IsEmpty ((F ⟶[SSet.{u + 1}] G) _⦋0⦌) :=
  ⟨fun a => by
    obtain ⟨x⟩ := hF
    obtain ⟨y, -⟩ := levelComponent_surjective (action a T (levelComponent x))
    exact hG.elim y⟩

/-- Some mapping space of `Cat_n` from an object with an empty level to an object whose level
is nonempty has a vertex: the empty presheaf maps to the point. -/
theorem exists_hom_from_empty (n : ℕ) :
    ∃ (F G : inftyNCat.{0} n) (T : (Theta n)ᵒᵖ),
      Nonempty ((F ⟶[SSet.{1}] G) _⦋0⦌) ∧ IsEmpty (F.obj.obj T) ∧ Nonempty (G.obj.obj T) :=
  ⟨constObj n (TopCat.of PEmpty), constObj n (TopCat.of PUnit), op (cell n 0 (Nat.zero_le n)),
    ⟨ofHom (F := constObj n (TopCat.of PEmpty)) (G := constObj n (TopCat.of PUnit))
      ((Functor.const (Theta n)ᵒᵖ).map
        (TopCat.ofHom ⟨fun x => x.elim, continuous_of_discreteTopology⟩))⟩,
    inferInstanceAs (IsEmpty PEmpty), inferInstanceAs (Nonempty PUnit)⟩

/-- The two-point discrete space and the point are not equivalent in `Cat_n`: no two vertices
of the mapping spaces between their constant presheaves are inverse up to homotopy. -/
theorem not_isHomotopyInverse_bool_punit (n : ℕ)
    (a : (constObj n (TopCat.of Bool) ⟶[SSet.{1}] constObj n (TopCat.of PUnit)) _⦋0⦌)
    (b : (constObj n (TopCat.of PUnit) ⟶[SSet.{1}] constObj n (TopCat.of Bool)) _⦋0⦌) :
    ¬ IsHomotopyInverse a b := fun h => by
  let T : (Theta n)ᵒᵖ := op (cell n 0 (Nat.zero_le n))
  have hinj := (bijective_action_of_isHomotopyInverse h T).injective
  have hsub : ∀ c d : ZerothHomotopy (TopCat.toDeltaGenerated.obj
      ((constObj n (TopCat.of PUnit)).obj.obj T)), c = d := fun c d => by
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective d
    rfl
  have e : levelComponent (n := n) (T := T) (F := (constObj n (TopCat.of Bool)).obj) true =
      levelComponent (n := n) (T := T) (F := (constObj n (TopCat.of Bool)).obj) false :=
    hinj (hsub _ _)
  obtain ⟨γ⟩ := Quotient.exact e
  have : DiscreteTopology (TopCat.toDeltaGenerated.obj
      ((constObj n (TopCat.of Bool)).obj.obj T)) := discreteTopology_coreflection (TopCat.of Bool)
  exact Bool.false_ne_true
    (γ.target.symm.trans ((path_const γ.toContinuousMap 1).trans γ.source))

/-- The two ends of an edge of a mapping space act in the same way on the path components of
every level. -/
theorem action_δ_one_eq_action_δ_zero {F G : inftyNCat.{u} n} (e : (F ⟶[SSet.{u + 1}] G) _⦋1⦌)
    (T : (Theta n)ᵒᵖ) :
    action ((F ⟶[SSet.{u + 1}] G).δ 1 e) T = action ((F ⟶[SSet.{u + 1}] G).δ 0 e) T := by
  unfold action
  exact funext fun x => ConcreteCategory.congr_hom
    (MorphismProperty.hammockVertexValue_δ (levelComponents_isInvertedBy n T) e) x

/-- Two vertices of a mapping space in the same path component act in the same way on the path
components of every level. -/
theorem action_eq_of_π₀_mk_eq {F G : inftyNCat.{u} n} {a b : (F ⟶[SSet.{u + 1}] G) _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) (T : (Theta n)ᵒᵖ) : action a T = action b T := by
  unfold action
  exact funext fun x => ConcreteCategory.congr_hom
    (congrArg (MorphismProperty.hammockComponentValue (levelComponents_isInvertedBy n T)) h) x

/-- The mapping space from the point to the two-point discrete space is not connected: the two
points of the space give vertices in different path components. -/
theorem π₀_mk_ofHom_false_ne_π₀_mk_ofHom_true (n : ℕ) :
    SSet.π₀.mk (ofHom (F := constObj n (TopCat.of PUnit)) (G := constObj n (TopCat.of Bool))
        ((Functor.const (Theta n)ᵒᵖ).map (TopCat.ofHom ⟨fun _ => false, continuous_const⟩))) ≠
      SSet.π₀.mk (ofHom (F := constObj n (TopCat.of PUnit)) (G := constObj n (TopCat.of Bool))
        ((Functor.const (Theta n)ᵒᵖ).map (TopCat.ofHom ⟨fun _ => true, continuous_const⟩))) :=
  fun h => by
    let T : (Theta n)ᵒᵖ := op (cell n 0 (Nat.zero_le n))
    have h₁ := action_ofHom (F := constObj n (TopCat.of PUnit)) (G := constObj n (TopCat.of Bool))
      ((Functor.const (Theta n)ᵒᵖ).map (TopCat.ofHom ⟨fun _ => false, continuous_const⟩)) T
      PUnit.unit
    have h₂ := action_ofHom (F := constObj n (TopCat.of PUnit)) (G := constObj n (TopCat.of Bool))
      ((Functor.const (Theta n)ᵒᵖ).map (TopCat.ofHom ⟨fun _ => true, continuous_const⟩)) T
      PUnit.unit
    rw [action_eq_of_π₀_mk_eq h T] at h₁
    obtain ⟨γ⟩ := Quotient.exact (h₁.symm.trans h₂)
    have : DiscreteTopology (TopCat.toDeltaGenerated.obj
        ((constObj n (TopCat.of Bool)).obj.obj T)) := discreteTopology_coreflection (TopCat.of Bool)
    exact Bool.false_ne_true
      (γ.source.symm.trans ((path_const γ.toContinuousMap 1).symm.trans γ.target))

/-! ### The ∞-category of Segal sheaves -/

/-- A presheaf of spaces underlies an object of the ∞-category of Segal sheaves exactly when it
is a Segal sheaf. -/
theorem exists_segalSheaf_obj_eq_iff (F : (Theta n)ᵒᵖ ⥤ TopCat.{u}) :
    (∃ C : SegalSheaf.{u} n, C.obj = F) ↔ IsSegalSheaf F :=
  ⟨fun ⟨C, h⟩ => h ▸ C.property, fun h => ⟨⟨F, h⟩, rfl⟩⟩

/-- The nerve of the category with two isomorphic objects is a Segal sheaf, although it is not
an (∞,1)-category. -/
theorem exists_segalSheaf_obj_eq_colourNerve :
    (∃ C : SegalSheaf.{0} 1, C.obj = colourNerve Bool) ∧
      ¬ ∃ C : inftyNCat.{0} 1, C.obj = colourNerve Bool :=
  ⟨⟨⟨_, SegalSheafSanity.isSegalSheaf_colourNerve Bool⟩, rfl⟩, not_exists_obj_eq_colourNerve⟩

/-- The presheaf of binary relations on the vertices is no Segal sheaf. -/
theorem not_exists_segalSheaf_obj_eq_relationNerve :
    ¬ ∃ C : SegalSheaf.{0} 1, C.obj = relationNerve :=
  fun ⟨C, h⟩ => SegalSheafSanity.not_isSegalSheaf_relationNerve (h ▸ C.property)

/-- An (∞,n)-category, as a Segal sheaf. -/
def toSegalSheaf (F : inftyNCat.{u} n) : SegalSheaf.{u} n :=
  ⟨F.obj, F.property.1⟩

/-- The (∞,n)-categories form a full subcategory of the Segal sheaves: the mapping spaces are
the same. -/
theorem segalSheaf_hom_toSegalSheaf (F G : inftyNCat.{u} n) :
    (toSegalSheaf F ⟶[SSet.{u + 1}] toSegalSheaf G) = (F ⟶[SSet.{u + 1}] G) :=
  rfl

/-- A natural transformation of Segal sheaves, as a vertex of their mapping space. -/
def segalOfHom {F G : SegalSheaf.{u} n} (α : F.obj ⟶ G.obj) :
    (F ⟶[SSet.{u + 1}] G) _⦋0⦌ :=
  (levelwiseWeakEquivalences.{u} n).hammockOfHom α

/-- The composite of the vertices of two natural transformations of Segal sheaves is the vertex
of their composite. -/
theorem eComp_segalOfHom {F G H : SegalSheaf.{u} n} (α : F.obj ⟶ G.obj) (β : G.obj ⟶ H.obj) :
    (eComp SSet.{u + 1} F G H).app (op ⦋0⦌) (segalOfHom α, segalOfHom β) = segalOfHom (α ≫ β) :=
  (levelwiseWeakEquivalences.{u} n).hammockComp_hammockOfHom α β

/-- A map of Segal sheaves that is a weak homotopy equivalence at every object of `Θ_n` has an
inverse up to homotopy. -/
theorem exists_inverse_segalOfHom {F G : SegalSheaf.{u} n} (α : F.obj ⟶ G.obj)
    (hα : ∀ T : (Theta n)ᵒᵖ,
      DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (α.app T))) :
    ∃ b : (G ⟶[SSet.{u + 1}] F) _⦋0⦌,
      SSet.π₀.mk ((eComp SSet.{u + 1} F G F).app (op ⦋0⦌) (segalOfHom α, b)) =
          SSet.π₀.mk ((eId SSet.{u + 1} F).app (op ⦋0⦌) PUnit.unit) ∧
        SSet.π₀.mk ((eComp SSet.{u + 1} G F G).app (op ⦋0⦌) (b, segalOfHom α)) =
          SSet.π₀.mk ((eId SSet.{u + 1} G).app (op ⦋0⦌) PUnit.unit) :=
  ⟨(levelwiseWeakEquivalences.{u} n).hammockOfInv α hα,
    MorphismProperty.π₀_mk_hammockOfHom_comp_hammockOfInv α hα,
    MorphismProperty.π₀_mk_hammockOfInv_comp_hammockOfHom α hα⟩

/-- Equivalent Segal sheaves need not be isomorphic presheaves. -/
theorem exists_equivalent_segalSheaf_not_iso (n : ℕ) :
    ∃ (F G : SegalSheaf.{0} n) (a : (F ⟶[SSet.{1}] G) _⦋0⦌) (b : (G ⟶[SSet.{1}] F) _⦋0⦌),
      SSet.π₀.mk ((eComp SSet.{1} F G F).app (op ⦋0⦌) (a, b)) =
          SSet.π₀.mk ((eId SSet.{1} F).app (op ⦋0⦌) PUnit.unit) ∧
        SSet.π₀.mk ((eComp SSet.{1} G F G).app (op ⦋0⦌) (b, a)) =
          SSet.π₀.mk ((eId SSet.{1} G).app (op ⦋0⦌) PUnit.unit) ∧
        IsEmpty (F.obj ≅ G.obj) := by
  obtain ⟨F, G, a, b, h₁, h₂, h₃⟩ := exists_equivalent_not_iso n
  exact ⟨toSegalSheaf F, toSegalSheaf G, a, b, h₁, h₂, h₃⟩

/-- Nothing maps from a Segal sheaf with a nonempty level to one whose level is empty. -/
theorem isEmpty_segalSheaf_hom (F G : SegalSheaf.{u} n) (T : (Theta n)ᵒᵖ)
    (hF : Nonempty (F.obj.obj T)) (hG : IsEmpty (G.obj.obj T)) :
    IsEmpty ((F ⟶[SSet.{u + 1}] G) _⦋0⦌) :=
  ⟨fun a => by
    obtain ⟨x⟩ := hF
    obtain ⟨y, -⟩ := levelComponent_surjective
      (MorphismProperty.hammockVertexValue (levelComponents_isInvertedBy n T) a (levelComponent x))
    exact hG.elim y⟩

/-- A mapping space of Segal sheaves has its source on the left: some vertex runs from a sheaf
with an empty level to one whose level is nonempty. -/
theorem exists_segalSheaf_hom_from_empty (n : ℕ) :
    ∃ (F G : SegalSheaf.{0} n) (T : (Theta n)ᵒᵖ),
      Nonempty ((F ⟶[SSet.{1}] G) _⦋0⦌) ∧ IsEmpty (F.obj.obj T) ∧ Nonempty (G.obj.obj T) := by
  obtain ⟨F, G, T, h₁, h₂, h₃⟩ := exists_hom_from_empty n
  exact ⟨toSegalSheaf F, toSegalSheaf G, T, h₁, h₂, h₃⟩

/-! ### The ∞-category of flagged (∞,n)-categories -/

/-- A sequence of (∞,n)-categories underlies an object of the ∞-category of flagged
(∞,n)-categories exactly when it is flagged. -/
theorem exists_flagged_obj_eq_iff (C : Fin (n + 1) ⥤ UnivalentSegalSheaf.{u} n) :
    (∃ A : FlaggedInftyNCategory.{u} n, A.obj = C) ↔ IsFlagged C :=
  ⟨fun ⟨A, h⟩ => h ▸ A.property, fun h => ⟨⟨C, h⟩, rfl⟩⟩

/-- The objectwise weak equivalences between sequences of presheaves of spaces. -/
abbrev seqWeq (n : ℕ) : MorphismProperty (Fin (n + 1) ⥤ (Theta n)ᵒᵖ ⥤ TopCat.{u}) :=
  (levelwiseWeakEquivalences.{u} n).functorCategory (Fin (n + 1))

instance : (seqWeq.{u} n).ContainsIdentities :=
  ⟨fun _ _ => levelwiseWeakEquivalences_containsIdentities.{u}.id_mem _⟩

/-- Every space gives a flagged (∞,n)-category: the constant sequence at its constant
presheaf. -/
def constFlagged (n : ℕ) (X : TopCat.{u}) : FlaggedInftyNCategory.{u} n :=
  ⟨(Functor.const (Fin (n + 1))).obj
    ⟨(Functor.const (Theta n)ᵒᵖ).obj X, SegalSheafSanity.isUnivalentSegalSheaf_const X⟩,
    SegalSheafSanity.isFlagged_const X _⟩

/-- The sequence of presheaves of spaces under a flagged (∞,n)-category. -/
abbrev underlyingSeq (A : FlaggedInftyNCategory.{u} n) :
    Fin (n + 1) ⥤ (Theta n)ᵒᵖ ⥤ TopCat.{u} :=
  A.obj ⋙ ObjectProperty.ι _

/-- A transformation of sequences, as a vertex of the mapping space. -/
def flaggedOfHom {A B : FlaggedInftyNCategory.{u} n} (α : underlyingSeq A ⟶ underlyingSeq B) :
    (A ⟶[SSet.{u + 1}] B) _⦋0⦌ :=
  (seqWeq.{u} n).hammockOfHom α

/-- The identity transformation gives the identity vertex. -/
theorem eId_eq_flaggedOfHom_id (A : FlaggedInftyNCategory.{u} n) :
    (eId SSet.{u + 1} A).app (op ⦋0⦌) PUnit.unit = flaggedOfHom (𝟙 (underlyingSeq A)) :=
  ((seqWeq.{u} n).hammockOfHom_id (underlyingSeq A)).symm

/-- The composite of the vertices of two transformations of sequences is the vertex of their
composite. -/
theorem eComp_flaggedOfHom {A B C : FlaggedInftyNCategory.{u} n}
    (α : underlyingSeq A ⟶ underlyingSeq B) (β : underlyingSeq B ⟶ underlyingSeq C) :
    (eComp SSet.{u + 1} A B C).app (op ⦋0⦌) (flaggedOfHom α, flaggedOfHom β) =
      flaggedOfHom (α ≫ β) :=
  (seqWeq.{u} n).hammockComp_hammockOfHom α β

/-- The flagged (∞,n)-categories of the point and of the unit interval are equivalent: the
vertex of the inclusion of `0` has an inverse up to homotopy. Their sequences are not
isomorphic. -/
theorem exists_equivalent_flagged_not_iso (n : ℕ) :
    ∃ (A B : FlaggedInftyNCategory.{0} n) (a : (A ⟶[SSet.{1}] B) _⦋0⦌)
      (b : (B ⟶[SSet.{1}] A) _⦋0⦌),
      SSet.π₀.mk ((eComp SSet.{1} A B A).app (op ⦋0⦌) (a, b)) =
          SSet.π₀.mk ((eId SSet.{1} A).app (op ⦋0⦌) PUnit.unit) ∧
        SSet.π₀.mk ((eComp SSet.{1} B A B).app (op ⦋0⦌) (b, a)) =
          SSet.π₀.mk ((eId SSet.{1} B).app (op ⦋0⦌) PUnit.unit) ∧
        IsEmpty (A.obj ≅ B.obj) := by
  let α : underlyingSeq (constFlagged n (TopCat.of PUnit.{1})) ⟶
      underlyingSeq (constFlagged n (TopCat.of unitInterval)) :=
    { app := fun _ => (Functor.const (Theta n)ᵒᵖ).map (TopCat.ofHom zeroMap)
      naturality := fun _ _ _ => rfl }
  have hα : seqWeq.{0} n α := fun _ _ => weq_zeroMap
  refine ⟨constFlagged n (TopCat.of PUnit.{1}), constFlagged n (TopCat.of unitInterval),
    flaggedOfHom α, (seqWeq.{0} n).hammockOfInv α hα,
    MorphismProperty.π₀_mk_hammockOfHom_comp_hammockOfInv α hα,
    MorphismProperty.π₀_mk_hammockOfInv_comp_hammockOfHom α hα, ⟨fun e => ?_⟩⟩
  have h := ConcreteCategory.congr_hom
    (((ObjectProperty.ι _).mapIso (e.app 0)).app (op (cell n 0 (Nat.zero_le n)))).inv_hom_id
  exact zero_ne_one (α := unitInterval) ((h (0 : unitInterval)).symm.trans (h (1 : unitInterval)))

/-- The mapping spaces of flagged (∞,n)-categories are not discrete: some edge ends at the
identity of the interval and starts at another vertex. -/
theorem exists_flagged_edge_δ_zero_eq_eId_and_δ_one_ne (n : ℕ) :
    ∃ (A : FlaggedInftyNCategory.{0} n) (e : (A ⟶[SSet.{1}] A) _⦋1⦌),
      (A ⟶[SSet.{1}] A).δ 0 e = (eId SSet.{1} A).app (op ⦋0⦌) PUnit.unit ∧
        (A ⟶[SSet.{1}] A).δ 1 e ≠ (eId SSet.{1} A).app (op ⦋0⦌) PUnit.unit := by
  let A : FlaggedInftyNCategory.{0} n := constFlagged n (TopCat.of unitInterval)
  let α : underlyingSeq (constFlagged n (TopCat.of PUnit.{1})) ⟶ underlyingSeq A :=
    { app := fun _ => (Functor.const (Theta n)ᵒᵖ).map (TopCat.ofHom zeroMap)
      naturality := fun _ _ _ => rfl }
  have hα : seqWeq.{0} n α := fun _ _ => weq_zeroMap
  refine ⟨A, MorphismProperty.hammockInvHomEdge α hα,
    MorphismProperty.hammockInvHomEdge_δ_zero α hα, ?_⟩
  exact MorphismProperty.hammockInvHomEdge_δ_one_ne
    ((evaluation _ _).obj 0 ⋙
      (evaluation (Theta n)ᵒᵖ TopCat.{0}).obj (op (cell n 0 (Nat.zero_le n))) ⋙ forget TopCat)
    α hα (1 : unitInterval) fun _ => zero_ne_one (α := unitInterval)

/-- The path components of the level `T` of the `k`-th term of a sequence, as a functor. -/
def seqComponents (n : ℕ) (k : Fin (n + 1)) (T : (Theta n)ᵒᵖ) :
    (Fin (n + 1) ⥤ (Theta n)ᵒᵖ ⥤ TopCat.{u}) ⥤ Type u :=
  (evaluation _ _).obj k ⋙ levelComponents n T

/-- Nothing maps from a flagged (∞,n)-category with a nonempty level in some term to one in
which that level of that term is empty. -/
theorem isEmpty_flagged_hom (A B : FlaggedInftyNCategory.{u} n) (k : Fin (n + 1))
    (T : (Theta n)ᵒᵖ) (hA : Nonempty ((A.obj.obj k).obj.obj T))
    (hB : IsEmpty ((B.obj.obj k).obj.obj T)) :
    IsEmpty ((A ⟶[SSet.{u + 1}] B) _⦋0⦌) :=
  ⟨fun a => by
    have hinv : (seqWeq.{u} n).IsInvertedBy (seqComponents n k T) :=
      fun _ _ _ hα => levelComponents_isInvertedBy n T _ (hα k)
    obtain ⟨x⟩ := hA
    obtain ⟨y, -⟩ := levelComponent_surjective
      (MorphismProperty.hammockVertexValue hinv a (levelComponent x))
    exact hB.elim y⟩

/-- The flagged (∞,1)-categories are not all the sequences: the constant sequence at the nerve
of the natural numbers is none, as its first term is no ∞-groupoid. -/
theorem not_exists_flagged_obj_eq_natNerve (hN : IsUnivalentSegalSheaf natNerve) :
    ¬ ∃ A : FlaggedInftyNCategory.{0} 1, A.obj = (Functor.const (Fin (1 + 1))).obj
      (⟨natNerve, hN⟩ : UnivalentSegalSheaf.{0} 1) := by
  rintro ⟨A, hA⟩
  exact SegalSheafSanity.not_isFlagged_const_natNerve hN (hA ▸ A.property)

/-- The inclusion of a point in the two truth values, a map of ∞-groupoids that is not onto the
objects, is the sequence of no flagged (∞,1)-category. -/
theorem not_exists_flagged_obj_eq_mk₁
    (hP : IsUnivalentSegalSheaf ((Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of PUnit)))
    (hB : IsUnivalentSegalSheaf ((Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of Bool))) :
    ¬ ∃ A : FlaggedInftyNCategory.{0} 1, A.obj = ComposableArrows.mk₁
      (X₀ := (⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of PUnit), hP⟩ :
        UnivalentSegalSheaf.{0} 1))
      (X₁ := ⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of Bool), hB⟩)
      (ObjectProperty.homMk ((Functor.const (Theta 1)ᵒᵖ).map
        (TopCat.ofHom (ContinuousMap.const PUnit true)))) := by
  rintro ⟨A, hA⟩
  exact SegalSheafSanity.not_isFlagged_mk₁_const_punit_bool hP hB (hA ▸ A.property)

/-- The flag `Bool → ∗`: two objects over the one object of the point. -/
def boolPointFlag : FlaggedInftyNCategory.{0} 1 :=
  ⟨ComposableArrows.mk₁
    (X₀ := (⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of Bool),
      SegalSheafSanity.isUnivalentSegalSheaf_const _⟩ : UnivalentSegalSheaf.{0} 1))
    (X₁ := ⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of PUnit),
      SegalSheafSanity.isUnivalentSegalSheaf_const _⟩)
    (ObjectProperty.homMk ((Functor.const (Theta 1)ᵒᵖ).map
      (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit)))),
    SegalSheafSanity.isFlagged_mk₁_const_bool_punit _ _⟩

/-- The action of a vertex of a mapping space on the path components of the objects of the first
term. -/
noncomputable def firstTermAction {A B : FlaggedInftyNCategory.{u} n}
    (a : (A ⟶[SSet.{u + 1}] B) _⦋0⦌) :
    (seqComponents.{u} n 0 (op (cell n 0 (Nat.zero_le n)))).obj (underlyingSeq A) ⟶
      (seqComponents.{u} n 0 (op (cell n 0 (Nat.zero_le n)))).obj (underlyingSeq B) :=
  MorphismProperty.hammockVertexValue (W := seqWeq.{u} n)
    (G := seqComponents.{u} n 0 (op (cell n 0 (Nat.zero_le n))))
    (fun _ _ _ hα => levelComponents_isInvertedBy n _ _ (hα 0)) a

/-- A map of flags that is an equivalence on the last terms need not be invertible: from the
non-constant flag `Bool → ∗` to the constant flag of the point the map is an equivalence at the
last index, and no two vertices between the two flags compose to the identity of `Bool → ∗` up
to homotopy. -/
theorem exists_flagged_top_equivalence_not_invertible :
    ∃ (A B : FlaggedInftyNCategory.{0} 1)
      (α : A.obj ⋙ ObjectProperty.ι _ ⟶ B.obj ⋙ ObjectProperty.ι _),
      (∀ T : (Theta 1)ᵒᵖ, DeltaGenerated.weakHomotopyEquivalences
        (TopCat.toDeltaGenerated.map ((α.app (Fin.last 1)).app T))) ∧
      ∀ (a : (A ⟶[SSet.{1}] B) _⦋0⦌) (b : (B ⟶[SSet.{1}] A) _⦋0⦌),
        SSet.π₀.mk ((eComp SSet.{1} A B A).app (op ⦋0⦌) (a, b)) ≠
          SSet.π₀.mk ((eId SSet.{1} A).app (op ⦋0⦌) PUnit.unit) := by
  refine ⟨boolPointFlag, constFlagged 1 (TopCat.of PUnit),
    ComposableArrows.homMk₁
      ((Functor.const (Theta 1)ᵒᵖ).map (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit)))
      (𝟙 _) rfl,
    fun T => levelwiseWeakEquivalences_containsIdentities.id_mem _ T, fun a b h => ?_⟩
  have hinv : (seqWeq.{0} 1).IsInvertedBy
      (seqComponents 1 0 (op (cell 1 0 (Nat.zero_le 1)))) :=
    fun _ _ _ hα => levelComponents_isInvertedBy 1 _ _ (hα 0)
  have e : firstTermAction a ≫ firstTermAction b = 𝟙 _ :=
    (MorphismProperty.hammockVertexValue_comp hinv a b).symm.trans
      ((congrArg (MorphismProperty.hammockComponentValue hinv) h).trans
        (MorphismProperty.hammockVertexValue_id hinv _))
  let T : (Theta 1)ᵒᵖ := op (cell 1 0 (Nat.zero_le 1))
  have hsub : ∀ c d : ZerothHomotopy (TopCat.toDeltaGenerated.obj
      ((constObj 1 (TopCat.of PUnit)).obj.obj T)), c = d := fun c d => by
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective d
    rfl
  have hl : Function.LeftInverse (fun c => firstTermAction b c) (fun c => firstTermAction a c) :=
    fun c => congrArg (fun g => g c) e
  have e' : levelComponent (n := 1) (T := T) (F := (constObj 1 (TopCat.of Bool)).obj) true =
      levelComponent (n := 1) (T := T) (F := (constObj 1 (TopCat.of Bool)).obj) false :=
    hl.injective (hsub _ _)
  obtain ⟨γ⟩ := Quotient.exact e'
  have : DiscreteTopology (TopCat.toDeltaGenerated.obj
      ((constObj 1 (TopCat.of Bool)).obj.obj T)) := discreteTopology_coreflection (TopCat.of Bool)
  exact Bool.false_ne_true
    (γ.target.symm.trans ((path_const γ.toContinuousMap 1).trans γ.source))

/-- Terminology 2.23 on a flagged (∞,2)-category: in each term the space of boundaries of a
`2`-cell is the homotopy pullback `C(c_1) ×ʰ_{C(∂c_1)} C(c_1)`, and that of a `0`-cell is a
point. -/
theorem flagged_cellBoundarySpace (A : FlaggedInftyNCategory.{u} 2) (k : Fin (2 + 1)) :
    (cellBoundarySpace.{u} 2 0 (Nat.zero_le 2)).obj.obj (A.obj.obj k).obj = TopCat.of PUnit ∧
      (cellBoundarySpace.{u} 2 (1 + 1) le_rfl).obj.obj (A.obj.obj k).obj =
        TopCat.of (ContinuousMap.HomotopyPullback
          ((cellBoundarySpace.{u} 2 1 one_le_two).restrict.app (A.obj.obj k).obj).hom
          ((cellBoundarySpace.{u} 2 1 one_le_two).restrict.app (A.obj.obj k).obj).hom) :=
  ⟨SegalSheafSanity.cellBoundarySpace_zero_obj _,
    SegalSheafSanity.cellBoundarySpace_two_obj le_rfl _⟩

end CategoryTheory.Theta.InftyNCatSanity
