/-
Cutting objects into pieces of finitely many kinds, family by family.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Restricted
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-!
# Families cut into pieces

When every object with a property is covered disjointly by pieces of given kinds, a family of
such objects has a family of pieces over it.  If every morphism from a piece into an object goes
into one of its pieces, the morphisms from families of pieces into the family are those into the
family of its pieces, continuously; so the morphisms of families act on the families of pieces.

* `FamClass.pieces`: the family of pieces of given kinds.
* `Cutting`: pieces for every object with a property; `Cutting.flatColour`, `Cutting.union`: the
  family of pieces over a family.
* `Cutting.IsSeparated`: every morphism from a piece goes into one piece.
* `Cutting.lift`: the morphism of the families of pieces of a morphism of families.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Topology

noncomputable section

namespace FactorizationHomology.Bridge

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {κ : Type}

/-- The family of pieces of the given kinds. -/
abbrev FamClass.pieces (Q : FamClass U hC) (piece : κ → C) {n : ℕ} (c : Fin n → κ) : Q.Wide :=
  ⟨⟨n, fun i => piece (c i)⟩⟩

/-- For every object with a property, finitely many pieces of given kinds embedded in it with
disjoint images. -/
structure Cutting (U : C ⥤ Type u) (piece : κ → C) (P : C → Prop) where
  /-- The number of pieces. -/
  card : ∀ M, P M → ℕ
  /-- The kinds of the pieces. -/
  colour : ∀ M h, Fin (card M h) → κ
  /-- The pieces. -/
  incl : ∀ M h a, piece (colour M h a) ⟶ M
  injective : ∀ M h a, Function.Injective (U.map (incl M h a))
  disjoint : ∀ M h a b, a ≠ b →
    Disjoint (Set.range (U.map (incl M h a))) (Set.range (U.map (incl M h b)))

namespace Cutting

variable {Q : FamClass U hC} {piece : κ → C} {P : C → Prop} (d : Cutting U piece P)

/-- The number of pieces of a member. -/
abbrev memberCard (X : {X : Q.Wide // ∀ i, P (X.fam.2 i)}) (j : Fin X.1.fam.1) : ℕ :=
  d.card (X.1.fam.2 j) (X.2 j)

/-- The number of pieces over a family. -/
abbrev flatCard (X : {X : Q.Wide // ∀ i, P (X.fam.2 i)}) : ℕ :=
  ∑ j, d.memberCard X j

section Flat

variable (X : {X : Q.Wide // ∀ i, P (X.fam.2 i)})

/-- The member of a piece and its place there. -/
def place : (Σ j, Fin (d.memberCard X j)) ≃ Fin (d.flatCard X) :=
  finSigmaFinEquiv

/-- The kinds of the pieces over a family. -/
def flatColour (i : Fin (d.flatCard X)) : κ :=
  d.colour _ (X.2 _) ((d.place X).symm i).2

/-- The pieces over a family, as one morphism of families. -/
def union : (Q.pieces piece (d.flatColour X)).fam ⟶ X.1.fam :=
  ⟨fun i => Sum.inr ⟨((d.place X).symm i).1, d.incl _ _ ((d.place X).symm i).2⟩, by
    refine ⟨fun i j f h => ?_, fun i i' j f f' hne h h' => ?_⟩
    · obtain ⟨rfl, hf⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl := eq_of_heq hf
      exact d.injective _ _ _
    · have key : ∀ (p p' : Σ j, Fin (d.memberCard X j)), p ≠ p' →
          ∀ (f : piece (d.colour _ (X.2 p.1) p.2) ⟶ X.1.fam.2 j)
            (f' : piece (d.colour _ (X.2 p'.1) p'.2) ⟶ X.1.fam.2 j),
            (⟨p.1, d.incl _ _ p.2⟩ : Σ l, (piece (d.colour _ (X.2 p.1) p.2) ⟶ X.1.fam.2 l)) =
              ⟨j, f⟩ →
            (⟨p'.1, d.incl _ _ p'.2⟩ : Σ l, (piece (d.colour _ (X.2 p'.1) p'.2) ⟶ X.1.fam.2 l)) =
              ⟨j, f'⟩ → Disjoint (Set.range (U.map f)) (Set.range (U.map f')) := by
        rintro ⟨l, a⟩ ⟨l', a'⟩ hp f f' e e'
        obtain ⟨rfl, hf⟩ := Sigma.mk.inj e
        obtain ⟨rfl, hf'⟩ := Sigma.mk.inj e'
        obtain rfl := eq_of_heq hf
        obtain rfl := eq_of_heq hf'
        exact d.disjoint _ _ a a' fun h => hp (congrArg (Sigma.mk _) h)
      exact key _ _ (fun e => hne ((d.place X).symm.injective e)) f f'
        (Sum.inr.inj h) (Sum.inr.inj h')⟩

theorem flatColour_place (j : Fin X.1.fam.1) (b : Fin (d.memberCard X j)) :
    d.flatColour X (d.place X ⟨j, b⟩) = d.colour _ (X.2 j) b :=
  congrArg (fun p : Σ j, Fin (d.memberCard X j) => d.colour _ (X.2 p.1) p.2)
    ((d.place X).symm_apply_apply ⟨j, b⟩)

theorem index_union (i : Fin (d.flatCard X)) :
    Fam.Hom.index (d.union X) i = some ((d.place X).symm i).1 :=
  rfl

theorem union_place (j : Fin X.1.fam.1) (b : Fin (d.memberCard X j)) :
    (d.union X).1 (d.place X ⟨j, b⟩) =
      Sum.inr ⟨j, eqToHom (congrArg piece (d.flatColour_place X j b)) ≫
        d.incl _ (X.2 j) b⟩ := by
  have key : ∀ (p : Σ j, Fin (d.memberCard X j)) (e : p = ⟨j, b⟩),
      (Sum.inr ⟨p.1, d.incl _ (X.2 p.1) p.2⟩ :
        PUnit.{u + 1} ⊕ (Σ l, (piece (d.colour _ (X.2 p.1) p.2) ⟶ X.1.fam.2 l))) =
        Sum.inr ⟨j, eqToHom (congrArg (fun p => piece (d.colour _ (X.2 p.1) p.2)) e) ≫
          d.incl _ (X.2 j) b⟩ := by
    rintro _ rfl
    rw [eqToHom_refl, Category.id_comp]
  exact key _ ((d.place X).symm_apply_apply ⟨j, b⟩)

end Flat

variable (Q) in
/-- Every morphism from a piece into an object with the property goes into exactly one of its
pieces, in an open set of morphisms, and the class does not see the difference. -/
structure IsSeparated : Prop where
  isOpenEmbedding : ∀ (a : κ) M h b,
    IsOpenEmbedding fun g : piece a ⟶ piece (d.colour M h b) => g ≫ d.incl M h b
  exists_factor : ∀ (a : κ) M h (f : piece a ⟶ M), ∃ b g, g ≫ d.incl M h b = f
  eq_of_factor : ∀ (a : κ) M h b b' (g : piece a ⟶ piece (d.colour M h b))
    (g' : piece a ⟶ piece (d.colour M h b')),
    g ≫ d.incl M h b = g' ≫ d.incl M h b' → b = b'
  mem_union : ∀ X : {X : Q.Wide // ∀ i, P (X.fam.2 i)}, Q.mem (d.union X)
  mem_of_comp : ∀ {n : ℕ} (c : Fin n → κ) (X : {X : Q.Wide // ∀ i, P (X.fam.2 i)})
    (G : (Q.pieces piece c).fam ⟶ (Q.pieces piece (d.flatColour X)).fam),
    Q.mem (G ≫ d.union X) → Q.mem G

namespace IsSeparated

variable {d} (hd : d.IsSeparated Q)
include hd

section Member

variable (a : κ) (M : C) (h : P M)

/-- A morphism from a piece is its piece and the morphism into that piece. -/
def factorHomeomorph : (Σ b, (piece a ⟶ piece (d.colour M h b))) ≃ₜ (piece a ⟶ M) := by
  refine IsHomeomorph.homeomorph (fun p : Σ b, (piece a ⟶ piece (d.colour M h b)) =>
      p.2 ≫ d.incl M h p.1)
    ⟨continuous_sigma fun b => (hd.isOpenEmbedding a M h b).continuous,
      isOpenMap_sigma.2 fun b => (hd.isOpenEmbedding a M h b).isOpenMap, ?_, fun f => ?_⟩
  · rintro ⟨b, g⟩ ⟨b', g'⟩ e
    obtain rfl := hd.eq_of_factor a M h b b' g g' e
    exact congrArg (Sigma.mk b) ((hd.isOpenEmbedding a M h b).injective e)
  · obtain ⟨b, g, e⟩ := hd.exists_factor a M h f
    exact ⟨⟨b, g⟩, e⟩

end Member

variable {n : ℕ} (c : Fin n → κ) (X : {X : Q.Wide // ∀ i, P (X.fam.2 i)})

/-- The morphisms into members as morphisms into the pieces over the family. -/
def toPieces (i : Fin n) :
    C(Fam.Component (Q.pieces piece c).fam X.1.fam i,
      Fam.Component (Q.pieces piece c).fam (Q.pieces piece (d.flatColour X)).fam i) where
  toFun := Sum.map id fun p =>
    let q := (hd.factorHomeomorph (c i) _ (X.2 p.1)).symm p.2
    ⟨d.place X ⟨p.1, q.1⟩, q.2 ≫ eqToHom (congrArg piece (d.flatColour_place X p.1 q.1).symm)⟩
  continuous_toFun := by
    refine continuous_id.sumMap (continuous_sigma fun j => ?_)
    have h₁ : Continuous fun p : Σ b, (piece (c i) ⟶ piece (d.colour _ (X.2 j) b)) =>
        (⟨d.place X ⟨j, p.1⟩, p.2 ≫ eqToHom (congrArg piece (d.flatColour_place X j p.1).symm)⟩ :
            Σ l, (piece (c i) ⟶ piece (d.flatColour X l))) :=
      continuous_sigma fun b =>
        (continuous_sigmaMk (σ := fun l => piece (c i) ⟶ piece (d.flatColour X l))
          (i := d.place X ⟨j, b⟩)).comp
            ((hC _ _ _).comp (continuous_id.prodMk (continuous_const
              (y := eqToHom (congrArg piece (d.flatColour_place X j b).symm)))) :)
    exact h₁.comp (hd.factorHomeomorph (c i) _ (X.2 j)).symm.continuous

theorem toPieces_factor (i : Fin n) (j : Fin X.1.fam.1) (b : Fin (d.memberCard X j))
    (g : piece (c i) ⟶ piece (d.colour _ (X.2 j) b)) :
    hd.toPieces c X i (Sum.inr ⟨j, g ≫ d.incl _ (X.2 j) b⟩) =
      Sum.inr ⟨d.place X ⟨j, b⟩, g ≫ eqToHom (congrArg piece (d.flatColour_place X j b).symm)⟩ :=
  congrArg (fun q : Σ b, (piece (c i) ⟶ piece (d.colour _ (X.2 j) b)) =>
      (Sum.inr ⟨d.place X ⟨j, q.1⟩,
        q.2 ≫ eqToHom (congrArg piece (d.flatColour_place X j q.1).symm)⟩ :
          Fam.Component (Q.pieces piece c).fam (Q.pieces piece (d.flatColour X)).fam i))
    ((hd.factorHomeomorph (c i) _ (X.2 j)).symm_apply_apply ⟨b, g⟩)

theorem compComponent_toPieces (i : Fin n)
    (F : Fam.Component (Q.pieces piece c).fam X.1.fam i) :
    Fam.compComponent (hd.toPieces c X i F) (d.union X).1 = F := by
  rcases F with ⟨⟩ | ⟨j, f⟩
  · rfl
  · obtain ⟨b, g, rfl⟩ := hd.exists_factor (c i) _ (X.2 j) f
    refine (Fam.compComponent_eq_inr_iff _ _ _ _).2
      ⟨_, _, _, hd.toPieces_factor c X i j b g, d.union_place X j b, ?_⟩
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem toPieces_compComponent (i : Fin n)
    (G : Fam.Component (Q.pieces piece c).fam (Q.pieces piece (d.flatColour X)).fam i) :
    hd.toPieces c X i (Fam.compComponent G (d.union X).1) = G := by
  rcases G with ⟨⟩ | ⟨l, g⟩
  · rfl
  · obtain ⟨⟨j, b⟩, rfl⟩ := (d.place X).surjective l
    obtain ⟨g', rfl⟩ : ∃ g' : piece (c i) ⟶ piece (d.colour _ (X.2 j) b),
        g = g' ≫ eqToHom (congrArg piece (d.flatColour_place X j b).symm) :=
      ⟨g ≫ eqToHom (congrArg piece (d.flatColour_place X j b)), by
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩
    rw [(Fam.compComponent_eq_inr_iff (Z := X.1.fam) _ _ j (g' ≫ d.incl _ (X.2 j) b)).2
      ⟨_, _, _, rfl, d.union_place X j b, by
        rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]⟩]
    exact hd.toPieces_factor c X i j b g'

theorem isHom_toPieces (F : (Q.pieces piece c).fam ⟶ X.1.fam) :
    Fam.IsHom fun i => hd.toPieces c X i (F.1 i) := by
  refine ⟨fun i l g e => ?_, fun i i' l g g' hne e e' => ?_⟩
  · obtain ⟨⟨j, b⟩, rfl⟩ := (d.place X).surjective l
    obtain ⟨j', f, hF, hinj⟩ : ∃ j' f, F.1 i = Sum.inr ⟨j', f⟩ ∧
        (Function.Injective (U.map f) → Function.Injective (U.map g)) := by
      have hc := hd.compComponent_toPieces c X i (F.1 i)
      rw [show hd.toPieces c X i (F.1 i) = _ from e] at hc
      obtain ⟨u, hu⟩ : ∃ u : piece (d.flatColour X (d.place X ⟨j, b⟩)) ⟶
          X.1.fam.2 ((d.place X).symm (d.place X ⟨j, b⟩)).1,
          (d.union X).1 (d.place X ⟨j, b⟩) = Sum.inr ⟨_, u⟩ := ⟨_, rfl⟩
      refine ⟨_, g ≫ u, hc.symm.trans ((Fam.compComponent_eq_inr_iff _ _ _ _).2
        ⟨_, g, u, rfl, hu, rfl⟩), fun h x y hxy => h ?_⟩
      rw [U.map_comp_apply, U.map_comp_apply, hxy]
    exact hinj (F.2.1 i j' f hF)
  · obtain ⟨u, hu⟩ : ∃ u, (d.union X).1 l = Sum.inr ⟨((d.place X).symm l).1, u⟩ := ⟨_, rfl⟩
    have hF : ∀ {m : Fin n} (k : piece (c m) ⟶ piece (d.flatColour X l)),
        hd.toPieces c X m (F.1 m) = Sum.inr ⟨l, k⟩ → F.1 m = Sum.inr ⟨_, k ≫ u⟩ := by
      intro m k hk
      rw [← hd.compComponent_toPieces c X m (F.1 m), hk]
      exact (Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨_, k, u, rfl, hu, rfl⟩
    have hdisj := F.2.2 i i' _ _ _ hne (hF g e) (hF g' e')
    rw [Fam.range_map_comp, Fam.range_map_comp] at hdisj
    exact Set.disjoint_image_iff ((d.union X).2.1 _ _ u hu) |>.1 hdisj

/-- The morphisms into the pieces over a family are those into the family. -/
def homeomorph : (Q.pieces piece c ⟶ Q.pieces piece (d.flatColour X)) ≃ₜ
    (Q.pieces piece c ⟶ X.1) where
  toFun G := G ≫ ⟨d.union X, hd.mem_union X⟩
  invFun F := ⟨⟨_, hd.isHom_toPieces c X F.1⟩, hd.mem_of_comp c X _
    ((Subtype.ext (funext fun i => hd.compComponent_toPieces c X i (F.1.1 i)) :
      (⟨_, hd.isHom_toPieces c X F.1⟩ : (Q.pieces piece c).fam ⟶
        (Q.pieces piece (d.flatColour X)).fam) ≫ d.union X = F.1).symm ▸ F.2)⟩
  left_inv G := FamClass.wide_ext
    (Subtype.ext (funext fun i => hd.toPieces_compComponent c X i (G.1.1 i)))
  right_inv F := FamClass.wide_ext
    (Subtype.ext (funext fun i => hd.compComponent_toPieces c X i (F.1.1 i)))
  continuous_toFun := (Q.continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const)
  continuous_invFun := continuous_induced_rng.2 (Continuous.subtype_mk
    (continuous_pi fun i => (hd.toPieces c X i).continuous.comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_induced_dom))) _)

/-- The pieces over a family, in the class. -/
def unionHom : Q.pieces piece (d.flatColour X) ⟶ X.1 :=
  ⟨d.union X, hd.mem_union X⟩

variable {X} {Y Z : {X : Q.Wide // ∀ i, P (X.fam.2 i)}}

/-- The morphism of the families of pieces of a morphism of families. -/
def lift : C(X.1 ⟶ Y.1, Q.pieces piece (d.flatColour X) ⟶ Q.pieces piece (d.flatColour Y)) :=
  ⟨fun f => (hd.homeomorph _ Y).symm (hd.unionHom X ≫ f),
    (hd.homeomorph _ Y).symm.continuous.comp
      ((Q.continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id))⟩

theorem lift_comp_unionHom (f : X.1 ⟶ Y.1) :
    hd.lift f ≫ hd.unionHom Y = hd.unionHom X ≫ f :=
  (hd.homeomorph _ Y).apply_symm_apply _

theorem lift_unique (f : X.1 ⟶ Y.1)
    (G : Q.pieces piece (d.flatColour X) ⟶ Q.pieces piece (d.flatColour Y))
    (h : G ≫ hd.unionHom Y = hd.unionHom X ≫ f) : hd.lift f = G :=
  (hd.homeomorph _ Y).injective ((hd.lift_comp_unionHom f).trans h.symm)

theorem lift_id (X : {X : Q.Wide // ∀ i, P (X.fam.2 i)}) : hd.lift (𝟙 X.1) = 𝟙 _ :=
  hd.lift_unique _ _ ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem lift_comp (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) : hd.lift f ≫ hd.lift g = hd.lift (f ≫ g) :=
  (hd.lift_unique _ _ (by
    rw [Category.assoc, lift_comp_unionHom, ← Category.assoc, lift_comp_unionHom,
      Category.assoc])).symm

theorem index_lift (f : X.1 ⟶ Y.1) (i : Fin (d.flatCard X)) :
    (Fam.Hom.index (hd.lift f).1 i).map (fun l => ((d.place Y).symm l).1) =
      Fam.Hom.index f.1 ((d.place X).symm i).1 := by
  have h := congrArg (fun G : Q.pieces piece (d.flatColour X) ⟶ Y.1 => Fam.Hom.index G.1 i)
    (hd.lift_comp_unionHom f)
  change Fam.Hom.index ((hd.lift f).1 ≫ d.union Y) i =
    Fam.Hom.index (d.union X ≫ f.1) i at h
  rw [Fam.Hom.index_comp, Fam.Hom.index_comp] at h
  exact (Option.map_eq_bind).trans h

end IsSeparated

end Cutting

end FactorizationHomology.Bridge

end
