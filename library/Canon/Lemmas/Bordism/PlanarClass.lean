/-
Planar bordisms of dimension two: genus zero, every component meeting an end.
-/
import Canon.Lemmas.Bordism.GeometricSplit
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.GenusZero
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Planar bordisms

A two-dimensional bordism is *planar* (`BordismB.IsPlanar`) when each of its components has genus
zero, for the genus `BordismB.genus`, and contains a circle of one of the two ends; a class of
bordisms is planar (`BordismB.Hom.IsPlanar`) when it is the class of a planar bordism.  The genus
is monotone under gluing, so a piece of a planar gluing cannot contain a handle, and the first
piece of a planar gluing with empty incoming end is planar.

## Main results

* `BordismB.IsPlanar.of_equiv`, `BordismB.Hom.isPlanar_mk_iff`: planarity is a property of the
  class.
* `BordismB.IsGluing.genus_left_le`, `BordismB.IsGluing.genus_right_le`: the genus of a component
  of a piece is at most the genus of the component of the gluing that contains it.
* `BordismB.IsGluing.isPlanar_left`, `BordismB.Hom.IsPlanar.of_comp`: with empty incoming end,
  the first factor of a planar composite is planar.
* `BordismB.Hom.not_isPlanar_comp_handle`, `BordismB.Hom.not_isPlanar_tensor_sphere`: a composite
  that ends with a handle on one circle, and a disjoint union with a closed sphere, are not
  planar.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1}

/-- A two-dimensional bordism is *planar* when each of its components has genus zero and
contains a circle of one of the two ends.  The genus is `BordismB.genus`; the condition
`BordismB.IsGenusZero` asks the same of every genus datum. -/
def IsPlanar (W : BordismB M N) : Prop :=
  (∀ c, genus W c = 0) ∧ ∀ c, c ∈ Set.range W.compIn ∪ Set.range W.compOut

/-- A class of two-dimensional bordisms is *planar* when it is the class of a planar bordism. -/
def Hom.IsPlanar (f : M ⟶ N) : Prop :=
  ∃ W : BordismB M N, Hom.mk W = f ∧ W.IsPlanar

/-! ### Invariance and monotonicity of the genus -/

/-- A function that is constant along the edges of a relation is constant along its chains. -/
theorem eq_of_eqvGen_of_edge {V P : Type*} {R : V → V → Prop} (κ : V → P)
    (hR : ∀ a b, R a b → κ a = κ b) {a b : V} (h : Relation.EqvGen R a b) : κ a = κ b := by
  induction h with
  | rel a b hab => exact hR a b hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Counting in a connected graph.  Let the vertices be `V₁ ⊕ V₂`, let every edge `e` join `s e`
and `t e`, let `κ` be constant along edges, and let any two vertices with the same value of `κ`
be joined by a chain of edges.  Then a class of `κ` has at most one more vertex than it has
edges. -/
theorem card_fiber_le_card_edges_add_one {V₁ V₂ E P : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype E] [DecidableEq P] (s : E → V₁) (t : E → V₂) (κ : V₁ ⊕ V₂ → P)
    (hedge : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hconn : ∀ a b, κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b) (c : P) :
    Fintype.card {v // κ v = c} ≤ Fintype.card {e // κ (Sum.inl (s e)) = c} + 1 := by
  classical
  rcases isEmpty_or_nonempty {v // κ v = c} with hemp | hne
  · rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
  have hR : ∀ a b : V₁ ⊕ V₂, (∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) → κ a = κ b := by
    rintro a b ⟨e, rfl, rfl⟩
    exact hedge e
  let G : SimpleGraph {v // κ v = c} :=
    SimpleGraph.fromRel fun a b => ∃ e, a.1 = Sum.inl (s e) ∧ b.1 = Sum.inr (t e)
  have hreach : ∀ a b : V₁ ⊕ V₂,
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b →
      ∀ (ha : κ a = c) (hb : κ b = c), G.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      intro ha hb
      obtain ⟨e, rfl, rfl⟩ := hab
      refine SimpleGraph.Adj.reachable
        ((SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl ⟨e, rfl, rfl⟩⟩)
      intro hh
      exact Sum.inl_ne_inr (congrArg Subtype.val hh)
    | refl a => intro ha hb; exact SimpleGraph.Reachable.refl _
    | symm a b _ ih => intro ha hb; exact (ih hb ha).symm
    | trans a b d hab _ ih₁ ih₂ =>
      intro ha hd
      have hb : κ b = c := (eq_of_eqvGen_of_edge κ hR hab).symm.trans ha
      exact (ih₁ ha hb).trans (ih₂ hb hd)
  have hG : G.Connected :=
    { preconnected := fun a b => hreach a.1 b.1 (hconn _ _ (a.2.trans b.2.symm)) a.2 b.2 }
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  let g : {e // κ (Sum.inl (s e)) = c} → Sym2 {v // κ v = c} := fun e =>
    s(⟨Sum.inl (s e.1), e.2⟩, ⟨Sum.inr (t e.1), (hedge e.1).symm.trans e.2⟩)
  have h2 : G.edgeSet ⊆ Set.range g := by
    intro ε hε
    induction ε using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at hε
      rcases hε.2 with ⟨e, he1, he2⟩ | ⟨e, he1, he2⟩
      · refine ⟨⟨e, ?_⟩, ?_⟩
        · rw [← he1]
          exact a.2
        · exact congrArg₂ (fun x y => s(x, y)) (Subtype.ext he1.symm) (Subtype.ext he2.symm)
      · refine ⟨⟨e, ?_⟩, ?_⟩
        · rw [← he1]
          exact b.2
        · refine Eq.trans ?_ Sym2.eq_swap
          exact congrArg₂ (fun x y => s(x, y)) (Subtype.ext he1.symm) (Subtype.ext he2.symm)
  have h3 : Nat.card G.edgeSet ≤ Nat.card {e // κ (Sum.inl (s e)) = c} :=
    (Nat.card_mono (Set.finite_range g) h2).trans (Finite.card_range_le g)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at *
  exact h1.trans (Nat.succ_le_succ h3)

/-- The genus is monotone along a connected graph.  Let the vertices be `V₁ ⊕ V₂`, let every
edge `e` join `s e` and `t e`, let any two vertices with the same value of `κ` be joined by a
chain of edges, and let the genus formula of a gluing hold.  Then the genus of a vertex is at
most the genus of its class. -/
theorem genus_le_of_eqvGen {V₁ V₂ E P : Type*} [Fintype V₁] [Fintype V₂] [Fintype E]
    [DecidableEq P] (s : E → V₁) (t : E → V₂) (κ : V₁ ⊕ V₂ → P) (g₁ : V₁ → ℕ) (g₂ : V₂ → ℕ)
    (gX : P → ℕ) (hedge : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hconn : ∀ a b, κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (hgen : ∀ c, gX c + Fintype.card {v // κ v = c} =
      ∑ v with κ v = c, Sum.elim g₁ g₂ v + Fintype.card {e // κ (Sum.inl (s e)) = c} + 1)
    (v : V₁ ⊕ V₂) : Sum.elim g₁ g₂ v ≤ gX (κ v) := by
  have hg := hgen (κ v)
  have hc := card_fiber_le_card_edges_add_one s t κ hedge hconn (κ v)
  have hs : Sum.elim g₁ g₂ v ≤ ∑ v' with κ v' = κ v, Sum.elim g₁ g₂ v' :=
    Finset.single_le_sum (f := Sum.elim g₁ g₂) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩)
  omega

/-- In a gluing of two bordisms, the genus of a component of one of the two pieces is at most
the genus of the component of the glued bordism that contains it. -/
theorem IsGluing.genus_le {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (v : ConnectedComponents W₁.carrier ⊕ ConnectedComponents W₂.carrier) :
    Sum.elim (genus W₁) (genus W₂) v ≤ genus X (h.compMap v) :=
  genus_le_of_eqvGen W₁.compOut W₂.compIn h.compMap (genus W₁) (genus W₂) (genus X)
    h.compMap_edge h.eqvGen_of_compMap_eq (fun c => genus_glue h (hasGenus _) (hasGenus _) c) v

/-- A bordism equivalent to a planar bordism is planar: an equivalence matches the components
of the two bordisms, with their genera and with the circles of the two ends that they
contain. -/
theorem IsPlanar.of_equiv {W W' : BordismB M N} (hW : W.IsPlanar) (h : W.Equiv W') :
    W'.IsPlanar := by
  obtain ⟨e, hin, hout, hg⟩ := h.exists_connectedComponentsEquiv
  refine ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨c, rfl⟩ := e.surjective c
    exact (hg genusData c).trans (hW.1 c)
  · obtain ⟨c, rfl⟩ := e.surjective c
    rcases hW.2 c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, hin a⟩
    · exact Or.inr ⟨b, hout b⟩

/-- The class of a bordism is planar exactly when the bordism itself is planar: planarity does
not depend on the representative of a class. -/
theorem Hom.isPlanar_mk_iff {W : BordismB M N} :
    Hom.IsPlanar (Hom.mk W : M ⟶ N) ↔ W.IsPlanar := by
  constructor
  · rintro ⟨W', hW', hp⟩
    exact hp.of_equiv (Hom.mk_eq_mk_iff.1 hW')
  · intro h
    exact ⟨W, rfl, h⟩

/-- In a gluing, the genus of a component of the first piece is at most the genus of the
component of the glued bordism that contains it. -/
theorem IsGluing.genus_left_le {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (v : ConnectedComponents W₁.carrier) : genus W₁ v ≤ genus X (h.compMap (Sum.inl v)) :=
  h.genus_le (Sum.inl v)

/-- In a gluing, the genus of a component of the second piece is at most the genus of the
component of the glued bordism that contains it. -/
theorem IsGluing.genus_right_le {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (v : ConnectedComponents W₂.carrier) : genus W₂ v ≤ genus X (h.compMap (Sum.inr v)) :=
  h.genus_le (Sum.inr v)

/-! ### The first piece of a planar gluing -/

/-- A component of the first piece of a gluing that contains no circle of the middle manifold
is alone in its class: the chains of middle circles do not leave it. -/
theorem IsGluing.eqvGen_inl_iff {W₁ : BordismB M N} {W₂ : BordismB N L}
    {v : ConnectedComponents W₁.carrier} (hv : v ∉ Set.range W₁.compOut)
    {a b : ConnectedComponents W₁.carrier ⊕ ConnectedComponents W₂.carrier}
    (hab : Relation.EqvGen (fun a b => ∃ e : ConnectedComponents N.carrier,
      a = Sum.inl (W₁.compOut e) ∧ b = Sum.inr (W₂.compIn e)) a b) :
    a = Sum.inl v ↔ b = Sum.inl v := by
  induction hab with
  | rel a b hr =>
    obtain ⟨e, rfl, rfl⟩ := hr
    refine ⟨fun h => absurd ⟨e, Sum.inl_injective h⟩ hv, fun h => absurd h Sum.inr_ne_inl⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If the incoming manifold is empty and a gluing of two bordisms is planar, then the first
piece is planar: its components have genus zero and each of them reaches the middle manifold. -/
theorem IsGluing.isPlanar_left [IsEmpty M.carrier] {W₁ : BordismB M N} {W₂ : BordismB N L}
    {X : BordismB M L} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) (hX : X.IsPlanar) : W₁.IsPlanar := by
  refine ⟨fun v => Nat.le_zero.1 ((h.genus_left_le v).trans_eq (hX.1 _)), fun v => ?_⟩
  by_contra hv
  have hv' : v ∉ Set.range W₁.compOut := fun h' => hv (Or.inr h')
  rcases hX.2 (h.compMap (Sum.inl v)) with ⟨c, -⟩ | ⟨b, hb⟩
  · obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
    exact isEmptyElim x
  · rw [← h.compMap_compOut] at hb
    have hiff := IsGluing.eqvGen_inl_iff hv' (h.eqvGen_of_compMap_eq _ _ hb)
    exact Sum.inr_ne_inl (hiff.2 rfl)

/-- If a composite of two classes of bordisms out of the empty manifold is planar, then the
first class is planar. -/
theorem Hom.IsPlanar.of_comp [IsEmpty M.carrier] {f : M ⟶ N} {g : N ⟶ L}
    (h : Hom.IsPlanar (f ≫ g)) : Hom.IsPlanar f := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W₁ W₂
  have hcomp : ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ L) : M ⟶ L) = (Hom.mk X : M ⟶ L) :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hcomp] at h
  exact Hom.isPlanar_mk_iff.2 (hX.isPlanar_left (Hom.isPlanar_mk_iff.1 h))

/-- If a composite of two classes of bordisms is planar, then every component of every
representative of the second class has genus zero. -/
theorem Hom.IsPlanar.genus_eq_zero_of_comp {f : M ⟶ N} {g : N ⟶ L} (h : Hom.IsPlanar (f ≫ g))
    (W₂ : BordismB N L) (hW₂ : Hom.mk W₂ = g) (c : ConnectedComponents W₂.carrier) :
    genus W₂ c = 0 := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
  subst hW₂
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W₁ W₂
  have hcomp : ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ L) : M ⟶ L) = (Hom.mk X : M ⟶ L) :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hcomp] at h
  exact Nat.le_zero.1 ((hX.genus_right_le c).trans_eq ((Hom.isPlanar_mk_iff.1 h).1 _))

/-! ### The handle and the sphere -/

/-- The handle, a reversed pair of pants followed by a pair of pants, is the class of a bordism
from the circle to the circle one of whose components has positive genus. -/
theorem exists_genus_ne_zero_handle :
    ∃ (H : BordismB circle circle) (c : ConnectedComponents H.carrier),
      (Hom.mk H : circle ⟶ circle) = ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) : circle ⟶ circle) ∧ genus H c ≠ 0 := by
  classical
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing copants pants
  have hcop := connectedSpace_copants
  have hpan := connectedSpace_pants
  obtain ⟨p⟩ : Nonempty copants.carrier := inferInstance
  refine ⟨X, h.compMap (Sum.inl (ConnectedComponents.mk p)),
    (Hom.mk_comp_mk_eq_of_isGluing h).symm, ?_⟩
  have key := genus_glue h (hasGenus copants) (hasGenus pants)
    (h.compMap (Sum.inl (ConnectedComponents.mk p)))
  -- at most two pieces
  have hV : Fintype.card {x // h.compMap x = h.compMap (Sum.inl (ConnectedComponents.mk p))} ≤
      2 := by
    refine (Fintype.card_subtype_le _).trans ?_
    have h₁ : Fintype.card (ConnectedComponents copants.carrier) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.2 inferInstance
    have h₂ : Fintype.card (ConnectedComponents pants.carrier) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.2 inferInstance
    rw [Fintype.card_sum]
    omega
  -- at least two circles in the middle
  have hE : 1 < Fintype.card {e : ConnectedComponents (circle.sum circle).carrier //
      h.compMap (Sum.inl (copants.compOut e)) =
        h.compMap (Sum.inl (ConnectedComponents.mk p))} := by
    refine Fintype.one_lt_card_iff.2
      ⟨⟨ConnectedComponents.mk (Sum.inl (1 : Circle)),
          congrArg (fun u => h.compMap (Sum.inl u)) (Subsingleton.elim _ _)⟩,
        ⟨ConnectedComponents.mk (Sum.inr (1 : Circle)),
          congrArg (fun u => h.compMap (Sum.inl u)) (Subsingleton.elim _ _)⟩,
        fun heq => ?_⟩
    have h0 : (ConnectedComponents.mk (Sum.inl (1 : Circle)) :
        ConnectedComponents (Circle ⊕ Circle)) = ConnectedComponents.mk (Sum.inr (1 : Circle)) :=
      congrArg Subtype.val heq
    have h' := congrArg (ConnectedComponents.equivSum Circle Circle) h0
    rw [ConnectedComponents.equivSum_mk_inl, ConnectedComponents.equivSum_mk_inr] at h'
    exact Sum.inl_ne_inr h'
  omega

/-- A class that ends with a handle on one circle, next to identities, is not planar: the
component of the handle has positive genus. -/
theorem Hom.not_isPlanar_comp_handle (Y Z : ClosedOrientedManifold 1)
    (q : M ⟶ Y ⊗ (circle ⊗ Z)) :
    ¬ Hom.IsPlanar (q ≫ (Y ◁ (((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) : circle ⟶ circle) ▷ Z))) := by
  intro hp
  obtain ⟨H, c, hH, hc⟩ := exists_genus_ne_zero_handle
  rw [← hH] at hp
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have h0 := hp.genus_eq_zero_of_comp ((cylinder Y).sum (H.sum (cylinder Z))) rfl
    (ConnectedComponents.mk (Sum.inr (Sum.inl x)))
  exact hc ((genus_sum_inl H (cylinder Z) x).symm.trans
    ((genus_sum_inr (cylinder Y) (H.sum (cylinder Z)) (Sum.inl x)).symm.trans h0))

/-- The disjoint union of a class from the empty manifold with a sphere, the disc followed by
the cap, is not planar: the sphere is a component that meets no end. -/
theorem Hom.not_isPlanar_tensor_sphere {Y : ClosedOrientedManifold 1}
    (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) :
    ¬ Hom.IsPlanar ((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫
      (g ⊗ₘ ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
        (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
        𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)))) := by
  intro hp
  obtain ⟨Wg, rfl⟩ := Hom.exists_rep g
  obtain ⟨S, j₁, j₂, hS⟩ := exists_isGluing disc cap
  have hS' : ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
      (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
      𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) = Hom.mk S :=
    Hom.mk_comp_mk_eq_of_isGluing hS
  rw [hS'] at hp
  have hcl : ((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫
      ((Hom.mk Wg : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) ⊗ₘ
        (Hom.mk S : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)))) =
      Hom.mk ((Wg.sum S).relabelIn _ _) :=
    Hom.ofDiffeo_comp_mk (Wg.sum S) _ _
  rw [hcl, Hom.isPlanar_mk_iff] at hp
  have hdisc := connectedSpace_disc
  obtain ⟨d⟩ : Nonempty disc.carrier := inferInstance
  rcases hp.2 (ConnectedComponents.mk (Sum.inr (j₁ d))) with ⟨a, -⟩ | ⟨b, hb⟩
  · obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe a
    exact isEmptyElim x
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    rcases y with y | y
    · have hb' : (ConnectedComponents.mk (Sum.inl (Wg.outCollar (Manifold.halfLineMk 0, y))) :
          ConnectedComponents (Wg.carrier ⊕ S.carrier)) =
          ConnectedComponents.mk (Sum.inr (j₁ d)) := hb
      have h' := congrArg (ConnectedComponents.equivSum Wg.carrier S.carrier) hb'
      rw [ConnectedComponents.equivSum_mk_inl, ConnectedComponents.equivSum_mk_inr] at h'
      exact Sum.inl_ne_inr h'
    · exact isEmptyElim y

end BordismB
