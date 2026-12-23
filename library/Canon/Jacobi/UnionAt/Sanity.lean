import Canon.Jacobi.UnionAt
import Canon.Jacobi.TangleSpace
import Canon.Jacobi.TangleDiagram.Sanity
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.Product
import Canon.Lemmas.Jacobi.SetLegs

/-!
# Tests for the product of Jacobi diagrams

The legs of the product at the chosen site are those of the first diagram followed by those of
the second; the other sites keep the legs of the second diagram; edges stay inside the two
diagrams; numbers of legs and degrees add up. The product of two chords is the chord diagram
with two chords side by side. Up to identification the product is associative, a diagram without
vertices is a unit, and the two factors may be exchanged on a circle and for free legs, but not on
an interval. At a free colour the product respects the identification of diagrams; on a circle the
diagram depends on the places where the two circles are cut, and its class in the space of
diagrams does not. On an interval or a circle the first diagram may be inserted at any place among
the legs of the second without changing the class, so that the class of a product of two diagrams
on one site never depends on their order. The product respects the link relations of the second
factor and the relations AS, IHX and STU of the first factor.
-/

namespace Jacobi

namespace UnionAtTest

open SmallDiagram TangleDiagram

variable {S : Type} [DecidableEq S]

/-! ### Legs -/

/-- At the site of the product the legs of the first diagram come first, in their order. -/
theorem legs_unionAt_tripod_strut :
    (unionAt () tripod strut).legs () =
      ([Sum.inl (0 : Fin 3), Sum.inl (1 : Fin 3), Sum.inl (2 : Fin 3), Sum.inr (0 : Fin 2),
        Sum.inr (1 : Fin 2)] : List (unionAt () tripod strut).L) := by
  decide

/-- The legs of the first diagram are placed at the chosen site only. -/
theorem legs_unionAt_strut_hDiagram :
    (unionAt true strut TangleDiagramTest.hDiagram).legs true =
        ([Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr (0 : Fin 4), Sum.inr (1 : Fin 4)] :
          List (unionAt true strut TangleDiagramTest.hDiagram).L) ∧
      (unionAt true strut TangleDiagramTest.hDiagram).legs false =
        ([Sum.inr (2 : Fin 4), Sum.inr (3 : Fin 4)] :
          List (unionAt true strut TangleDiagramTest.hDiagram).L) := by
  decide

/-- The number of legs at the site of the product is the sum of the numbers of legs. -/
theorem numLegs_unionAt_self (s : S) (D : TangleDiagram Unit) (E : TangleDiagram S) :
    (unionAt s D E).numLegs s = D.numLegs () + E.numLegs s := by
  simp [unionAt, numLegs]

/-- The other sites keep the number of legs of the second diagram. -/
theorem numLegs_unionAt_of_ne (s : S) (D : TangleDiagram Unit) (E : TangleDiagram S) {t : S}
    (h : t ≠ s) : (unionAt s D E).numLegs t = E.numLegs t := by
  simp [unionAt, numLegs, h]

/-! ### The graph -/

/-- The numbers of trivalent vertices and of legs add up. -/
theorem card_unionAt (s : S) (D : TangleDiagram Unit) (E : TangleDiagram S) :
    Fintype.card (unionAt s D E).V = Fintype.card D.V + Fintype.card E.V ∧
      Fintype.card (unionAt s D E).L = Fintype.card D.L + Fintype.card E.L :=
  ⟨Fintype.card_sum, Fintype.card_sum⟩

/-- The degree of the product of the tripod and the strut is the sum of their degrees. -/
theorem degree_unionAt_tripod_strut : (unionAt () tripod strut).degree = 3 := by decide

/-- An edge of the first diagram is an edge of the product. -/
theorem unionAt_pair_inl :
    (unionAt () tripod strut).graph.pair (Sum.inl (Sum.inl (), (1 : Fin 3)))
      = Sum.inr (Sum.inl (1 : Fin 3)) :=
  rfl

/-- An edge of the second diagram is an edge of the product. -/
theorem unionAt_pair_inr :
    (unionAt () tripod strut).graph.pair (Sum.inr (Sum.inr (0 : Fin 2)))
      = Sum.inr (Sum.inr (1 : Fin 2)) :=
  rfl

/-! ### Laws -/

omit [DecidableEq S] in
/-- The number of vertices of a diagram, trivalent and univalent together, is even. -/
theorem two_dvd_card (D : TangleDiagram S) : 2 ∣ Fintype.card D.V + Fintype.card D.L := by
  have h := Equiv.Perm.two_dvd_card_support (σ := D.graph.pair)
    (by ext x; simp [sq])
  have hs : D.graph.pair.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, D.graph.pair_ne]
  rw [hs, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- Degrees add under the product. -/
theorem degree_unionAt (s : S) (D : TangleDiagram Unit) (E : TangleDiagram S) :
    (unionAt s D E).degree = D.degree + E.degree := by
  have h1 := two_dvd_card D
  have h2 := two_dvd_card E
  change (Fintype.card (D.V ⊕ E.V) + Fintype.card (D.L ⊕ E.L)) / 2
    = (Fintype.card D.V + Fintype.card D.L) / 2 + (Fintype.card E.V + Fintype.card E.L) / 2
  rw [Fintype.card_sum, Fintype.card_sum]
  omega

/-- The two products of two diagrams on one site are identified unless the site is an interval:
on a circle the exchange of the factors is a rotation of the legs, and free legs have no order. -/
theorem iso_unionAt_comm {κ : Unit → SiteKind} (hκ : κ () ≠ SiteKind.interval)
    (D E : TangleDiagram Unit) : Iso κ (unionAt () D E) (unionAt () E D) := by
  refine ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L, Diagram.sum_comm D.graph E.graph,
    fun t => ?_⟩
  cases t
  have e : ((D.legs ()).map Sum.inl ++ (E.legs ()).map Sum.inr).map (Equiv.sumComm D.L E.L)
      = (D.legs ()).map Sum.inr ++ (E.legs ()).map Sum.inl := by
    simp [Function.comp_def]
  change (κ ()).SameLegs ((E.legs ()).map Sum.inl ++ (D.legs ()).map Sum.inr)
    (((D.legs ()).map Sum.inl ++ (E.legs ()).map Sum.inr).map (Equiv.sumComm D.L E.L))
  rw [e]
  cases h : κ ()
  · exact absurd h hκ
  · exact List.isRotated_append
  · exact List.perm_append_comm
  · exact List.perm_append_comm

/-- On an interval the order of the factors is seen: the strut followed by the tripod and the
tripod followed by the strut are not identified. -/
theorem not_iso_interval_unionAt_comm :
    ¬ Iso (fun _ : Unit => SiteKind.interval) (unionAt () strut tripod)
      (unionAt () tripod strut) := by
  rintro ⟨f, (g : Fin 2 ⊕ Fin 3 ≃ Fin 3 ⊕ Fin 2), hG, hl⟩
  have h1 : ([Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1] : List (Fin 3 ⊕ Fin 2))
      = ([Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2] : List (Fin 2 ⊕ Fin 3)).map g :=
    hl ()
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  have h2 : (unionAt () tripod strut).graph.pair (Sum.inr (g (Sum.inl (0 : Fin 2))))
      = Sum.inr (g (Sum.inl (1 : Fin 2))) :=
    Iso.pair_eq hG (Sum.inr (Sum.inl (0 : Fin 2)))
  rw [← h1.1, ← h1.2.1] at h2
  have key : (unionAt () tripod strut).graph.pair (Sum.inr (Sum.inl (0 : Fin 3)))
      = Sum.inl (Sum.inl (), (0 : Fin 3)) := rfl
  exact Sum.inl_ne_inr (key.symm.trans h2)

/-- The legs of an iterated product, listed for the two ways of bracketing it. -/
theorem legs_sumAssoc {A B C : Type*} (c : Prop) [Decidable c] (P : List A) (Q : List B)
    (R : List (A ⊕ B)) (hR : R = P.map Sum.inl ++ Q.map Sum.inr) (l : List C) :
    (if c then P.map Sum.inl else []) ++
        ((if c then Q.map Sum.inl else []) ++ l.map Sum.inr).map Sum.inr
      = ((if c then R.map Sum.inl else []) ++ l.map Sum.inr).map (Equiv.sumAssoc A B C) := by
  subst hR
  split_ifs <;> simp [Function.comp_def]

/-- The product is associative up to identification. -/
theorem iso_unionAt_assoc (κ : S → SiteKind) (s : S) (D E : TangleDiagram Unit)
    (F : TangleDiagram S) :
    Iso κ (unionAt s (unionAt () D E) F) (unionAt s D (unionAt s E F)) := by
  refine ⟨Equiv.sumAssoc D.V E.V F.V, Equiv.sumAssoc D.L E.L F.L,
    Diagram.sum_assoc D.graph E.graph F.graph, fun t => ?_⟩
  refine SiteKind.SameLegs.of_eq _ (legs_sumAssoc (t = s) (D.legs ()) (E.legs ()) _ ?_ (F.legs t))
  simp [unionAt]

/-- The legs of a product whose first factor has none. -/
theorem legs_emptySum {A B : Type*} [IsEmpty A] (c : Prop) [Decidable c] (l : List B) :
    ((if c then ([] : List A).map Sum.inl else []) ++ l.map Sum.inr).map
      (Equiv.emptySum A B) = l := by
  split_ifs <;> simp [Function.comp_def]

/-- A diagram without vertices is a unit for the product. -/
theorem iso_unionAt_of_isEmpty (κ : S → SiteKind) (s : S) (D : TangleDiagram Unit) [IsEmpty D.V]
    [IsEmpty D.L] (E : TangleDiagram S) : Iso κ (unionAt s D E) E := by
  have key : ∀ z : HalfEdge E.V E.L,
      halfEdgeEquiv (Equiv.emptySum D.V E.V) (Equiv.emptySum D.L E.L)
        (Diagram.sumEquiv D.V E.V D.L E.L (Sum.inr z)) = z := by
    rintro (⟨e, i⟩ | l) <;> rfl
  refine Iso.of_pair (Equiv.emptySum D.V E.V) (Equiv.emptySum D.L E.L) (fun x => ?_)
    (fun t => ?_)
  · obtain ⟨x, rfl⟩ := (Diagram.sumEquiv D.V E.V D.L E.L).surjective x
    rcases x with y | w
    · rcases y with ⟨v, _⟩ | l
      · exact isEmptyElim v
      · exact isEmptyElim l
    · refine (congrArg _ (key w)).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.emptySum D.V E.V)
        (Equiv.emptySum D.L E.L)) (Diagram.sum_pair_inr D.graph E.graph w).symm)
      exact (key _).symm
  · have hD : D.legs () = [] := List.eq_nil_iff_forall_not_mem.mpr fun l => isEmptyElim l
    refine SiteKind.SameLegs.of_eq _ ?_
    have h := legs_emptySum (A := D.L) (t = s) (E.legs t)
    change E.legs t = ((if t = s then (D.legs ()).map Sum.inl else []) ++
      (E.legs t).map Sum.inr).map (Equiv.emptySum D.L E.L)
    rw [hD]
    exact h.symm

/-! ### Independence of the cut -/

/-- At a free colour the product respects the identification of diagrams in both factors. -/
theorem iso_unionAt_of_iso {κ : S → SiteKind} {s : S}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) {D D' : TangleDiagram Unit}
    (hD : Iso (fun _ : Unit => SiteKind.asterisk) D D') {E E' : TangleDiagram S}
    (hE : Iso κ E E') : Iso κ (unionAt s D E) (unionAt s D' E') := by
  obtain ⟨f, g, hg, hl⟩ := hD
  obtain ⟨f', g', hg', hl'⟩ := hE
  have hp : (D'.legs ()).Perm ((D.legs ()).map g) := hl ()
  have h2 : ((D'.legs ()).map Sum.inl ++ (E.legs s).map (Sum.inr : E.L → D'.L ⊕ E.L)).Perm
      (((D.legs ()).map g).map Sum.inl ++ (E.legs s).map Sum.inr) :=
    (hp.map Sum.inl).append_right _
  have h1 : Iso κ (unionAt s D E) (unionAt s D' E) := by
    refine iso_unionAt_left s E f g hg ?_
    rcases hs with hs | hs <;> rw [hs] <;> exact h2
  have h3 : Iso κ (unionAt s D' E) (unionAt s D' E') :=
    iso_unionAt_right s D' f' g' hg' hl' (fun h => by rcases hs with hs | hs <;> simp [hs] at h)
  exact h1.trans h3

/-- On a circle the product depends on the places where the two circles are cut, but its class in
the space of diagrams does not: factors identified with the given ones, in particular the same
diagrams with their legs on the circle listed from other starting points, give the same class. -/
theorem of_unionAt_eq_of_iso (k : Type*) [CommRing k] [Invertible (2 : k)] {κ : S → SiteKind}
    {s : S} (hs : κ s = SiteKind.circle) {D D' : TangleDiagram Unit}
    (hD : Iso (fun _ : Unit => SiteKind.circle) D D') {E E' : TangleDiagram S} (hE : Iso κ E E') :
    TangleSpace.of k κ (unionAt s D' E') = TangleSpace.of k κ (unionAt s D E) :=
  (TangleSpace.of_unionAt_iso_right s D' hE).trans
    (TangleSpace.of_unionAt_iso_left_of_circle s E hD (Or.inr hs))

/-- On a component of the skeleton, an interval or a circle, the first diagram may be inserted at
any place among the legs of the second: if the legs of `E` on `s` are the list `l₁` followed by
the list `l₂`, the diagram in which the legs of `D` stand between `l₁` and `l₂` has the class of
the product. -/
theorem of_unionAt_setLegs_eq (k : Type*) [CommRing k] [Invertible (2 : k)] {κ : S → SiteKind}
    {s : S} (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (D : TangleDiagram Unit)
    (E : TangleDiagram S) (l₁ l₂ : List E.L) (h : E.legs s = l₁ ++ l₂) :
    TangleSpace.of k κ ((unionAt s D E).setLegs s
        (l₁.map Sum.inr ++ ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr)))
      = TangleSpace.of k κ (unionAt s D E) := by
  have hr : ∀ (a : E.L) (v : D.L ⊕ E.L), v ∈ (D.legs ()).map Sum.inl ↔
      v ≠ Sum.inr a ∧ (Sum.inr v : (unionAt s D E).V ⊕ (unionAt s D E).L) ∈ firstPart s D E := by
    intro a v
    refine Iff.trans ?_ (and_congr_right' (inr_mem_firstPart s D E v).symm)
    constructor
    · intro hv
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hv
      exact ⟨Sum.inl_ne_inr, d, rfl⟩
    · rintro ⟨-, d, rfl⟩
      exact List.mem_map.mpr ⟨d, D.mem_legs_unit d, rfl⟩
  have key : ∀ l₁ l₂ : List E.L, (l₁ ++ l₂).Perm (E.legs s) →
      TangleSpace.of k κ ((unionAt s D E).setLegs s
          (l₁.map Sum.inr ++ ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr)))
        = TangleSpace.of k κ ((unionAt s D E).setLegs s
          ((D.legs ()).map Sum.inl ++ (l₁ ++ l₂).map Sum.inr)) := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil => intro l₂ _; rfl
    | append_singleton l₁ a ih =>
      intro l₂ hp
      have hp' : (l₁ ++ a :: l₂).Perm (E.legs s) := by
        rw [List.append_assoc] at hp
        exact hp
      have hperm : (l₁.map (Sum.inr : E.L → D.L ⊕ E.L) ++
          Sum.inr a :: ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr)).Perm
          ((unionAt s D E).legs s) := by
        rw [unionAt_legs_self]
        have e : (l₁.map (Sum.inr : E.L → D.L ⊕ E.L) ++
            Sum.inr a :: ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr)).Perm
            ((D.legs ()).map Sum.inl ++ (l₁ ++ a :: l₂).map Sum.inr) := by
          rw [List.map_append, List.map_cons]
          refine List.Perm.trans ?_ List.perm_append_comm
          rw [List.append_assoc]
          refine List.Perm.append_left _ ?_
          refine List.Perm.cons _ ?_
          exact List.perm_append_comm
        exact e.trans (List.Perm.append_left _ (hp'.map Sum.inr))
      have h1 := TangleSpace.of_setLegs_slide_eq (k := k) (κ := κ) (unionAt s D E) hs
        (Sum.inr a) (l₁.map Sum.inr) ((D.legs ()).map Sum.inl) (l₂.map Sum.inr) hperm
        (firstPart s D E) (firstPart_adj s D E) (hr a)
      have e1 : (l₁ ++ [a]).map (Sum.inr : E.L → D.L ⊕ E.L) ++
          ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr)
          = l₁.map Sum.inr ++ Sum.inr a :: ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr) := by
        simp
      have e2 : l₁.map (Sum.inr : E.L → D.L ⊕ E.L) ++ (D.legs ()).map Sum.inl ++
          Sum.inr a :: l₂.map Sum.inr
          = l₁.map Sum.inr ++ ((D.legs ()).map Sum.inl ++ (a :: l₂).map Sum.inr) := by
        simp
      have e3 : (l₁ ++ [a]) ++ l₂ = l₁ ++ a :: l₂ := by simp
      exact (congrArg (fun l => TangleSpace.of k κ ((unionAt s D E).setLegs s l)) e1).trans
        (h1.trans ((congrArg (fun l => TangleSpace.of k κ ((unionAt s D E).setLegs s l)) e2).trans
          ((ih (a :: l₂) hp').trans (congrArg (fun l => TangleSpace.of k κ
            ((unionAt s D E).setLegs s ((D.legs ()).map Sum.inl ++ l.map Sum.inr))) e3.symm))))
  have h2 := key l₁ l₂ (h ▸ List.Perm.refl _)
  have e : (D.legs ()).map Sum.inl ++ (l₁ ++ l₂).map Sum.inr = (unionAt s D E).legs s := by
    rw [← h]
    exact (unionAt_legs_self s D E).symm
  exact h2.trans ((congrArg (fun l => TangleSpace.of k κ ((unionAt s D E).setLegs s l)) e).trans
    (congrArg (TangleSpace.of k κ) (setLegs_self (unionAt s D E) s)))

/-- The class of the product of two diagrams on one site does not depend on their order, whatever
the kind of the site; on an interval the two diagrams themselves are not identified. -/
theorem of_unionAt_comm (k : Type*) [CommRing k] [Invertible (2 : k)] (κ : Unit → SiteKind)
    (D E : TangleDiagram Unit) :
    TangleSpace.of k κ (unionAt () E D) = TangleSpace.of k κ (unionAt () D E) := by
  by_cases hκ : κ () = SiteKind.interval
  · have h1 := of_unionAt_setLegs_eq k (κ := κ) (s := ()) (Or.inl hκ) D E (E.legs ()) []
      (List.append_nil _).symm
    rw [← h1]
    have hp : ((E.legs ()).map (Sum.inr : E.L → D.L ⊕ E.L) ++
        ((D.legs ()).map Sum.inl ++ ([] : List E.L).map Sum.inr)).Perm
        ((unionAt () D E).legs ()) := by
      rw [unionAt_legs_self, List.map_nil, List.append_nil]
      exact List.perm_append_comm
    refine TangleSpace.of_iso ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L,
      Diagram.sum_comm D.graph E.graph, fun t => ?_⟩
    cases t
    refine SiteKind.SameLegs.of_eq _ ?_
    have e : (E.legs ()).map (Sum.inl : E.L → E.L ⊕ D.L) ++ (D.legs ()).map Sum.inr
        = ((E.legs ()).map (Sum.inr : E.L → D.L ⊕ E.L) ++
          ((D.legs ()).map Sum.inl ++ ([] : List E.L).map Sum.inr)).map
            (Equiv.sumComm D.L E.L) := by
      simp [Function.comp_def]
    exact (unionAt_legs_self () E D).trans
      (e.trans (congrArg (List.map (Equiv.sumComm D.L E.L))
        (setLegs_legs_self (unionAt () D E) (s := ()) hp).symm))
  · exact (TangleSpace.of_iso (iso_unionAt_comm hκ E D)).symm

/-- The product respects the link relations of the second factor: for a leg `ℓ` of `E` of a
colour with link relations, the products of `D` with the diagrams in which `ℓ` is merged into
another leg of that colour add up to zero. -/
theorem sum_of_unionAt_fuse_eq_zero (k : Type*) [CommRing k] [Invertible (2 : k)]
    {κ : S → SiteKind} (s : S) (D : TangleDiagram Unit) (E : TangleDiagram S) {t : S} {ℓ : E.L}
    (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ E.legs t) :
    ∑ v : {v : E.L // v ≠ ℓ},
      (if v.1 ∈ E.legs t then TangleSpace.of k κ (unionAt s D (E.fuse v.1 ℓ v.2)) else 0) = 0 :=
  TangleSpace.sum_of_unionAt_fuse_right s D E ht hℓ

/-! ### The relations in the first factor -/

/-- The product respects the antisymmetry relation in the first factor: when the cyclic order at
a trivalent vertex of `D` is reversed, the class of the product changes sign. -/
theorem of_unionAt_swapSlots_eq_neg (k : Type*) [CommRing k] {κ : S → SiteKind} (s : S)
    (D : TangleDiagram Unit) (E : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    TangleSpace.of k κ (unionAt s (D.swapSlots v i j) E) = - TangleSpace.of k κ (unionAt s D E) :=
  TangleSpace.of_unionAt_swapSlots_left s D E v hij

/-- The product respects the IHX relation in the first factor: for an edge of `D` between two
trivalent vertices, the class of the product is the sum of the classes of the products of the
two other diagrams of the relation with `E`. -/
theorem of_unionAt_eq_add_of_ihx (k : Type*) [CommRing k] {κ : S → SiteKind} (s : S)
    (D : TangleDiagram Unit) (E : TangleDiagram S) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    TangleSpace.of k κ (unionAt s D E)
      = TangleSpace.of k κ (unionAt s (D.ihxSwap v w 1 hD (by decide)) E)
        + TangleSpace.of k κ (unionAt s (D.ihxSwap v w 2 hD (by decide)) E) :=
  TangleSpace.of_unionAt_ihx_left s D E hD hvw

/-- The product respects the STU relation in the first factor, on a component of the skeleton:
for two neighbouring legs `p`, `q` of `D`, the class of the product of the diagram in which they
are merged into a trivalent vertex is the difference of the classes of the products of `D` and
of `D` with `p` and `q` exchanged. -/
theorem of_unionAt_fuse_eq_sub (k : Type*) [CommRing k] {κ : S → SiteKind} (s : S)
    (D : TangleDiagram Unit) (E : TangleDiagram S) {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    TangleSpace.of k κ (unionAt s (D.fuse p q hpq) E)
      = TangleSpace.of k κ (unionAt s D E)
        - TangleSpace.of k κ (unionAt s (D.permLegs (Equiv.swap p q)) E) :=
  TangleSpace.of_unionAt_stu_left s D E hpq hs hl

/-! ### The product of two chords -/

/-- The product of two chords is the chord diagram with two chords side by side, whatever the
kind of the site. -/
theorem parallelChords_iso_unionAt (κ : Unit → SiteKind) :
    Iso κ parallelChords (unionAt () strut strut) := by
  refine ⟨(Equiv.sumEmpty Empty Empty).symm, (finSumFinEquiv (m := 2) (n := 2)).symm, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v | v, i⟩ | l | l
    · exact v.elim
    · exact v.elim
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl
  · have h : (unionAt () strut strut).legs s
        = (parallelChords.legs s).map (finSumFinEquiv (m := 2) (n := 2)).symm := rfl
    rw [h]
    cases κ s
    · rfl
    · exact List.IsRotated.refl _
    · exact List.Perm.refl _
    · exact List.Perm.refl _

end UnionAtTest

end Jacobi
