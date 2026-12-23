import Canon.FiniteTypeFoundations.JacobiCategory.Gluing
import Canon.Jacobi.Operations
import Canon.Lemmas.Jacobi.KeepPlain

/-!
# Substantial diagrams and the parts of a series of Jacobi diagrams

A property of coloured graphs that the relations AS and IHX preserve gives a projection of the
space of diagrams. This gives the subspace of diagrams substantial for a set of colours, the
`s`- and `Y`-reductions, the connected part and the grading by the number of trivalent vertices.

## Main definitions

* `DiagramSpace.IsSubstantial T G col`, `DiagramSpace.substantialPart k T`,
  `JacobiSeries.substantial k T`: no strut has both ends coloured in `T`.
* `JacobiSeries.sPart`, `JacobiSeries.yPart`: the `s`-reduction and the `Y`-reduction.
* `JacobiSeries.connectedPart`: the connected part.
* `JacobiSeries.iDegreePart`, `JacobiSeries.iFilter`: the internal degree and its filtration.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable (k : Type u) [CommRing k] {C : Type}

namespace DiagramSpace

/-- A condition on coloured graphs. -/
abbrev Condition (C : Type) : Type 1 := ∀ V L : Type, Diagram V L → (L → C) → Prop

/-- A condition on coloured graphs that renaming, AS and IHX preserve. -/
def Condition.Stable (P : Condition C) : Prop :=
  (∀ (V W L M : Type) (f : V ≃ W) (g : L ≃ M) (G : Diagram V L) (col : M → C),
    P W M (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) col ↔
      P V L G (col ∘ g)) ∧
  (∀ (V L : Type) [DecidableEq V] [DecidableEq L] (G : Diagram V L) (col : L → C)
    (v : V) (i j : Fin 3),
    P V L (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col ↔ P V L G col) ∧
  ∀ (V L : Type) [DecidableEq V] [DecidableEq L] (G : Diagram V L) (col : L → C)
    (v w : V) (j : Fin 3), G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → j ≠ 0 →
    (P V L (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))) col ↔ P V L G col)

theorem Condition.Stable.map {P : Condition C} (h : P.Stable) :
    ∀ (V W L M : Type) (f : V ≃ W) (g : L ≃ M) (G : Diagram V L) (col : M → C),
      P W M (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) col ↔
        P V L G (col ∘ g) :=
  h.1

theorem Condition.Stable.swap_slots {P : Condition C} (h : P.Stable) :
    ∀ (V L : Type) [DecidableEq V] [DecidableEq L] (G : Diagram V L) (col : L → C)
      (v : V) (i j : Fin 3),
      P V L (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col ↔ P V L G col :=
  h.2.1

theorem Condition.Stable.ihx {P : Condition C} (h : P.Stable) :
    ∀ (V L : Type) [DecidableEq V] [DecidableEq L] (G : Diagram V L) (col : L → C)
      (v w : V) (j : Fin 3), G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → j ≠ 0 →
      (P V L (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))) col ↔ P V L G col) :=
  h.2.2

variable {P : Condition C}

open Classical in
/-- The projection that keeps the diagrams satisfying a stable condition and sends the others to
zero. -/
def keep (hP : P.Stable) : DiagramSpace k C →ₗ[k] DiagramSpace k C :=
  lift
    (fun L _ _ col => Space.lift (fun n G => if P (Fin n) L G col then of k G col else 0)
      (fun n G f => by
        simp only [show P _ _ (G.relabel f) col ↔ P _ _ G col from
          hP.map _ _ _ _ f (Equiv.refl L) G col]
        split_ifs
        · exact of_map G f (Equiv.refl L) col col fun _ => rfl
        · rfl)
      (fun n G v i j hij => by
        simp only [hP.swap_slots _ _ G col v i j]
        split_ifs
        · exact of_swap_slots G col v hij
        · exact neg_zero.symm)
      (fun n G v w hvw h => by
        simp only [hP.ihx _ _ G col v w 1 h (by decide), hP.ihx _ _ G col v w 2 h (by decide)]
        split_ifs
        · exact of_ihx G col hvw h
        · exact (add_zero 0).symm))
    (fun L L' _ _ _ _ e col x => by
      induction x using Space.induction_on with
      | h0 => simp
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsmul r x hx => simp only [map_smul, hx]
      | hof n G =>
        rw [Space.relabelLegs_of, Space.lift_of, Space.lift_of]
        simp only [show P _ _ (G.relabelLegs e) col ↔ P _ _ G (col ∘ e) from
          hP.map _ _ _ _ (Equiv.refl (Fin n)) e G col]
        split_ifs
        · exact of_map G (Equiv.refl (Fin n)) e (col ∘ e) col fun _ => rfl
        · rfl)

variable {k}

open Classical in
theorem keep_of (hP : P.Stable) {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) : keep k hP (of k G col) = if P V L G col then of k G col else 0 := by
  rw [keep, lift_of, Diagram.cls, Space.lift_of]
  simp only [show P _ _ (G.relabel (Fintype.equivFin V)) col ↔ P V L G col from
    hP.map _ _ _ _ (Fintype.equivFin V) (Equiv.refl L) G col]
  split_ifs
  · exact of_map G (Fintype.equivFin V) (Equiv.refl L) col col fun _ => rfl
  · rfl

theorem keep_mem_degreePart (hP : P.Stable) (d : ℕ) (x : DiagramSpace k C)
    (hx : x ∈ degreePart k C d) : keep k hP x ∈ degreePart k C d := by
  refine degreePart_induction (P := fun x => keep k hP x ∈ degreePart k C d) hx (by simp)
    (fun n L _ _ G col hn => ?_) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r a ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha)
  rw [keep_of]
  split_ifs
  · exact of_mem_degreePart G col (by rwa [Fintype.card_fin])
  · exact Submodule.zero_mem _

theorem degreeProj_of {V L : Type} [Fintype V] [Fintype L] (n : ℕ) (G : Diagram V L)
    (col : L → C) : degreeProj n (of k G col) =
      if Fintype.card V + Fintype.card L = 2 * n then of k G col else 0 := by
  classical
  obtain ⟨r, hr⟩ := even_card_vertices G
  rw [of_eq, degreeProj]
  refine (BasedSpace.degreeProj_of n (ofColoured G col)).trans (if_congr ?_ rfl rfl)
  show (Fintype.card V + Fintype.card L) / 2 = n ↔ _
  omega

end DiagramSpace

/-! ### Substantial diagrams -/

namespace DiagramSpace

/-- A coloured graph is substantial for the set of colours `T` when no strut has both ends
coloured in `T`: no edge joins two legs both of whose colours lie in `T`.

See more: chm-functorial-lmo-invariant p.16
Convention: a component is a strut exactly when it is an edge between two legs; `T` is a set of the colours of the graph. -/
def IsSubstantial (T : Set C) {V L : Type} (G : Diagram V L) (col : L → C) : Prop :=
  ∀ l l' : L, G.pair (Sum.inr l) = Sum.inr l' → ¬ (col l ∈ T ∧ col l' ∈ T)

theorem pair_conj_swap_inr_iff {V L : Type} [DecidableEq V] [DecidableEq L] (G : Diagram V L)
    (a b : V × Fin 3) (l l' : L) :
    (G.conj (Equiv.swap (Sum.inl a) (Sum.inl b))).pair (Sum.inr l) = Sum.inr l' ↔
      G.pair (Sum.inr l) = Sum.inr l' := by
  have h : ∀ x : L, Equiv.swap (Sum.inl a : HalfEdge V L) (Sum.inl b) (Sum.inr x) = Sum.inr x :=
    fun x => Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
  rw [Diagram.map_pair, Equiv.symm_swap, h]
  exact (Equiv.eq_symm_apply _).symm.trans (by rw [Equiv.symm_swap, h])

theorem isSubstantial_stable (T : Set C) :
    Condition.Stable (fun _ _ G col => IsSubstantial T G col) := by
  refine ⟨fun V W L M f g G col => ?_,
    fun V L _ _ G col v i j =>
      forall₂_congr fun l l' => imp_congr (pair_conj_swap_inr_iff G _ _ l l') Iff.rfl,
    fun V L _ _ G col v w j _ _ =>
      forall₂_congr fun l l' => imp_congr (pair_conj_swap_inr_iff G _ _ l l') Iff.rfl⟩
  ·
    refine ⟨fun h l l' hl => ?_, fun h m m' hm => ?_⟩
    · exact h (g l) (g l') (by simp [hl])
    · obtain ⟨l, rfl⟩ := g.surjective m
      obtain ⟨l', rfl⟩ := g.surjective m'
      refine h l l' ?_
      rcases hp : G.pair (Sum.inr l) with ⟨v, i⟩ | l'' <;> simp [hp] at hm ⊢
      exact hm

/-- The span of the diagrams that are substantial for the colours `T`.

See more: chm-functorial-lmo-invariant p.16
Convention: before completion, over any commutative ring. -/
def substantialPart (T : Set C) : Submodule k (DiagramSpace k C) :=
  Submodule.span k {x | ∃ (n m : ℕ) (G : Diagram (Fin n) (Fin m)) (col : Fin m → C),
    IsSubstantial T G col ∧ x = of k G col}

variable {k}

theorem of_mem_substantialPart {T : Set C} {V L : Type} [Fintype V] [Fintype L]
    {G : Diagram V L} {col : L → C} (h : IsSubstantial T G col) :
    of k G col ∈ substantialPart k T := by
  refine Submodule.subset_span ⟨_, _, G.map (Equiv.sumCongr (Equiv.prodCongr (Fintype.equivFin V)
    (Equiv.refl (Fin 3))) (Fintype.equivFin L)), col ∘ (Fintype.equivFin L).symm, ?_, ?_⟩
  · refine ((isSubstantial_stable T).map _ _ _ _ _ _ G _).mpr ?_
    convert h using 1
    funext l
    simp
  · exact (of_map G _ _ col _ fun l => by simp).symm

theorem degreeProj_mem_substantialPart {T : Set C} {x : DiagramSpace k C}
    (hx : x ∈ substantialPart k T) (n : ℕ) : degreeProj n x ∈ substantialPart k T := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n', m, G, col, hG, rfl⟩ := hx
    rw [degreeProj_of]
    split_ifs
    · exact of_mem_substantialPart hG
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-! ### Stable conditions on coloured graphs -/

theorem noVertices_stable : Condition.Stable (C := C) (fun V _ _ _ => IsEmpty V) :=
  ⟨fun _ _ _ _ f _ _ _ => f.symm.isEmpty_congr, fun _ _ _ _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem vertexCount_stable (m : ℕ) :
    Condition.Stable (C := C) (fun V _ _ _ => Nat.card V = m) :=
  ⟨fun _ _ _ _ f _ _ _ => by show Nat.card _ = m ↔ Nat.card _ = m; rw [Nat.card_congr f], fun _ _ _ _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem connected_stable : Condition.Stable (C := C) (fun _ _ G _ => G.Connected) := by
  refine ⟨fun V W L M f g G _ => ?_, fun V L _ _ G _ v i j => ?_,
    fun V L _ _ G _ v w j hG hj => ?_⟩
  · refine ⟨fun h => ⟨h.1.map (Sum.map f.symm g.symm), fun a b =>
      (Diagram.linked_map_sumCongr_iff G f g a b).mp (h.2 _ _)⟩,
      fun h => ⟨h.1.map (Sum.map f g), fun a b => ?_⟩⟩
    have := (Diagram.linked_map_sumCongr_iff G f g (Sum.map f.symm g.symm a)
      (Sum.map f.symm g.symm b)).mpr (h.2 _ _)
    simpa using this
  · exact and_congr Iff.rfl (forall₂_congr fun p q =>
    Diagram.linked_conj_swap_iff G (Sum.inl (v, i)) (Sum.inl (v, j))
      (Diagram.Linked.refl G (Sum.inl v)) (Diagram.Linked.refl _ (Sum.inl v)) p q)
  · have h1 : G.Linked (Sum.inl v) (Sum.inl w) := by
      have h := G.linked_pair (Sum.inl (v, 0))
      rwa [hG] at h
    exact and_congr Iff.rfl (forall₂_congr fun p q =>
      Diagram.linked_conj_swap_iff G (Sum.inl (v, 2)) (Sum.inl (w, j)) h1
        (Diagram.Linked.conj_swap_ihx hG (by decide) hj h1) p q)

end DiagramSpace

namespace JacobiSeries

/-- The series substantial for the colours `T`: those all of whose terms are combinations of
substantial diagrams. This is the closure, for the degree topology, of their span.

See more: chm-functorial-lmo-invariant p.16
Convention: each term of a series is asked to be a combination of substantial diagrams. -/
def substantial (T : Set C) : Submodule k (JacobiSeries k C) :=
  ⨅ d, (DiagramSpace.substantialPart k T).comap (GradedCompletion.component _ d)

variable {k}

theorem mem_substantial {T : Set C} {x : JacobiSeries k C} :
    x ∈ substantial k T ↔
      ∀ d, GradedCompletion.component _ d x ∈ DiagramSpace.substantialPart k T := by
  simp [substantial]

variable (k C)

/-- The `s`-reduction `x ↦ x^s`: the diagrams made of struts only are kept and those with a
trivalent vertex go to zero, in every degree.

See more: chm-functorial-lmo-invariant p.15
Convention: a projection of the space to itself; the source's quotient by the diagrams with an internal vertex is identified with its image, as there. -/
def sPart : JacobiSeries k C →ₗ[k] JacobiSeries k C :=
  GradedCompletion.mapL (DiagramSpace.keep k DiagramSpace.noVertices_stable)
    (DiagramSpace.keep_mem_degreePart _)

/-- The `Y`-reduction `x ↦ x^Y`: the diagrams without struts, those substantial for all the
colours, are kept and those with a strut go to zero, in every degree.

See more: chm-functorial-lmo-invariant p.15
Convention: a projection of the space to itself; the source's quotient by the ideal of the struts is identified with its image, as there. -/
def yPart : JacobiSeries k C →ₗ[k] JacobiSeries k C :=
  GradedCompletion.mapL (DiagramSpace.keep k (DiagramSpace.isSubstantial_stable Set.univ))
    (DiagramSpace.keep_mem_degreePart _)

/-- The connected part of a series: the non-empty connected diagrams are kept and all others go
to zero, in every degree.

See more: chm-functorial-lmo-invariant p.15
Convention: `A^c(C)` is its image; the empty diagram is not connected. -/
def connectedPart : JacobiSeries k C →ₗ[k] JacobiSeries k C :=
  GradedCompletion.mapL (DiagramSpace.keep k DiagramSpace.connected_stable)
    (DiagramSpace.keep_mem_degreePart _)

/-- The part of internal degree `m` of a series: the diagrams with exactly `m` trivalent vertices
are kept, in every degree.

See more: chm-functorial-lmo-invariant p.15
Convention: the internal degree is the number of trivalent vertices. -/
def iDegreePart (m : ℕ) : JacobiSeries k C →ₗ[k] JacobiSeries k C :=
  GradedCompletion.mapL (DiagramSpace.keep k (DiagramSpace.vertexCount_stable m))
    (DiagramSpace.keep_mem_degreePart _)

/-- The series of i-filter at least `n`: those whose diagrams all have at least `n` trivalent
vertices, that is, with no part of internal degree below `n`. The quotient by the series of
i-filter at least `n + 1` is the truncation at internal degree `n`.

See more: chm-functorial-lmo-invariant p.15
Convention: without skeleton the internal degree is a grading, so this is the source's filtration. -/
def iFilter (n : ℕ) : Submodule k (JacobiSeries k C) :=
  ⨅ m ∈ Finset.range n, LinearMap.ker (iDegreePart k C m)

end JacobiSeries

end FiniteTypeFoundations

end
