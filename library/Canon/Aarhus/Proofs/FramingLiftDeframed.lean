/-
The parallels of `ν` are deframed, and connected sums commute with stacking.
-/
import Canon.Kontsevich.CheckedStringLink
import Canon.Lemmas.Jacobi.Forest.Deframe
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.OneComponent
import Canon.Lemmas.Jacobi.SlideApart
import Canon.Lemmas.Jacobi.StrutComponents
import Canon.Lemmas.Kontsevich.Milnor.DeframeFeet
import Canon.Lemmas.Kontsevich.RemoveChordSeries

/-!
# The parallels of `ν` are deframed

The removal of a chord kills the element `ν`, so `ν` is the symmetrisation of a combination of
diagrams without struts: it is a combination of diagrams in which no edge joins two legs.  The
parallels of such a diagram have the same graph, so deframing fixes them.  The connected sum with
a closed diagram on a strand commutes with stacking a diagram in front.

## Main results

* `Aarhus.deframe_parallelNu`: deframing fixes the series `Δ ν`.
* `Aarhus.mul_connSum`: a connected sum may be moved across a factor of a stacking product.
-/

noncomputable section

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

namespace Aarhus

/-- No edge of the diagram joins two legs. -/
def IsChordFree {S : Type} (D : TangleDiagram S) : Prop :=
  ∀ l l', D.graph.pair (Sum.inr l) ≠ Sum.inr l'

/-- The span of the diagrams in which no edge joins two legs. -/
def chordFree {S : Type} (κ : S → SiteKind) : Submodule ℂ (TangleSpace ℂ κ) :=
  Submodule.span ℂ {x | ∃ D : TangleDiagram S, IsChordFree D ∧ x = of ℂ κ D}

theorem of_mem_chordFree {S : Type} (κ : S → SiteKind) {D : TangleDiagram S} (h : IsChordFree D) :
    of ℂ κ D ∈ chordFree κ :=
  Submodule.subset_span ⟨D, h, rfl⟩

theorem map_mem_chordFree {S S' : Type} {κ : S → SiteKind} {κ' : S' → SiteKind}
    (f : TangleSpace ℂ κ →ₗ[ℂ] TangleSpace ℂ κ')
    (hf : ∀ D, IsChordFree D → f (of ℂ κ D) ∈ chordFree κ')
    {x : TangleSpace ℂ κ} (hx : x ∈ chordFree κ) : f x ∈ chordFree κ' := by
  have h : chordFree κ ≤ (chordFree κ').comap f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    exact hf D hD
  exact h hx

theorem IsChordFree.empty {S : Type} : IsChordFree (TangleDiagram.empty S) :=
  fun l => Empty.elim l

theorem sum_pair_inr_ne_inr {V W L M : Type} (G : Diagram V L) (H : Diagram W M)
    (hG : ∀ l l', G.pair (Sum.inr l) ≠ Sum.inr l') (hH : ∀ l l', H.pair (Sum.inr l) ≠ Sum.inr l')
    (x y : L ⊕ M) : (G.sum H).pair (Sum.inr x) ≠ Sum.inr y := by
  intro h
  rcases x with a | a
  · rw [show (Sum.inr (Sum.inl a) : HalfEdge (V ⊕ W) (L ⊕ M))
      = Diagram.sumEquiv V W L M (Sum.inl (Sum.inr a)) from rfl, Diagram.sum_pair_inl] at h
    rcases hp : G.pair (Sum.inr a) with ⟨v, i⟩ | b
    · simp [hp, Diagram.sumEquiv] at h
    · exact hG a b hp
  · rw [show (Sum.inr (Sum.inr a) : HalfEdge (V ⊕ W) (L ⊕ M))
      = Diagram.sumEquiv V W L M (Sum.inr (Sum.inr a)) from rfl, Diagram.sum_pair_inr] at h
    rcases hp : H.pair (Sum.inr a) with ⟨v, i⟩ | b
    · simp [hp, Diagram.sumEquiv] at h
    · exact hH a b hp

theorem IsChordFree.unionAt {S : Type} [DecidableEq S] (s : S) {D : TangleDiagram Unit}
    {E : TangleDiagram S} (hD : IsChordFree D) (hE : IsChordFree E) :
    IsChordFree (Jacobi.TangleDiagram.unionAt s D E) :=
  fun x y => sum_pair_inr_ne_inr D.graph E.graph hD hE x y

/-- A combination of diagrams on a strand that the removal of a chord kills is a combination of
diagrams in which no edge joins two legs. -/
theorem mem_chordFree_of_removeChord_eq_zero
    (hκ : ∀ _ : Fin 1, SiteKind.interval ≠ SiteKind.circledAsterisk)
    {y : TangleSpace ℂ fun _ : Fin 1 => SiteKind.interval} (hy : removeChord hκ 0 0 y = 0) :
    y ∈ chordFree fun _ : Fin 1 => SiteKind.interval := by
  have hl := List.nodup_finRange 1
  have h : ∀ s ∈ List.finRange 1, colourKinds 1 s = SiteKind.asterisk ∧
      SiteKind.interval = SiteKind.interval := fun _ _ => ⟨rfl, rfl⟩
  have h' : ∀ t, t ∉ List.finRange 1 → SiteKind.interval = colourKinds 1 t :=
    fun t ht => absurd (List.mem_finRange t) ht
  have hno := colouredOpenAlgebra.colourKinds_ne_circledAsterisk 1
  obtain ⟨χ, hχ⟩ : ∃ χ : TangleSpace ℂ (colourKinds 1) ≃ₗ[ℂ]
      TangleSpace ℂ fun _ : Fin 1 => SiteKind.interval,
      ∀ x, χ x = symmetrization ℂ _ _ _ hl h h' x :=
    ⟨symmetrizationEquiv ℂ _ _ _ hl h h' hno, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := χ.surjective y
  have hx : removeChord hno 0 0 x = 0 := by
    refine χ.map_eq_zero_iff.mp ?_
    rw [← hy, hχ, hχ, symmetrization_eq_symmetrizationAlong, removeChord_symmetrizationAlong]
  have hfree := colouredOpenAlgebra.mem_span_legsOnVertices_of_removeChord_eq_zero (x := x)
    fun a b => by rw [Subsingleton.elim a 0, Subsingleton.elim b 0, hx]
  rw [hχ]
  refine symmetrization_mem_span (P := IsChordFree) hl h h' (fun _ _ _ hD _ => hD)
    (Submodule.span_mono ?_ hfree)
  rintro _ ⟨D, hD, rfl⟩
  refine ⟨D, fun l l' h => ?_, rfl⟩
  obtain ⟨p, hp⟩ := hD l
  exact Sum.inl_ne_inr (hp.symm.trans h)

/-- The element `ν` on a circle is a combination of diagrams in which no edge joins two legs. -/
theorem humpPower_one_mem_chordFree (e : ℕ) :
    Kontsevich.stringLinkIntegral.humpPower 1 e ∈ chordFree fun _ : Unit => SiteKind.circle := by
  have hκ : ∀ _ : Fin 1, SiteKind.interval ≠ SiteKind.circledAsterisk := fun _ h => nomatch h
  rw [← closeUp_connSum_empty ℂ (fun _ : Fin 1 => SiteKind.interval) (Or.inl rfl)
    (Kontsevich.stringLinkIntegral.humpPower 1 e)]
  refine map_mem_chordFree _ (fun D hD => ?_) (mem_chordFree_of_removeChord_eq_zero hκ ?_)
  · rw [closeUp_of]
    exact of_mem_chordFree _ fun a b => hD a b
  · rw [removeChord_connSum hκ circle_ne_circledAsterisk,
      Kontsevich.stringLinkIntegral.removeChord_humpPower, removeChord_of_empty]
    simp

/-- Every term of `Δ ν` is a combination of diagrams in which no edge joins two legs. -/
theorem component_parallelNu_mem_chordFree (m d : ℕ) :
    GradedCompletion.component _ d (Kontsevich.parallelNu m)
      ∈ chordFree fun _ : Fin m => SiteKind.interval := by
  rw [Kontsevich.parallelNu, GradedCompletion.component_mk]
  refine map_mem_chordFree (parallelStrands ℂ m) (fun D hD => ?_) ?_
  · rw [show parallelStrands ℂ m (of ℂ _ D)
      = ∑ f : D.L → Fin m, of ℂ _ (D.liftLegs f) from TangleSpace.lift_of ..]
    exact Submodule.sum_mem _ fun f _ => of_mem_chordFree _ fun a b => hD a b
  · refine map_mem_chordFree ((connSum ℂ (fun _ : Unit => SiteKind.interval) () (Or.inl rfl)).flip
      (of ℂ _ (TangleDiagram.empty Unit))) (fun D hD => ?_) (humpPower_one_mem_chordFree d)
    rw [LinearMap.flip_apply, connSum_of_of]
    exact of_mem_chordFree _ (hD.unionAt () IsChordFree.empty)

/-- **The parallels of `ν` are deframed.** -/
theorem deframe_parallelNu (m d : ℕ) :
    TangleSpace.deframe ℂ (Set.univ : Set (Fin m))
        (GradedCompletion.component _ d (Kontsevich.parallelNu m))
      = GradedCompletion.component _ d (Kontsevich.parallelNu m) := by
  refine LinearMap.eqOn_span (f := TangleSpace.deframe ℂ (Set.univ : Set (Fin m)))
    (g := LinearMap.id) ?_ (component_parallelNu_mem_chordFree m d)
  rintro _ ⟨D, hD, rfl⟩
  exact TangleSpace.deframe_of_eq_self (k := ℂ) (D := D) fun _ _ l _ l' _ => hD l l'

variable {m : ℕ}

/-- The first two summands of a sum of three exchanged. -/
def leftComm (A B C : Type) : A ⊕ (B ⊕ C) ≃ B ⊕ (A ⊕ C) :=
  (Equiv.sumAssoc A B C).symm.trans
    (((Equiv.sumComm A B).sumCongr (Equiv.refl C)).trans (Equiv.sumAssoc B A C))

/-- The exchange of the first two summands on a list of each. -/
theorem map_leftComm {A B C : Type} (a : List A) (b : List B) (c : List C) :
    ((a.map Sum.inl) ++ ((b.map Sum.inl ++ c.map Sum.inr).map Sum.inr)).map (leftComm A B C)
      = (a.map Sum.inl).map Sum.inr ++ (b.map Sum.inl ++ (c.map Sum.inr).map Sum.inr) := by
  simp only [List.map_append, List.map_map]
  rfl

/-- The sum of three graphs does not depend on the order of the first two. -/
theorem sum_sum_pair_leftComm {U V W L M N : Type} (G : Diagram U L) (H : Diagram V M)
    (I : Diagram W N) (x : HalfEdge (U ⊕ (V ⊕ W)) (L ⊕ (M ⊕ N))) :
    (H.sum (G.sum I)).pair (halfEdgeEquiv (leftComm U V W) (leftComm L M N) x)
      = halfEdgeEquiv (leftComm U V W) (leftComm L M N) ((G.sum (H.sum I)).pair x) := by
  have h1 : ∀ a, halfEdgeEquiv (leftComm U V W) (leftComm L M N)
      (Diagram.sumEquiv _ _ _ _ (Sum.inl a))
        = Diagram.sumEquiv _ _ _ _ (Sum.inr (Diagram.sumEquiv _ _ _ _ (Sum.inl a))) := by
    rintro (⟨v, s⟩ | l) <;> rfl
  have h2 : ∀ a, halfEdgeEquiv (leftComm U V W) (leftComm L M N)
      (Diagram.sumEquiv _ _ _ _ (Sum.inr (Diagram.sumEquiv _ _ _ _ (Sum.inl a))))
        = Diagram.sumEquiv _ _ _ _ (Sum.inl a) := by
    rintro (⟨v, s⟩ | l) <;> rfl
  have h3 : ∀ a, halfEdgeEquiv (leftComm U V W) (leftComm L M N)
      (Diagram.sumEquiv _ _ _ _ (Sum.inr (Diagram.sumEquiv _ _ _ _ (Sum.inr a))))
        = Diagram.sumEquiv _ _ _ _ (Sum.inr (Diagram.sumEquiv _ _ _ _ (Sum.inr a))) := by
    rintro (⟨v, s⟩ | l) <;> rfl
  obtain ⟨a | y, rfl⟩ := (Diagram.sumEquiv _ _ _ _).surjective x
  · simp only [h1, Diagram.sum_pair_inl, Diagram.sum_pair_inr]
  · obtain ⟨a | a, rfl⟩ := (Diagram.sumEquiv _ _ _ _).surjective y
    · simp only [h2, Diagram.sum_pair_inl, Diagram.sum_pair_inr]
    · simp only [h3, Diagram.sum_pair_inr]

/-- **Connected sums commute with stacking**: joining a closed diagram to a strand of a stacking
product is joining it to that strand of the second factor. -/
theorem mul_connSum (i : Fin m) (a : ClosedSpace ℂ)
    (x y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl) a (x * y)
      = x * connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl) a y := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof C =>
    induction x using TangleSpace.induction_on with
    | h0 => simp
    | hof D =>
      induction y using TangleSpace.induction_on with
      | h0 => simp
      | hof E =>
        rw [connSum_of_of, TangleSpace.of_mul_of_eq_of_stack, connSum_of_of,
          TangleSpace.of_mul_of_eq_of_stack,
          ← of_unionAt_setLegs_snd (k := ℂ) (κ := fun _ : Fin m => SiteKind.interval) (s := i)
            (Or.inl rfl) C (D.stack E) ((D.legs i).map Sum.inl)
            ((E.legs i).map Sum.inr) rfl]
        refine of_iso (Iso.of_pair (leftComm D.V C.V E.V) (leftComm D.L C.L E.L)
          (sum_sum_pair_leftComm D.graph C.graph E.graph) fun t => SiteKind.SameLegs.of_eq _ ?_)
        by_cases ht : t = i
        · subst ht
          refine Eq.trans (setLegs_legs_self _ ?_) ?_
          · change List.Perm _ ((if t = t then (C.legs ()).map Sum.inl else [])
              ++ ((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr).map Sum.inr)
            rw [if_pos rfl, List.map_append]
            exact (List.perm_append_comm_assoc ..)
          · change _ = ((D.legs t).map Sum.inl ++
              ((if t = t then (C.legs ()).map Sum.inl else [])
                ++ (E.legs t).map Sum.inr).map Sum.inr).map (leftComm D.L C.L E.L)
            rw [if_pos rfl]
            exact (map_leftComm _ _ _).symm
        · refine Eq.trans (setLegs_legs_of_ne _ _ ht) ?_
          change (if t = i then (C.legs ()).map Sum.inl else [])
              ++ ((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr).map Sum.inr
            = ((D.legs t).map Sum.inl ++
              ((if t = i then (C.legs ()).map Sum.inl else [])
                ++ (E.legs t).map Sum.inr).map Sum.inr).map (leftComm D.L C.L E.L)
          have hb : (if t = i then (C.legs ()).map (Sum.inl : C.L → C.L ⊕ E.L) else [])
              = ([] : List C.L).map Sum.inl := if_neg ht
          rw [hb]
          refine Eq.trans ?_ (map_leftComm _ _ _).symm
          simp only [if_neg ht, List.map_nil, List.nil_append]
          exact List.map_append
      | hadd y z hy hz => simp only [mul_add, map_add, hy, hz]
      | hsmul r y hy => simp only [mul_smul_comm, map_smul, hy]
    | hadd x z hx hz => simp only [add_mul, map_add, hx, hz]
    | hsmul r x hx => simp only [smul_mul_assoc, map_smul, hx]
  | hadd a b ha hb => simp only [mul_add, map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, ha]

end Aarhus

end
