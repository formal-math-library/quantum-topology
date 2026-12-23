/-
Equivalence of bimodules that keeps a grading on each strand.
-/
import Canon.Lemmas.BorderedKnot.Multigraded.Strands
import Canon.Lemmas.FurtherNotions.Agreement.ConeEquivalence

/-!
# Equivalences that keep gradings on strands

Two type DA bimodules, each with a grading on the strands, are equivalent if they are the ends of a
null homotopic cone that keeps these gradings.  Such equivalences pass to box tensor products on
either side, with the sums of the gradings.  The ends of a chain of them are homotopy equivalent by
maps and homotopies that keep the gradings.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `ComparisonTheorems.Strands.IsKeptAlong`: a null homotopic cone that keeps gradings.
* `ComparisonTheorems.Strands.IsKeptChain`: a chain of such cones and renamings.
* `ComparisonTheorems.Strands.KeptEquivalent`: homotopy equivalence by maps that keep gradings.

## Main results

* `ComparisonTheorems.Strands.IsKeptChain.box_outer`,
  `ComparisonTheorems.Strands.IsKeptChain.box_inner`: box tensor products on either side.
* `ComparisonTheorems.Strands.IsKeptChain.keptEquivalent`: from chains to maps.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot SliceAlgebra DAOperations FurtherTheory

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ} {W V : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
  {ι : Type} {e e' e'' : ℕ → ι}

/-- The operations of a bimodule with a value for each generator and each strand. -/
abbrev GradedOperations (ι : Type) (m₂ k₂ : ℕ) (S₂ : Finset ℕ) (m₁ k₁ : ℕ) (S₁ : Finset ℕ) :
    Type 1 :=
  Σ P : DAOperations m₂ k₂ S₂ m₁ k₁ S₁, P.Gen → ι → ℚ

/-- The box tensor product, with the sum of the gradings. -/
noncomputable def GradedOperations.box (P : GradedOperations ι m₃ k₃ S₃ m₂ k₂ S₂)
    (Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁) : GradedOperations ι m₃ k₃ S₃ m₁ k₁ S₁ :=
  ⟨P.1.box Q.1, fun z => P.2 z.1.1 + Q.2 z.1.2⟩

/-- The operations keep the grading. -/
def GradedOperations.IsGraded (e e' : ℕ → ι) (P : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁) : Prop :=
  IsHomogeneous e e' P.2 P.2 P.1.op

/-- There is a map from `P` to `Q` whose cone has a null homotopy, the whole graded by the
one-manifold of the matching `W` and keeping the gradings of `P` and `Q`. -/
def IsKeptAlong (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (e e' : ℕ → ι) (P Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁) :
    Prop :=
  ∃ F H, (threeCopies (coneOf P.1 Q.1 F) H).IsDABimodule ∧
    (threeCopies (coneOf P.1 Q.1 F) H).IsGradedBy W ∧
    GradedOperations.IsGraded e e' ⟨threeCopies (coneOf P.1 Q.1 F) H, fun z => Sum.elim P.2 Q.2 z.1⟩

/-- The two bimodules differ only in the names of their generators. -/
def IsRenamed (P Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁) : Prop :=
  ∃ r, IsRelabelling P.1 Q.1 r ∧ ∀ x, Q.2 (r x) = P.2 x

/-- A chain of null homotopic cones that keep gradings and of renamings, either way round. -/
def IsKeptChain (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (e e' : ℕ → ι) :
    GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁ → GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁ → Prop :=
  Relation.EqvGen fun P Q => IsKeptAlong W e e' P Q ∨ IsRenamed P Q

/-- The sum of the gradings is kept. -/
theorem GradedOperations.IsGraded.box {P : GradedOperations ι m₃ k₃ S₃ m₂ k₂ S₂}
    {Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁} (hP : P.IsGraded e e') (hQ : Q.IsGraded e' e'') :
    (P.box Q).IsGraded e e'' :=
  IsHomogeneous.box_op hP hQ

/-- A renaming keeps a grading. -/
theorem GradedOperations.IsGraded.of_relabelling {P Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁}
    (hP : P.IsGraded e e') {r : P.1.Gen ≃ Q.1.Gen} (hr : IsRelabelling P.1 Q.1 r)
    (hg : ∀ x, Q.2 (r x) = P.2 x) : Q.IsGraded e e' := fun x as y c hc s => by
  obtain ⟨x, rfl⟩ := r.surjective x
  obtain ⟨y, rfl⟩ := r.surjective y
  rw [hr.op] at hc
  rw [hg, hg]
  exact hP x as y c hc s

/-! ### Box tensor products -/

/-- Box tensor products with a fixed inner bimodule respect chains. -/
theorem IsKeptChain.box_outer {W' : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {P Q : GradedOperations ι m₃ k₃ S₃ m₂ k₂ S₂}
    (h : IsKeptChain W e e' P Q) {A : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁} (hA : A.IsGraded e' e'')
    (hbox : ∀ T : DAOperations m₃ k₃ S₃ m₂ k₂ S₂, T.IsDABimodule → T.IsGradedBy W →
      (T.box A.1).IsDABimodule ∧ (T.box A.1).IsGradedBy W') :
    IsKeptChain W' e e'' (P.box A) (Q.box A) := by
  induction h with
  | rel P Q h =>
    refine .rel _ _ (h.imp ?_ ?_)
    · rintro ⟨F, H, hD, hW, hg⟩
      obtain ⟨F', H', hr⟩ :=
        exists_relabelling_box_outer (P := P.1) (Q := Q.1) (F := F) (H := H) A.1
      refine ⟨F', H', hr.isDABimodule (hbox _ hD hW).1, hr.isGradedBy (hbox _ hD hW).2,
        (hg.box hA).of_relabelling hr ?_⟩
      rintro ⟨⟨⟨x | x, i⟩, a⟩, h⟩ <;> rfl
    · rintro ⟨r, hr, hg⟩
      obtain ⟨r', hr', h'⟩ := hr.box_outer A.1
      exact ⟨r', hr', fun z => (congrArg (fun q => Q.2 q.1 + A.2 q.2) (h' z)).trans
        (congrArg (· + _) (hg _))⟩
  | refl P => exact .refl _
  | symm P Q _ ih => exact .symm _ _ ih
  | trans P Q R _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Box tensor products with a fixed outer bimodule respect chains. -/
theorem IsKeptChain.box_inner {W' : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {P Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁}
    (h : IsKeptChain V e' e'' P Q) {X : GradedOperations ι m₃ k₃ S₃ m₂ k₂ S₂} (hX : X.IsGraded e e')
    (hXD : X.1.IsDABimodule)
    (hbox : ∀ T : DAOperations m₂ k₂ S₂ m₁ k₁ S₁, T.IsDABimodule → T.IsGradedBy V →
      (X.1.box T).IsDABimodule ∧ (X.1.box T).IsGradedBy W') :
    IsKeptChain W' e e'' (X.box P) (X.box Q) := by
  induction h with
  | rel P Q h =>
    refine .rel _ _ (h.imp ?_ ?_)
    · rintro ⟨F, H, hD, hV, hg⟩
      obtain ⟨F', H', hr⟩ :=
        exists_relabelling_box_inner (P := P.1) (Q := Q.1) (F := F) (H := H) hXD
      refine ⟨F', H', hr.isDABimodule (hbox _ hD hV).1, hr.isGradedBy (hbox _ hD hV).2,
        (hX.box hg).of_relabelling hr ?_⟩
      rintro ⟨⟨x, y | y, i⟩, h⟩ <;> rfl
    · rintro ⟨r, hr, hg⟩
      obtain ⟨r', hr', h'⟩ := hr.box_inner X.1
      exact ⟨r', hr', fun z => (congrArg (fun q => X.2 q.1 + Q.2 q.2) (h' z)).trans
        (congrArg (_ + ·) (hg _))⟩
  | refl P => exact .refl _
  | symm P Q _ ih => exact .symm _ _ ih
  | trans P Q R _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A chain only sees the names of the points of the line below. -/
theorem IsKeptChain.congr_names {P Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁}
    (h : IsKeptChain W e e' P Q) (he : ∀ t ∈ Finset.Icc 1 m₂, e'' t = e t) :
    IsKeptChain W e'' e' P Q := by
  refine Relation.EqvGen.mono (fun P Q => Or.imp_left ?_) _ _ h
  exact fun ⟨F, H, hD, hW, hg⟩ => ⟨F, H, hD, hW, fun x as y c hc s => by
    rw [strandWeight_congr he]
    exact hg x as y c hc s⟩

/-! ### Maps and homotopies -/

/-- There are homomorphisms both ways and homotopies from their composites to the identities, all of
which keep the gradings. -/
def KeptEquivalent (e e' : ℕ → ι) (P Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁) : Prop :=
  P.1.IsDABimodule ∧ Q.1.IsDABimodule ∧
    ∃ (f : DAMaps P.1 Q.1) (g : DAMaps Q.1 P.1) (h : DAMaps P.1 P.1) (h' : DAMaps Q.1 Q.1),
      ((f.IsMorphism 0 ∧ f.differential = 0) ∧ (g.IsMorphism 0 ∧ g.differential = 0) ∧
        (h.IsMorphism 1 ∧ f.comp g - DAMaps.id P.1 = h.differential) ∧
        h'.IsMorphism 1 ∧ g.comp f - DAMaps.id Q.1 = h'.differential) ∧
      IsHomogeneous e e' P.2 Q.2 f ∧ IsHomogeneous e e' Q.2 P.2 g ∧ IsHomogeneous e e' P.2 P.2 h ∧
        IsHomogeneous e e' Q.2 Q.2 h'

namespace KeptEquivalent

variable {P Q R : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁}

/-- A renaming of the generators as a morphism, and the renaming back. -/
theorem renaming_spec {r : P.1.Gen ≃ Q.1.Gen} (hr : IsRelabelling P.1 Q.1 r)
    (hQ : Q.1.IsDABimodule) (hg : ∀ x, Q.2 (r x) = P.2 x) :
    let f : DAMaps P.1 Q.1 := fun x as y => DAMaps.id Q.1 (r x) as y
    let g : DAMaps Q.1 P.1 := fun y as x => DAMaps.id P.1 (r.symm y) as x
    (f.IsMorphism 0 ∧ f.differential = 0) ∧ IsHomogeneous e e' P.2 Q.2 f ∧
      f.comp g - DAMaps.id P.1 = (0 : DAMaps P.1 P.1).differential := by
  intro f g
  refine ⟨⟨fun x as y b hb => ?_, DAHomotopyEquivalent.differential_renaming hQ r hr.op⟩,
    fun x as y b hb s => ?_, ?_⟩
  · rw [← hr.left, ← hr.right, ← hr.maslov, ← hr.alexander]
    exact DAMaps.isMorphism_id Q.1 (r x) as y b hb
  · rw [← hg x]
    exact isHomogeneous_id Q.2 (r x) as y b hb s
  · have hl : ∀ y as x, ∀ b : PureElement m₂ k₂ S₂, coeff (g y as x) b ≠ 0 →
        b.left = Q.1.left y := fun y as x b hb => by
      rw [(DAMaps.isMorphism_id P.1 (r.symm y) as x b hb).1.1, ← hr.left, r.apply_symm_apply]
    rw [DAMaps.differential_zero, sub_eq_zero]
    refine funext fun x => funext fun as => funext fun y => ?_
    exact (congrFun (congrFun (congrFun (DAMaps.id_comp hl) (r x)) as) y).trans
      (congrArg (DAMaps.id P.1 · as y) (r.symm_apply_apply x))

/-- Bimodules that differ in the names of their generators are equivalent. -/
theorem of_relabelling (hP : P.1.IsDABimodule) {r : P.1.Gen ≃ Q.1.Gen}
    (hr : IsRelabelling P.1 Q.1 r) (hg : ∀ x, Q.2 (r x) = P.2 x) : KeptEquivalent e e' P Q := by
  have hQ := hr.isDABimodule hP
  have h0 : ∀ X : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁, (0 : DAMaps X.1 X.1).IsMorphism 1 ∧
      IsHomogeneous e e' X.2 X.2 (0 : DAMaps X.1 X.1) := fun X =>
    ⟨fun _ _ _ _ hb => absurd rfl hb, isHomogeneous_zero⟩
  obtain ⟨h1, h2, h3⟩ := renaming_spec (e := e) (e' := e') hr hQ hg
  obtain ⟨h1', h2', h3'⟩ := renaming_spec (e := e) (e' := e') (FurtherNotions.isRelabelling_symm hr) hP
    fun y => by rw [← hg, r.apply_symm_apply]
  exact ⟨hP, hQ, _, _, 0, 0, ⟨h1, h1', ⟨(h0 P).1, h3⟩, (h0 Q).1, h3'⟩, h2, h2', (h0 P).2, (h0 Q).2⟩

/-- A graded bimodule is equivalent to itself. -/
theorem refl (hP : P.1.IsDABimodule) : KeptEquivalent e e' P P :=
  of_relabelling hP (r := Equiv.refl _) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl⟩ fun _ => rfl

/-- Equivalence is symmetric. -/
theorem symm (h : KeptEquivalent e e' P Q) : KeptEquivalent e e' Q P := by
  obtain ⟨hP, hQ, f, g, h, h', ⟨hf, hg, hh, hh'⟩, h1, h2, h3, h4⟩ := h
  exact ⟨hQ, hP, g, f, h', h, ⟨hg, hf, hh', hh⟩, h2, h1, h4, h3⟩

/-- Equivalence is transitive. -/
theorem trans (hPQ : KeptEquivalent e e' P Q) (hQR : KeptEquivalent e e' Q R) :
    KeptEquivalent e e' P R := by
  obtain ⟨hP, -, f, g, h, h', ⟨⟨hf, hf0⟩, ⟨hg, hg0⟩, ⟨hh, hhd⟩, hh', hhd'⟩, h1, h2, h3, h4⟩ := hPQ
  obtain ⟨-, hR, p, q, k, k', ⟨⟨hp, hp0⟩, ⟨hq, hq0⟩, ⟨hk, hkd⟩, hk', hkd'⟩, e1, e2, e3, e4⟩ := hQR
  refine ⟨hP, hR, f.comp p, q.comp g, h + f.comp (k.comp g), k' + q.comp (h'.comp p),
    ⟨⟨hf.comp hp, ?_⟩, ⟨hq.comp hg, ?_⟩, ⟨hh.add (hf.comp (hk.comp hg)), ?_⟩,
      hk'.add (hq.comp (hh'.comp hp)), ?_⟩, h1.comp e1, e2.comp h2, h3.add (h1.comp (e3.comp h2)),
    e4.add (e2.comp (h4.comp e1))⟩
  · rw [DAMaps.differential_comp, hf0, hp0, DAMaps.zero_comp, DAMaps.comp_zero, add_zero]
  · rw [DAMaps.differential_comp, hg0, hq0, DAMaps.zero_comp, DAMaps.comp_zero, add_zero]
  · exact DAMaps.comp_homotopy hf hf0 hg0 hhd hkd
  · exact DAMaps.comp_homotopy hq hq0 hp0 hkd' hhd'

end KeptEquivalent

/-- Maps that are operations of a graded bimodule keep its grading. -/
theorem isHomogeneous_of_op {X Y T : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {a : X.Gen → ι → ℚ}
    {b : Y.Gen → ι → ℚ} {c : T.Gen → ι → ℚ} (hT : IsHomogeneous e e' c c T.op) (f : DAMaps X Y)
    (s : X.Gen → T.Gen) (t : Y.Gen → T.Gen) (hf : ∀ x as y, T.op (s x) as (t y) = f x as y)
    (hs : ∀ x, c (s x) = a x) (ht : ∀ y, c (t y) = b y) : IsHomogeneous e e' a b f :=
  fun x as y r hr => by
    rw [← hf] at hr
    rw [← hs, ← ht]
    exact hT _ as _ r hr

/-- The operations of the ends of a null homotopic cone keep the gradings. -/
theorem IsKeptAlong.isGraded {P Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁}
    (h : IsKeptAlong W e e' P Q) : P.IsGraded e e' ∧ Q.IsGraded e e' := by
  obtain ⟨F, H, -, -, hg⟩ := h
  exact ⟨isHomogeneous_of_op hg P.1.op (fun x => (.inl x, 0)) (fun x => (.inl x, 0))
      (fun x as y => threeCopies_op_self _ _ as 0) (fun _ => rfl) fun _ => rfl,
    isHomogeneous_of_op hg Q.1.op (fun x => (.inr x, 0)) (fun x => (.inr x, 0))
      (fun x as y => threeCopies_op_self _ _ as 0) (fun _ => rfl) fun _ => rfl⟩

/-- If the operations at one end of a chain keep the grading, so do those at the other end. -/
theorem IsKeptChain.isGraded_iff {P Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁}
    (h : IsKeptChain W e e' P Q) : P.IsGraded e e' ↔ Q.IsGraded e e' := by
  induction h with
  | rel P Q h =>
    rcases h with h | ⟨r, hr, hg⟩
    · exact iff_of_true h.isGraded.1 h.isGraded.2
    · exact ⟨fun hP => hP.of_relabelling hr hg, fun hQ =>
        hQ.of_relabelling (FurtherNotions.isRelabelling_symm hr) fun y => by
          rw [← hg, r.apply_symm_apply]⟩
  | refl P => rfl
  | symm P Q _ ih => exact ih.symm
  | trans P Q R _ _ ih ih' => exact ih.trans ih'

/-- **The ends of a null homotopic cone that keeps gradings are equivalent by maps that keep
them.** -/
theorem IsKeptAlong.keptEquivalent {P Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁}
    (h : IsKeptAlong W e e' P Q) : KeptEquivalent e e' P Q := by
  obtain ⟨F, H, hT, -, hg⟩ := h
  obtain ⟨hP, hQ⟩ := FurtherNotions.isDABimodule_of_threeCopies hT
  exact ⟨hP, hQ, _, _, _, _, FurtherNotions.homotopies_of_threeCopies hT,
    isHomogeneous_of_op hg _ (fun x => (.inl x, 0)) (fun y => (.inr y, 0))
      (fun x as y => threeCopies_op_self _ _ as 0) (fun _ => rfl) fun _ => rfl,
    isHomogeneous_of_op hg _ (fun y => (.inr y, 0)) (fun x => (.inl x, 2))
      (fun y as x => threeCopies_op_far _ _ as) (fun _ => rfl) fun _ => rfl,
    isHomogeneous_of_op hg _ (fun x => (.inl x, 0)) (fun x => (.inl x, 2))
      (fun x as y => threeCopies_op_far _ _ as) (fun _ => rfl) fun _ => rfl,
    isHomogeneous_of_op hg _ (fun y => (.inr y, 0)) (fun y => (.inr y, 2))
      (fun x as y => threeCopies_op_far _ _ as) (fun _ => rfl) fun _ => rfl⟩

/-- **The ends of a chain are equivalent by maps that keep the gradings**, when one of them is a
type DA bimodule. -/
theorem IsKeptChain.keptEquivalent {P Q : GradedOperations ι m₂ k₂ S₂ m₁ k₁ S₁}
    (h : IsKeptChain W e e' P Q) (hP : P.1.IsDABimodule) : KeptEquivalent e e' P Q := by
  have key : (P.1.IsDABimodule ↔ Q.1.IsDABimodule) ∧
      (P.1.IsDABimodule → KeptEquivalent e e' P Q) := by
    clear hP
    induction h with
    | rel P Q h =>
      rcases h with h | ⟨r, hr, hg⟩
      · have := h.keptEquivalent
        exact ⟨iff_of_true this.1 this.2.1, fun _ => this⟩
      · exact ⟨⟨hr.isDABimodule, (FurtherNotions.isRelabelling_symm hr).isDABimodule⟩,
          fun hP => .of_relabelling hP hr hg⟩
    | refl P => exact ⟨Iff.rfl, .refl⟩
    | symm P Q _ ih => exact ⟨ih.1.symm, fun hQ => (ih.2 (ih.1.2 hQ)).symm⟩
    | trans P Q R _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hP => (ih.2 hP).trans (ih'.2 (ih.1.1 hP))⟩
  exact key.2 hP

end ComparisonTheorems.Strands
