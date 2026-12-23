/-
The complexes of the two kinds of crossings among vertical strands, and stacked saddles.
-/
import Canon.Khovanov.JonesWenzlProjector.TwistComplex
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingSmoothings
import Canon.Lemmas.BarNatan.JonesWenzl.LocalMoves
import Canon.Lemmas.BarNatan.JonesWenzl.SquareComplex
import Canon.Lemmas.BarNatan.JonesWenzl.StackDiagrams

/-!
# Crossings of both signs

The crossing of the strands `i`, `i + 1` with overcrossing bit `o` and shift `s`, placed in the
degrees `p → q` of any shape, is the saddle from its `0`-smoothing shifted by `s` to its
`1`-smoothing shifted by `s + 1`: the identity to the generator for `o = false`, the generator to
the identity for `o = true`.

* `BarNatan.signedCrossing`, `BarNatan.crossingComplex_eq_signedCrossing`: the complex.
* `BarNatan.ShiftedDotted.IsSaddle.stackLeft`, `BarNatan.ShiftedDotted.IsSaddle.stackRight`: a
  saddle stacked with a fixed smoothing without circles is a saddle.
* `BarNatan.exists_twoSummands_of_saddles`: two saddles through one circle as the inclusion of a
  summand and an inverse of the other.
* `BarNatan.nonempty_homotopyEquiv_twoTerm_inl`, `BarNatan.nonempty_homotopyEquiv_twoTerm_snd`:
  elimination in a two-term complex.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {n a b c : ℕ} {sh : ComplexShape ℤ}

variable (R) in
/-- The `b`-smoothing of the crossing of the strands `i`, `i + 1` with overcrossing bit `o`,
shifted by `s`. -/
def crossingObj (i : ℕ) (h : i + 1 < n) (o b : Bool) (s : ℤ) : ShiftedDotted R (n + n) :=
  ((crossingArcs i h).shiftedDotOp (isDrawable_crossingArcs i h)).obj fun _ =>
    ShiftedDotted.of R (crossingSmoothing o b) s

/-- The shift of a smoothed crossing. -/
theorem shift_crossingObj (i : ℕ) (h : i + 1 < n) (o b : Bool) (s : ℤ) :
    (crossingObj R i h o b s).shift = s :=
  Fin.sum_univ_one fun _ => s

/-- The diagram of a smoothed crossing. -/
theorem toDiagram_crossingObj (i : ℕ) (h : i + 1 < n) (o b : Bool) (s : ℤ) :
    (crossingObj R i h o b s).smoothing.toDiagram = crossingDiagram i h o b :=
  (crossingArcs_smoothing i h o b).1

/-- A smoothed crossing has no circle. -/
theorem loopCount_crossingObj (i : ℕ) (h : i + 1 < n) (o b : Bool) (s : ℤ) :
    (crossingObj R i h o b s).smoothing.loopCount = 0 :=
  (crossingArcs_smoothing i h o b).2

variable (R) in
/-- The saddle in the hole of a crossing, from the shift `s` to the shift `s + 1`. -/
def holeEdge (o : Bool) (s : ℤ) :
    (fun _ : Fin 1 => ShiftedDotted.of R (crossingSmoothing o false) s) ⟶
      fun _ : Fin 1 => ShiftedDotted.of R (crossingSmoothing o true) (s + 1) := fun _ =>
  ShiftedDotted.homMk R
    (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob o false true)))
    (ShiftedDotted.homMk_mem_shiftedHom_of_deg _ (by
      rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism, degree_crossingCob]
      simp))

variable (R) in
/-- The saddle of a crossing among vertical strands. -/
def crossingEdge (i : ℕ) (h : i + 1 < n) (o : Bool) (s : ℤ) :
    crossingObj R i h o false s ⟶ crossingObj R i h o true (s + 1) :=
  ((crossingArcs i h).shiftedDotOp (isDrawable_crossingArcs i h)).map (holeEdge R o s)

variable (R) in
/-- The complex of a crossing of either kind in the degrees `p → q`. -/
def signedCrossing (i : ℕ) (h : i + 1 < n) (o : Bool) (s : ℤ) {p q : ℤ} (hpq : sh.Rel p q) :
    HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh :=
  twoTermOf (crossingEdge R i h o s) hpq

variable (R) in
/-- The complex of an elementary braid is the crossing whose `1`-smoothing is vertical, in the
degrees `-1 → 0` with the shift `-1`. -/
theorem crossingComplex_eq_signedCrossing (i : ℕ) (h : i + 1 < n) :
    crossingComplex R i h = signedCrossing R i h true (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) :=
  rfl

namespace ShiftedDotted

/-- A morphism of shifted smoothings that is a saddle, on their smoothings and shifts. -/
abbrev IsSaddleHom {k : ℕ} {X Y : ShiftedDotted R k} (f : X ⟶ Y) : Prop :=
  IsSaddle (O := X.smoothing) (O' := Y.smoothing) (m := X.shift) (m' := Y.shift) f

/-- The identity is the product surface. -/
theorem exists_hom_id_eq {k : ℕ} (X : ShiftedDotted R k) :
    ∃ b : X.smoothing.Iso X.smoothing, (𝟙 X : X ⟶ X).hom =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso b)) := by
  refine ⟨Smoothing.Iso.refl _, ?_⟩
  rw [Cobordism.ofIso, Cobordism.transport_refl]
  exact (Cob3Dotl.homMk_id R _).symm

/-- The edge of a crossing is a saddle. -/
theorem isSaddleHom_crossingEdge (i : ℕ) (h : i + 1 < n) (o : Bool) (s : ℤ) :
    IsSaddleHom (crossingEdge R i h o s) := by
  have : ∀ b, IsEmpty (crossingSmoothing o b).Loop := fun _ => inferInstanceAs (IsEmpty (Fin 0))
  refine IsSaddle.map (crossingArcs i h) (isDrawable_crossingArcs i h) (0 : Fin 1)
    (P := fun _ => crossingSmoothing o false) (P' := fun _ => crossingSmoothing o true)
    (a := fun _ => s) (a' := fun _ => s + 1) (holeEdge R o s) ?_
    (fun j hj => absurd (Subsingleton.elim j 0) hj)
    (Or.inl (Fintype.card_eq_zero_iff.1 (crossingArcs_smoothing i h o false).2))
  exact isSaddle_homMk (crossingCob o false true) (by cases o <;> rfl)
    (by rw [degree_crossingCob]; rfl) _

/-- A saddle stacked on a fixed smoothing without circles. -/
theorem IsSaddle.stackLeft {X X' : ShiftedDotted R (b + c)} {f : X ⟶ X'} (hf : IsSaddleHom f)
    (Y : ShiftedDotted R (a + b)) (hY : Y.smoothing.loopCount = 0)
    (he : (stackObj X Y).smoothing.loopCount = 0 ∨ (stackObj X' Y).smoothing.loopCount = 0) :
    IsSaddleHom (stackMap f (𝟙 Y)) :=
  IsSaddle.map (stackArcs a b c) (isDrawable_stackArcs a b c) (0 : Fin 2)
    (P := fun i => (stackSlots X Y i).smoothing) (P' := fun i => (stackSlots X' Y i).smoothing)
    (a := fun i => (stackSlots X Y i).shift) (a' := fun i => (stackSlots X' Y i).shift)
    (stackSlotsHom f (𝟙 Y)) hf
    (fun i hi => match i, hi with
      | ⟨0, _⟩, hi => absurd rfl hi
      | ⟨1, _⟩, _ => ⟨Fintype.card_eq_zero_iff.1 hY, exists_hom_id_eq Y⟩)
    (he.imp Fintype.card_eq_zero_iff.1 Fintype.card_eq_zero_iff.1)

/-- A saddle below a fixed smoothing without circles. -/
theorem IsSaddle.stackRight (X : ShiftedDotted R (b + c)) {Y Y' : ShiftedDotted R (a + b)}
    {g : Y ⟶ Y'} (hg : IsSaddleHom g) (hX : X.smoothing.loopCount = 0)
    (he : (stackObj X Y).smoothing.loopCount = 0 ∨ (stackObj X Y').smoothing.loopCount = 0) :
    IsSaddleHom (stackMap (𝟙 X) g) :=
  IsSaddle.map (stackArcs a b c) (isDrawable_stackArcs a b c) (1 : Fin 2)
    (P := fun i => (stackSlots X Y i).smoothing) (P' := fun i => (stackSlots X Y' i).smoothing)
    (a := fun i => (stackSlots X Y i).shift) (a' := fun i => (stackSlots X Y' i).shift)
    (stackSlotsHom (𝟙 X) g) hg
    (fun i hi => match i, hi with
      | ⟨0, _⟩, _ => ⟨Fintype.card_eq_zero_iff.1 hX, exists_hom_id_eq X⟩
      | ⟨1, _⟩, hi => absurd rfl hi)
    (he.imp Fintype.card_eq_zero_iff.1 Fintype.card_eq_zero_iff.1)

end ShiftedDotted

/-- Equal diagrams have equal pairings. -/
theorem Smoothing.pair_eq_of_toDiagram {O O' : Smoothing (a + c)}
    (h : O.toDiagram = O'.toDiagram) (q : Fin (a + c)) : O.pair q = O'.pair q := by
  obtain ⟨x, rfl⟩ := (boundaryEquiv a c).surjective q
  have h' := congrFun (congrArg Subtype.val h) x
  exact (boundaryEquiv a c).symm.injective h'

open ShiftedDotted in
/-- **Two saddles through one circle.**  The saddle into the smoothing with a circle is the
inclusion of a summand, and the saddle out of it is invertible on the other summand. -/
theorem exists_twoSummands_of_saddles {X Z X' : ShiftedDotted R (a + c)} (f : X ⟶ Z) (g : Z ⟶ X')
    (hf : IsSaddleHom f) (hg : IsSaddleHom g) (D : Diagram a c)
    (hX : X.smoothing.toDiagram = D ∧ X.smoothing.loopCount = 0)
    (hZ : Z.smoothing.toDiagram = D ∧ Z.smoothing.loopCount = 1)
    (hX' : X'.smoothing.toDiagram = D ∧ X'.smoothing.loopCount = 0)
    (hs : X.shift + 1 = Z.shift) (hs' : Z.shift + 1 = X'.shift) :
    ∃ (X'' : ShiftedDotted R (a + c)) (W : TwoSummands Z X X'') (φ : X'' ≅ X'),
      W.inl = f ∧ W.inr ≫ g = φ.hom := by
  have : IsEmpty X.smoothing.Loop := Fintype.card_eq_zero_iff.1 hX.2
  obtain ⟨i⟩ := Smoothing.nonempty_iso (O := X.smoothing) (O' := X'.smoothing)
    (hX.1.trans hX'.1.symm) (hX.2.trans hX'.2.symm)
  obtain ⟨T, hT, hT'⟩ := exists_twoSummands_split (R := R) (O := X.smoothing) (B := Z.smoothing)
    (Smoothing.pair_eq_of_toDiagram (hZ.1.trans hX.1.symm))
    (Fintype.equivOfCardEq ((Fintype.card_fin 1).trans hZ.2.symm)) hs hs' f hf
  exact ⟨_, T, isoOfIso R i rfl, hT, hT' _ i g hg⟩

open ShiftedDotted in
/-- A saddle into a smoothing with one circle is the inclusion of a summand, the other one being
the smoothing without the circle with the shift one higher than there. -/
theorem exists_twoSummands_inl {X Z : ShiftedDotted R (a + c)} (f : X ⟶ Z) (hf : IsSaddleHom f)
    (D : Diagram a c) (hX : X.smoothing.toDiagram = D ∧ X.smoothing.loopCount = 0)
    (hZ : Z.smoothing.toDiagram = D ∧ Z.smoothing.loopCount = 1) (hs : X.shift + 1 = Z.shift) :
    ∃ W : TwoSummands Z X (ShiftedDotted.of R X.smoothing (Z.shift + 1)), W.inl = f := by
  have : IsEmpty X.smoothing.Loop := Fintype.card_eq_zero_iff.1 hX.2
  obtain ⟨T, hT, -⟩ := exists_twoSummands_split (R := R) (O := X.smoothing) (B := Z.smoothing)
    (Smoothing.pair_eq_of_toDiagram (hZ.1.trans hX.1.symm))
    (Fintype.equivOfCardEq ((Fintype.card_fin 1).trans hZ.2.symm)) hs rfl f hf
  exact ⟨T, hT⟩

open ShiftedDotted in
/-- A saddle out of a smoothing with one circle is the projection to a summand, the other one
being the smoothing without the circle with the shift one lower than there. -/
theorem exists_twoSummands_snd {Z X : ShiftedDotted R (a + c)} (g : Z ⟶ X) (hg : IsSaddleHom g)
    (D : Diagram a c) (hX : X.smoothing.toDiagram = D ∧ X.smoothing.loopCount = 0)
    (hZ : Z.smoothing.toDiagram = D ∧ Z.smoothing.loopCount = 1) (hs : Z.shift + 1 = X.shift) :
    ∃ W : TwoSummands Z (ShiftedDotted.of R X.smoothing (Z.shift - 1)) X, W.snd = g := by
  have : IsEmpty X.smoothing.Loop := Fintype.card_eq_zero_iff.1 hX.2
  exact exists_twoSummands_merge (R := R) (O := X.smoothing) (B := Z.smoothing)
    (Smoothing.pair_eq_of_toDiagram (hZ.1.trans hX.1.symm))
    (Fintype.equivOfCardEq ((Fintype.card_fin 1).trans hZ.2.symm)) (sub_add_cancel _ _) hs g hg

section TwoTerm

variable {k l : ℕ} {A B : ShiftedDotted R k}

/-- A two-term complex whose map is the inclusion of a summand leaves the other summand. -/
theorem nonempty_homotopyEquiv_twoTerm_inl (hc : StepsByOne sh) {A' : ShiftedDotted R k}
    (f : A ⟶ B) {p q : ℤ} (hpq : sh.Rel p q) (T : TwoSummands B A A') (hT : T.inl = f) :
    Nonempty (HomotopyEquiv (twoTermOf f hpq)
      ((HomologicalComplex.single _ sh q).obj ((Mat_.embedding _).obj A'))) := by
  obtain ⟨e, ho, he⟩ := hc.exists_rel_iff
  have := (he p q).1 hpq
  have e0 : e ≠ 0 := fun h => Int.not_odd_zero (h ▸ ho)
  have npq : p ≠ q := by omega
  refine TwoSummands.nonempty_homotopyEquiv_single_inl hpq ((he q (q + e)).2 rfl) npq (by omega)
    (by omega) (fun i h h' => HomologicalComplex.isZero_double_X _ _ i h h')
    ((T.map (Mat_.embedding _)).ofIso (HomologicalComplex.doubleXIso₁ _ hpq npq).symm
      (HomologicalComplex.doubleXIso₀ _ hpq).symm (Iso.refl _)) ?_
  simp [HomologicalComplex.double_d _ _ npq, hT]

/-- A two-term complex whose map is the projection to a summand leaves the other summand. -/
theorem nonempty_homotopyEquiv_twoTerm_snd (hc : StepsByOne sh) {A' : ShiftedDotted R k}
    (f : A ⟶ B) {p q : ℤ} (hpq : sh.Rel p q) (T : TwoSummands A A' B) (hT : T.snd = f) :
    Nonempty (HomotopyEquiv (twoTermOf f hpq)
      ((HomologicalComplex.single _ sh p).obj ((Mat_.embedding _).obj A'))) := by
  obtain ⟨e, ho, he⟩ := hc.exists_rel_iff
  have := (he p q).1 hpq
  have e0 : e ≠ 0 := fun h => Int.not_odd_zero (h ▸ ho)
  have npq : p ≠ q := by omega
  refine TwoSummands.nonempty_homotopyEquiv_single_snd ((he (p - e) p).2 (by omega)) hpq
    (by omega) npq (by omega) (fun i h h' => HomologicalComplex.isZero_double_X _ _ i h h')
    ((T.map (Mat_.embedding _)).ofIso (HomologicalComplex.doubleXIso₀ _ hpq).symm (Iso.refl _)
      (HomologicalComplex.doubleXIso₁ _ hpq npq).symm) ?_
  simp [HomologicalComplex.double_d _ _ npq, hT]

/-- An additive functor carries a two-term complex to the two-term complex of the image. -/
def mapTwoTermIso (G : ShiftedDotted R k ⥤ ShiftedDotted R l) [G.Additive] (f : A ⟶ B) {p q : ℤ}
    (hpq : sh.Rel p q) (npq : p ≠ q) :
    (G.mapMat_.mapHomologicalComplex sh).obj (twoTermOf f hpq) ≅ twoTermOf (G.map f) hpq := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i =>
    if h₀ : i = p then
      G.mapMat_.mapIso ((twoTermOf f hpq).XIsoOfEq h₀ ≪≫ HomologicalComplex.doubleXIso₀ _ hpq) ≪≫
        (HomologicalComplex.doubleXIso₀ _ hpq).symm ≪≫ ((twoTermOf (G.map f) hpq).XIsoOfEq h₀).symm
    else if h₁ : i = q then
      G.mapMat_.mapIso
          ((twoTermOf f hpq).XIsoOfEq h₁ ≪≫ HomologicalComplex.doubleXIso₁ _ hpq npq) ≪≫
        (HomologicalComplex.doubleXIso₁ _ hpq npq).symm ≪≫
          ((twoTermOf (G.map f) hpq).XIsoOfEq h₁).symm
    else (G.mapMat_.map_isZero (HomologicalComplex.isZero_double_X _ _ i h₀ h₁)).iso
      (HomologicalComplex.isZero_double_X _ _ i h₀ h₁)) fun i j hij => ?_
  by_cases h : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := h
    have hm : G.mapMat_.map ((Mat_.embedding _).map f) = (Mat_.embedding _).map (G.map f) := rfl
    have key : ∀ {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : Mat_ (ShiftedDotted R l)} (α : X₀ ⟶ Y₀) (β : Z₀ ≅ Y₀)
        (μ : Y₀ ⟶ Y₁) (γ : X₁ ≅ Y₁) (δ : Z₁ ≅ Y₁),
        (α ≫ β.inv ≫ 𝟙 Z₀) ≫ β.hom ≫ μ ≫ δ.inv =
          (α ≫ μ ≫ γ.inv) ≫ γ.hom ≫ δ.inv ≫ 𝟙 Z₁ := fun α β μ γ δ => by simp
    simp [npq.symm, twoTermOf, HomologicalComplex.double_d _ _ npq, ← hm,
      HomologicalComplex.XIsoOfEq]
    exact key _ _ _ (G.mapMat_.mapIso (HomologicalComplex.doubleXIso₁ _ hpq npq)) _
  · rcases not_and_or.1 h with h | h
    · simp only [twoTermOf, Functor.mapHomologicalComplex_obj_d]
      rw [HomologicalComplex.double_d_eq_zero₀ _ _ _ _ h,
        HomologicalComplex.double_d_eq_zero₀ _ _ _ _ h, Functor.map_zero]
      exact Limits.comp_zero.trans Limits.zero_comp.symm
    · simp only [twoTermOf, Functor.mapHomologicalComplex_obj_d]
      rw [HomologicalComplex.double_d_eq_zero₁ _ _ _ _ h,
        HomologicalComplex.double_d_eq_zero₁ _ _ _ _ h, Functor.map_zero]
      exact Limits.comp_zero.trans Limits.zero_comp.symm

end TwoTerm

end BarNatan

end
