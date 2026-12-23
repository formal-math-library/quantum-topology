/-
Right fibrations over pairs with a section of final values: fibre products are comma objects.
-/
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.Descent.TerminalArrows
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.RightFibrationSpheres
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CommaGroupoid

/-!
# Pairs with an action are arrows into the centre

Let `ρ = (π, r) : P ⟶ K ⊗ A` be a right fibration over a product with an ∞-groupoid and let `π`
have a section `s` whose values are final over `K`.  Then the objects of `P` over a map
`a : E ⟶ A` from an ∞-groupoid are the arrows from `a` to `s ≫ r`: an object is sent to the
image of its arrow to the final one, and an arrow back to its lift with that end (Lurie, *Higher
algebra*, 4.7.1.41: actions are maps to the centre).

## Main results

* `FieldTheoryResults.DefectTriple.kanComplex_of_isRightFibration`: a right fibration over an ∞-groupoid
  has an ∞-groupoid as source.
* `FieldTheoryResults.DefectTriple.exists_isEquivalence_pullback_comma`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat HomotopicalAlgebra

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {T P K A E X : SSet.{u}}

/-- A simplex of the interval lies at the end `j`. -/
def IsAtEnd (j : Fin 2) {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) : Prop :=
  ∀ i, stdSimplex.asOrderHom t i = j

/-- Faces of a simplex at an end are at that end. -/
theorem IsAtEnd.map {j : Fin 2} {d e : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj d}
    (h : IsAtEnd j t) (φ : d ⟶ e) : IsAtEnd j ((Δ[1] : SSet.{u}).map φ t) :=
  fun _ => h _

/-- A simplex at neither end ends at `1`. -/
theorem eq_one_of_not_isAtEnd {m : ℕ} {t : (Δ[1] : SSet.{u}) _⦋m⦌}
    (h : ¬(IsAtEnd 0 t ∨ IsAtEnd 1 t)) :
    stdSimplex.asOrderHom t (Fin.last m) = 1 := by
  rw [not_or] at h
  refine ((by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) _).resolve_left fun h0 => h.1 fun i => ?_
  exact Fin.le_zero_iff.1 (h0 ▸ (stdSimplex.asOrderHom t).monotone (Fin.le_last i))

open Classical in
/-- Two cylinders give one map on the squares on which they agree apart from the ends. -/
theorem exists_pairMap (L L' : T ⊗ Δ[1] ⟶ X) (C : ((T ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex)
    (hC : ∀ d, ∀ x ∈ C.obj d,
      IsAtEnd 0 x.1.2 ∨ IsAtEnd 1 x.1.2 ∨ L.app d (x.1.1, x.2) = L'.app d (x.1.1, x.2)) :
    ∃ f : (C : SSet.{u}) ⟶ X,
      (∀ d x (hx : x ∈ C.obj d), IsAtEnd 1 x.1.2 →
        f.app d ⟨x, hx⟩ = L'.app d (x.1.1, x.2)) ∧
      ∀ d x (hx : x ∈ C.obj d), ¬IsAtEnd 1 x.1.2 →
        f.app d ⟨x, hx⟩ = L.app d (x.1.1, x.2) := by
  refine ⟨{ app := fun d => ↾fun x =>
              if IsAtEnd 1 x.1.1.2 then L'.app d (x.1.1.1, x.1.2) else L.app d (x.1.1.1, x.1.2)
            naturality := fun d e φ => ConcreteCategory.hom_ext _ _ fun x => ?_ },
    fun d x hx h => if_pos h, fun d x hx h => if_neg h⟩
  change (if IsAtEnd 1 ((Δ[1] : SSet.{u}).map φ x.1.1.2) then
      L'.app e (T.map φ x.1.1.1, (Δ[1] : SSet.{u}).map φ x.1.2)
    else L.app e (T.map φ x.1.1.1, (Δ[1] : SSet.{u}).map φ x.1.2)) =
    X.map φ (if IsAtEnd 1 x.1.1.2 then L'.app d (x.1.1.1, x.1.2) else L.app d (x.1.1.1, x.1.2))
  have hL := NatTrans.naturality_apply L φ ((x.1.1.1, x.1.2) : (T ⊗ Δ[1] : SSet.{u}).obj d)
  have hL' := NatTrans.naturality_apply L' φ ((x.1.1.1, x.1.2) : (T ⊗ Δ[1] : SSet.{u}).obj d)
  by_cases h1 : IsAtEnd 1 x.1.1.2
  · rw [if_pos h1, if_pos (h1.map φ)]
    exact hL'
  rw [if_neg h1]
  split
  next h =>
    obtain h0 | h' | he := hC d x.1 x.2
    · exact absurd (((h0.map φ) 0).symm.trans (h 0)) (by decide)
    · exact absurd h' h1
    · exact hL'.trans (congrArg (X.map φ) he.symm)
  next h => exact hL

/-- Cylinders with the same ends over the base, ending at final values, are the sides of a
square that is constant on the ends. -/
theorem exists_square_of_isFinalOver {S : SSet.{u}} {π : P ⟶ S} (L L' : T ⊗ Δ[1] ⟶ P)
    (h₀ : ι₀ ≫ L = ι₀ ≫ L') (h₁ : ι₁ ≫ L = ι₁ ≫ L') (hπ : L ≫ π = L' ≫ π)
    (hfin : ∀ x, IsFinalOver π ((ι₁ ≫ L').app _ x)) :
    ∃ G : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ P, ι₀ ≫ G = fst _ _ ≫ ι₀ ≫ L ∧ ι₁ ≫ G = fst _ _ ≫ ι₁ ≫ L ∧
      (ι₀ ▷ Δ[1]) ≫ G = L ∧ (ι₁ ▷ Δ[1]) ≫ G = L' := by
  let C : ((T ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun d => {x | (IsAtEnd 0 x.1.2 ∨ IsAtEnd 1 x.1.2) ∨ IsAtEnd 0 x.2 ∨ IsAtEnd 1 x.2}
      map := fun φ x hx => hx.imp (fun h => h.imp (·.map φ) (·.map φ))
        fun h => h.imp (·.map φ) (·.map φ) }
  have hend : ∀ {d} (j : Fin 2) (t : T.obj d) (w : (Δ[1] : SSet.{u}).obj d), IsAtEnd j w →
      ((![ι₀, ι₁] j : T ⟶ T ⊗ Δ[1])).app d t = (t, w) := fun {d} j t w h => by
    refine Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun i => ?_)
    · fin_cases j <;> rfl
    · refine Eq.trans ?_ (h i).symm
      fin_cases j <;> rfl
  have hC : ∀ d, ∀ x ∈ C.obj d,
      IsAtEnd 0 x.1.2 ∨ IsAtEnd 1 x.1.2 ∨ L.app d (x.1.1, x.2) = L'.app d (x.1.1, x.2) := by
    rintro d x ((h | h) | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [← hend 0 x.1.1 x.2 h]
      exact Or.inr (Or.inr (ConcreteCategory.congr_hom (congr_app h₀ d) x.1.1))
    · rw [← hend 1 x.1.1 x.2 h]
      exact Or.inr (Or.inr (ConcreteCategory.congr_hom (congr_app h₁ d) x.1.1))
  have hvert : ∀ b : ((T ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌, b ∈ C.obj (op ⦋0⦌) := fun b => by
    refine Or.inl ?_
    have h : stdSimplex.asOrderHom b.1.2 0 = 0 ∨ stdSimplex.asOrderHom b.1.2 0 = 1 :=
      (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) _
    exact h.imp (fun h i => by rw [Fin.fin_one_eq_zero i]; exact h)
      fun h i => by rw [Fin.fin_one_eq_zero i]; exact h
  obtain ⟨f, hf₁, hf₀⟩ := exists_pairMap L L' C hC
  let v : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ S := (fst T Δ[1] ▷ Δ[1]) ≫ L ≫ π
  obtain ⟨G, hG, -⟩ := IsFinalOver.exists_extension C hvert f v (by
    ext d ⟨x, hx⟩
    change π.app d (f.app d ⟨x, hx⟩) = π.app d (L.app d (x.1.1, x.2))
    by_cases h : IsAtEnd 1 x.1.2
    · rw [hf₁ d x hx h]
      exact (ConcreteCategory.congr_hom (congr_app hπ d) _).symm
    · rw [hf₀ d x hx h]) fun m b _ hbC => by
    have h₂ : IsAtEnd 1 ((Δ[1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1.2) :=
      fun _ => eq_one_of_not_isAtEnd fun h => hbC (Or.inl h)
    have h₃ : IsAtEnd 1 ((Δ[1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2) :=
      fun _ => eq_one_of_not_isAtEnd fun h => hbC (Or.inr h)
    refine Eq.mpr (congrArg (IsFinalOver π) ?_) (hfin (T.map
      (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1.1))
    refine (hf₁ _ _ _ h₂).trans ?_
    exact congrArg (L'.app _) (hend 1 _ _ h₃).symm
  have hGx : ∀ d x (hx : x ∈ C.obj d), G.app d x = f.app d ⟨x, hx⟩ := fun d x hx =>
    ConcreteCategory.congr_hom (congr_app hG d) ⟨x, hx⟩
  have hat : ∀ (j : Fin 2) {d : SimplexCategoryᵒᵖ} (q : T.obj d),
      IsAtEnd j ((![ι₀, ι₁] j : T ⟶ T ⊗ Δ[1]).app d q).2 := fun j d q i => by
    fin_cases j <;> rfl
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · ext d x
    have h0 : IsAtEnd 0 ((ι₀ (X := T ⊗ Δ[1])).app d x).2 := fun _ => rfl
    refine (hGx d _ (Or.inr (Or.inl h0))).trans ?_
    by_cases h : IsAtEnd 1 x.2
    · exact (hf₁ d _ _ h).trans (ConcreteCategory.congr_hom (congr_app h₀ d) x.1).symm
    · exact hf₀ d _ _ h
  · ext d x
    have h0 : IsAtEnd 1 ((ι₁ (X := T ⊗ Δ[1])).app d x).2 := fun _ => rfl
    refine (hGx d _ (Or.inr (Or.inr h0))).trans ?_
    by_cases h : IsAtEnd 1 x.2
    · exact (hf₁ d _ _ h).trans (ConcreteCategory.congr_hom (congr_app h₁ d) x.1).symm
    · exact hf₀ d _ _ h
  · ext d x
    have h0 : IsAtEnd 0 ((ι₀ (X := T)).app d x.1).2 := hat 0 x.1
    exact (hGx d _ (Or.inl (Or.inl h0))).trans
      (hf₀ d _ _ fun h => absurd ((h0 0).symm.trans (h 0)) (by decide))
  · ext d x
    have h0 : IsAtEnd 1 ((ι₁ (X := T)).app d x.1).2 := hat 1 x.1
    exact (hGx d _ (Or.inl (Or.inr h0))).trans (hf₁ d _ _ h0)

/-- Lifts to a right fibration with the same image and the same end are the sides of a square
over that image. -/
theorem exists_square_of_isRightFibration {B : SSet.{u}} {q : X ⟶ B}
    (hq : InfinityCat.IsRightFibration q)
    (L L' : T ⊗ Δ[1] ⟶ X) (h : L ≫ q = L' ≫ q) (h₁ : ι₁ ≫ L = ι₁ ≫ L') :
    ∃ G : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ X, G ≫ q = (fst T Δ[1] ▷ Δ[1]) ≫ L ≫ q ∧
      (ι₀ ▷ Δ[1]) ≫ G = L ∧ (ι₁ ▷ Δ[1]) ≫ G = L' := by
  let D : (T ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun d => {x | IsAtEnd 0 x.2 ∨ IsAtEnd 1 x.2}
      map := fun φ x hx => hx.imp (·.map φ) (·.map φ) }
  let C : ((T ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun d => {x | IsAtEnd 0 x.1.2 ∨ IsAtEnd 1 x.1.2}
      map := fun φ x hx => hx.imp (·.map φ) (·.map φ) }
  have hC : ∀ d, ∀ x ∈ C.obj d,
      IsAtEnd 0 x.1.2 ∨ IsAtEnd 1 x.1.2 ∨ L.app d (x.1.1, x.2) = L'.app d (x.1.1, x.2) :=
    fun d x hx => hx.imp id Or.inl
  obtain ⟨f, hf₁, hf₀⟩ := exists_pairMap L L' C hC
  let u' : (D : SSet.{u}) ⊗ Δ[1] ⟶ X := Subcomplex.lift (D.ι ▷ Δ[1]) (by
    rintro d _ ⟨x, rfl⟩
    exact x.1.2) ≫ f
  obtain ⟨G, hGq, hGu, -⟩ := exists_homotopy_lift hq D.ι ((fst T Δ[1] ▷ Δ[1]) ≫ L ≫ q) u'
    (fst T Δ[1] ≫ ι₁ ≫ L) (by
      ext d x
      change q.app d (f.app d _) = q.app d (L.app d (x.1.1.1, x.2))
      by_cases h' : IsAtEnd 1 x.1.1.2
      · exact (congrArg (q.app d) (hf₁ d _ _ h')).trans
          (ConcreteCategory.congr_hom (congr_app h d) _).symm
      · exact congrArg (q.app d) (hf₀ d _ _ h'))
    (by
      ext d x
      rfl)
    (by
      ext d x
      change L.app d _ = f.app d _
      by_cases h' : IsAtEnd 1 x.1.2
      · refine Eq.trans ?_ (hf₁ d _ _ h').symm
        exact ConcreteCategory.congr_hom (congr_app h₁ d) x.1.1
      · exact (hf₀ d ((x.1, _)) _ h').symm)
  refine ⟨G, hGq, ?_, ?_⟩
  · ext d x
    have h0 : IsAtEnd 0 ((ι₀ (X := T)).app d x.1).2 := fun _ => rfl
    exact (ConcreteCategory.congr_hom (congr_app hGu d)
      ((⟨_, Or.inl h0⟩, x.2) : ((D : SSet.{u}) ⊗ Δ[1]).obj d)).trans
      (hf₀ d ((ι₀ (X := T)).app d x.1, x.2) _ fun h => absurd ((h0 0).symm.trans (h 0)) (by decide))
  · ext d x
    have h0 : IsAtEnd 1 ((ι₁ (X := T)).app d x.1).2 := fun _ => rfl
    exact (ConcreteCategory.congr_hom (congr_app hGu d)
      ((⟨_, Or.inr h0⟩, x.2) : ((D : SSet.{u}) ⊗ Δ[1]).obj d)).trans
      (hf₁ d ((ι₁ (X := T)).app d x.1, x.2) _ h0)

/-- A right fibration over an ∞-groupoid has an ∞-groupoid as source. -/
theorem kanComplex_of_isRightFibration {B : SSet.{u}} [KanComplex B] {q : X ⟶ B}
    (hq : InfinityCat.IsRightFibration q) : KanComplex X := by
  have : InnerFibration q := hq.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  have hc : IsConservative q := by
    rw [← isConservative_opFunctor_map_iff]
    exact isConservative_of_leftFibrations hq.leftFibrations_opFunctor
  exact kanComplex_of_core_eq_top fun d s e =>
    hc _ (InfinityCat.isInvertibleEdge_of_kanComplex _)

/-- **Objects over `a` in a right fibration over pairs are the arrows from `a` to the final
ones.** -/
theorem exists_isEquivalence_pullback_comma [Quasicategory A] [KanComplex E] [KanComplex K]
    {π : P ⟶ K} {r : P ⟶ A} {s : K ⟶ P} (hs : s ≫ π = 𝟙 K)
    (hfin : ∀ x, IsFinalOver π (s.app _ x)) (hρ : InfinityCat.IsRightFibration (lift π r))
    (a : E ⟶ A) :
    KanComplex (pullback r a : SSet.{u}) ∧
      ∃ Φ : pullback r a ⟶ comma a (s ≫ r), IsEquivalence Φ ∧
        Φ ≫ comma.toProd _ _ = lift (pullback.snd r a) (pullback.fst r a ≫ π) := by
  let Y := pullback r a
  let y : Y ⟶ P := pullback.fst r a
  let e : Y ⟶ E := pullback.snd r a
  let g : E ⊗ K ⟶ K ⊗ A := lift (snd E K) (fst E K ≫ a)
  have : KanComplex (E ⊗ K) := HigherCat.kanComplex_tensor E K
  have sq : IsPullback y (lift e (y ≫ π)) (lift π r) g := by
    refine IsPullback.of_isLimit' ⟨by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [g, y, e, pullback.condition]⟩ ?_
    refine PullbackCone.IsLimit.mk _ (fun c => pullback.lift c.fst (c.snd ≫ fst E K) ?_)
      (fun c => pullback.lift_fst _ _ _) (fun c => ?_) (fun c m h₁ h₂ => ?_)
    · simpa [g] using c.condition =≫ snd K A
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [e, Category.assoc, lift_fst]
        exact pullback.lift_snd _ _ _
      · simp only [y, Category.assoc, lift_snd]
        refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
        simpa [g] using c.condition =≫ fst K A
    · refine pullback.hom_ext (h₁.trans (pullback.lift_fst _ _ _).symm) ?_
      rw [pullback.lift_snd, ← h₂, Category.assoc, lift_fst]
  have hσ : InfinityCat.IsRightFibration (lift e (y ≫ π)) :=
    (isRightFibration_iff_rlp _).2
      (MorphismProperty.of_isPullback sq ((isRightFibration_iff_rlp _).1 hρ))
  have hY : KanComplex Y := kanComplex_of_isRightFibration hσ
  have := kanComplex_comma a (s ≫ r)
  obtain ⟨W, hW₀, hW₁, hWπ⟩ := arrowsFrom.exists_prism_to_section hs hfin (𝟙 P)
  rw [Category.id_comp] at hW₁ hWπ
  obtain ⟨Φ, hΦc, hΦe⟩ := exists_commaCylinder_eq (p := a) (q := s ≫ r) (lift e (y ≫ π))
    ((y ▷ Δ[1]) ≫ W ≫ r)
    (by rw [← Category.assoc, ι₀_comp, Category.assoc, reassoc_of% hW₀, lift_fst_assoc,
      pullback.condition])
    (by rw [← Category.assoc, ι₁_comp, Category.assoc, reassoc_of% hW₁, lift_snd_assoc,
      Category.assoc])
  let c := comma a (s ≫ r)
  let cE : c ⟶ E := comma.toProd _ _ ≫ fst _ _
  let cK : c ⟶ K := comma.toProd _ _ ≫ snd _ _
  let h : c ⊗ Δ[1] ⟶ A := commaCylinder (𝟙 c)
  have hh₁ : ι₁ ≫ h = cK ≫ s ≫ r := by
    simpa [h, cK] using ι₁_commaCylinder (𝟙 c)
  have hh₀ : ι₀ ≫ h = cE ≫ a := by
    simpa [h, cE] using ι₀_commaCylinder (𝟙 c)
  have : IsEmpty ((((⊥ : c.Subcomplex) : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :=
    ⟨fun x => x.1.2.elim⟩
  obtain ⟨e₀⟩ := nonempty_hom_of_isEmpty (X := ((⊥ : c.Subcomplex) : SSet.{u}) ⊗ Δ[1]) P
  have : IsEmpty (((⊥ : c.Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x => x.2.elim⟩
  obtain ⟨L, hLq, -, hL₁⟩ := exists_homotopy_lift hρ (⊥ : c.Subcomplex).ι
    (lift (fst _ _ ≫ cK) h) e₀ (cK ≫ s) (hom_ext_of_isEmpty_vertex _ _)
    (by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [hh₁, hs, cK]) (hom_ext_of_isEmpty_vertex _ _)
  have hLπ : L ≫ π = fst _ _ ≫ cK := by simpa using hLq =≫ fst K A
  have hLr : L ≫ r = h := by simpa using hLq =≫ snd K A
  let Ψ : c ⟶ Y := pullback.lift (ι₀ ≫ L) cE (by rw [Category.assoc, hLr, hh₀])
  have hΨy : Ψ ≫ y = ι₀ ≫ L := pullback.lift_fst _ _ _
  have hΨe : Ψ ≫ e = cE := pullback.lift_snd _ _ _
  refine ⟨hY, Φ, (isEquivalence_iff_isWeakEquivalence Φ).2
    (HigherCat.isWeakEquivalence_of_homotopyInverse Φ Ψ ?_ ?_), hΦe⟩
  · -- an object and the lift of its arrow have the same end
    let L₁ : Y ⊗ Δ[1] ⟶ P := (Φ ▷ Δ[1]) ≫ L
    let L₂ : Y ⊗ Δ[1] ⟶ P := (y ▷ Δ[1]) ≫ W
    have hΦK : Φ ≫ cK = y ≫ π := by rw [← Category.assoc, hΦe, lift_snd]
    obtain ⟨G, hGq, hG₀, hG₁⟩ := exists_square_of_isRightFibration hρ L₁ L₂ (by
        apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, lift_fst, lift_snd]
        · rw [Category.assoc, Category.assoc, hLπ, hWπ, whiskerRight_fst_assoc,
            whiskerRight_fst_assoc, hΦK]
        · rw [Category.assoc, Category.assoc, hLr, ← commaCylinder_comp, Category.comp_id, hΦc])
      (by rw [← Category.assoc, ← Category.assoc, ι₁_comp, ι₁_comp, Category.assoc,
        Category.assoc, hL₁, hW₁, reassoc_of% hΦK])
    have hc : (Φ ▷ Δ[1]) ≫ h = (y ▷ Δ[1]) ≫ W ≫ r := by
      rw [← commaCylinder_comp, Category.comp_id, hΦc]
    have hc₀ : ι₀ ≫ (y ▷ Δ[1]) ≫ W ≫ r = e ≫ a := by
      rw [← Category.assoc, ι₀_comp, Category.assoc, reassoc_of% hW₀]
      exact pullback.condition
    have hG : (ι₀ ≫ G) ≫ r = (fst _ _ ≫ e) ≫ a := by
      have h' := (ι₀ ≫= hGq) =≫ snd K A
      simp only [Category.assoc, lift_snd] at h'
      rw [Category.assoc, h', ← Category.assoc, ι₀_comp, Category.assoc, Category.assoc, hLr, hc,
        hc₀, Category.assoc]
    refine HigherCat.HomotopyClass.mk_eq_of_homotopy
      (InfinityCat.homotopyMk (pullback.lift (ι₀ ≫ G) (fst _ _ ≫ e) hG) ?_ ?_)
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← ι₀_comp, Category.assoc, hG₀,
          ← Category.assoc, ι₀_comp, Category.assoc, Category.assoc, hΨy]
      · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.assoc, hΨe,
          ← Category.assoc, hΦe, lift_fst]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← ι₀_comp, Category.assoc, hG₁,
          ← Category.assoc, ι₀_comp, Category.assoc, hW₀, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.id_comp]
  · -- an arrow and the image of the cylinder at the start of its lift have the same ends
    let L₂ : c ⊗ Δ[1] ⟶ P := ((ι₀ ≫ L) ▷ Δ[1]) ≫ W
    have h0 : (ι₀ ≫ L) ≫ π = cK := by rw [Category.assoc, hLπ, ι₀_fst_assoc]
    have hL₂₁ : ι₁ ≫ L₂ = cK ≫ s := by
      rw [← Category.assoc, ι₁_comp, Category.assoc, hW₁, ← Category.assoc, h0]
    obtain ⟨G, hG₀, hG₁, hG₂, hG₃⟩ := exists_square_of_isFinalOver (π := π) L L₂
      (by rw [← Category.assoc ι₀ _ W, ι₀_comp, Category.assoc, hW₀, Category.comp_id])
      (hL₁.trans hL₂₁.symm)
      (by rw [Category.assoc, hWπ, whiskerRight_fst_assoc, h0, hLπ])
      (fun x => by
        rw [hL₂₁]
        exact hfin _)
    obtain ⟨H, hHc, hHe⟩ := exists_commaCylinder_eq (p := a) (q := s ≫ r)
      (fst c Δ[1] ≫ comma.toProd _ _) (G ≫ r)
      (by rw [reassoc_of% hG₀, hLr, hh₀, Category.assoc]; rfl)
      (by rw [reassoc_of% hG₁, hLr, hh₁, Category.assoc]; simp)
    have hΨc : (Ψ ≫ Φ) ≫ comma.toProd _ _ = comma.toProd _ _ := by
      rw [Category.assoc, hΦe]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, hΨe]
      · rw [Category.assoc, lift_snd, reassoc_of% hΨy, hLπ, ι₀_fst_assoc]
    refine (HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk H ?_ ?_)).symm
    · refine comma_hom_ext ?_ (by rw [Category.assoc, hHe, ι₀_fst_assoc, Category.id_comp])
      rw [commaCylinder_comp, hHc, ← Category.assoc (ι₀ ▷ _), hG₂, hLr]
    · refine comma_hom_ext ?_ (by rw [Category.assoc, hHe, ι₁_fst_assoc, hΨc])
      rw [commaCylinder_comp, hHc, ← Category.assoc (ι₁ ▷ _), hG₃, commaCylinder_comp, hΦc,
        Category.assoc, ← Category.assoc (Ψ ▷ _), ← comp_whiskerRight, hΨy]

end FieldTheoryResults.DefectTriple

end
