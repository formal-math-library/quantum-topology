import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Space
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor.Sanity

universe u

open CategoryTheory Limits Simplicial CartesianMonoidalCategory HomotopicalAlgebra

namespace SSet

open ExactFunctorSanity

namespace SpaceSanity

/-- The discrete simplicial set on `ℕ`. -/
abbrev discreteNat : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} ℕ)

/-- A terminal simplicial set is a Kan complex. -/
theorem kanComplex_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) : KanComplex X := by
  have : IsIso (terminal.from X) := isIso_of_isTerminal hX terminalIsTerminal _
  infer_instance

/-- A simplicial set with no vertices is a Kan complex (a horn has a vertex). -/
theorem kanComplex_of_isEmpty {K : SSet.{u}} (h : IsEmpty (K _⦋0⦌)) : KanComplex K :=
  KanComplex.iff.2 fun n i f _ => isEmptyElim
    ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.const n 0 (Opposite.op ⦋0⦌)))

open modelCategoryQuillen in
/-- Being a Kan complex is invariant under isomorphism. -/
theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [KanComplex X] : KanComplex Y := by
  have : Fibration e.inv := by
    rw [fibration_iff]
    exact MorphismProperty.rlp_of_isIso (T := _) e.inv
  exact isFibrant_of_fibration e.inv

/-- A simplicial set contractible in the sense `X ⟶ *` a trivial fibration has a
vertex. -/
theorem nonempty_of_trivialFibrations {P : SSet.{u}} (h : trivialFibrations (toUnit P)) :
    Nonempty (P _⦋0⦌) := by
  have sq : CommSq (Subcomplex.isInitialBot.to P)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨yonedaEquiv sq.lift⟩

/-- A terminal simplicial set has at most one vertex. -/
theorem subsingleton_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    Subsingleton (X _⦋0⦌) :=
  ⟨fun _ _ => yonedaEquiv.symm.injective (hX.hom_ext _ _)⟩

/-- Every terminal simplicial set is a finite `(k - 2)`-type, for every `k`. -/
theorem isFiniteTypeAux_of_isTerminal :
    ∀ (k : ℕ) {X : SSet.{u}}, IsTerminal X → IsFiniteTypeAux k X
  | 0, _, hX => trivialFibrations_toUnit_of_isTerminal hX
  | k + 1, X, hX => by
    have := subsingleton_of_isTerminal hX
    simp only [IsFiniteTypeAux]
    exact ⟨kanComplex_of_isTerminal hX, Finite.of_surjective _ π₀.mk_surjective,
      fun x y => isFiniteTypeAux_of_isTerminal k (isTerminalHomSpace hX x y)⟩

/-- The discrete simplicial set on `ℕ` has infinitely many components. -/
theorem infinite_π₀_discreteNat : Infinite (π₀ discreteNat.{u}) :=
  Infinite.of_surjective
    (π₀.lift (X := discreteNat.{u}) (T := ULift.{u} ℕ) (fun x => x)
      fun _ _ e => e.src_eq.symm.trans e.tgt_eq)
    fun n => ⟨π₀.mk n, rfl⟩

open Bicategory in
/-- In a bicategory, if `l ⊣ r` has counit `ν`, then for any `l ⊣ r'` the adjunct
`r ⟶ r'` of `ν` is an isomorphism: it is the conjugate of `𝟙 l`. -/
theorem isIso_homEquiv₂_comp_leftUnitor_of_counit {B : Type*} [Bicategory B] {c d : B}
    {l : c ⟶ d} {r r' : d ⟶ c} (adj : Bicategory.Adjunction l r)
    (adj' : Bicategory.Adjunction l r') (ν : r ≫ l ⟶ 𝟙 d) (hν : adj.counit = ν) :
    IsIso (adj'.homEquiv₂ ν ≫ (λ_ r').hom) := by
  have : adj'.homEquiv₂ ν ≫ (λ_ r').hom = Bicategory.conjugateEquiv adj adj' (𝟙 l) := by
    rw [Bicategory.conjugateEquiv_apply', Bicategory.Adjunction.homEquiv₂_apply, ← hν]
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.assoc]
  rw [this]
  infer_instance

/-- The discrete (constant) simplicial set on `T`. -/
abbrev discreteOf (T : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj T

/-- A map into a discrete simplicial set is invariant under the simplicial operators. -/
theorem app_map_discreteOf {Y : SSet.{u}} {T : Type u} (φ : Y ⟶ discreteOf T)
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (y : Y.obj m) : φ.app n (Y.map θ y) = φ.app m y :=
  NatTrans.naturality_apply φ θ y

/-- A map `Δ[m] ⟶ discreteOf T` is constant, with value `yonedaEquiv φ`. -/
theorem app_stdSimplex_discreteOf {m : ℕ} {T : Type u} (φ : Δ[m] ⟶ discreteOf T)
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) : φ.app k y = yonedaEquiv φ := by
  have hy : y = Δ[m].map (stdSimplex.objEquiv y).op (yonedaEquiv (𝟙 Δ[m])) := by
    rw [stdSimplex.map_objEquiv_op_apply, Equiv.symm_apply_apply]; rfl
  rw [hy, app_map_discreteOf, ← yonedaEquiv_comp, Category.id_comp]

/-- A discrete simplicial set is a Kan complex (every horn has constant faces). -/
theorem kanComplex_discreteOf (T : Type u) : KanComplex (discreteOf T) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j, hj⟩ := exists_ne i
  have key : ∀ k (hk : k ≠ i), yonedaEquiv (f k hk) = yonedaEquiv (f j hj) := by
    intro k hk
    cases n with
    | zero => obtain rfl : k = j := by omega
              rfl
    | succ n =>
      have hδ : ∀ (a : Fin (n + 2)) (g : Δ[n + 1] ⟶ discreteOf T),
          yonedaEquiv (stdSimplex.δ a ≫ g) = yonedaEquiv g := fun a g => by
        rw [yonedaEquiv_comp, app_stdSimplex_discreteOf]
      rcases lt_trichotomy k j with h | rfl | h
      · rw [← hδ (j.pred (Fin.ne_zero_of_lt h)) (f k hk),
          ← hδ (k.castPred (Fin.ne_last_of_lt h)) (f j hj), hf k j hk hj h]
      · rfl
      · rw [← hδ (j.castPred (Fin.ne_last_of_lt h)) (f k hk),
          ← hδ (k.pred (Fin.ne_zero_of_lt h)) (f j hj), hf j k hj hk h]
  refine ⟨yonedaEquiv.symm (show T from yonedaEquiv (f j hj)), fun k hk => ?_⟩
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, app_stdSimplex_discreteOf, Equiv.apply_symm_apply, key k hk]

section

open MonoidalCategory MonoidalClosed

/-- A map `Δ¹ ⊗ W ⟶ discreteOf T` that is `x` on `{0} ⊗ W` is constant: every vertex is
joined to `{0} ⊗ W` by an edge, and an edge of a discrete simplicial set is constant. -/
theorem eq_const_of_discreteOf {W : SSet.{u}} {T : Type u} {x : T}
    (h : (Δ[1] : SSet.{u}) ⊗ W ⟶ discreteOf T)
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ h = const x) :
    h = const x := by
  have hv : ∀ w : W _⦋0⦌, ∀ i : Fin 2, h.app _ (stdSimplex.obj₀Equiv.symm i, w) = x := by
    intro w i
    have hz0 : h.app _ (stdSimplex.obj₀Equiv.symm 0, w) = x := congrArg (fun φ => φ.app _ w) h0
    fin_cases i
    · exact hz0
    · let z : ((Δ[1] : SSet.{u}) ⊗ W) _⦋1⦌ :=
        (yonedaEquiv (𝟙 Δ[1]), W.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w)
      have hw : ∀ k : Fin 2, W.map (SimplexCategory.δ k).op
          (W.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w) = w := fun k => by
        rw [← Functor.map_comp_apply, ← op_comp,
          Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id, Functor.map_id_apply]
      have e1 : ((Δ[1] : SSet.{u}) ⊗ W).map (SimplexCategory.δ 1).op z =
          (stdSimplex.obj₀Equiv.symm 0, w) := by
        refine Prod.ext ?_ (hw 1)
        ext j; fin_cases j; rfl
      have e2 : ((Δ[1] : SSet.{u}) ⊗ W).map (SimplexCategory.δ 0).op z =
          (stdSimplex.obj₀Equiv.symm 1, w) := by
        refine Prod.ext ?_ (hw 0)
        ext j; fin_cases j; rfl
      change h.app _ (stdSimplex.obj₀Equiv.symm 1, w) = x
      rw [← e2, app_map_discreteOf, ← hz0, ← e1, app_map_discreteOf]
  ext n ⟨b, w⟩
  change h.app n (b, w) = x
  refine (app_map_discreteOf h (SimplexCategory.const ⦋0⦌ n.unop 0).op (b, w)).symm.trans ?_
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op b)
  change h.app _ ((Δ[1] : SSet.{u}).map _ b, W.map _ w) = x
  rw [← hi]
  exact hv _ i

/-- Evaluation at a vertex of `Δ¹` after `g : Z ⟶ X^{Δ¹}` is evaluation of `uncurry g`. -/
theorem comp_lift_const_ev {Z X : SSet.{u}} (g : Z ⟶ (ihom Δ[1]).obj X)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X = lift (const v) (𝟙 Z) ≫ uncurry g := by
  rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc, comp_lift,
    comp_const, Category.comp_id]

/-- The path space `P_{x,x}` of a discrete simplicial set is terminal. -/
noncomputable def isTerminalPathSpaceDiscreteOf {T : Type u} (x : T) :
    IsTerminal (pathSpace (discreteOf T) x x) := by
  have key : ∀ {Z : SSet.{u}} (g : Z ⟶ (ihom Δ[1]).obj (discreteOf T)),
      g ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app _ = const x →
      g = curry (const x) := by
    intro Z g hg
    rw [← curry_uncurry g, eq_const_of_discreteOf (uncurry g) (by rw [← comp_lift_const_ev, hg])]
  unfold pathSpace homSpace
  refine IsTerminal.ofUniqueHom (fun Z => pullback.lift (curry (const x))
    (stdSimplex.isTerminalObj₀.from Z) ?_) (fun Z m => pullback.hom_ext ?_
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [Category.assoc, lift_fst, lift_snd, comp_const, comp_lift_const_ev,
        uncurry_curry]
  · rw [pullback.lift_fst]
    apply key
    have h := (m ≫= pullback.condition) =≫ fst _ _
    simpa only [Category.assoc, lift_fst, comp_const] using h

end

section

open MonoidalCategory EnrichedCategory

/-- The simplicial category of Kan complexes, whose simplicial nerve is `S`. -/
abbrev KanComplexCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y

/-- Composing two constant identity families gives the constant identity family. -/
theorem tensorHom_eComp_const {C : Type*} [EnrichedCategory SSet.{u} C] (c : C)
    (A B : SSet.{u}) :
    (toUnit A ≫ eId SSet c ⊗ₘ toUnit B ≫ eId SSet c) ≫ eComp SSet c c c =
      toUnit _ ≫ eId SSet c := by
  have h : eId SSet c ▷ _ ≫ eComp SSet c c c = (λ_ _).hom := by
    rw [← cancel_epi (λ_ _).inv, e_id_comp, Iso.inv_hom_id]
  rw [← tensorHom_comp_tensorHom, tensorHom_def' (eId SSet c) (eId SSet c), Category.assoc,
    Category.assoc, h, leftUnitor_naturality, ← Category.assoc,
    toUnit_unique (_ ≫ _) (toUnit _)]

/-- A simplicial set with no vertex is initial. -/
noncomputable def isInitialOfIsEmpty {K : SSet.{u}} (h : IsEmpty (K _⦋0⦌)) : IsInitial K :=
  have (n : SimplexCategoryᵒᵖ) : IsEmpty (K.obj n) :=
    ⟨fun σ => isEmptyElim (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op σ)⟩
  IsInitial.ofUniqueHom
    (fun _ => { app := fun _ => ↾fun σ => isEmptyElim σ
                naturality := fun _ _ _ => by ext σ; exact isEmptyElim σ })
    (fun _ _ => by ext n σ; exact isEmptyElim σ)

/-- The thickening of `[1]` has no path from `1` to `0`. -/
theorem isEmpty_path_one_zero :
    IsEmpty (((⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] ⟨⟨0⟩⟩) _⦋0⦌) :=
  ⟨fun F => absurd (SimplicialThickening.Path.le (F.obj 0)) (by decide)⟩

/-- An edge of `S` from `X` to a terminal Kan complex `T`, as a simplicial functor on the
thickening of `[1]`: `0 ↦ X`, `1 ↦ T`, the identity on paths `0 → 0` and the unique map on paths
into `T`. -/
noncomputable def projectionEdge (X T : KanComplexCat.{u}) (hT : IsTerminal T.obj) :
    EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 2))) KanComplexCat.{u} where
  obj i := ![X, T] i.as.down
  map
    | _, ⟨⟨1⟩⟩ => (isTerminalIhom hT _).from _
    | ⟨⟨0⟩⟩, ⟨⟨0⟩⟩ => toUnit _ ≫ eId SSet X
    | ⟨⟨1⟩⟩, ⟨⟨0⟩⟩ => (isInitialOfIsEmpty isEmpty_path_one_zero).to _
  map_id := by
    rintro ⟨⟨i⟩⟩
    fin_cases i
    · change eId SSet _ ≫ toUnit _ ≫ eId SSet X = eId SSet X
      rw [← Category.assoc, toUnit_unique (_ ≫ _) (𝟙 _), Category.id_comp]
    · exact (isTerminalIhom hT _).hom_ext _ _
  map_comp := by
    rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ⟨⟨k⟩⟩
    fin_cases i <;> fin_cases j <;> fin_cases k
    · change eComp SSet _ _ _ ≫ toUnit _ ≫ eId SSet X =
        (toUnit _ ≫ eId SSet X ⊗ₘ toUnit _ ≫ eId SSet X) ≫ eComp SSet X X X
      rw [tensorHom_eComp_const, ← Category.assoc, toUnit_unique (_ ≫ _) (toUnit _)]
    all_goals first
      | exact (isTerminalIhom hT _).hom_ext _ _
      | refine (isInitialOfIsEmpty ?_).hom_ext _ _
        first
          | exact ⟨fun p => isEmpty_path_one_zero.false p.1⟩
          | exact ⟨fun p => isEmpty_path_one_zero.false p.2⟩

end

end SpaceSanity

open SpaceSanity

/-- The point `Δ[0]` is a finite `n`-type for every `n ≥ -2`. -/
theorem isFiniteNType_stdSimplex_zero (n : ℤ) (hn : -2 ≤ n) :
    IsFiniteNType n (Δ[0] : SSet.{u}) :=
  ⟨hn, isFiniteTypeAux_of_isTerminal _ stdSimplex.isTerminalObj₀⟩

/-- Degenerate case: the empty Kan complex is a finite `(-1)`-type (empty or contractible) but
not a finite `(-2)`-type (contractible spaces are nonempty). -/
theorem isFiniteNType_neg_one_empty_and_not_neg_two :
    IsFiniteNType (-1) emptySSet.{u} ∧ ¬ IsFiniteNType (-2) emptySSet.{u} := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · rw [show ((-1 : ℤ) + 2).toNat = 1 from rfl]
    simp only [IsFiniteTypeAux]
    exact ⟨kanComplex_of_isEmpty inferInstance, Finite.of_surjective _ π₀.mk_surjective,
      fun x => isEmptyElim x⟩
  · rintro ⟨-, h⟩
    rw [show ((-2 : ℤ) + 2).toNat = 0 from rfl] at h
    simp only [IsFiniteTypeAux] at h
    obtain ⟨v⟩ := nonempty_of_trivialFibrations h
    exact isEmptyElim v

/-- Non-instance (truncation): two discrete points are not a finite `(-1)`-type; the path space
between the two points is empty, hence not contractible. -/
theorem not_isFiniteNType_neg_one_discreteTwo : ¬ IsFiniteNType (-1) discreteTwo.{u} := by
  rintro ⟨-, h⟩
  rw [show ((-1 : ℤ) + 2).toNat = 1 from rfl] at h
  simp only [IsFiniteTypeAux] at h
  obtain ⟨v⟩ := nonempty_of_trivialFibrations (h.2.2 ⟨false⟩ ⟨true⟩)
  obtain ⟨e, h1, h0⟩ := exists_edge_of_homSpace v
  have : (⟨false⟩ : ULift.{u} Bool) = ⟨true⟩ := h1.symm.trans h0
  exact Bool.false_ne_true (congrArg ULift.down this)

/-- Non-instance (finiteness): the discrete simplicial set on `ℕ`, whose homotopy groups all
vanish, is not a finite `n`-type for any `n ≥ -1`, since `π₀` is infinite. -/
theorem not_isFiniteNType_discreteNat (n : ℤ) (hn : -1 ≤ n) :
    ¬ IsFiniteNType n discreteNat.{u} := by
  rintro ⟨-, h⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (n + 2).toNat = k + 1 := ⟨(n + 1).toNat, by omega⟩
  rw [hk] at h
  simp only [IsFiniteTypeAux] at h
  have := infinite_π₀_discreteNat.{u}
  have := h.2.1
  exact not_finite (π₀ discreteNat.{u})

/-- Test (`K(π, 0)`): a finite discrete simplicial set is a finite `0`-type. It is a Kan complex
with finitely many components; its path space `P_{x,x}` is terminal and `P_{x,y}` has no vertex
for `x ≠ y`. Together with `not_isFiniteNType_neg_one_discreteTwo` this separates levels `0` and
`-1`. -/
theorem isFiniteNType_zero_const (T : Type u) [Finite T] :
    IsFiniteNType 0 ((Functor.const SimplexCategoryᵒᵖ).obj T) := by
  refine ⟨by norm_num, ?_⟩
  rw [show ((0 : ℤ) + 2).toNat = 1 + 1 from rfl]
  have : Finite ((discreteOf T) _⦋0⦌) := ‹Finite T›
  refine ⟨kanComplex_discreteOf T, Finite.of_surjective _ π₀.mk_surjective, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    exact isFiniteTypeAux_of_isTerminal 1 (isTerminalPathSpaceDiscreteOf x)
  · have : IsEmpty ((pathSpace (discreteOf T) x y) _⦋0⦌) := ⟨fun v => hxy (by
      obtain ⟨e, h1, h0⟩ := exists_edge_of_homSpace v
      exact h1.symm.trans h0)⟩
    exact ⟨kanComplex_of_isEmpty this, Finite.of_surjective _ π₀.mk_surjective,
      fun a => isEmptyElim a⟩

/-- The hom-categories of the homotopy 2-category `QCat`. -/
local instance homCategoryQCatSpaceSanity (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {LS : SSet.{u + 1}} {q : LS ⟶ kanComplexNerve.{u}} [InnerFibration q] {D : BaseChange q}

/-- Characterisation: a weakly `C`-ambidextrous simplicial set is a Kan complex. -/
theorem IsWeaklyAmbidextrousSpace.kanComplex {X : SSet.{u}}
    (h : IsWeaklyAmbidextrousSpace D X) : KanComplex X :=
  h.1

/-- Non-vacuity: every Kan complex `X` has a projection edge in `S`, an edge `s ⟶ t` with
`kanComplexNerveObj s ≅ X` and `kanComplexNerveObj t` terminal, so the quantifier over projection
edges in `IsWeaklyAmbidextrousSpace` and `IsAmbidextrousSpace` is never empty. -/
theorem exists_projection_edge (X : SSet.{u}) [KanComplex X] :
    ∃ (s t : kanComplexNerve.{u} _⦋0⦌) (_ : Edge s t),
      Nonempty (kanComplexNerveObj s ≅ X) ∧ Nonempty (IsTerminal (kanComplexNerveObj t)) :=
  ⟨_, _, Edge.mk' (X := kanComplexNerve.{u})
    (projectionEdge ⟨X, inferInstance⟩ ⟨Δ[0], kanComplex_of_isTerminal stdSimplex.isTerminalObj₀⟩
      stdSimplex.isTerminalObj₀), ⟨Iso.refl _⟩, ⟨stdSimplex.isTerminalObj₀⟩⟩

/-- Characterisation: weak `C`-ambidexterity depends only on the isomorphism class of `X`. -/
theorem IsWeaklyAmbidextrousSpace.of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (h : IsWeaklyAmbidextrousSpace D X) : IsWeaklyAmbidextrousSpace D Y :=
  ⟨haveI := h.1; kanComplex_of_iso e, fun _ _ ⟨e'⟩ ht f => h.2 ⟨e' ≪≫ e.symm⟩ ht f⟩

/-- Characterisation (norm map): if `X` is `C`-ambidextrous, then for the projection
`f : X ⟶ *` and any right adjoint `f_*` of `f^*`, the norm map `Nm_f : f_! ⟶ f_*` is an
isomorphism; it is the conjugate of `𝟙 f^*` between `f^* ⊣ f_!` (counit `ν_f`) and
`f^* ⊣ f_*`. -/
theorem IsAmbidextrousSpace.isIso_normMap {X : SSet.{u}} (h : IsAmbidextrousSpace D X)
    {s t : kanComplexNerve.{u} _⦋0⦌} (hs : Nonempty (kanComplexNerveObj s ≅ X))
    (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t)
    (hf : D.IsWeaklyAmbidextrous f) {fStar : fiberQCat q s ⟶ fiberQCat q t}
    (A : Bicategory.Adjunction (D.adj f).pull fStar) : IsIso (D.normMap f hf A) := by
  obtain ⟨hw, hA⟩ := h
  obtain ⟨B, hB⟩ := hA hs ht f
  exact isIso_homEquiv₂_comp_leftUnitor_of_counit B A (D.nu f hf) hB

end SSet
