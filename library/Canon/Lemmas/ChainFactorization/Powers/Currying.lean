import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport
import Canon.Lemmas.ChainFactorization.Powers.Marked

/-!
# Currying relative sections into powers

Let `c : L ⟶ N(Fin_*)`, let `N` and `M` be sets of edges of `L` and `O` with all degenerate edges
and `b` a diagram on `O` sending `M` to coCartesian edges.  Currying is an isomorphism between
the maps on `L ⊗ O` over the pairing that send pairs of marked edges to coCartesian edges and are
`b` at a vertex `x`, and the sections over `c` of the marked power that send `N` to coCartesian
edges and are `b` at `x`.

## Main results

* `FieldTheoryResults.DefectTriple.exists_markedPowers_vertex`
* `FieldTheoryResults.DefectTriple.exists_currying_isIso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {O L V T : SSet.{u}} (q : V ⟶ NFin.{u}) (β : O ⊗ NFin.{u} ⟶ NFin.{u})
  (M : Set (O _⦋1⦌))

/-- The variables of a map of two variables in the order of the power. -/
def powerVariables (L O T : SSet.{u}) : (L ⊗ O) ⊗ T ⟶ O ⊗ (L ⊗ T) :=
  lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _))

/-- The variables of a map to the power in the order of two variables. -/
def pairVariables (L O T : SSet.{u}) : O ⊗ (L ⊗ T) ⟶ (L ⊗ O) ⊗ T :=
  lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)

/-- The pairing after `c`, with the variable of `c` first. -/
def curriedBase (c : L ⟶ NFin.{u}) : L ⊗ O ⟶ NFin.{u} :=
  lift (snd _ _) (fst _ _ ≫ c) ≫ β

variable {q β M}

/-- A diagram sending marked edges to coCartesian edges over the slice of the pairing at `z` is a
vertex of the marked power over `z`. -/
theorem exists_markedPowers_vertex (z : NFin.{u} _⦋0⦌) (B : O ⟶ V)
    (hB : B ≫ q = lift (𝟙 O) (SSet.const z) ≫ β) (hM : ∀ e ∈ M, IsCoCartesianEdge q (B.app _ e)) :
    ∃ b : (markedPowers q β M : SSet.{u}) _⦋0⦌, (markedPowers.proj q β M).app _ b = z ∧
      lift (𝟙 O) (SSet.const b.1) ≫ powers.eval q β = B := by
  obtain ⟨l, hl, hlB⟩ := exists_powers_hom q β (SSet.const z : Δ[0] ⟶ NFin.{u})
    (fst O _ ≫ B) (by
      rw [Category.assoc, hB, comp_lift_assoc, Category.comp_id]
      ext d t
      rfl)
  let x : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hx : lift (𝟙 O) (SSet.const (l.app _ x)) ≫ powers.eval q β = B := by
    refine Eq.trans ?_ ((congrArg (lift (𝟙 O) (SSet.const x) ≫ ·) hlB).trans
      ((lift_fst_assoc _ _ _).trans (Category.id_comp B)))
    rw [← Category.assoc, lift_whiskerLeft, SSet.const_comp]
  refine ⟨⟨l.app _ x, (vertex_mem_fullSubcomplex_iff _).2 fun e he => ?_⟩, ?_, hx⟩
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hM e he)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hx _) e)
    exact congrArg (fun w => (powers.eval q β).app _ (e, w)) (const_app_one _ _).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl _) x).trans (const_app_zero _ _)

variable {c : L ⟶ NFin.{u}} {N : Set (L _⦋1⦌)}

/-- **Currying into the marked power is an isomorphism of relative sections.** -/
theorem exists_currying_isIso (hq : IsCoCartesianFibration q)
    (hN : ∀ x, L.σ 0 x ∈ N) (hM : ∀ o, O.σ 0 o ∈ M) (x₀ : L _⦋0⦌)
    (b : (markedPowers q β M : SSet.{u}) _⦋0⦌)
    (hb : (markedPowers.proj q β M).app _ b = c.app _ x₀) :
    ∃ φ : (relativeSections (markedPowers.proj q β M) c
          (fun g => ∀ e ∈ N, IsCoCartesianEdge (markedPowers.proj q β M) (g.app _ e))
          (SSet.const x₀ : Δ[0] ⟶ L) (SSet.const b) : SSet.{u}) ⟶
        (relativeSections q (curriedBase β c)
          (fun g => ∀ e ∈ N, ∀ e' ∈ M, IsCoCartesianEdge q (g.app _ (e, e')))
          (lift (SSet.const x₀) (𝟙 O))
          (lift (𝟙 O) (SSet.const b.1) ≫ powers.eval q β) : SSet.{u}),
      uncurry (φ ≫ Subfunctor.ι _) = powerVariables L O _ ≫
          O ◁ (uncurry (Subfunctor.ι _) ≫ (markedPowers q β M).ι) ≫ powers.eval q β ∧
        IsIso φ := by
  let q' := markedPowers.proj q β M
  let E := powers.eval q β
  let P' : (L ⟶ (markedPowers q β M : SSet.{u})) → Prop := fun g =>
    ∀ e ∈ N, IsCoCartesianEdge q' (g.app _ e)
  let P : (L ⊗ O ⟶ V) → Prop := fun g =>
    ∀ e ∈ N, ∀ e' ∈ M, IsCoCartesianEdge q (g.app _ (e, e'))
  let B : O ⟶ V := lift (𝟙 O) (SSet.const b.1) ≫ E
  let Y := relativeSections q' c P' (SSet.const x₀ : Δ[0] ⟶ L) (SSet.const b)
  let X := relativeSections q (curriedBase β c) P (lift (SSet.const x₀) (𝟙 O)) B
  let U' : L ⊗ (Y : SSet.{u}) ⟶ (markedPowers q β M : SSet.{u}) := uncurry Y.ι
  let U : (L ⊗ O) ⊗ (X : SSet.{u}) ⟶ V := uncurry X.ι
  let f : (L ⊗ O) ⊗ (Y : SSet.{u}) ⟶ V :=
    powerVariables L O _ ≫ O ◁ (U' ≫ (markedPowers q β M).ι) ≫ E
  have hU' : (U' ≫ (markedPowers q β M).ι) ≫ powers.proj q β = fst _ _ ≫ c := by
    rw [Category.assoc]
    exact uncurry_relativeSections_comp
  have hfq : f ≫ q = fst (L ⊗ O) _ ≫ curriedBase β c := by
    simp only [f, E]
    rw [Category.assoc, Category.assoc, powers.eval_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hU', curriedBase,
      powerVariables, lift_whiskerLeft_assoc]
    ext d t
    rfl
  have hU'x : ∀ {d : SimplexCategoryᵒᵖ} (y : (Y : SSet.{u}).obj d),
      U'.app d (((SSet.const x₀ : (Y : SSet.{u}) ⟶ L)).app d y, y) =
        (SSet.const b : (Y : SSet.{u}) ⟶ _).app d y := fun {d} y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (whiskerRight_uncurry_relativeSections (q := q') (v := c) (P := P')
        (m := (SSet.const x₀ : Δ[0] ⟶ L)) (B := SSet.const b)) d)
      (((stdSimplex.isTerminalObj₀.from (Y : SSet.{u})).app d y, y) :
        ((Δ[0] : SSet.{u}) ⊗ (Y : SSet.{u})).obj d) :)
  have hfm : lift (SSet.const x₀) (𝟙 O) ▷ _ ≫ f = fst O (Y : SSet.{u}) ≫ B := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨o, y⟩ => ?_
    exact congrArg (fun z => E.app d (o, z.1)) (hU'x y)
  have hfP : ∀ y, P (lift (𝟙 _) (SSet.const y) ≫ f) := fun y e he e' he' => by
    let w : (markedPowers q β M : SSet.{u}) _⦋1⦌ :=
      (lift (𝟙 L) (SSet.const y) ≫ U').app _ e
    have hw := (isCoCartesianEdge_markedPowers_iff hq w).1 ((relativeSections_vertex y).1 e he)
    refine Eq.mp ?_ (isCoCartesianEdge_eval_of_left hq.1
      ((vertex_mem_fullSubcomplex_iff _).1 ((markedPowers q β M : SSet.{u}).δ 1 w).2 e' he')
      (hw (O.δ 0 e')))
    rfl
  let φ : (Y : SSet.{u}) ⟶ (X : SSet.{u}) :=
    Subcomplex.lift (curry f) (range_curry_le_relativeSections f hfq hfm hfP)
  -- the inverse
  obtain ⟨l, hl, hlE⟩ := exists_powers_hom q β (fst L (X : SSet.{u}) ≫ c)
    (pairVariables L O _ ≫ U) (by
      rw [Category.assoc, uncurry_relativeSections_comp]
      ext d t
      rfl)
  have hlE' : ∀ {d : SimplexCategoryᵒᵖ} (o : O.obj d) (z : (L ⊗ (X : SSet.{u})).obj d),
      E.app d (o, l.app d z) = U.app d ((z.1, o), z.2) := fun {d} o z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hlE d)
      ((o, z) : (O ⊗ (L ⊗ (X : SSet.{u}))).obj d) :)
  have hUP : ∀ (y : (X : SSet.{u}) _⦋0⦌), ∀ e ∈ N, ∀ e' ∈ M,
      IsCoCartesianEdge q (U.app _ ((e, e'), (X : SSet.{u}).σ 0 y)) := fun y e he e' he' => by
    have h := (relativeSections_vertex y).1 e he e' he'
    refine Eq.mp ?_ h
    exact congrArg (fun z => IsCoCartesianEdge q (U.app _ ((e, e'), z))) 
      (const_app_one (A := L ⊗ O) y ((e, e') : (L ⊗ O) _⦋1⦌))
  let l' : L ⊗ (X : SSet.{u}) ⟶ (markedPowers q β M : SSet.{u}) :=
    Subcomplex.lift l (range_le_fullSubcomplex l fun z e he => by
      obtain ⟨x, y⟩ := z
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hUP y _ (hN x) e he)
      refine Eq.trans ?_ (hlE' e ((L.σ 0 x, (X : SSet.{u}).σ 0 y) :))
      exact congrArg (fun w => E.app _ (e, w)) (σ_naturality_apply l 0 _).symm)
  have hl'm : (SSet.const x₀ : Δ[0] ⟶ L) ▷ _ ≫ l' = fst Δ[0] (X : SSet.{u}) ≫ SSet.const b := by
    refine (cancel_mono (markedPowers q β M).ι).1 (powers_hom_ext ?_ ?_)
    · simp only [Category.assoc]
      refine (congrArg (_ ≫ ·) hl).trans ?_
      rw [whiskerRight_fst_assoc, SSet.const_comp, SSet.const_comp]
      exact congrArg (fun z => fst Δ[0] (X : SSet.{u}) ≫ SSet.const z) hb.symm
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨o, ⟨s, y⟩⟩ => ?_
      refine (hlE' o _).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (whiskerRight_uncurry_relativeSections (q := q) (v := curriedBase β c) (P := P)
          (m := lift (SSet.const x₀) (𝟙 O)) (B := B)) d)
        ((o, y) : (O ⊗ (X : SSet.{u})).obj d) :)
  have hl'P : ∀ y, P' (lift (𝟙 L) (SSet.const y) ≫ l') := fun y e he => by
    refine (isCoCartesianEdge_markedPowers_iff hq _).2 fun o => ?_
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hUP y e he _ (hM o))
    refine (hlE' _ _).trans (congrArg (fun z => U.app _ ((e, O.σ 0 o), z)) ?_)
    exact const_app_one y _
  let ψ : (X : SSet.{u}) ⟶ (Y : SSet.{u}) := Subcomplex.lift (curry l')
    (range_curry_le_relativeSections l' (by
      simp only [q', markedPowers.proj]
      exact hl) hl'm hl'P)
  have hφ : uncurry (φ ≫ X.ι) = f := by rw [Subcomplex.lift_ι, uncurry_curry]
  have hψ : uncurry (ψ ≫ Y.ι) = l' := by rw [Subcomplex.lift_ι, uncurry_curry]
  refine ⟨φ, hφ, ψ, ?_, ?_⟩
  · rw [← cancel_mono Y.ι, Category.assoc, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, hψ]
    refine (cancel_mono (markedPowers q β M).ι).1 (powers_hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc]
      refine (congrArg (_ ≫ ·) hl).trans ?_
      rw [whiskerLeft_fst_assoc]
      exact hU'.symm
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨o, ⟨x, y⟩⟩ => ?_
      refine (hlE' o _).trans ?_
      have h := uncurry_natural_left φ X.ι
      rw [hφ] at h
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h d)
        (((x, o), y) : ((L ⊗ O) ⊗ (Y : SSet.{u})).obj d) :).symm
  · rw [← cancel_mono X.ι, Category.assoc, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, hφ]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, o⟩, y⟩ => ?_
    refine Eq.trans ?_ (hlE' o ((x, y) :))
    have h := uncurry_natural_left ψ Y.ι
    rw [hψ] at h
    exact congrArg (fun z => E.app d (o, z.1))
      (ConcreteCategory.congr_hom (NatTrans.congr_app h d)
        ((x, y) : (L ⊗ (X : SSet.{u})).obj d) :).symm

section Pairing

variable {O L : SSet.{u}}

/-- The pairing `(o, ⟨m⟩) ↦ ⟨m⟩ ∧ p o`. -/
abbrev smashPairing (p : O ⟶ NFin.{u}) : O ⊗ NFin.{u} ⟶ NFin.{u} :=
  (β_ O NFin.{u}).hom ≫ ChainFactorization.smashProj (𝟙 NFin.{u}) p

/-- The pairing after `c` is the smash product of `c` and `p`. -/
theorem curriedBase_smashPairing (p : O ⟶ NFin.{u}) (c : L ⟶ NFin.{u}) :
    curriedBase (smashPairing p) c = ChainFactorization.smashProj c p := by
  ext d t
  rfl

end Pairing

end FieldTheoryResults.DefectTriple

end
