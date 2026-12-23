import Canon.ChainFactorization.HigherCentre.EndomorphismObject
import Canon.Lemmas.ChainFactorization.CentralizersAgreement
import Canon.Lemmas.ChainFactorization.CentralizersFibration
import Canon.Lemmas.ChainFactorization.CountingEndomorphisms
import Canon.Lemmas.ChainFactorization.SelfEndomorphisms
import Canon.Lemmas.FurtherTheory.SetCentres.TwoCentres
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport
import Canon.Models.FurtherNotions.SetEndomorphisms.MonoidEndomorphisms

/-!
# Tests for the centralizer of the identity of an algebra

The centralizer of the identity of an algebra is unique up to equivalence, with its action.  It is
the case of the identity in the definition of the centralizer of a map `1 ⊗ M ⟶ N`, for an
∞-category left-tensored over a monoidal one.  In a join-semilattice it is the value of the algebra;
the unit acts on the algebra too, but it is not the centralizer.  In an ordered commutative monoid
the centralizer acts on all values of the algebra along the arrows out of `X`, not only on the value
at `X`; in the natural numbers under addition it is the unit.  In sets the centralizer for a
commutative monoid is the monoid, not the set of all maps of it to itself.
-/

namespace ChainFactorization

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat InfinityCat.JoinFam

noncomputable section

/-! ### Objects with at most one point of each colour -/

/-- The objects of `pointedModules` have at most one module point and at most one algebra point. -/
theorem mem_pointedModules_iff (x : (moduleOperad.{u} : SSet.{u}) _⦋0⦌) :
    x ∈ pointedModules.obj _ ↔ (nerveEquiv x.1).points.2.Subsingleton ∧
      (nerveEquiv x.1).points.2ᶜ.Subsingleton := by
  refine (vertex_mem_fullSubcomplex_iff _).trans ⟨fun h => ⟨fun i hi j hj => ?_,
    fun i hi j hj => ?_⟩, fun h i j hij => ?_⟩
  · exact h i j (iff_of_true hi hj)
  · exact h i j (iff_of_false hi hj)
  · by_cases hi : i ∈ (nerveEquiv x.1).points.2
    · exact h.1 hi (hij.1 hi)
    · exact h.2 hi fun hj => hi (hij.2 hj)

/-! ### The centralizer of a map -/

/-- The centralizer of the identity of an algebra `A` is the centralizer of this identity as a map:
among all objects `Z` under the unit with a map `Z ⊗ A ⟶ A` that extends the identity of `A`, the
final one.  Here `A` is an object of the functors on the arrows out of `X`, a coCartesian fibration
over the operad of left modules on which the objects of `V` act at the chosen point. -/
theorem isModuleCentralizer_iff_centralizer_of_identity {O V : SSet.{u}} [Quasicategory O]
    {p : O ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} {A : O ⟶ V} {X : O _⦋0⦌}
    (f : (pointedModules.{u} : SSet.{u}) ⟶ V) :
    IsModuleCentralizer p q A X f ↔ IsSymmetricMonoidal q ∧ IsOperadMap p q A ∧
      IsCoCartesianFibration (arrowModules.proj p q X) ∧
      ∃ z : (selfActions p q A X : SSet.{u}) _⦋0⦌,
        lift (𝟙 _) (SSet.const (identityArrow X)) ≫ (homVertexEquiv _ V).symm z.1 = f ∧
        ∃ (b : (arrowModules p q X : SSet.{u}) _⦋0⦌)
          (y : (extensions (arrowModules.proj p q X) ((arrowModules p q X : SSet.{u}).σ 0 b) :
            SSet.{u}) _⦋0⦌),
          IsUnderlyingExtension z y ∧ IsCentralizer (arrowModules.proj p q X) _ y :=
  (isModuleCentralizer_iff_isCentralizer f).trans (and_congr_right fun hq => and_congr_right
    fun _ => (and_iff_right (isCoCartesianFibration_arrowModules hq)).symm)

/-! ### Uniqueness -/

section Unique

variable {O V : SSet.{u}} {p : O ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} {A : O ⟶ V} {X : O _⦋0⦌}

/-- The actions on an algebra as a module over itself form an ∞-category. -/
theorem quasicategory_selfActions [InnerFibration q] :
    Quasicategory (selfActions p q A X : SSet.{u}) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let m : altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ⟶ (pointedModules.{u} : SSet.{u}) ⊗ _ :=
    lift (SSet.const pointedModules.module) (𝟙 _)
  have : Mono m := (SplitMono.mk (snd _ _) (lift_snd _ _) : SplitMono m).mono
  exact FieldTheoryResults.DefectTriple.quasicategory_relativeSections (q := q) (m := m)
    (v := smashProj (pointedModules.ι ≫ moduleOperad.proj) (altSlice.forget _ ≫ p))
    (P := fun F => (∀ e l, IsInertEdgeOver moduleOperad.proj e.1 →
        IsInertEdgeOver p ((altSlice.forget _).app _ l) → IsInertEdgeOver q (F.app _ (e, l))) ∧
      ∀ w : (pointedModules.{u} : SSet.{u}) _⦋0⦌, (nerveEquiv w.1.1).points.2 = ∅ → ∀ l,
        IsCoCartesianEdge q (F.app _ ((pointedModules : SSet.{u}).σ 0 w, l)))
    (B := altSlice.forget _ ≫ A)

/-- Two centralizers of the identity of an algebra are naturally equivalent, as objects with an
action. -/
theorem areNaturallyEquivalentOver_of_isModuleCentralizer
    {f f' : (pointedModules.{u} : SSet.{u}) ⟶ V} (h : IsModuleCentralizer p q A X f)
    (h' : IsModuleCentralizer p q A X f') : AreNaturallyEquivalentOver q f f' := by
  obtain ⟨hq, -, z, rfl, hz⟩ := h
  obtain ⟨-, -, z', rfl, hz'⟩ := h'
  have : InnerFibration q := hq.1.1
  have := quasicategory_selfActions (p := p) (q := q) (A := A) (X := X)
  have hF := (isStronglyFinal_iff_isHomTerminal z).2 hz
  have hF' := (isStronglyFinal_iff_isHomTerminal z').2 hz'
  obtain ⟨e⟩ := hF'.nonempty_edge z
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _
    (FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_isInvertibleEdge
      (selfActions p q A X).ι (homVertexEquiv _ NFin.{u} (smashProj
        (pointedModules.ι ≫ moduleOperad.proj) (altSlice.forget _ ≫ p)))
    ((congrArg (Subcomplex.homOfLE (inf_le_left.trans inf_le_left : selfActions p q A X ≤ _) ≫ ·)
      (fibre_ι_comp _ _)).trans (comp_const _ _)) (hF.isInvertibleEdge hF' e))

end Unique

/-! ### Join-semilattices -/

section Join

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {O : SSet.{u}} [Quasicategory O]
  {p : O ⟶ NFin.{u}} {A : O ⟶ nerve (JoinFam L)}

/-- In a join-semilattice the identity of an algebra `A` has a centralizer at every object `X`: the
value of `A` at `X`. -/
theorem exists_isModuleCentralizer (hA : IsOperadMap p (JoinFam.proj L) A) (X : O _⦋0⦌) :
    ∃ f, IsModuleCentralizer p (JoinFam.proj L) A X f ∧ ∀ a : Fin (baseSet p X).card,
      JoinFam.memOr (JoinFam.vertexFam (f.app _ pointedModules.algebra)) ⊥ a =
        JoinFam.memOr (JoinFam.vertexFam (A.app _ X)) ⊥ a := by
  obtain ⟨z, hzt, hz⟩ := exists_isHomTerminal_selfActions hA X
  refine ⟨_, ⟨inferInstance, hA, z, rfl, hzt⟩, fun a => ?_⟩
  rw [app_identity]
  refine Eq.trans ?_ (hz pointedModules.algebra (0 : Fin 1) a)
  exact congrArg (JoinFam.memOr _ ⊥) (by simp [finProdFinEquiv])

/-- The unit acts on every algebra, but it is the centralizer only where the value of the algebra is
the unit. -/
theorem exists_unit_isModuleCentralizer_iff (hA : IsOperadMap p (JoinFam.proj L) A)
    (X : O _⦋0⦌) :
    ∃ z : (selfActions p (JoinFam.proj L) A X : SSet.{u}) _⦋0⦌,
      (∀ a : Fin (baseSet p X).card, JoinFam.memOr (JoinFam.vertexFam
        (((homVertexEquiv _ _).symm z.1).app (op ⦋0⦌) (pointedModules.algebra, identityArrow X)))
          ⊥ a = ⊥) ∧
      (IsModuleCentralizer p (JoinFam.proj L) A X
          (lift (𝟙 _) (SSet.const (identityArrow X)) ≫ (homVertexEquiv _ _).symm z.1) ↔
        ∀ a : Fin (baseSet p X).card, JoinFam.memOr (JoinFam.vertexFam (A.app _ X)) ⊥ a = ⊥) := by
  let T := JoinFam.liftMap (altSlice.forget (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ p)
    (fun _ _ => (⊥ : L)) fun _ _ _ _ _ _ _ => le_rfl
  have hT (l) (m : ℕ) : JoinFam.memOr (JoinFam.vertexFam (T.app _ l)) ⊥ m = ⊥ :=
    (congrArg (fun x => JoinFam.memOr x ⊥ m) (JoinFam.vertexFam_liftMap _ _ _ l)).trans
      (dite_eq_right_iff.2 fun _ => rfl)
  obtain ⟨z, hz⟩ := exists_selfActions hA (T := T) rfl (fun e => by
    obtain ⟨D, D', ψ, hψ⟩ := ComposableArrows.mk₁_surjective
      ((altSlice.forget _ ≫ p).app _ e : ComposableArrows FinPtd.{u} 1)
    exact (JoinFam.memOr_edge_iff T rfl e ψ hψ).2.2 fun y b _ => (hT _ _).trans_le bot_le)
    fun l m => (hT l m).trans_le bot_le
  have hX : (altSlice.forget _).app _ (identityArrow X) = X := SSet.yonedaEquiv_const X
  have hz' (w) (c : Fin (baseSet pointedModules.proj w).card) (a : Fin (baseSet p X).card) :
      JoinFam.memOr (JoinFam.vertexFam (((homVertexEquiv _ _).symm z.1).app (op ⦋0⦌)
        (w, identityArrow X))) ⊥ (finProdFinEquiv (c, a)) =
          open Classical in if IsMarked w c then JoinFam.memOr (JoinFam.vertexFam (A.app _ X)) ⊥ a
            else ⊥ := by
    revert a
    rw [← baseSet_identityArrow (p := p) (X := X)]
    exact fun a => (hz w (identityArrow X) c a).trans (by rw [hX, hT])
  have hu (a : Fin (baseSet p X).card) : JoinFam.memOr (JoinFam.vertexFam
      (((homVertexEquiv _ _).symm z.1).app (op ⦋0⦌) (pointedModules.algebra, identityArrow X)))
        ⊥ a = ⊥ := by
    refine Eq.trans (congrArg (JoinFam.memOr _ ⊥) (by simp [finProdFinEquiv]))
      ((hz' pointedModules.algebra (0 : Fin 1) a).trans (if_neg ?_))
    exact fun ⟨i, hi, _⟩ => Set.notMem_empty i hi
  refine ⟨z, hu, (isModuleCentralizer_iff hA X (identity_comp_proj z)).trans
    ⟨fun h a => ?_, fun h w c a => ?_⟩⟩
  · refine (h pointedModules.algebra (0 : Fin 1) a).symm.trans ?_
    rw [app_identity]
    exact Eq.trans (congrArg (JoinFam.memOr _ ⊥) (by simp [finProdFinEquiv])) (hu a)
  · rw [app_identity, h a]
    exact (hz' w c a).trans (by rw [h a, ite_self])

end Join

/-! ### Ordered commutative monoids -/

/-- An object that acts on an algebra acts on its values at the targets of all arrows out of `X`.
If only the unit `0` acts on one of these values, then `0` is the centralizer at `X`, whatever acts
on the value at `X`. -/
theorem exists_isModuleCentralizer_of_edge {L : Type} [AddCommMonoid L] [PartialOrder L]
    [IsOrderedAddMonoid L] {O : SSet.{0}} [Quasicategory O] {p : O ⟶ NFin.{0}}
    {A : O ⟶ nerve (SumFam L)} (hA : IsOperadMap p (SumFam.proj L) A) {X Y : O _⦋0⦌} (e : Edge X Y)
    (he : p.app _ e.edge = (NFin.{0}).σ 0 (p.app _ X)) (h : ∀ (a : ℕ) (z : L), 0 ≤ z →
      z + sumValue (A.app _ Y) a ≤ sumValue (A.app _ Y) a → z = 0) :
    (∃ f, IsModuleCentralizer p (SumFam.proj L) A X f) ∧
      ∀ f, IsModuleCentralizer p (SumFam.proj L) A X f →
        ∀ a : Fin (baseSet p X).card, sumValue (f.app _ pointedModules.algebra) a = 0 := by
  have hz := onlyUnitActs_of_edge e he h
  refine ⟨?_, ?_⟩
  · obtain ⟨z⟩ := nonempty_selfActions hA X
    exact ⟨_, inferInstance, hA, z, rfl, NerveOver.isHomTerminal_of_forall_eq (SumFam.index L)
      (inf_le_left.trans inf_le_left) z fun v => eq_of_selfActions hz v z⟩
  · rintro _ ⟨-, -, z, rfl, -⟩
    have hw : (SSet.const (identityArrow X) : (pointedModules.{0} : SSet.{0}) ⟶ _).app
      (op ⦋0⦌) pointedModules.algebra = identityArrow X := SSet.const_app_vertex _ _
    rw [← baseSet_identityArrow (p := p) (X := X)]
    refine fun a => Eq.trans ?_ (hz z (identityArrow X) a)
    exact congrArg₂ sumValue (congrArg (fun l => ((homVertexEquiv _ _).symm z.1).app (op ⦋0⦌)
      (pointedModules.algebra, l)) hw) (by simp [finProdFinEquiv])

/-- In the natural numbers under addition the identity of every algebra has a centralizer, and it is
the unit, whatever the value of the algebra: if `z + a ≤ a`, then `z = 0`. -/
theorem exists_isModuleCentralizer_sumFam {O : SSet.{0}} [Quasicategory O] {p : O ⟶ NFin.{0}}
    {A : O ⟶ nerve (SumFam ℕ)} (hA : IsOperadMap p (SumFam.proj ℕ) A) (X : O _⦋0⦌) :
    (∃ f, IsModuleCentralizer p (SumFam.proj ℕ) A X f) ∧
      ∀ f, IsModuleCentralizer p (SumFam.proj ℕ) A X f →
        ∀ a : Fin (baseSet p X).card, sumValue (f.app _ pointedModules.algebra) a = 0 :=
  exists_isModuleCentralizer_of_edge hA (Edge.id X) (σ_naturality_apply p 0 X)
    fun a z _ h => by omega

/-! ### Commutative monoids in sets -/

/-- The centralizer of the identity of a commutative monoid `M` in sets is `M` again: among all maps
of its underlying set only the additions of its elements are maps of modules over it. -/
theorem exists_isModuleCentralizer_monoid (M : Type) [AddCommMonoid M] :
    IsOperadMap (𝟙 NFin.{1}) TypeProd.proj (FurtherNotions.SetEndomorphisms.monoidAlgebra M) ∧
      ∃ f, IsModuleCentralizer (𝟙 NFin.{1}) TypeProd.proj
          (FurtherNotions.SetEndomorphisms.monoidAlgebra M) (nerveEquiv.symm (FinPtd.of 1)) f ∧
        Nonempty ((∀ i, (nerveEquiv (f.app (op ⦋0⦌) pointedModules.algebra)).mem i) ≃ M) :=
  ⟨FurtherNotions.SetEndomorphisms.isOperadMap_monoidAlgebra M,
    FurtherNotions.SetEndomorphisms.exists_isModuleCentralizer M⟩

end

end ChainFactorization
