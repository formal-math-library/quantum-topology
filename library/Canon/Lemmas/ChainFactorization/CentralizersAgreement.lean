/-
The centralizer of the identity of an algebra is the centralizer of a map.
-/
import Canon.Lemmas.ChainFactorization.CentralizersCurrying
import Canon.Lemmas.ChainFactorization.CentralizersParts

/-!
# The centralizer of the identity of an algebra is the centralizer of a map

The functors on the arrows out of an object `X` of an ∞-operad, with values in a symmetric monoidal
∞-category, form an ∞-category on which the functors that are carried along by all arrows act: an
∞-category over the ∞-operad `LM`.  An algebra `A` is one of its objects, as a module over itself.
The centralizer of the identity of `A`, defined through the actions on `A`, is the centralizer of
this identity in the sense of Lurie, *Higher algebra*, Definition 5.3.1.2.

## Main definitions and results

* `ChainFactorization.arrowModules`: the functors on the arrows out of `X`, over `LM`.
* `ChainFactorization.IsUnderlyingExtension`: the extension of the identity of `A` that underlies an
  action on `A`.
* `ChainFactorization.isModuleCentralizer_iff_isCentralizer`: the comparison.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite InfinityCat FieldTheoryResults.DefectTriple

noncomputable section

namespace ChainFactorization

variable {O V : SSet.{u}} (p : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (A : O ⟶ V) (X : O _⦋0⦌)

/-- The ∞-category over `LM` of the functors on the arrows out of `X`, which over a coherent
∞-operad are the semi-inert ones.  Over the module colour they are all functors, the modules at `X`
over the algebras that they give on the arrows that choose no point (*Higher algebra*, 3.3.3.8);
over the algebra colour they are carried along by all arrows, objects of the ambient ∞-category that
act at the chosen point.  An extension of the identity of an algebra is the identity where no point
is chosen, so that it is a map of modules over this algebra. -/
abbrev arrowModules : (pullback (arrowFunctors.proj p q X) moduleOperad.proj).Subcomplex :=
  tensoredOver (arrowFunctors.proj p q X) (arrowFunctors.carried p q X)

/-- Its map to the ∞-operad `LM`. -/
abbrev arrowModules.proj : (arrowModules p q X : SSet.{u}) ⟶ (moduleOperad.{u} : SSet.{u}) :=
  tensoredOver.proj _ _

/-- The value of a functor at an arrow out of `X`. -/
def arrowModules.value :
    (arrowModules p q X : SSet.{u}) ⊗ altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ⟶ V :=
  (β_ _ _).hom ≫ _ ◁ ((arrowModules p q X).ι ≫ pullback.fst _ _ ≫ (arrowFunctors p q X).ι) ≫
    powers.eval q _

/-- The diagram `𝔪 ⟶ 𝔞𝔪 ⇉ 𝔪` consists of words with at most one point of each colour. -/
def extensionDiagram.pointed : nerve ExtensionPlace.{u} ⟶ (pointedModules.{u} : SSet.{u}) :=
  Subcomplex.lift (B := pointedModules.{u}) extensionDiagram
    (range_le_fullSubcomplex _ fun x => by
      change ∀ i j : Fin (ExtensionPlace.word (nerveEquiv x)).points.1,
        (i ∈ (ExtensionPlace.word (nerveEquiv x)).points.2 ↔
          j ∈ (ExtensionPlace.word (nerveEquiv x)).points.2) → i = j
      cases nerveEquiv x
      case pair => exact SmallFamily.pair.{u}.property
      all_goals exact fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _)

variable {p q A X}

/-- The extension `y` of the identity of the object `b` *underlies* the action `z` on the algebra
`A`. -/
structure IsUnderlyingExtension (z : (selfActions p q A X : SSet.{u}) _⦋0⦌)
    {b : (arrowModules p q X : SSet.{u}) _⦋0⦌}
    (y : (extensions (arrowModules.proj p q X) ((arrowModules p q X : SSet.{u}).σ 0 b) :
      SSet.{u}) _⦋0⦌) : Prop where
  /-- The object `b` lies over the module colour. -/
  colour : (arrowModules.proj p q X).app _ b = moduleOperad.module
  /-- It is the algebra `A`: its value at an arrow `X ⟶ Y` is `A(Y)`. -/
  algebra : lift (SSet.const b) (𝟙 _) ≫ arrowModules.value p q X = altSlice.forget _ ≫ A
  /-- The maps `A ⟶ (Z, A) ⇉ A` of `y` are those of `z`, at all arrows. -/
  action : (homVertexEquiv _ _).symm y.1 ▷ _ ≫ arrowModules.value p q X =
    extensionDiagram.pointed ▷ _ ≫ (homVertexEquiv _ V).symm z.1

/-- An action on an algebra has an underlying extension of the identity, which is its centralizer if
and only if the action is final. -/
theorem exists_isUnderlyingExtension [Quasicategory O] (hq : IsSymmetricMonoidal q)
    {b : (arrowModules p q X : SSet.{u}) _⦋0⦌}
    (hb : (arrowModules.proj p q X).app _ b = moduleOperad.module)
    (hbA : lift (SSet.const b) (𝟙 _) ≫ arrowModules.value p q X = altSlice.forget _ ≫ A)
    (z : (selfActions p q A X : SSet.{u}) _⦋0⦌) :
    ∃ y : (extensions (arrowModules.proj p q X) ((arrowModules p q X : SSet.{u}).σ 0 b) :
        SSet.{u}) _⦋0⦌, IsUnderlyingExtension z y ∧
      (IsCentralizer _ _ y ↔ IsHomTerminal (selfActions p q A X : SSet.{u}) z) := by
  let Q := arrowFunctors.proj p q X
  let b₁ := (pullback.fst Q moduleOperad.proj).app _ b.1
  have hb₁ : Q.app _ b₁ = NFin.pt 1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := Q)
      (g := moduleOperad.proj.{u})) _) b.1).trans
        ((congrArg (moduleOperad.proj.app _) hb).trans (ComposableArrows.ext₀ rfl))
  have hbA₁ : lift (𝟙 _) (SSet.const b₁.1) ≫ powers.eval q _ = altSlice.forget _ ≫ A := by
    refine Eq.trans ?_ hbA
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun l => ?_
    exact congrArg (fun w => (powers.eval q _).app d (l, w)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (const_comp b ((arrowModules p q X).ι ≫ pullback.fst _ _ ≫
        (arrowFunctors p q X).ι)) d) l).symm
  have hQ : IsSymmetricMonoidal Q := isSymmetricMonoidal_arrowFunctors hq
  have hcl : IsPushforwardClosed Q (arrowFunctors.carried p q X) :=
    isPushforwardClosed_carried hq.isCoCartesianFibration
  have h0 : ∀ x, Q.app _ x = NFin.pt 0 → x ∈ arrowFunctors.carried p q X :=
    fun x hx => mem_carried_of_pt_zero hq hx
  obtain ⟨y₁, hy₁, ht₁⟩ := exists_smallActions_iff hq.isCoCartesianFibration b₁ hb₁ hbA₁ z
  obtain ⟨y₂, hy₂⟩ := exists_partActions_of_smallActions hQ hcl h0 hb₁ y₁
  obtain ⟨y, hy, ht⟩ := exists_isCentralizer_iff_partActions hQ.isCoCartesianFibration
    (arrowFunctors.carried p q X) b hb y₂
  refine ⟨y, ⟨hb, hbA, ?_⟩, ht.trans
    ((isHomTerminal_smallActions_iff hQ hcl h0 hb₁ y₁ y₂ hy₂).symm.trans ht₁)⟩
  let j : nerve ExtensionPlace.{u} ⟶ nerve SmallFamily.{u} :=
    nerveMap ExtensionPlace.toPart.{u}.monotone.functor ≫ partInclusion ≫ nerveMap standardInclusion
  have hj : extensionDiagram.pointed = j ≫ smallToPointed := by
    rw [← cancel_mono pointedModules.ι]
    exact toPart_diagram.symm
  have e : (homVertexEquiv _ _).symm y.1 ≫ (arrowModules p q X).ι ≫ pullback.fst _ _ =
      j ≫ (homVertexEquiv _ _).symm y₁.1 := by
    rw [hy, hy₂]
    simp only [j, Category.assoc]
  have e' := congrArg (· ≫ (arrowFunctors p q X).ι) e
  simp only [Category.assoc] at e'
  rw [hj, arrowModules.value, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, e', MonoidalCategory.whiskerLeft_comp_assoc, hy₁,
    ← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc]
  exact (comp_whiskerRight_assoc j _ _ _).symm

/-- An action has only one underlying extension. -/
theorem IsUnderlyingExtension.eq {z : (selfActions p q A X : SSet.{u}) _⦋0⦌}
    {b : (arrowModules p q X : SSet.{u}) _⦋0⦌}
    {y y' : (extensions (arrowModules.proj p q X) ((arrowModules p q X : SSet.{u}).σ 0 b) :
      SSet.{u}) _⦋0⦌} (h : IsUnderlyingExtension z y) (h' : IsUnderlyingExtension z y') :
    y = y' := by
  have hr (y : (extensions (arrowModules.proj p q X) ((arrowModules p q X : SSet.{u}).σ 0 b) :
      SSet.{u}) _⦋0⦌) : (homVertexEquiv _ _).symm y.1 ≫ arrowModules.proj p q X =
        extensionDiagram.{u} := by
    have := (vertex_mem_fibre_iff _ _ _).1 y.2.1.1
    rw [← homVertexEquiv_symm_map_app, this, Equiv.symm_apply_apply]
  refine Subtype.ext ((homVertexEquiv _ _).symm.injective (tensoredOver.hom_ext ?_
    ((hr y).trans (hr y').symm)))
  rw [← cancel_mono (arrowFunctors p q X).ι]
  refine powers_hom_ext ?_ ?_
  · have e (F : nerve ExtensionPlace.{u} ⟶ (arrowModules p q X : SSet.{u})) :
        ((F ≫ tensoredOver.toFamily _ _) ≫ (arrowFunctors p q X).ι) ≫ powers.proj q _ =
          (F ≫ arrowModules.proj p q X) ≫ moduleOperad.proj := by
      simp only [Category.assoc]
      exact congrArg (F ≫ (arrowModules p q X).ι ≫ ·) pullback.condition
    rw [e, e, hr, hr]
  · have e (F : nerve ExtensionPlace.{u} ⟶ (arrowModules p q X : SSet.{u})) :
        altSlice _ ◁ ((F ≫ tensoredOver.toFamily _ _) ≫ (arrowFunctors p q X).ι) ≫
          powers.eval q _ = (β_ _ _).hom ≫ F ▷ _ ≫ arrowModules.value p q X := by
      rw [arrowModules.value, BraidedCategory.braiding_naturality_left_assoc,
        SymmetricCategory.symmetry_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
      simp only [Category.assoc]
    rw [e, e, h.action, h'.action]

/-- **The centralizer of the identity of an algebra is the centralizer of a map.**  The functor `f`
exhibits an object as the centralizer of the identity of the algebra `A`, as a module over itself, if
and only if it is the value at the identity of `X` of an action on `A` whose underlying extension is
the centralizer of the identity of `A` in the ∞-category over `LM` of the functors on the arrows out
of `X` (Lurie, *Higher algebra*, 5.3.1.2). -/
theorem isModuleCentralizer_iff_isCentralizer [Quasicategory O]
    (f : (pointedModules.{u} : SSet.{u}) ⟶ V) :
    IsModuleCentralizer p q A X f ↔ IsSymmetricMonoidal q ∧ IsOperadMap p q A ∧
      ∃ z : (selfActions p q A X : SSet.{u}) _⦋0⦌,
        lift (𝟙 _) (SSet.const (identityArrow X)) ≫ (homVertexEquiv _ V).symm z.1 = f ∧
        ∃ (b : (arrowModules p q X : SSet.{u}) _⦋0⦌)
          (y : (extensions (arrowModules.proj p q X) ((arrowModules p q X : SSet.{u}).σ 0 b) :
            SSet.{u}) _⦋0⦌),
          IsUnderlyingExtension z y ∧ IsCentralizer (arrowModules.proj p q X) _ y := by
  refine and_congr_right fun hq => and_congr_right fun hA => exists_congr fun z =>
    and_congr_right fun _ => ⟨fun ht => ?_, fun ⟨b, y, h, ht⟩ => ?_⟩
  · obtain ⟨b₁, hb₁, hbA₁⟩ := exists_arrowFunctors_vertex hA X
    obtain ⟨x, hx₁, hx₂⟩ := exists_app_of_isPullback
      (IsPullback.of_hasPullback (arrowFunctors.proj p q X) moduleOperad.proj.{u}) b₁
        moduleOperad.module (hb₁.trans (ComposableArrows.ext₀ rfl))
    let b : (arrowModules p q X : SSet.{u}) _⦋0⦌ := ⟨x, mem_tensoredOver_of_forall (by
      rw [hx₂]
      exact fun i => Set.mem_univ _)⟩
    obtain ⟨y, h, hy⟩ := exists_isUnderlyingExtension hq (b := b) hx₂ (by
      rw [← hbA₁, ← hx₁]
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun l => ?_
      exact congrArg (fun w => (powers.eval q _).app d (l, w)) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (const_comp b ((arrowModules p q X).ι ≫ pullback.fst _ _ ≫
          (arrowFunctors p q X).ι)) d) l)) z
    exact ⟨b, y, h, hy.2 ht⟩
  · obtain ⟨y', h', hy'⟩ := exists_isUnderlyingExtension hq h.colour h.algebra z
    exact hy'.1 (h.eq h' ▸ ht)

end ChainFactorization

end
