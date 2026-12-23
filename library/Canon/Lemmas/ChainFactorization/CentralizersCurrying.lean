/-
Self-actions of an algebra as actions in the functors on the arrows out of an object.
-/
import Canon.Lemmas.ChainFactorization.Powers.Currying
import Canon.Lemmas.ChainFactorization.SmashInert
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.FinalOverZero
import Canon.Lemmas.InfinityCat.InertDegenerate
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.InertModules
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedModules
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallRestriction

/-!
# Self-actions by currying

An object `Z` that acts on an algebra `A` at an object `X` of an ∞-operad is a functor of two
variables, in the operad of left modules and in the arrows out of `X`.  By currying it is an action
on one object of a symmetric monoidal ∞-category, that of the functors on the arrows out of `X` that
send inert edges to inert edges; the acting functors are those that are carried along by all
arrows.

## Main definitions and results

* `ChainFactorization.arrowFunctors`, with `arrowFunctors.carried`.
* `ChainFactorization.exists_smallActions_iff`: self-actions are such actions, and the final ones
  correspond.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- An isomorphism between simplicial subsets that matches two sets of vertices keeps and reflects
final objects of the full parts on these. -/
theorem exists_isHomTerminal_full_iff {B D : SSet.{u}} {Y Y' : B.Subcomplex} {X X' : D.Subcomplex}
    (φ : (Y : SSet.{u}) ⟶ (X : SSet.{u})) [IsIso φ] {P : Set (B _⦋0⦌)} {R : Set (D _⦋0⦌)}
    (hY : Y' = Y ⊓ InfinityCat.fullSubcomplex B P) (hX : X' = X ⊓ InfinityCat.fullSubcomplex D R)
    (h : ∀ y : (Y : SSet.{u}) _⦋0⦌, y.1 ∈ P ↔ (φ.app _ y).1 ∈ R) (x' : (X' : SSet.{u}) _⦋0⦌) :
    ∃ (y : (Y : SSet.{u}) _⦋0⦌) (y' : (Y' : SSet.{u}) _⦋0⦌), y.1 = y'.1 ∧ (φ.app _ y).1 = x'.1 ∧
      (IsHomTerminal (X' : SSet.{u}) x' ↔ IsHomTerminal (Y' : SSet.{u}) y') := by
  subst hY hX
  let Y' := Y ⊓ InfinityCat.fullSubcomplex B P
  let X' := X ⊓ InfinityCat.fullSubcomplex D R
  let iY : (Y' : SSet.{u}) ⟶ Y := Subcomplex.homOfLE inf_le_left
  let iX : (X' : SSet.{u}) ⟶ X := Subcomplex.homOfLE inf_le_left
  have inv_app (z : (X : SSet.{u}) _⦋0⦌) : φ.app _ ((inv φ).app _ z) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id φ) _) _
  let θ : (Y' : SSet.{u}) ⟶ (X' : SSet.{u}) := Subcomplex.lift (iY ≫ φ ≫ X.ι)
    (le_inf (by
      rintro d _ ⟨z, rfl⟩
      exact (φ.app _ (iY.app _ z)).2)
      (range_le_fullSubcomplex _ fun z => (h _).1 ((vertex_mem_fullSubcomplex_iff _).1 z.2.2)))
  let θ' : (X' : SSet.{u}) ⟶ (Y' : SSet.{u}) := Subcomplex.lift (iX ≫ inv φ ≫ Y.ι)
    (le_inf (by
      rintro d _ ⟨z, rfl⟩
      exact ((inv φ).app _ (iX.app _ z)).2)
      (range_le_fullSubcomplex _ fun z => (h _).2 (Set.mem_of_eq_of_mem
        (congrArg Subtype.val (inv_app (iX.app _ z)))
          ((vertex_mem_fullSubcomplex_iff _).1 z.2.2))))
  have hθ : θ ≫ iX = iY ≫ φ := by
    rw [← cancel_mono X.ι]
    rfl
  have hθ' : θ' ≫ iY = iX ≫ inv φ := by
    rw [← cancel_mono Y.ι]
    rfl
  let I : (X' : SSet.{u}) ≅ (Y' : SSet.{u}) := ⟨θ', θ, by
    rw [← cancel_mono iX, Category.assoc, hθ, ← Category.assoc, hθ', Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp], by
    rw [← cancel_mono iY, Category.assoc, hθ', ← Category.assoc, hθ, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]⟩
  exact ⟨(inv φ).app _ (iX.app _ x'), θ'.app _ x', rfl, congrArg Subtype.val (inv_app _),
    (isHomTerminal_iff_of_iso I x').symm⟩

section Sections

variable {A W W' V S : SSet.{u}} {q : V ⟶ S} {v : W ⟶ S} {v' : W' ⟶ S}
    {P : (W ⟶ V) → Prop} {P' : (W' ⟶ V) → Prop} {m : A ⟶ W} {m' : A ⟶ W'} {B B' : A ⟶ V}

/-- Relative sections with two properties. -/
theorem relativeSections_and (R : (W ⟶ V) → Prop) :
    relativeSections q v (fun g => P g ∧ R g) m B = relativeSections q v P m B ⊓
      InfinityCat.fullSubcomplex _ {x | R ((homVertexEquiv W V).symm x)} :=
  le_antisymm (le_inf (inf_le_inf_right _ (inf_le_inf_left _ fun _ _ hx w => (hx w).1))
      (inf_le_left.trans (inf_le_right.trans fun _ _ hx w => (hx w).2)))
    fun _ _ hx => ⟨⟨hx.1.1.1, fun w => ⟨hx.1.1.2 w, hx.2 w⟩⟩, hx.1.2⟩

/-- Restriction along an isomorphism of domains keeps and reflects final relative sections. -/
theorem exists_isHomTerminal_restrict_iff
    (k : W' ≅ W) (hv : k.hom ≫ v = v') (hm : m' ≫ k.hom = m) (hB : B = B')
    (hP : ∀ g : W ⟶ V, g ≫ q = v → (P g ↔ P' (k.hom ≫ g)))
    (z : (relativeSections q v' P' m' B' : SSet.{u}) _⦋0⦌) :
    ∃ x : (relativeSections q v P m B : SSet.{u}) _⦋0⦌,
      (homVertexEquiv _ V).symm x.1 = k.inv ≫ (homVertexEquiv _ V).symm z.1 ∧
        (IsHomTerminal _ x ↔ IsHomTerminal _ z) := by
  subst hB
  have hv' : k.inv ≫ v' = v := by rw [← hv, k.inv_hom_id_assoc]
  have hm' : m ≫ k.inv = m' := by rw [← hm, Category.assoc, k.hom_inv_id, Category.comp_id]
  have hP' : ∀ g : W' ⟶ V, g ≫ q = v' → (P' g ↔ P (k.inv ≫ g)) := fun g hg => by
    have := hP (k.inv ≫ g) (by rw [Category.assoc, hg, hv'])
    rw [k.hom_inv_id_assoc] at this
    exact this.symm
  let ψ : (relativeSections q v' P' m' B : SSet.{u}) ⟶ (relativeSections q v P m B : SSet.{u}) :=
    restrictSections k.inv hv' (𝟙 A) (by rw [hm', Category.id_comp]) (Category.id_comp _)
      fun g hg => (hP' g hg).1
  have hψ : (homVertexEquiv _ V).symm (ψ.app _ z).1 = k.inv ≫ (homVertexEquiv _ V).symm z.1 :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Subcomplex.ι _) (ψ.app _ z)).trans
      ((lift_restrictSections _ _ _ _ _ _ z).trans (congrArg (k.inv ≫ ·)
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Subcomplex.ι _) z).symm))
  refine ⟨ψ.app _ z, hψ, fun hx => ?_, fun hz => ?_⟩
  · obtain ⟨y, e, t⟩ := exists_isHomTerminal_restrict (P := P) (P' := P') k hv hm hP _ hx
    have : y = z := Subtype.ext ((homVertexEquiv _ V).symm.injective (e.trans (by
      rw [hψ, k.hom_inv_id_assoc])))
    exact this ▸ t
  · obtain ⟨y, e, t⟩ := exists_isHomTerminal_restrict (P := P') (P' := P) k.symm hv' hm' hP' z hz
    have : y = ψ.app _ z := Subtype.ext ((homVertexEquiv _ V).symm.injective (e.trans hψ.symm))
    exact this ▸ t

end Sections

end FieldTheoryResults.DefectTriple

namespace ChainFactorization

open FieldTheoryResults.DefectTriple

variable {O V : SSet.{u}} (p : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (A : O ⟶ V) (X : O _⦋0⦌)

/-- The edges between arrows out of `X` that lie over inert edges. -/
abbrev inertArrows : Set ((altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)) _⦋1⦌) :=
  {l | IsInertEdgeOver p ((altSlice.forget _).app _ l)}

/-- The symmetric monoidal ∞-category of the functors on the arrows out of `X`, with values in
`q : V ⟶ N(Fin_*)`, that lie over `p` and send inert edges to inert edges, with the pointwise tensor
product. -/
abbrev arrowFunctors : (powers q (smashPairing
    (altSlice.forget (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ p))).Subcomplex :=
  markedPowers q (smashPairing (altSlice.forget _ ≫ p)) (inertArrows p X)

/-- Its map to the nerve of pointed finite sets. -/
abbrev arrowFunctors.proj : (arrowFunctors p q X : SSet.{u}) ⟶ NFin.{u} :=
  markedPowers.proj q _ _

/-- The functors that are carried along by all arrows: they send all edges to coCartesian edges, so
that they are given by their value at the identity of `X`. -/
def arrowFunctors.carried : Set ((arrowFunctors p q X : SSet.{u}) _⦋0⦌) :=
  {x | x.1 ∈ markedVertices q (smashPairing (altSlice.forget _ ≫ p)) Set.univ}

variable {p q A X}

/-- The functors on the arrows out of an object form a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_arrowFunctors [Quasicategory O] (hq : IsSymmetricMonoidal q) :
    IsSymmetricMonoidal (arrowFunctors.proj p q X) :=
  isSymmetricMonoidal_markedPowers hq (isPartitionFamily_braiding_smashProj _)

/-- The functors that are carried along by all arrows are closed under tensor products. -/
theorem isPushforwardClosed_carried (hq : IsCoCartesianFibration q) :
    IsPushforwardClosed (arrowFunctors.proj p q X) (arrowFunctors.carried p q X) :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  fun e he hx => isPushforwardClosed_markedVertices (M := Set.univ) hq e.1
    (isCoCartesianEdge_of_fullSubfamily (isCoCartesianFibration_powers hq)
      (isPushforwardClosed_markedVertices hq) he) hx

/-- Families of no functors are carried along by all arrows. -/
theorem mem_carried_of_pt_zero (hq : IsSymmetricMonoidal q)
    {x : (arrowFunctors p q X : SSet.{u}) _⦋0⦌}
    (hx : (arrowFunctors.proj p q X).app _ x = NFin.pt 0) : x ∈ arrowFunctors.carried p q X := by
  intro e _
  let L := altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)
  let β := smashPairing (altSlice.forget (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ p)
  have hβ (o : L _⦋0⦌) : β.app (op ⦋0⦌) (o, NFin.pt 0) = NFin.pt 0 :=
    ComposableArrows.ext₀ (ULift.ext _ _ (Nat.zero_mul _))
  refine hq.isCoCartesianEdge_of_target_zero ?_
  refine (congrArg (q.app _) (δ_naturality_apply (powers.eval q β) 0 _).symm).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (powers.eval_comp q β) _) _).trans ?_
  refine Eq.trans ?_ (hβ (L.δ 0 e))
  refine congrArg (β.app (op ⦋0⦌)) (Prod.ext rfl ?_)
  exact (congrArg ((powers.proj q β).app _) (δ_comp_σ_self_apply (i := 0) x.1)).trans hx

/-- An algebra is an object of the functors on the arrows out of any object. -/
theorem exists_arrowFunctors_vertex (hA : IsOperadMap p q A) (X : O _⦋0⦌) :
    ∃ b : (arrowFunctors p q X : SSet.{u}) _⦋0⦌, (arrowFunctors.proj p q X).app _ b = NFin.pt 1 ∧
      lift (𝟙 _) (SSet.const b.1) ≫ powers.eval q _ = altSlice.forget _ ≫ A := by
  have h : lift (𝟙 _) (SSet.const (NFin.pt.{u} 1)) ≫
      smashPairing (altSlice.forget (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ p) =
        altSlice.forget _ ≫ p := by
    ext d l
    let α : ComposableArrows FinPtd.{u} d.unop.len :=
      (altSlice.forget (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ p).app d l
    show Functor.prod' ((Functor.const _).obj (FinPtd.of.{u} 1)) α ⋙ FinPtd.smash = α
    exact CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (one_mul (α.obj i).card))
      fun i j h => FinPtd.smash_map_one (α.map h)
  exact exists_markedPowers_vertex (NFin.pt 1) _ (by rw [Category.assoc, hA.1, h])
    fun e he => (hA.2 _ he).2

/-- **Self-actions are actions in the functors on the arrows.** -/
theorem exists_smallActions_iff [Quasicategory O] (hq : IsCoCartesianFibration q)
    (b : (arrowFunctors p q X : SSet.{u}) _⦋0⦌)
    (hb : (arrowFunctors.proj p q X).app _ b = NFin.pt 1)
    (hbA : lift (𝟙 _) (SSet.const b.1) ≫ powers.eval q _ = altSlice.forget _ ≫ A)
    (z : (selfActions p q A X : SSet.{u}) _⦋0⦌) :
    ∃ y : (smallActions (arrowFunctors.proj p q X) (arrowFunctors.carried p q X) b :
        SSet.{u}) _⦋0⦌,
      (altSlice _) ◁ ((homVertexEquiv _ _).symm y.1 ≫ (arrowFunctors p q X).ι) ≫ powers.eval q _ =
          (β_ _ _).hom ≫ smallToPointed ▷ _ ≫ (homVertexEquiv _ V).symm z.1 ∧
        (IsHomTerminal _ y ↔ IsHomTerminal (selfActions p q A X : SSet.{u}) z) := by
  let L := altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)
  let β := smashPairing (altSlice.forget (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ p)
  let N : Set ((nerve SmallFamily.{u}) _⦋1⦌) := {e | IsCoCartesianEdge moduleEnvelope
    ((smallInclusion.{u} ≫ nerveMap splitInclusion).app _ e)}
  obtain ⟨φ, hφ, hφiso⟩ := exists_currying_isIso (c := smallEnvelope.{u}) (β := β) (N := N)
    (M := inertArrows p X) hq
    (fun x => by
      show IsCoCartesianEdge moduleEnvelope _
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ (p := moduleEnvelope.{u}) (innerFibration_nerveMap _) _)
    (fun o => by
      show IsInertEdgeOver p _
      rw [σ_naturality_apply]
      exact isInertEdgeOver_σ_zero p _)
    (nerveEquiv.symm smallModule.{u}) b (hb.trans (ComposableArrows.ext₀ rfl))
  let k : (pointedModules.{u} : SSet.{u}) ⊗ L ≅ nerve SmallFamily.{u} ⊗ L :=
    whiskerRightIso pointedIsoSmall L
  let R : (nerve SmallFamily.{u} ⊗ L ⟶ V) → Prop := fun g =>
    ∀ x : SmallFamily.{u}, IsAlgebraFamily x.obj → ∀ l : L _⦋1⦌,
      IsCoCartesianEdge q (g.app _ ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm x), l))
  let P : (nerve SmallFamily.{u} ⊗ L ⟶ V) → Prop := fun g =>
    ∀ e ∈ N, ∀ e' ∈ inertArrows p X, IsCoCartesianEdge q (g.app _ (e, e'))
  have hv : k.hom ≫ curriedBase β smallEnvelope.{u} =
      smashProj (pointedModules.ι ≫ moduleOperad.proj) (altSlice.forget _ ≫ p) := by
    rw [curriedBase_smashPairing]
    rfl
  have hm : lift (SSet.const pointedModules.module) (𝟙 L) ≫ k.hom =
      lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 L) :=
    (lift_whiskerRight _ _ _).trans (congrArg (lift · (𝟙 L)) ((const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl))))
  let P' : ((pointedModules.{u} : SSet.{u}) ⊗ L ⟶ V) → Prop := fun g =>
    (∀ e l, IsInertEdgeOver moduleOperad.proj e.1 →
        IsInertEdgeOver p ((altSlice.forget _).app _ l) →
          IsInertEdgeOver q (g.app _ (e, l))) ∧
      ∀ w : (pointedModules.{u} : SSet.{u}) _⦋0⦌, (nerveEquiv w.1.1).points.2 = ∅ → ∀ l,
        IsCoCartesianEdge q (g.app _ ((pointedModules : SSet.{u}).σ 0 w, l))
  have hP : ∀ g : nerve SmallFamily.{u} ⊗ L ⟶ V, g ≫ q = curriedBase β smallEnvelope.{u} →
      ((P g ∧ R g) ↔ P' (k.hom ≫ g)) := fun g hg => by
    refine and_congr ⟨fun h e l he hl => ?_, fun h e he l hl => ?_⟩
      ⟨fun h w hw l => ?_, fun h x hx l => ?_⟩
    · have hkg : (k.hom ≫ g) ≫ q = smashProj (pointedModules.ι ≫ moduleOperad.proj)
          (altSlice.forget _ ≫ p) := by rw [Category.assoc, hg, hv]
      refine ⟨(congrArg (fun f => NFin.IsInertEdge (f.app (op ⦋1⦌) (e, l))) hkg).mpr
        (isInertEdge_smashProj _ _ he.1 hl.1), ?_⟩
      exact h (pointedToSmall.app _ e) ((isInertEdgeOver_moduleOperad_iff e.1).1 he) l hl
    · exact (h (smallToPointed.app _ e) l ((isInertEdgeOver_moduleOperad_iff _).2 he) hl).2
    · exact (congrArg (fun v => IsCoCartesianEdge q (g.app _ ((nerve SmallFamily.{u}).σ 0 v, l)))
        (nerveEquiv.symm_apply_apply _)).mp (h (nerveEquiv (pointedToSmall.app _ w))
          (fun i hi => (hw ▸ hi : i ∈ (∅ : Set _))) l)
    · exact h (smallToPointed.app _ (nerveEquiv.symm x)) (Set.eq_empty_of_forall_notMem hx) l
  obtain ⟨x, hx, hxz⟩ := exists_isHomTerminal_restrict_iff (P := fun g => P g ∧ R g) (P' := P')
    k hv hm hbA hP z
  let q' := arrowFunctors.proj p q X
  let P₂ : (nerve SmallFamily.{u} ⟶ (arrowFunctors p q X : SSet.{u})) → Prop := fun g =>
    ∀ e ∈ N, IsCoCartesianEdge q' (g.app _ e)
  let R₂ : (nerve SmallFamily.{u} ⟶ (arrowFunctors p q X : SSet.{u})) → Prop := fun g =>
    ∀ x : SmallFamily.{u}, IsAlgebraFamily x.obj →
      g.app (op ⦋0⦌) (nerveEquiv.symm x) ∈ arrowFunctors.carried p q X
  have hval (y) : (homVertexEquiv _ V).symm (φ.app (op ⦋0⦌) y).1 = (β_ _ _).hom ≫
      L ◁ ((homVertexEquiv _ _).symm y.1 ≫ (arrowFunctors p q X).ι) ≫ powers.eval q β := by
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Subcomplex.ι _) _).trans ?_
    have e : lift (𝟙 _) (SSet.const (φ.app _ y)) ≫ uncurry (Subcomplex.ι _) =
        lift (𝟙 _) (SSet.const y) ≫ uncurry (φ ≫ Subcomplex.ι _) := by
      rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
    rw [e]
    have e' := homVertexEquiv_symm_app_eq_lift_comp_uncurry (Subcomplex.ι _) y
    refine (congrArg (lift (𝟙 _) (SSet.const y) ≫ ·) hφ).trans ?_
    refine Eq.trans ?_ (congrArg (fun g => (β_ _ _).hom ≫ L ◁ (g ≫ (arrowFunctors p q X).ι) ≫
      powers.eval q β) e').symm
    ext d t
    rfl
  have hiff (y) : R₂ ((homVertexEquiv _ _).symm y.1) ↔
      R ((homVertexEquiv _ V).symm (φ.app (op ⦋0⦌) y).1) := by
    rw [hval]
    refine forall₂_congr fun x _ => ?_
    have e (l : L _⦋1⦌) := congrArg (fun w => IsCoCartesianEdge q ((powers.eval q β).app _ (l, w)))
      (σ_naturality_apply ((homVertexEquiv _ _).symm y.1 ≫ (arrowFunctors p q X).ι) 0
        (nerveEquiv.symm x))
    exact ⟨fun h l => (e l).mpr (h l trivial), fun h l _ => (e l).mp (h l)⟩
  obtain ⟨y, y', hy, hyx, hyt⟩ := exists_isHomTerminal_full_iff φ
    (relativeSections_and (P := P₂) R₂) (relativeSections_and (P := P) R) hiff x
  refine ⟨y', ?_, hyt.symm.trans hxz⟩
  have e := (hval y).symm.trans ((congrArg (homVertexEquiv _ V).symm hyx).trans hx)
  rw [← hy]
  exact (SymmetricCategory.symmetry_assoc _ _ _).symm.trans (congrArg ((β_ _ _).hom ≫ ·) e)

end ChainFactorization

end
