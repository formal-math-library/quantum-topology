import Canon.CobordismSingularities.Evaluation
import Canon.Lemmas.CobordismSingularities.LoopFibres
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Canon.Lemmas.HigherCat.HoPullbackPi

/-!
# Consequences of the definitions of pairs and of evaluation at cones

* Without labels of the greatest codimension a pair is a functor on the shorter datum.
* The link is the empty bordism exactly when all its strata are empty.
* Into a target with discrete levels a pair is a functor `Z₀` and, for each label, a cell with
  trivial looped boundary and start whose target is the value of `Z₀` at the link; when all the
  links are empty these cells are the closed `(k + 1)`-morphisms.

## Main results

* `CobordismSingularities.PairsFacts.isIso_fst`.
* `CobordismSingularities.PairsFacts.map_zero_linkObject_iff`.
* `CobordismSingularities.PairsFacts.pairs_hom_ext`, `exists_pair_iff`,
  `map_zero_linkValue`, `map_zero_target_pairArrow`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat
open CobordismSingularities.LoopFibres (generator not_looped_id not_outOfUnit_id)

noncomputable section

namespace CobordismSingularities.PairsFacts

variable {n k : ℕ} (X : SingularityDatum n (k + 1))
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-! ### Without labels and with one label -/

/-- Without labels of the greatest codimension a pair is a functor on the shorter datum. -/
theorem isIso_fst [IsEmpty (X.Label (Fin.last (k + 1)))] :
    IsIso (hoPullback.fst _ _ : X.pairs C ⟶ (symmMonoidalFun X.below.bord C).core) :=
  ⟨hoPullback.mk (𝟙 _) (Pi.lift isEmptyElim) (pathSpace.pi isEmptyElim)
      (Limits.Pi.hom_ext _ _ isEmptyElim) (Limits.Pi.hom_ext _ _ isEmptyElim),
    hoPullback.hom_ext (by simp) (Limits.Pi.hom_ext _ _ isEmptyElim)
      (pathSpace.pi_hom_ext isEmptyElim),
    hoPullback.mk_fst _ _ _ _ _⟩

/-! ### Empty links -/

/-- The zero morphism of `⟨1⟩`. -/
abbrev zeroHom : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ) :=
  SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0

/-- The link is the empty bordism exactly when all its strata are empty. -/
theorem map_zero_linkObject_iff (x : X.Label (Fin.last (k + 1))) :
    ((X.below.bord.map zeroHom).app (op (morphismIndex n k))).app _ (X.linkObject x) =
        X.linkObject x ↔ ∀ j, X.link (Fin.last k) x j = ∅ := by
  constructor
  · intro h j
    have hj : (linkGraph k k '' X.link (Fin.last k) x j : Set _) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz => ?_
      have := (Set.ext_iff.1 (congrArg (fun p => p.1.2 j (0 : Fin 1)) h) z).2 hz
      obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 this
      obtain ⟨e, -⟩ := Set.mem_iUnion.1 hβ
      exact Nat.succ_ne_zero _ (congrArg Fin.val e).symm
    exact Set.image_eq_empty.1 hj
  · intro h
    refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
    ext z
    refine iff_of_false (fun hz => ?_) fun hz => ?_
    · obtain ⟨β', hβ⟩ := Set.mem_iUnion.1 hz
      obtain ⟨e, -⟩ := Set.mem_iUnion.1 hβ
      exact Nat.succ_ne_zero _ (congrArg Fin.val e).symm
    · obtain ⟨w, hw, -⟩ := hz
      exact (Set.ext_iff.1 (h j) w).1 hw

/-! ### Homotopy fibre products of families over constant paths -/

section Family

variable {ι : Type} {A K : SSet.{0}} {Y Z : ι → SSet.{0}} {f : ∀ i, A ⟶ Z i} {g : ∀ i, Y i ⟶ Z i}

/-- Over factors with only constant paths the square of a family commutes. -/
theorem family_condition (hZ : ∀ i, HasConstantPaths (Z i)) (i : ι) :
    hoPullback.fst (Pi.lift f) (Limits.Pi.map g) ≫ f i =
      (hoPullback.snd (Pi.lift f) (Limits.Pi.map g) ≫ Pi.π Y i) ≫ g i := by
  have hP : HasConstantPaths (∏ᶜ Z) := fun K Φ => Limits.Pi.hom_ext _ _ fun i => by
    simpa only [Category.assoc] using hZ i K (Φ ≫ Pi.π Z i)
  have h := congrArg (· ≫ Pi.π Z i)
    (hP.hoPullback_condition (f := Pi.lift f) (g := Limits.Pi.map g))
  simp only [Category.assoc, Pi.lift_π, Limits.Pi.map_π] at h
  rw [Category.assoc]
  exact h

/-- Over factors with only constant paths a point is given by its components. -/
theorem family_hom_ext (hZ : ∀ i, HasConstantPaths (Z i))
    {φ ψ : K ⟶ hoPullback (Pi.lift f) (Limits.Pi.map g)}
    (h₁ : φ ≫ hoPullback.fst _ _ = ψ ≫ hoPullback.fst _ _)
    (h₂ : ∀ i, (φ ≫ hoPullback.snd _ _) ≫ Pi.π Y i = (ψ ≫ hoPullback.snd _ _) ≫ Pi.π Y i) :
    φ = ψ := by
  refine hoPullback.hom_ext h₁ (Limits.Pi.hom_ext _ _ h₂) (pathSpace.pi_hom_ext fun i => ?_)
  have hp : ∀ p : K ⟶ pathSpace (Z i), p = (p ≫ pathSpace.ev _ 0) ≫ pathSpace.const _ :=
    fun p => by rw [Category.assoc, (hZ i).ev_comp_const, Category.comp_id]
  rw [hp (_ ≫ _), hp ((ψ ≫ _) ≫ _)]
  simp only [Category.assoc, pathSpace.map_ev_assoc]
  rw [← hoPullback.condition₀_assoc, reassoc_of% h₁]

/-- Compatible components give a point, with constant paths. -/
theorem exists_family_lift (a : K ⟶ A) (b : ∀ i, K ⟶ Y i) (h : ∀ i, a ≫ f i = b i ≫ g i) :
    ∃ φ : K ⟶ hoPullback (Pi.lift f) (Limits.Pi.map g), φ ≫ hoPullback.fst _ _ = a ∧
      ∀ i, (φ ≫ hoPullback.snd _ _) ≫ Pi.π Y i = b i := by
  have w : a ≫ Pi.lift f = Pi.lift b ≫ Limits.Pi.map g :=
    Limits.Pi.hom_ext _ _ fun i => by simp [h i]
  exact ⟨hoPullback.lift w, hoPullback.lift_fst w,
    fun i => by rw [hoPullback.lift_snd, Pi.lift_π]⟩

end Family

/-! ### Targets with discrete levels -/

/-- The levels of a `Γ`-object are discrete, with sets `V`. -/
abbrev HasLevels (V : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ → Type) : Prop :=
  ∀ d, (Functor.uncurry.obj C).obj d = discrete.obj (V d)

/-- The value at the cell of the coherent maps out of a pointed cell. -/
abbrev cellValue {c : Fin n → SimplexCategory} (B : UnitPart c) (hB : ¬ B.Mem (𝟙 c)) :
    coherentNat (pointedCellDiagram B) (Functor.uncurry.obj C) ⟶
      (C.obj (1 : ℕ)).obj (op c) :=
  coherentNat.evalAt (G := Functor.uncurry.obj C) (((1 : ℕ), op c) : SegalGamma × _)
    (generator B hB)

/-- The value at the cell of a closed `k`-morphism. -/
abbrev objectValue : loopObjects X.coneDirection C ⟶
    (C.obj (1 : ℕ)).obj (op (morphismIndex n k)) :=
  cellValue C _ (not_looped_id X.coneDirection)

/-- The value at the cell of an arrow out of the unit. -/
abbrev arrowValue : loopUnitArrows X.coneDirection C ⟶
    (C.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1))) :=
  cellValue C _ (not_outOfUnit_id X.coneDirection)

/-- Every vertex of a pointed cell is an image of its generator. -/
theorem exists_map_generator {c : Fin n → SimplexCategory} (B : UnitPart c) (hB : ¬ B.Mem (𝟙 c))
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((pointedCellDiagram.{0} B).obj d) _⦋0⦌) :
    ∃ g : (((1 : ℕ), op c) : SegalGamma × _) ⟶ d,
      ((pointedCellDiagram B).map g).app _ (generator B hB) = x := by
  obtain ⟨⟨⟨φ, j⟩, hj⟩⟩ := x
  refine ⟨Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => j) φ.op, ?_⟩
  refine ULift.ext _ _ (Subtype.ext (Prod.ext (Category.comp_id φ) ?_))
  classical
  show (if B.Mem (φ ≫ 𝟙 c) then 0 else j) = j
  split
  next h => exact (hj ((Category.comp_id φ) ▸ h)).symm
  next h => rfl

variable {C} {V : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ → Type}

/-- The levels have only constant paths. -/
theorem hasConstantPaths_levels (hV : HasLevels C V)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((Functor.uncurry.obj C).obj d) :=
  (hV d).symm ▸ hasConstantPaths_discrete _

/-- Into discrete levels a coherent map out of a pointed cell is its value at the cell. -/
theorem mono_cellValue (hV : HasLevels C V) {c : Fin n → SimplexCategory} (B : UnitPart c)
    (hB : ¬ B.Mem (𝟙 c)) : Mono (cellValue C B hB) := by
  have : ∀ Δ, Mono ((cellValue C B hB).app Δ) := fun Δ => (mono_iff_injective _).2 fun φ ψ h => by
    refine Subtype.ext (CoherentFamily.ext_of_evalAt_of_eq_discrete hV φ.2 ψ.2 fun d x => ?_)
    obtain ⟨g, rfl⟩ := exists_map_generator B hB d x
    rw [φ.2.evalAt_map g (hasConstantPaths_levels hV d),
      ψ.2.evalAt_map g (hasConstantPaths_levels hV d)]
    exact congrArg (· ≫ _) (SSet.yonedaEquiv.injective h)
  exact NatTrans.mono_of_mono_app _

/-- A cell with trivial boundary on the part is the value of a map out of the pointed cell. -/
theorem exists_cellValue {c : Fin n → SimplexCategory} (B : UnitPart c) (hB : ¬ B.Mem (𝟙 c))
    (f : ((C.obj (1 : ℕ)).obj (op c)) _⦋0⦌) (hf : B.IsTrivialOn f) :
    ∃ v, (cellValue C B hB).app _ v = f := by
  refine ⟨coherentNat.ofNatTrans (B.cellNat f hf), (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_⟩
  show ((C.obj (1 : ℕ)).obj (op c)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    (((C.map (SegalGamma.ofFun (m := 1) fun _ => (1 : Fin 2))).app (op c)).app _
      (((C.obj (1 : ℕ)).map (𝟙 c).op).app _ f)) = f
  have h1 : SegalGamma.ofFun (m := 1) (fun _ => (1 : Fin 2)) = 𝟙 _ :=
    SegalGamma.hom_ext fun t => by fin_cases t <;> rfl
  rw [h1, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, C.map_id,
    op_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- The values have trivial boundary on the part. -/
theorem isTrivialOn_cellValue (hV : HasLevels C V) {c : Fin n → SimplexCategory} (B : UnitPart c)
    (hB : ¬ B.Mem (𝟙 c)) (v : coherentNat (pointedCellDiagram B) (Functor.uncurry.obj C) _⦋0⦌) :
    B.IsTrivialOn ((cellValue C B hB).app _ v) := by
  intro l φ hφ
  let G := Functor.uncurry.obj C
  let g : (((1 : ℕ), op c) : SegalGamma × _) ⟶ ((1 : ℕ), op l) := Prod.mkHom (𝟙 _) φ.op
  let g₀ : (((1 : ℕ), op c) : SegalGamma × _) ⟶ ((1 : ℕ), op l) := Prod.mkHom zeroHom φ.op
  have e : ((pointedCellDiagram B).map g₀).app _ (generator B hB) =
      ((pointedCellDiagram B).map g).app _ (generator B hB) := by
    classical
    refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_))
    have h : B.Mem (φ ≫ 𝟙 c) := (Category.comp_id φ).symm ▸ hφ
    exact (if_pos h).trans (if_pos h).symm
  have hP := hasConstantPaths_levels hV (((1 : ℕ), op l) : SegalGamma × _)
  have h₁ := congrArg (fun t => t.app (op ⦋0⦌) v)
    (coherentNat.evalAt_map (G := G) g hP (generator B hB))
  have h₂ := congrArg (fun t => t.app (op ⦋0⦌) v)
    (coherentNat.evalAt_map (G := G) g₀ hP (generator B hB))
  rw [e] at h₂
  have hG : G.map g = (C.obj (1 : ℕ)).map φ.op := by
    show (C.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _ = _
    rw [C.map_id]
    exact Category.id_comp _
  have hG₀ : G.map g₀ = (C.obj (1 : ℕ)).map φ.op ≫ (C.map zeroHom).app (op l) :=
    ((C.map zeroHom).naturality φ.op).symm
  rw [hG] at h₁
  rw [hG₀] at h₂
  exact h₂.symm.trans h₁

/-- The spaces of coherent maps out of pointed cells have only constant paths. -/
theorem hasConstantPaths_cell (hV : HasLevels C V) {c : Fin n → SimplexCategory} (B : UnitPart c)
    (hB : ¬ B.Mem (𝟙 c)) :
    HasConstantPaths (coherentNat (pointedCellDiagram B) (Functor.uncurry.obj C)) := fun K Φ => by
  have := mono_cellValue hV B hB
  rw [← cancel_mono (cellValue C B hB), Category.assoc, Category.assoc]
  exact hasConstantPaths_levels hV (((1 : ℕ), op c) : SegalGamma × _) K (Φ ≫ cellValue C B hB)

/-- Into discrete levels the target of an arrow has as value the target of its value. -/
theorem loopTarget_cellValue (hV : HasLevels C V) (i : Fin n) :
    loopTarget i C ≫ cellValue C _ (not_looped_id i) =
      cellValue C _ (not_outOfUnit_id i) ≫ (C.obj (1 : ℕ)).map (targetHom i).op := by
  refine (coherentNat.precomp_evalAt _ _ _).trans ?_
  let g : (((1 : ℕ), op (morphismIndex n (i.val + 1))) : SegalGamma × _) ⟶
      ((1 : ℕ), op (morphismIndex n i.val)) := Prod.mkHom (𝟙 _) (targetHom i).op
  have hG : (Functor.uncurry.obj C).map g = (C.obj (1 : ℕ)).map (targetHom i).op := by
    show (C.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _ = _
    rw [C.map_id]
    exact Category.id_comp _
  have key := coherentNat.evalAt_map (G := Functor.uncurry.obj C) g (hasConstantPaths_levels hV _)
    (generator (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))) (not_outOfUnit_id i))
  rw [hG] at key
  refine (congrArg _ ?_).trans key
  classical
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine (if_neg ?_).symm
    intro h
    refine not_looped_id i ((outOfUnit_comp_targetHom i (𝟙 _)).1 ?_)
    have h' : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).Mem
        (targetHom i ≫ 𝟙 (morphismIndex n (i.val + 1))) := h
    rw [Category.comp_id] at h'
    rwa [Category.id_comp]

/-- Into discrete levels, at the direction of the cones of `X`, the target of an arrow has as value
the target of its value. -/
theorem loopTarget_objectValue (hV : HasLevels C V) :
    loopTarget X.coneDirection C ≫ objectValue X C =
      arrowValue X C ≫ (C.obj (1 : ℕ)).map (targetHom X.coneDirection).op :=
  loopTarget_cellValue hV X.coneDirection

/-- The arrow of a pair at a label. -/
abbrev pairArrow (x : X.Label (Fin.last (k + 1))) :
    X.pairs C ⟶ loopUnitArrows X.coneDirection C :=
  hoPullback.snd _ _ ≫ Pi.π (fun _ => loopUnitArrows X.coneDirection C) x

/-- The values of functors at a link. -/
abbrev linkValue (x : X.Label (Fin.last (k + 1))) :
    (symmMonoidalFun X.below.bord C).core ⟶ (C.obj (1 : ℕ)).obj (op (morphismIndex n k)) :=
  loopObjectsEval X.coneDirection (X.linkObject x) (X.isTrivialOn_linkObject x) C ≫
    objectValue X C

/-- Into discrete levels the objects of the looping have only constant paths. -/
theorem hasConstantPaths_loopObjects (hV : HasLevels C V) :
    HasConstantPaths (loopObjects X.coneDirection C) :=
  hasConstantPaths_cell hV _ (not_looped_id X.coneDirection)

/-- The values at the cells of closed morphisms and of arrows determine them. -/
theorem mono_values (hV : HasLevels C V) : Mono (objectValue X C) ∧ Mono (arrowValue X C) :=
  ⟨mono_cellValue hV _ (not_looped_id X.coneDirection),
    mono_cellValue hV _ (not_outOfUnit_id X.coneDirection)⟩

/-- **A pair into a discrete target is its functor and the cells of its arrows.** -/
theorem pairs_hom_ext (hV : HasLevels C V) {K : SSet.{0}} {φ ψ : K ⟶ X.pairs C}
    (h₁ : φ ≫ hoPullback.fst _ _ = ψ ≫ hoPullback.fst _ _)
    (h₂ : ∀ x, (φ ≫ pairArrow X x) ≫ arrowValue X C = (ψ ≫ pairArrow X x) ≫ arrowValue X C) :
    φ = ψ := by
  have := (mono_values X hV).2
  exact family_hom_ext (fun _ => hasConstantPaths_loopObjects X hV) h₁ fun x =>
    (Category.assoc _ _ _).trans (((cancel_mono (arrowValue X C)).1 (h₂ x)).trans
      (Category.assoc _ _ _).symm)

/-- **Into a discrete target the pairs over a functor are the families of cells out of the unit
whose targets are its values at the links.** -/
theorem exists_pair_iff (hV : HasLevels C V) (Z₀ : (symmMonoidalFun X.below.bord C).core _⦋0⦌)
    (f : X.Label (Fin.last (k + 1)) → ((C.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1)))) _⦋0⦌) :
    (∃ p : (X.pairs C) _⦋0⦌, (hoPullback.fst _ _ : X.pairs C ⟶ _).app _ p = Z₀ ∧
        ∀ x, (arrowValue X C).app _ ((pairArrow X x).app _ p) = f x) ↔
      ∀ x, (UnitPart.outOfUnit X.coneDirection (morphismIndex n (k + 1))).IsTrivialOn (f x) ∧
        ((C.obj (1 : ℕ)).map (targetHom X.coneDirection).op).app _ (f x) =
          (linkValue X x).app _ Z₀ := by
  have hc := fun _ : X.Label (Fin.last (k + 1)) => hasConstantPaths_loopObjects X hV
  have hT := fun v => ConcreteCategory.congr_hom
    (NatTrans.congr_app (loopTarget_objectValue X hV) (op ⦋0⦌)) v
  constructor
  · rintro ⟨p, rfl, hp⟩ x
    rw [← hp x]
    refine ⟨isTrivialOn_cellValue hV _ (not_outOfUnit_id X.coneDirection) _, (hT _).symm.trans ?_⟩
    exact congrArg ((objectValue X C).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (family_condition hc x) (op ⦋0⦌)) p).symm
  · intro h
    choose η hη using fun x => exists_cellValue (C := C) _ (not_outOfUnit_id X.coneDirection)
      (f x) (h x).1
    have := (mono_values X hV).1
    have hinj := (mono_iff_injective _).1
      (inferInstance : Mono ((objectValue X C).app (op ⦋0⦌)))
    have hx : ∀ x, (loopObjectsEval X.coneDirection (X.linkObject x)
        (X.isTrivialOn_linkObject x) C).app _ Z₀ = (loopTarget X.coneDirection C).app _ (η x) :=
      fun x => hinj ((h x).2.symm.trans ((congrArg _ (hη x).symm).trans (hT (η x)).symm))
    obtain ⟨φ, hφ₁, hφ₂⟩ := exists_family_lift
      (f := fun x => loopObjectsEval X.coneDirection (X.linkObject x)
        (X.isTrivialOn_linkObject x) C)
      (g := fun _ => loopTarget X.coneDirection C) (SSet.yonedaEquiv.symm Z₀)
      (fun x => SSet.yonedaEquiv.symm (η x)) fun x => SSet.yonedaEquiv.injective
        ((SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans
          ((hx x).trans ((congrArg _ (Equiv.apply_symm_apply _ _).symm).trans
            (SSet.yonedaEquiv_comp _ _).symm))))
    refine ⟨SSet.yonedaEquiv φ, ?_, fun x => ?_⟩
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv hφ₁).trans (Equiv.apply_symm_apply _ _))
    · refine (congrArg _ ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).symm.trans (hφ₂ x))).trans (Equiv.apply_symm_apply _ _)))).trans ?_
      exact hη x

/-- At an empty link every functor into discrete levels has the unit as value. -/
theorem map_zero_linkValue (hV : HasLevels C V) (x : X.Label (Fin.last (k + 1)))
    (hE : ∀ j, X.link (Fin.last k) x j = ∅) :
    linkValue X x ≫ (C.map zeroHom).app (op (morphismIndex n k)) = linkValue (C := C) X x := by
  let i := X.coneDirection
  let B := UnitPart.looped i.val (morphismIndex n i.val)
  let Φ := lift (B.cellNat (A := X.below.bord) (X.linkObject x) (X.isTrivialOn_linkObject x))
    (toPointCell _)
  let d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (morphismIndex n i.val))
  let z : d ⟶ d := Prod.mkHom zeroHom (𝟙 _)
  let u := generator B (not_looped_id i)
  have e : linkValue (C := C) X x = coherentNat.evalAt d ((Φ.app d).app _ u) :=
    coherentNat.precomp_evalAt _ _ _
  have hG : (Functor.uncurry.obj C).map z = (C.map zeroHom).app (op (morphismIndex n i.val)) := by
    show _ ≫ (C.obj (1 : ℕ)).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hfix : (Φ.app d).app _ (((pointedCellDiagram B).map z).app _ u) = (Φ.app d).app _ u := by
    classical
    refine Prod.ext ?_ rfl
    show ((X.below.bord.obj (1 : ℕ)).obj _).map _
        (((X.below.bord.map (SegalGamma.ofFun (m := 1) fun _ => _)).app _).app _
          (((X.below.bord.obj (1 : ℕ)).map (𝟙 _ ≫ 𝟙 _).op).app _ (X.linkObject x))) =
      ((X.below.bord.obj (1 : ℕ)).obj _).map _
        (((X.below.bord.map (SegalGamma.ofFun (m := 1) fun _ => (1 : Fin 2))).app _).app _
          (((X.below.bord.obj (1 : ℕ)).map (𝟙 _).op).app _ (X.linkObject x)))
    have h0 : (SegalGamma.ofFun (m := 1) fun _ =>
        if B.Mem (𝟙 (morphismIndex n i.val) ≫ 𝟙 (morphismIndex n i.val)) then (0 : Fin 2)
        else zeroHom.hom.toFun 1) = zeroHom :=
      congrArg (fun t => SegalGamma.ofFun (m := 1) (m' := 1) t) (funext fun _ => ite_self _)
    have h1 : SegalGamma.ofFun (m := 1) (fun _ => (1 : Fin 2)) = 𝟙 _ :=
      SegalGamma.hom_ext fun t => by fin_cases t <;> rfl
    erw [h0, h1, X.below.bord.map_id, Category.id_comp, op_id, CategoryTheory.Functor.map_id]
    exact congrArg _ ((map_zero_linkObject_iff X x).2 hE)
  have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.naturality z) (op ⦋0⦌)) u
  rw [e]
  refine (congrArg (coherentNat.evalAt d _ ≫ ·) hG.symm).trans ?_
  refine (coherentNat.evalAt_map (G := Functor.uncurry.obj C) z (hasConstantPaths_levels hV d)
    ((Φ.app d).app _ u)).symm.trans (congrArg _ ?_)
  exact hnat.symm.trans hfix

/-- **At an empty link the arrow of a pair into a discrete target goes from the unit to the
unit.** -/
theorem map_zero_target_pairArrow (hV : HasLevels C V) (x : X.Label (Fin.last (k + 1)))
    (hE : ∀ j, X.link (Fin.last k) x j = ∅) (p : (X.pairs C) _⦋0⦌) :
    ((C.map zeroHom).app (op (morphismIndex n k))).app _
        (((C.obj (1 : ℕ)).map (targetHom X.coneDirection).op).app _
          ((arrowValue X C).app _ ((pairArrow X x).app _ p))) =
      ((C.obj (1 : ℕ)).map (targetHom X.coneDirection).op).app _
        ((arrowValue X C).app _ ((pairArrow X x).app _ p)) := by
  obtain ⟨-, ht⟩ := (exists_pair_iff X hV _ _).1 ⟨p, rfl, fun _ => rfl⟩ x
  rw [ht]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (map_zero_linkValue X hV x hE) (op ⦋0⦌)) _

end CobordismSingularities.PairsFacts
