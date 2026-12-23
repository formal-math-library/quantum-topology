import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.FibreTransformations
import Canon.Bridge.Proofs.InfinityCat.SelfModule.WhiskerRight
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarTransports
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceReindex

/-!
# The fibres of the sheaves on constant tuples and on the bar tuples

At the identity of an object of `Δᵒᵖ` the action of the sheaves on a constant tuple is an
equivalence with the fibre over the object.  The sheaves on a tuple of the bar construction are
the product of those on the inner tuple of `S` and on the two outer stacks.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.deltaValue`, `FieldTheoryResults.SurfaceTFT.isEquivalence_deltaValue`
* `FieldTheoryResults.SurfaceTFT.isCategoricalEquivalence_splitEnds`
-/

universe v u w

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace InfinityCat

/-- The fibre of a base change is the fibre. -/
theorem isIso_fibreMapTo_of_isPullback {P E S T : SSet.{u}} {π : P ⟶ E} {π' : P ⟶ S} {q : E ⟶ T}
    {g : S ⟶ T} (sq : IsPullback π π' q g) {s : S _⦋0⦌} {t : T _⦋0⦌} (hst : g.app _ s = t) :
    IsIso (fibreMapTo π sq.w hst) := by
  have w : (fibre q t).ι ≫ q = SSet.const s ≫ g := by rw [fibre_ι_comp, SSet.const_comp, hst]
  refine ⟨⟨Subcomplex.lift (sq.lift (fibre q t).ι (SSet.const s) w)
    (range_le_fibre π' s _ (sq.lift_snd _ _ _)), ?_, ?_⟩⟩
  · refine (cancel_mono (fibre π' s).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, fibreMapTo_ι]
    · rw [Category.assoc, sq.lift_snd, SSet.comp_const, fibre_ι_comp]
  · refine (cancel_mono (fibre q t).ι).1 ?_
    rw [Category.assoc, fibreMapTo_ι, ← Category.assoc, Subcomplex.lift_ι, sq.lift_fst,
      Category.id_comp]

end InfinityCat

/-- A product over a sum of index sets is the product of the two products. -/
theorem SSet.isIso_sumSplit {ι ι' : Type} (B : ι ⊕ ι' → SSet.{u}) :
    IsIso (CartesianMonoidalCategory.lift (Pi.lift fun i => Pi.π B (.inl i))
      (Pi.lift fun i => Pi.π B (.inr i))) := by
  let Ψ : ((∏ᶜ fun i => B (.inl i)) ⊗ ∏ᶜ fun i => B (.inr i)) ⟶ ∏ᶜ B :=
    Pi.lift fun i => match i with
      | .inl i => fst _ _ ≫ Pi.π _ i
      | .inr i => snd _ _ ≫ Pi.π _ i
  refine ⟨⟨Ψ, Pi.hom_ext _ _ fun i => ?_, CartesianMonoidalCategory.hom_ext _ _
    (Pi.hom_ext _ _ fun i => ?_) (Pi.hom_ext _ _ fun i => ?_)⟩⟩
  · cases i <;> simp [Ψ]
  all_goals simp [Ψ]

/-- An equivalence with a product over three groups of indices, one group after another. -/
theorem SSet.IsCategoricalEquivalence_o.lift_sum {X : SSet.{u}} {κ ι ι' ι'' : Type}
    {A : κ → SSet.{u}} {f : ∀ c, X ⟶ A c} (h : IsCategoricalEquivalence_o (Pi.lift f))
    (e : ι ⊕ ι' ⊕ ι'' ≃ κ) {B : ι ⊕ ι' ⊕ ι'' → SSet.{u}} (w : ∀ i, A (e i) ≅ B i) :
    IsCategoricalEquivalence_o (CartesianMonoidalCategory.lift
      (Pi.lift fun i => f (e (.inl i)) ≫ (w (.inl i)).hom)
      (CartesianMonoidalCategory.lift
        (Pi.lift fun i => f (e (.inr (.inl i))) ≫ (w (.inr (.inl i))).hom)
        (Pi.lift fun i => f (e (.inr (.inr i))) ≫ (w (.inr (.inr i))).hom))) := by
  have h₁ := h.lift_reindex e w
  have := isIso_sumSplit B
  have := isIso_sumSplit fun i => B (.inr i)
  have h₂ := h₁.comp_isIso (lift (Pi.lift fun i => Pi.π B (.inl i))
      (Pi.lift fun i => Pi.π B (.inr i)) ≫ (∏ᶜ fun i => B (.inl i)) ◁
    lift (Pi.lift fun i => Pi.π (fun i => B (.inr i)) (.inl i))
      (Pi.lift fun i => Pi.π (fun i => B (.inr i)) (.inr i)))
  refine (congrArg IsCategoricalEquivalence_o ?_).mp h₂
  refine CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => ?_)
    (CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => ?_)
      (Pi.hom_ext _ _ fun i => ?_)) <;> simp

/-- A product of categorical equivalences is one. -/
theorem SSet.isCategoricalEquivalence_tensorHom {X X' Y Y' : SSet.{u}} [Quasicategory X]
    [Quasicategory X'] [Quasicategory Y] [Quasicategory Y'] {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsCategoricalEquivalence_o f) (hg : IsCategoricalEquivalence_o g) :
    IsCategoricalEquivalence_o (f ⊗ₘ g) := by
  have : Quasicategory (X ⊗ Y) := quasicategory_tensor
  have : Quasicategory (X' ⊗ Y) := quasicategory_tensor
  have : Quasicategory (X' ⊗ Y') := quasicategory_tensor
  rw [MonoidalCategory.tensorHom_def]
  exact (isCategoricalEquivalence_whiskerRight Y hf).comp
    (isCategoricalEquivalence_whiskerLeft X' hg)

/-- The value of an entrywise functor at a tuple is the product of its values at three tuples
whose positions are, with their entries, those of the tuple. -/
theorem InfinityCat.PointedTuple.IsEntrywise.isCategoricalEquivalence_split {C : Type u}
    [Category.{v} C] {F : PointedTuple C ⥤ SSet.{w}} (hF : IsEntrywise F)
    {T T₁ T₂ T₃ : PointedTuple C} (m₁ : T ⟶ T₁) (m₂ : T ⟶ T₂) (m₃ : T ⟶ T₃)
    (e : Fin T₁.index.card ⊕ Fin T₂.index.card ⊕ Fin T₃.index.card ≃ Fin T.index.card)
    (e₁ : ∀ j, T₁.obj j = T.obj (e (.inl j)))
    (e₂ : ∀ j, T₂.obj j = T.obj (e (.inr (.inl j))))
    (e₃ : ∀ j, T₃.obj j = T.obj (e (.inr (.inr j))))
    (h₁ : ∀ j, m₁ ≫ T₁.inert j = T.inert (e (.inl j)) ≫
      eqToHom (congrArg (fun W => (constant 1).obj (op W)) (e₁ j).symm))
    (h₂ : ∀ j, m₂ ≫ T₂.inert j = T.inert (e (.inr (.inl j))) ≫
      eqToHom (congrArg (fun W => (constant 1).obj (op W)) (e₂ j).symm))
    (h₃ : ∀ j, m₃ ≫ T₃.inert j = T.inert (e (.inr (.inr j))) ≫
      eqToHom (congrArg (fun W => (constant 1).obj (op W)) (e₃ j).symm)) :
    IsCategoricalEquivalence_o (CartesianMonoidalCategory.lift (F.map m₁)
      (CartesianMonoidalCategory.lift (F.map m₂) (F.map m₃))) := by
  have := fun X => hF.quasicategory X
  have q₁ := hF.components T₁
  have q₂ := hF.components T₂
  have q₃ := hF.components T₃
  have := q₁.2.1
  have := q₂.2.1
  have := q₃.2.1
  have := (hF.components T).2.1
  have : Quasicategory (F.obj T₂ ⊗ F.obj T₃) := quasicategory_tensor
  have : Quasicategory (F.obj T₁ ⊗ (F.obj T₂ ⊗ F.obj T₃)) := quasicategory_tensor
  have : Quasicategory ((∏ᶜ fun j => F.obj ((constant 1).obj (op (T₂.obj j)))) ⊗
      ∏ᶜ fun j => F.obj ((constant 1).obj (op (T₃.obj j)))) := quasicategory_tensor
  have hK := isCategoricalEquivalence_tensorHom
    ((isEquivalence_iff_isCategoricalEquivalence _).1 q₁)
    (isCategoricalEquivalence_tensorHom ((isEquivalence_iff_isCategoricalEquivalence _).1 q₂)
      ((isEquivalence_iff_isCategoricalEquivalence _).1 q₃))
  have eW : ∀ i, Sum.elim T₁.obj (Sum.elim T₂.obj T₃.obj) i = T.obj (e i) := by
    rintro (j | j | j)
    exacts [e₁ j, e₂ j, e₃ j]
  have h := IsCategoricalEquivalence_o.lift_sum
    ((isEquivalence_iff_isCategoricalEquivalence _).1 (hF.components T)) e
    fun i => F.mapIso (eqToIso (congrArg (fun W => (constant 1).obj (op W)) (eW i).symm))
  refine hK.of_comp ((congrArg IsCategoricalEquivalence_o ?_).mp h)
  refine Eq.trans ?_ (lift_map _ _ _ _).symm
  refine congrArg₂ CartesianMonoidalCategory.lift ?_
    ((congrArg₂ CartesianMonoidalCategory.lift ?_ ?_).trans (lift_map _ _ _ _).symm)
  · exact (congrArg Pi.lift (funext fun j => ((F.map_comp _ _).symm.trans
      (congrArg F.map (h₁ j).symm)).trans (F.map_comp _ _))).trans
        (comp_pi_lift _ _).symm
  · exact (congrArg Pi.lift (funext fun j => ((F.map_comp _ _).symm.trans
      (congrArg F.map (h₂ j).symm)).trans (F.map_comp _ _))).trans
        (comp_pi_lift _ _).symm
  · exact (congrArg Pi.lift (funext fun j => ((F.map_comp _ _).symm.trans
      (congrArg F.map (h₃ j).symm)).trans (F.map_comp _ _))).trans
        (comp_pi_lift _ _).symm

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The identity of an object, as a vertex of the maps out of it. -/
abbrev idVertex {C : Type u} [Category.{0} C] (a : C) : (nerve (Under a) : SSet.{u}) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 a))

/-- The action at the identity lies over the object. -/
theorem lift_idVertex_deltaAction_proj (Y : PerfectOver S) (a : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (lift (𝟙 _) (SSet.const (idVertex a)) ≫ deltaAction Y a) ≫
        associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y)) =
      SSet.const (nerveEquiv.symm a : (NDelta.{u + 1} 1) _⦋0⦌) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (deltaAction_proj Y a)).trans
    ((lift_snd_assoc _ _ _).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl)))))

/-- The sheaves on a constant tuple in the fibre over the object. -/
def deltaValue (Y : PerfectOver S) (a : (DeltaN.{u + 1} 1)ᵒᵖ) :
    deltaSheaves Y a ⟶
      (fibre (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y)))
        (nerveEquiv.symm a : (NDelta.{u + 1} 1) _⦋0⦌) : SSet.{u + 1}) :=
  Subcomplex.lift (lift (𝟙 _) (SSet.const (idVertex a)) ≫ deltaAction Y a)
    (range_le_fibre _ _ _ (lift_idVertex_deltaAction_proj Y a))

/-- The inclusion of the value. -/
theorem deltaValue_ι (Y : PerfectOver S) (a : (DeltaN.{u + 1} 1)ᵒᵖ) :
    deltaValue Y a ≫ (fibre _ _).ι = lift (𝟙 _) (SSet.const (idVertex a)) ≫ deltaAction Y a :=
  Subcomplex.lift_ι _ _

/-- The value in the sheaves is the sections at the identity of the positions. -/
theorem deltaValue_ι_fst (Y : PerfectOver S) (a : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (deltaValue Y a ≫ (fibre _ _).ι) ≫
        pullback.fst (qcProj ((PerfectOver.forget S).obj Y)) (NDelta.cut.{u + 1} 1) =
      lift (𝟙 _) (SSet.const (underVertex (𝟙 ((DeltaN.cut.{u + 1} 1).obj a)))) ≫
        constantSections ((simplicialPointsOver k).obj ((PerfectOver.forget S).obj Y))
          (simplicialModuleFamilyProj k) ((DeltaN.cut 1).obj a) := by
  refine ((congrArg (· ≫ _) (deltaValue_ι Y a)).trans (Category.assoc _ _ _)).trans
    ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_whiskerLeft _ _ _)).trans ?_)
  refine congrArg (fun v => lift (𝟙 _) v ≫ _)
    ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ ?_)))
  exact congrArg Under.mk ((DeltaN.cut.{u + 1} 1).map_id a)

/-- **The sheaves on a constant tuple are the fibre over the object.** -/
theorem isEquivalence_deltaValue (Y : PerfectOver S) (a : (DeltaN.{u + 1} 1)ᵒᵖ) :
    InfinityCat.IsEquivalence (deltaValue Y a) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := animatedAlgebras.quasicategory k
  let Z := (PerfectOver.forget S).obj Y
  let d := (DeltaN.cut.{u + 1} 1).obj a
  have hst : (NDelta.cut.{u + 1} 1).app (op ⦋0⦌)
      (nerveEquiv.symm a : (NDelta.{u + 1} 1) _⦋0⦌) = (nerveEquiv.symm d : NFin.{u + 1} _⦋0⦌) :=
          ComposableArrows.ext₀ rfl
  let R := fibreMapTo (pullback.fst (qcProj Z) (NDelta.cut.{u + 1} 1))
    (pullback.condition (f := qcProj Z) (g := NDelta.cut.{u + 1} 1)) hst
  have hR : IsIso R := isIso_fibreMapTo_of_isPullback (IsPullback.of_hasPullback _ _) hst
  have hc := (isDeltaMonoidal_qc Z).isCoCartesianFibration
  have : InnerFibration (associativeMonoidal (qcProj Z)) := hc.1
  have := quasicategory_fibre (associativeMonoidal (qcProj Z))
    (nerveEquiv.symm a : (NDelta.{u + 1} 1) _⦋0⦌)
  have : Quasicategory (fibre (pullback.snd (qcProj Z) (NDelta.cut.{u + 1} 1))
      (nerveEquiv.symm a : (NDelta.{u + 1} 1) _⦋0⦌) : SSet.{u + 1}) :=
    quasicategory_fibre (associativeMonoidal (qcProj Z))
      (nerveEquiv.symm a : (NDelta.{u + 1} 1) _⦋0⦌)
  let P := (simplicialPointsOver k).obj Z
  have e : deltaValue Y a ≫ R = constantValue P (simplicialModuleFamilyProj k) (𝟙 d) := by
    refine (cancel_mono (fibre (coCartesianSectionsProj (simplicialModuleFamilyProj k)
      (P.hom ▷ NFin.{u + 1})) (nerveEquiv.symm d : NFin.{u + 1} _⦋0⦌)).ι).1 ?_
    refine Eq.trans ?_ ((deltaValue_ι_fst Y a).trans (constantValue_ι P (𝟙 d)).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (deltaValue Y a ≫ ·)
      (fibreMapTo_ι _ _ _)).trans (Category.assoc _ _ _).symm)
  exact (isEquivalence_of_isIso R).of_comp_right
    (e ▸ isEquivalence_constantValue_id ((simplicialPointsOver k).obj Z) hq d)

/-! ### The sheaves on a bar tuple split -/

/-- A map whose position `i` alone goes to `j` and fixes the entry, followed by the inert map to
`j`, is the inert map to `i`. -/
theorem comp_inert_eq {T T' : PointedTuple (PerfectOver S)} (m : T ⟶ T') {i : Fin T.index.card}
    {j : Fin T'.index.card} (hi : ∀ i', m.index i' = some j ↔ i' = i) (e : T'.obj j = T.obj i)
    (hm : m.map i j ((hi i).2 rfl) = eqToHom e) :
    m ≫ T'.inert j = T.inert i ≫
      eqToHom (congrArg (fun W => (PointedTuple.constant 1).obj (op W)) e.symm) := by
  have key : ∀ {W W' : PerfectOver S} (eW : W = W') (i' : Fin 1),
      (eqToHom (congrArg (fun W => (PointedTuple.constant 1).obj (op W)) eW) :
        (PointedTuple.constant 1).obj (op W) ⟶ _).index i' = some (0 : Fin 1) ∧
      ∀ (j' : Fin 1) h, (eqToHom (congrArg (fun W => (PointedTuple.constant 1).obj (op W)) eW) :
        (PointedTuple.constant 1).obj (op W) ⟶ _).map i' j' h = eqToHom eW.symm := by
    rintro W _ rfl i'
    exact ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _), fun j' h => rfl⟩
  refine Hom.ext' (funext fun i' => ?_) fun i' j' h h' => ?_
  · change (m.index i').bind (T'.inert j).index = ((T.inert i).index i').bind _
    by_cases hi' : i' = i
    · subst hi'
      refine (congrArg (Option.bind · _) ((hi i').2 rfl)).trans ?_
      refine Eq.trans ?_ (congrArg (Option.bind · _) (if_pos rfl)).symm
      exact (show (T'.inert j).index j = some (0 : Fin 1) from if_pos rfl).trans
        (key e.symm (0 : Fin 1)).1.symm
    · refine Eq.trans ?_ (congrArg (Option.bind · _) (if_neg hi')).symm
      cases hl : m.index i' with
      | none => rfl
      | some l => exact if_neg fun hlj => hi' ((hi i').1 (hl.trans (congrArg some hlj)))
  · obtain ⟨l, hl, hl'⟩ := Option.bind_eq_some_iff.1 (show (m.index i').bind _ = some j' from h)
    obtain rfl : l = j := by
      by_contra hne
      exact Option.some_ne_none _ (hl'.symm.trans (if_neg hne))
    obtain rfl : i' = i := (hi i').1 hl
    have h₁ : (T.inert i').index i' = some (0 : Fin 1) := if_pos rfl
    refine (Hom.comp_map m (T'.inert l) hl hl' h).trans ?_
    refine Eq.trans ?_ (Hom.comp_map (T.inert i') _ h₁ (by
      exact (key e.symm (0 : Fin 1)).1.trans
        (congrArg some (Subsingleton.elim (α := Fin 1) _ _))) h').symm
    refine (congrArg (_ ≫ ·) hm).trans
      (Eq.trans ?_ (congrArg (· ≫ _) ((key e.symm (0 : Fin 1)).2 j' _)).symm)
    exact (eqToHom_trans (X := T'.obj l) rfl e).trans (eqToHom_trans (X := T'.obj l) e rfl).symm

variable (hS : IsPerfectQC S) {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B) (n : ℕ)

/-- The object of `Δᵒᵖ` of an interval. -/
abbrev intervalObj : (DeltaN.{u + 1} 1)ᵒᵖ :=
  op (DeltaN.of fun _ => ⦋n⦌)

/-- A map onto consecutive vertices of the bar construction has the cells between them. -/
theorem cut_map_barNum_eq_some_iff {X : (DeltaN.{u + 1} 1)ᵒᵖ} {Z : DeltaN.{u + 1} 1}
    (g : Z ⟶ DeltaN.of (DeltaN.barTarget X.unop)) (v : Fin (Z.shape 0).len →
      Fin ((X.unop.shape 0).len + 2))
    (h₀ : ∀ j, (g 0).toOrderHom j.castSucc = (v j).castSucc)
    (h₁ : ∀ j, (g 0).toOrderHom j.succ = (v j).succ) (c : Fin (barCells X).card)
    (d : Fin ((DeltaN.cut 1).obj (op Z)).card) :
    (DeltaN.cut 1).map g.op c = some d ↔
      c = DeltaN.barNum X.unop (v ((DeltaN.cellEquiv Z.shape).symm d 0)) := by
  obtain ⟨c, rfl⟩ := (DeltaN.barNum X.unop).surjective c
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv Z.shape).surjective d
  refine (DeltaN.cut_map_eq_some_iff g (fun _ => c) d).trans ?_
  have hd : v ((DeltaN.cellEquiv Z.shape).symm (DeltaN.cellEquiv Z.shape d) 0) = v (d 0) :=
    congrArg (fun e => v (e 0)) ((DeltaN.cellEquiv Z.shape).symm_apply_apply d)
  refine ⟨fun h => ?_, fun h k => ?_⟩
  · have h' := h 0
    rw [h₀, h₁] at h'
    exact congrArg (DeltaN.barNum X.unop) ((le_antisymm (Fin.succ_le_succ_iff.1 h'.2)
      (Fin.castSucc_le_castSucc_iff.1 h'.1)).trans hd.symm)
  · obtain rfl := Subsingleton.elim k 0
    obtain rfl := ((DeltaN.barNum X.unop).injective h).trans hd
    exact ⟨(h₀ _).le, (h₁ _).ge⟩

/-- The map from the first interval to an interval with a further first vertex. -/
abbrev firstStep : DeltaN.addMarkedFirst.op.obj (intervalObj.{u} n) ⟶
    op (DeltaN.of fun _ : Fin 1 => ⦋1⦌) :=
  (DeltaN.ofHom.{u + 1} (SimplexCategory.mkOfSucc (0 : Fin (n + 1)))).op

/-- The map from the last interval to an interval with a further last vertex. -/
abbrev lastStep : DeltaN.addMarked.op.obj (intervalObj.{u} n) ⟶
    op (DeltaN.of fun _ : Fin 1 => ⦋1⦌) :=
  (DeltaN.ofHom.{u + 1} (SimplexCategory.mkOfSucc (Fin.last n))).op

/-- The inner entries sit at the inner positions. -/
theorem innerCells_eq_some_iff (c : Fin (barCells (intervalObj.{u} n)).card)
    (d : Fin ((DeltaN.cut 1).obj (intervalObj.{u} n)).card) :
    innerCells (intervalObj.{u} n) c = some d ↔ c = DeltaN.barNum (intervalObj.{u} n).unop
      ((DeltaN.cellEquiv fun _ => ⦋n⦌).symm d 0).succ.castSucc := by
  let g := DeltaN.skipMarkedFirst.app (intervalObj.{u} n).unop ≫
    DeltaN.skipMarked.app (DeltaN.addMarkedFirst.obj (intervalObj.{u} n).unop) ≫
      barIncl (intervalObj.{u} n).unop
  have e : innerCells (intervalObj.{u} n) = (DeltaN.cut 1).map g.op :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((DeltaN.cut 1).map_comp _ _).symm).trans
      ((DeltaN.cut 1).map_comp _ _).symm)
  refine (iff_of_eq (congrArg (· = some d) (congrFun e c))).trans ?_
  refine cut_map_barNum_eq_some_iff g (fun j => j.succ.castSucc) (fun j => ?_) (fun j => ?_) c d
  · change (Fin.last _).succAbove ((0 : Fin (n + 2)).succAbove j.castSucc) = _
    rw [Fin.succAbove_zero, Fin.succAbove_last, Fin.succ_castSucc]
  · change (Fin.last _).succAbove ((0 : Fin (n + 2)).succAbove j.succ) = _
    rw [Fin.succAbove_zero, Fin.succAbove_last, Fin.succ_castSucc]

/-- The first entry sits at the first position. -/
theorem firstStep_eq_some_iff (c : Fin (barCells (intervalObj.{u} n)).card)
    (d : Fin ((DeltaN.cut.{u + 1} 1).obj (op (DeltaN.of fun _ : Fin 1 => ⦋1⦌))).card) :
    (firstCells (intervalObj.{u} n) ≫ (DeltaN.cut 1).map (firstStep.{u} n)) c = some d ↔
      c = endCell (intervalObj.{u} n) 0 := by
  let g := DeltaN.ofHom (SimplexCategory.mkOfSucc (0 : Fin (n + 1))) ≫
    DeltaN.skipMarked.app (DeltaN.addMarkedFirst.obj (intervalObj.{u} n).unop) ≫
      barIncl (intervalObj.{u} n).unop
  have e : firstCells (intervalObj.{u} n) ≫ (DeltaN.cut 1).map (firstStep.{u} n) =
      (DeltaN.cut 1).map g.op :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((DeltaN.cut 1).map_comp _ _).symm).trans
      ((DeltaN.cut 1).map_comp _ _).symm)
  refine (iff_of_eq (congrArg (· = some d) (congrFun e c))).trans ?_
  refine cut_map_barNum_eq_some_iff g (fun _ => 0) (fun j => ?_) (fun j => ?_) c d
  · change Fin 1 at j
    obtain rfl := Subsingleton.elim j 0
    rfl
  · change Fin 1 at j
    obtain rfl := Subsingleton.elim j 0
    rfl

/-- The last entry sits at the last position. -/
theorem lastStep_eq_some_iff (c : Fin (barCells (intervalObj.{u} n)).card)
    (d : Fin ((DeltaN.cut.{u + 1} 1).obj (op (DeltaN.of fun _ : Fin 1 => ⦋1⦌))).card) :
    (lastCells (intervalObj.{u} n) ≫ (DeltaN.cut 1).map (lastStep.{u} n)) c = some d ↔
      c = endCell (intervalObj.{u} n) 1 := by
  let g := DeltaN.ofHom (SimplexCategory.mkOfSucc (Fin.last n)) ≫
    DeltaN.addMarked.map (DeltaN.skipMarkedFirst.app (intervalObj.{u} n).unop) ≫
      barIncl (intervalObj.{u} n).unop
  have e : lastCells (intervalObj.{u} n) ≫ (DeltaN.cut 1).map (lastStep.{u} n) =
      (DeltaN.cut 1).map g.op :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((DeltaN.cut 1).map_comp _ _).symm).trans
      ((DeltaN.cut 1).map_comp _ _).symm)
  refine (iff_of_eq (congrArg (· = some d) (congrFun e c))).trans ?_
  refine cut_map_barNum_eq_some_iff g (fun _ => Fin.last _) (fun j => ?_) (fun j => ?_) c d
  · change Fin 1 at j
    obtain rfl := Subsingleton.elim j 0
    exact SimplexCategory.addTop_map_apply_castSucc
      (SimplexCategory.δ (0 : Fin (n + 2))) (Fin.last n)
  · change Fin 1 at j
    obtain rfl := Subsingleton.elim j 0
    exact SimplexCategory.addTop_map_apply_last _

/-- The map to the first stack. -/
abbrev toFirst : barSource hS φA φB (intervalObj.{u} n) ⟶
    (constantAt A).obj ((DeltaN.cut 1).obj (op (DeltaN.of fun _ : Fin 1 => ⦋1⦌))) :=
  mA hS φA φB (intervalObj.{u} n) ≫ (constantAt A).map ((DeltaN.cut 1).map (firstStep.{u} n))

/-- The map to the last stack. -/
abbrev toLast : barSource hS φA φB (intervalObj.{u} n) ⟶
    (constantAt B).obj ((DeltaN.cut 1).obj (op (DeltaN.of fun _ : Fin 1 => ⦋1⦌))) :=
  mB hS φA φB (intervalObj.{u} n) ≫ (constantAt B).map ((DeltaN.cut 1).map (lastStep.{u} n))

/-- The map to the first stack fixes it. -/
theorem toFirst_map (j) (h : (toFirst hS φA φB n).index (endCell (intervalObj.{u} n) 0) = some j) :
    (toFirst hS φA φB n).map _ j h = eqToHom (barSource_obj_zero hS φA φB _).symm := by
  obtain ⟨l, hl, hl'⟩ := Option.bind_eq_some_iff.1 h
  refine (Hom.comp_map (mA hS φA φB (intervalObj.{u} n))
    ((constantAt A).map ((DeltaN.cut 1).map (firstStep.{u} n))) hl hl' h).trans ?_
  refine (Category.id_comp _).trans ?_
  exact (barHom_map_zero hS φA φB (firstCells (intervalObj.{u} n)) (fun _ => 𝟙 A)
    (fun h => absurd (firstCells_endCell_one _) h) l hl).trans (Category.id_comp _)

/-- The map to the last stack fixes it. -/
theorem toLast_map (j) (h : (toLast hS φA φB n).index (endCell (intervalObj.{u} n) 1) = some j) :
    (toLast hS φA φB n).map _ j h = eqToHom (barSource_obj_one hS φA φB _).symm := by
  obtain ⟨l, hl, hl'⟩ := Option.bind_eq_some_iff.1 h
  refine (Hom.comp_map (mB hS φA φB (intervalObj.{u} n))
    ((constantAt B).map ((DeltaN.cut 1).map (lastStep.{u} n))) hl hl' h).trans ?_
  refine (Category.id_comp _).trans ?_
  exact (barHom_map_one hS φA φB (lastCells (intervalObj.{u} n))
    (fun h => absurd (lastCells_endCell_zero _) h) (fun _ => 𝟙 B) l hl).trans
      (Category.id_comp _)

/-- Maps back to a base entry are the equalities. -/
theorem mS_map (i j) (h : (mS hS φA φB (intervalObj.{u} n)).index i = some j)
    (e : ((constantAt (basePoint hS)).obj ((DeltaN.cut 1).obj (intervalObj.{u} n))).obj j =
      (barSource hS φA φB (intervalObj.{u} n)).obj i) :
    (mS hS φA φB (intervalObj.{u} n)).map i j h = eqToHom e :=
  (cancel_mono (eqToHom e.symm)).1 ((isTerminalBasePoint hS).hom_ext _ _)

/-- **The sheaves on a bar tuple are the product of those on its three parts.** -/
theorem isCategoricalEquivalence_splitEnds :
    IsCategoricalEquivalence_o (CartesianMonoidalCategory.lift
      ((sheaves S).map (mS hS φA φB (intervalObj.{u} n)))
      (CartesianMonoidalCategory.lift ((sheaves S).map (toFirst hS φA φB n))
        ((sheaves S).map (toLast hS φA φB n)))) := by
  let X := intervalObj.{u} n
  let T := barSource hS φA φB X
  let a₁ := (DeltaN.cut.{u + 1} 1).obj (op (DeltaN.of fun _ : Fin 1 => ⦋1⦌))
  let TS := (constantAt (basePoint hS)).obj ((DeltaN.cut 1).obj X)
  let TA := (constantAt A).obj a₁
  let TB := (constantAt B).obj a₁
  have hE := isEntrywise_sheaves (S := S)
  let F := sheaves S
  have := fun Y => hE.quasicategory Y
  let pos : Fin TS.index.card ⊕ Fin TA.index.card ⊕ Fin TB.index.card → Fin T.index.card :=
    Sum.elim
      (fun j => DeltaN.barNum X.unop ((DeltaN.cellEquiv fun _ => ⦋n⦌).symm j 0).succ.castSucc)
      (Sum.elim (fun _ => endCell X 0) fun _ => endCell X 1)
  have hone : Subsingleton (Fin a₁.card) :=
    (Equiv.subsingleton_congr (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋1⦌))).1
      ⟨fun x y => funext fun k => Subsingleton.elim (α := Fin 1) (x k) (y k)⟩
  have hpos : Function.Bijective pos := by
    refine ⟨?_, fun c => ?_⟩
    · rintro (j | j | j) (j' | j' | j') h
      · refine congrArg Sum.inl ((DeltaN.cellEquiv fun _ => ⦋n⦌).symm.injective
          (funext fun k => ?_))
        obtain rfl := Subsingleton.elim k 0
        exact Fin.succ_injective _ (Fin.castSucc_injective _ ((DeltaN.barNum X.unop).injective h))
      · exact absurd ((DeltaN.barNum X.unop).injective h)
          (by simp [Fin.ext_iff, Fin.val_succ])
      · refine absurd ((DeltaN.barNum X.unop).injective h) ?_
        rw [if_neg (by decide)]
        exact (Fin.castSucc_lt_last _).ne
      · exact absurd ((DeltaN.barNum X.unop).injective h)
          (by simp [Fin.ext_iff, Fin.val_succ])
      · exact congrArg (Sum.inr ∘ Sum.inl) (hone.elim j j')
      · exact absurd h (endCell_zero_ne_one X)
      · refine absurd ((DeltaN.barNum X.unop).injective h).symm ?_
        rw [if_neg (by decide)]
        exact (Fin.castSucc_lt_last _).ne
      · exact absurd h.symm (endCell_zero_ne_one X)
      · exact congrArg (Sum.inr ∘ Sum.inr) (hone.elim j j')
    · obtain ⟨c, rfl⟩ := (DeltaN.barNum X.unop).surjective c
      let j₁ : Fin a₁.card := DeltaN.cellEquiv (fun _ : Fin 1 => ⦋1⦌) fun _ => (0 : Fin 1)
      induction c using Fin.lastCases with
      | last => exact ⟨.inr (.inr j₁), rfl⟩
      | cast c =>
        induction c using Fin.cases with
        | zero => exact ⟨.inr (.inl j₁), rfl⟩
        | succ c =>
          refine ⟨.inl (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋n⦌) fun _ => c), ?_⟩
          exact congrArg (DeltaN.barNum X.unop) ((congrArg
            (fun w : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => (w 0).succ.castSucc)
            ((DeltaN.cellEquiv fun _ : Fin 1 => ⦋n⦌).symm_apply_apply fun _ => c)))
  let e := Equiv.ofBijective pos hpos
  have eS : ∀ j, TS.obj j = T.obj (e (.inl j)) := fun j =>
    (barTuples_obj_middle hS φA φB ((DeltaN.changeUniverse 1).obj X)
      (fun h => absurd ((DeltaN.barNum X.unop).injective h)
        (by rw [← Fin.succ_castSucc]; exact Fin.succ_ne_zero _))
      fun h => (Fin.castSucc_lt_last _).ne ((DeltaN.barNum X.unop).injective h)).symm
  have eA : ∀ j, TA.obj j = T.obj (e (.inr (.inl j))) := fun _ =>
    (barSource_obj_zero hS φA φB X).symm
  have eB : ∀ j, TB.obj j = T.obj (e (.inr (.inr j))) := fun _ =>
    (barSource_obj_one hS φA φB X).symm
  exact hE.isCategoricalEquivalence_split (mS hS φA φB X) (toFirst hS φA φB n)
    (toLast hS φA φB n) e eS eA eB
    (fun j => comp_inert_eq (mS hS φA φB X) (fun c => innerCells_eq_some_iff.{u} n c j) (eS j)
      (mS_map hS φA φB n _ _ _ _))
    (fun j => comp_inert_eq (toFirst hS φA φB n) (fun c => firstStep_eq_some_iff.{u} n c j) (eA j)
      (toFirst_map hS φA φB n j _))
    fun j => comp_inert_eq (toLast hS φA φB n) (fun c => lastStep_eq_some_iff.{u} n c j) (eB j)
      (toLast_map hS φA φB n j _)

end FieldTheoryResults.SurfaceTFT

end
