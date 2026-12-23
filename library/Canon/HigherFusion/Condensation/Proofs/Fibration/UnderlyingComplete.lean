import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.FibrewiseComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectivelyFibrantLines
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Product

/-!
# The underlying fold space of a complete uple space is complete

Let an injectively fibrant multi-simplicial space be a complete Segal space in each direction,
with zeros in the later entries. Making it constant above one direction keeps this property: above
that direction a line is the fibre product of the line given, a finite power of it and a constant
one, and below it nothing changes. So its underlying fold Segal space is a complete one.

## Main results

* `HigherFusion.Condensation.isCompleteNFoldSegalSpace_of_isUnderlyingNFold`
* `HigherFusion.Condensation.exists_underlying_complete`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

/-- A finite product of discretely fibrant complete Segal spaces is one. -/
theorem isCompleteSegalSpace_pi : ∀ {N : ℕ} {F : Fin N → SimplicialSpace.{u}},
    (∀ b, (F b).IsDiscretelyFibrant) → (∀ b, (F b).IsCompleteSegalSpace) →
      (∏ᶜ F).IsDiscretelyFibrant ∧ (∏ᶜ F).IsCompleteSegalSpace := by
  intro N
  have hp : SimplicialSpace.IsCompleteSegalSpace (SimplicialSpace.point.{u}) := by
    have := SimplicialSpace.isDiscretelyFibrant_point.{u}
    exact isCompleteSegalSpace_const _ inferInstance
  induction N with
  | zero =>
    intro F _ _
    have e : SimplicialSpace.point ≅ ∏ᶜ F := SimplicialSpace.isTerminalPoint.uniqueUpToIso
      (IsTerminal.ofUniqueHom (fun _ => Pi.lift fun b => b.elim0)
        fun _ _ => Pi.hom_ext _ _ fun b => b.elim0)
    refine ⟨fun K L c hc => ?_, hp.of_levelwise (F := e.hom)
      (fun a => IsWeakEquivalence.of_isIso (e.app a).hom)
      (SimplicialSpace.kanComplex_pi_obj fun b => b.elim0)⟩
    exact SimplicialSpace.IsDiscreteFibration.isDiscretelyFibrant
      (F := e.inv) (.of_isInjectiveFibration fun _ _ _ _ _ => inferInstance)
      SimplicialSpace.isDiscretelyFibrant_point c hc
  | succ N ih =>
    intro F hF hc
    obtain ⟨hR, cR⟩ := ih (F := fun b => F b.castSucc) (fun b => hF _) fun b => hc _
    let t := SimplicialSpace.isTerminalPoint.from (F (Fin.last N))
    have sq : IsPullback (Pi.π F (Fin.last N)) (Pi.lift fun b : Fin N => Pi.π F b.castSucc)
        t (SimplicialSpace.isTerminalPoint.from _) :=
      .of_isLimit' ⟨SimplicialSpace.isTerminalPoint.hom_ext _ _⟩ (PullbackCone.IsLimit.mk _
        (fun s => Pi.lift (Fin.lastCases s.fst fun b => s.snd ≫ Pi.π _ b))
        (fun s => by rw [Pi.lift_π, Fin.lastCases_last])
        (fun s => Pi.hom_ext _ _ fun b => by
          rw [Category.assoc, Pi.lift_π, Pi.lift_π, Fin.lastCases_castSucc])
        fun s m h₁ h₂ => Pi.hom_ext _ _ fun b => by
          induction b using Fin.lastCases with
          | last => rw [Pi.lift_π, Fin.lastCases_last, h₁]
          | cast b => rw [Pi.lift_π, Fin.lastCases_castSucc, ← h₂, Category.assoc, Pi.lift_π])
    have ht := (hF (Fin.last N)).isDiscreteFibration_toPoint
    exact ⟨(ht.of_isPullback sq).isDiscretelyFibrant hR,
      SimplicialSpace.IsCompleteSegalSpace.of_isPullback sq ht hR
        SimplicialSpace.isDiscretelyFibrant_point (hc _) cR hp⟩

variable {n : ℕ}

/-- A line on which the index is fixed is a complete Segal space. -/
theorem isCompleteSegalSpace_fixed {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ w, SSet.KanComplex (F.obj w)) (c : MultiSimplex n) :
    SimplicialSpace.IsCompleteSegalSpace (((Functor.const SimplexCategory).obj c).op ⋙ F) := by
  let e : (Functor.const SimplexCategoryᵒᵖ).obj (F.obj (op c)) ≅
      ((Functor.const SimplexCategory).obj c).op ⋙ F :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id _).trans ((F.map_id (op c)).symm.trans (Category.id_comp _).symm)
  exact (isCompleteSegalSpace_const _ (hF (op c))).of_levelwise (F := e.hom)
    (fun a => IsWeakEquivalence.of_isIso (e.app a).hom) fun _ => hF _

/-- An injective fibration restricts to one in each direction. -/
theorem isInjectiveFibration_direction {X Y : MultiSimplicialSpace.{u} n} {p : X ⟶ Y}
    (hp : IsInjectiveFibration p) (i : Fin n) (k : MultiSimplex n) :
    IsInjectiveFibration (X := X.direction i k) (Y := Y.direction i k)
      (Functor.whiskerLeft (directionFunctor i k).op p) := fun _ _ c hc hw => by
  have := hc
  exact ((alongDirectionAdjunction i k).hasLiftingProperty_iff c p).1
    (hp _ (mono_alongDirection_map c) (isLevelwiseWeakEquivalence_alongDirection_map hw))

/-- Two universal maps into one diagram, each from a diagram of the class over which the other is
universal, have equivalent sources. -/
theorem exists_levelwise_of_universal {J : Type} [SmallCategory J] {U U' X : J ⥤ SSet.{u}}
    {η : U ⟶ X} {η' : U' ⟶ X} (hX : IsInjectivelyFibrant X) (hU : IsInjectivelyFibrant U)
    (hU' : IsInjectivelyFibrant U') (h₁ : IsWeakEquivalence (mapSpace.postcomp U η))
    (h₂ : IsWeakEquivalence (mapSpace.postcomp U' η))
    (h₁' : IsWeakEquivalence (mapSpace.postcomp U η'))
    (h₂' : IsWeakEquivalence (mapSpace.postcomp U' η')) :
    ∃ g : U' ⟶ U, IsLevelwiseWeakEquivalence g := by
  obtain ⟨c, hg⟩ := h₂.bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom η'))
  obtain ⟨g', rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective g'
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hg
  obtain ⟨H, h₀, h₁H⟩ := mapSpace.exists_homotopy_of_π₀_eq hX hg
  have key : ∀ V, IsWeakEquivalence (mapSpace.postcomp V η) →
      IsWeakEquivalence (mapSpace.postcomp V η') → IsWeakEquivalence (mapSpace.postcomp V g) :=
    fun V h h' => by
      have := h'.congr_isHomotopic (mapSpace.isHomotopic_postcomp (P := V) H h₀ h₁H).symm
      rw [mapSpace.postcomp_comp] at this
      exact (IsWeakEquivalence.comp_iff_left h).1 this
  exact ⟨g, mapSpace.isLevelwiseWeakEquivalence_of_postcomp g hU' hU (key _ h₂ h₂')
    (key _ h₁ h₁')⟩

section Vertices

open vertexProducts

/-- The index category of a single multi-simplicial space, read as a diagram of them. -/
abbrev Single : Type := Discrete PUnit.{1}

/-- Its object. -/
abbrev single : Single := ⟨⟨⟩⟩

variable {i j : Fin n} (hij : i ≠ j) (k : MultiSimplex n)
  {A : Vanishing Single i ⥤ SSet.{u}}

include hij in
/-- Along a line on which the entry in the direction is fixed, the products over the vertices are
a complete Segal space when the line reset in that direction is. -/
theorem isCompleteSegalSpace_line_of_fixed (hA : IsInjectivelyFibrant (vertexProducts.obj A))
    (h : SimplicialSpace.IsCompleteSegalSpace
      (((directionFunctor j k).op ⋙ Prod.sectR single _) ⋙ retraction Single i ⋙ A)) :
    SimplicialSpace.IsCompleteSegalSpace
      (((directionFunctor j k).op ⋙ Prod.sectR single _) ⋙ vertexProducts.obj A) := by
  let L : SimplexCategoryᵒᵖ ⥤ Single × (MultiSimplex n)ᵒᵖ :=
    (directionFunctor j k).op ⋙ Prod.sectR single _
  let G : SimplicialSpace.{u} := L ⋙ retraction Single i ⋙ A
  have hi : ∀ a, (L.obj a).2.unop i = k i := fun a =>
    directionFunctor_obj_of_ne hij a.unop
  let r (a) (t : Fin ((k i).len + 1)) : Fin (((L.obj a).2.unop i).len + 1) :=
    Fin.cast (by rw [hi a]) t
  have hr : ∀ {a b} (f : a ⟶ b) (t), ((L.map f).2.unop i).toOrderHom (r b t) = r a t :=
    fun {a b} f t => by
      change ((directionFunctor j k).map f.unop i).toOrderHom (r b t) = r a t
      rw [directionFunctor_map_of_ne hij]
      refine Fin.ext ?_
      rw [eqToHom_trans]
      exact toOrderHom_eqToHom _ _
  have hG : IsInjectivelyFibrant G := by
    have hiso : ∀ l, IsIso ((counit Single i A).app l) := fun l => by
      have : IsIso (proj A l.obj 0) :=
        ⟨lift A l.obj fun _ => 𝟙 _, vertexProducts.hom_ext fun a => by
          obtain rfl := Subsingleton.elim a 0
          rw [Category.assoc, lift_proj, Category.comp_id, Category.id_comp], lift_proj _ _ _ _⟩
      change IsIso (proj A l.obj 0 ≫ _)
      infer_instance
    have := NatIso.isIso_of_isIso_app (counit Single i A)
    refine IsInjectivelyFibrant.of_diagramIso ?_
      (Functor.isoWhiskerLeft (L ⋙ retraction Single i) (asIso (counit Single i A)))
    change IsInjectivelyFibrant ((directionFunctor j k ⋙ MultiSimplex.reset i).op ⋙
      Prod.sectR single _ ⋙ vertexProducts.obj A)
    rw [directionFunctor_comp_reset hij.symm]
    exact isInjectivelyFibrant_direction (hA.sectR _) j _
  let F : Fin ((k i).len + 1) → SimplicialSpace.{u} := fun _ => G
  let π (t) : L ⋙ vertexProducts.obj A ⟶ G :=
    { app := fun a => proj A (L.obj a) (r a t)
      naturality := fun a b f => by
        change (vertexProducts.obj A).map (L.map f) ≫ _ = _ ≫ A.map _
        rw [map_proj, hr] }
  let e : L ⋙ vertexProducts.obj A ≅ ∏ᶜ F :=
    { hom := Pi.lift π
      inv :=
        { app := fun a => lift A _ fun t => (Pi.π F (Fin.cast (by rw [hi a]) t)).app a
          naturality := fun a b f => vertexProducts.hom_ext fun t => by
            rw [Category.assoc, Category.assoc, lift_proj]
            refine ((Pi.π F _).naturality f).trans ?_
            change _ = lift A _ _ ≫ (vertexProducts.obj A).map (L.map f) ≫ proj A (L.obj b) t
            rw [map_proj, show t = r b (Fin.cast (by rw [hi b]) t) from Fin.ext rfl, hr,
              lift_proj_assoc]
            rfl }
      hom_inv_id := NatTrans.ext (funext fun a => vertexProducts.hom_ext fun t => by
        rw [NatTrans.comp_app, Category.assoc, lift_proj, ← NatTrans.comp_app, Pi.lift_π]
        exact (Category.id_comp _).symm)
      inv_hom_id := Pi.hom_ext _ _ fun t => by
        rw [Category.assoc, Pi.lift_π, Category.id_comp]
        exact NatTrans.ext (funext fun a => lift_proj _ _ _ _) }
  have hd : G.IsDiscretelyFibrant := fun _ _ c _ =>
    have := mono_discreteSpaceMap c
    mapSpace.fibration_precomp _ hG
  exact (isCompleteSegalSpace_pi (F := F) (fun _ => hd) fun _ => h).2.of_levelwise
    (F := e.inv) (fun a => IsWeakEquivalence.of_isIso (e.app a).inv) fun _ => hA.kanComplex_obj _

variable {X U : Single × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The lines of a diagram having zeros in the entries above their direction are complete Segal
spaces. -/
abbrev HasCompleteLines (X : Single × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ (j : Fin n) (k : MultiSimplex n), (∀ l, j < l → k l = ⦋0⦌) →
    SimplicialSpace.IsCompleteSegalSpace (((directionFunctor j k).op ⋙ Prod.sectR single _) ⋙ X)

/-- Maps into an index vanishing above a direction factor uniquely through setting the entries
above it to zero. -/
theorem bijective_toZeroAbove_comp {x : MultiSimplex n} (hx : ∀ l, i < l → x l = ⦋0⦌)
    (v : MultiSimplex n) :
    Function.Bijective fun g : zeroAbove i v ⟶ x => toZeroAbove i v ≫ g := by
  have hs : ∀ {l} (y : SimplexCategory), i < l → Subsingleton (y ⟶ x l) := fun y h => by
    rw [hx _ h]
    infer_instance
  have hiso : ∀ {l}, ¬i < l → IsIso (toZeroAbove i v l) := fun h => by
    rw [toZeroAbove, dif_neg h]
    exact (eqToIso ((if_neg h : zeroAbove i v _ = _).symm)).isIso_hom
  let inv' : ∀ l, ¬i < l → (zeroAbove i v l ⟶ v l) := fun l h =>
    haveI := hiso h
    CategoryTheory.inv (toZeroAbove i v l)
  refine ⟨fun g g' e => funext fun l => ?_, fun g => ⟨fun l => if h : i < l then
    SimplexCategory.const _ _ 0 else inv' l h ≫ g l, funext fun l => ?_⟩⟩
  · by_cases h : i < l
    · exact (hs _ h).elim _ _
    · have := hiso h
      exact (cancel_epi (toZeroAbove i v l)).1 (congrFun e l)
  · change toZeroAbove i v l ≫ dite _ _ _ = g l
    by_cases h : i < l
    · exact (hs _ h).elim _ _
    · have := hiso h
      rw [dif_neg h]
      exact IsIso.hom_inv_id_assoc _ _

/-- The corepresentable of an index vanishing above a direction is constant above it. -/
theorem isConstantAbove_uliftCorep {D : Type} [SmallCategory D] {a : D} {x : MultiSimplex n}
    (hx : ∀ l, i < l → x l = ⦋0⦌) :
    IsConstantAbove (mapSpace.uliftCorep.{u} (a, op x)) i := by
  rintro ⟨⟨d, ⟨v⟩⟩, hv⟩
  obtain ⟨hinj, hsurj⟩ := bijective_toZeroAbove_comp hx v
  refine @IsWeakEquivalence.of_isIso _ _ _ ((NatTrans.isIso_iff_isIso_app _).2 fun m =>
    (isIso_iff_bijective _).2 ⟨?_, fun g => ?_⟩)
  · rintro ⟨g⟩ ⟨g'⟩ e
    exact ULift.ext _ _ (Prod.ext ((Category.comp_id _).symm.trans ((congrArg (fun t => t.down.1)
      e).trans (Category.comp_id _))) (Quiver.Hom.unop_inj
      (hinj (congrArg (fun t => (t.down.2).unop) e))))
  · obtain ⟨g⟩ := g
    obtain ⟨g', e⟩ := hsurj g.2.unop
    exact ⟨⟨Prod.mkHom g.1 g'.op⟩,
      ULift.ext _ _ (Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj e))⟩

/-- Making a diagram constant above a direction keeps complete lines complete. -/
theorem hasCompleteLines_step {η : U ⟶ X} (hX : IsInjectivelyFibrant X)
    (hU : IsInjectivelyFibrant U) (hc : IsConstantAbove U i)
    (hu : ∀ W, IsConstantAbove W i → IsWeakEquivalence (mapSpace.postcomp W η))
    (h : HasCompleteLines X) : HasCompleteLines U := by
  intro j k hk
  by_cases hij : i < j
  · have hne : i ≠ j := hij.ne
    obtain ⟨M, p, U', η', q, t, ht, sq, hRp, hη', hMK, -, hU'c, hu'⟩ := exists_fibre_above hX i
    have hU' : IsInjectivelyFibrant U' := hη'.isInjectivelyFibrant hX
    obtain ⟨g, hg⟩ := exists_levelwise_of_universal hX hU hU' (hu _ hc) (hu _ hU'c) (hu' _ hc)
      (hu' _ hU'c)
    let L : SimplexCategoryᵒᵖ ⥤ Single × (MultiSimplex n)ᵒᵖ :=
      (directionFunctor j k).op ⋙ Prod.sectR single _
    have adjι := (inclAdjunction Single i).whiskerLeft SSet.{u}
    have hoA : IsInjectivelyFibrant (vertexProducts.obj (incl Single i ⋙ X)) :=
      (hX.of_adjunction adjι).of_adjunction (vertexProducts.adjunction Single i)
    have hoM := hRp.isInjectivelyFibrant hoA
    have hK : ∀ {Y : Single × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}, IsInjectivelyFibrant Y →
        SimplicialSpace.IsDiscretelyFibrant (L ⋙ Y) := fun hY =>
      isDiscretelyFibrant_direction (hY.sectR _) j k
    have hk' : ∀ l, j < l → (MultiSimplex.reset i).obj k l = ⦋0⦌ := fun l hl =>
      (MultiSimplex.reset_obj_of_ne i (hij.trans hl).ne' k).trans (hk l hl)
    have cA : SimplicialSpace.IsCompleteSegalSpace
        (L ⋙ retraction Single i ⋙ incl Single i ⋙ X) := by
      change SimplicialSpace.IsCompleteSegalSpace
        ((directionFunctor j k ⋙ MultiSimplex.reset i).op ⋙
        Prod.sectR single _ ⋙ X)
      rw [directionFunctor_comp_reset hne.symm]
      exact h j _ hk'
    have c₀ : SimplicialSpace.IsCompleteSegalSpace (L ⋙ retraction Single i ⋙
        aboveRetraction Single i ⋙ aboveIncl Single i ⋙ incl Single i ⋙ X) := by
      change SimplicialSpace.IsCompleteSegalSpace (((directionFunctor j k ⋙ MultiSimplex.reset i) ⋙
        zeroAboveFunctor i).op ⋙ Prod.sectR single _ ⋙ X)
      rw [directionFunctor_comp_reset hne.symm, directionFunctor_comp_zeroAbove_of_lt hij]
      exact isCompleteSegalSpace_fixed (fun _ => hX.kanComplex_obj _) _
    have cM : SimplicialSpace.IsCompleteSegalSpace (L ⋙ retraction Single i ⋙ M) :=
      c₀.of_levelwise (F := Functor.whiskerLeft (L ⋙ retraction Single i) t) (fun _ => ht _)
        fun _ => hMK _
    have hd : SimplicialSpace.IsDiscreteFibration
        (Functor.whiskerLeft L (vertexProducts.map p)) :=
      .of_isInjectiveFibration (isInjectiveFibration_direction
        (hRp.comp_equivalence (prod.leftUnitorEquivalence.{0} (MultiSimplex n)ᵒᵖ).symm) j k)
    have cU' : SimplicialSpace.IsCompleteSegalSpace (L ⋙ U') :=
      SimplicialSpace.IsCompleteSegalSpace.of_isPullback
        (sq.map ((Functor.whiskeringLeft _ _ _).obj L)).flip hd (hK hX) (hK hoA)
        (isCompleteSegalSpace_line_of_fixed hne k hoM cM) (h j k hk)
        (isCompleteSegalSpace_line_of_fixed hne k hoA cA)
    exact cU'.of_levelwise (F := Functor.whiskerLeft L g) (fun _ => hg _)
      fun _ => hU.kanComplex_obj _
  · refine (h j k hk).of_levelwise_target
      (F := Functor.whiskerLeft ((directionFunctor j k).op ⋙ Prod.sectR single _) η) (fun a => ?_)
      fun _ => hU.kanComplex_obj _
    let x := (directionFunctor j k).obj a.unop
    let e := mapSpace.evalUliftCorep (single, op x)
    change IsWeakEquivalence (η.app (single, op x))
    refine (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso (e U).hom)).1 ?_
    rw [← mapSpace.postcomp_evalUliftCorep]
    refine (hu _ (isConstantAbove_uliftCorep fun l hl => ?_)).comp (IsWeakEquivalence.of_isIso _)
    have hl' : j < l := (not_lt.1 hij).trans_lt hl
    exact (directionFunctor_obj_of_ne hl'.ne' _).trans (hk l hl')

end Vertices

/-- An injectively fibrant uple Segal space whose lines with zeros above their direction are
complete has an underlying fold Segal space which is complete. -/
theorem exists_underlying_complete {X : MultiSimplicialSpace.{u} n} (hX : IsInjectivelyFibrant X)
    (hS : X.IsNUpleSegalSpace)
    (hc : ∀ (i : Fin n) (k : MultiSimplex n), (∀ l, i < l → k l = ⦋0⦌) →
      (X.direction i k).IsCompleteSegalSpace) :
    ∃ (U : MultiSimplicialSpace.{u} n) (ι : U ⟶ X),
      IsUnderlyingNFold ι ∧ U.IsCompleteNFoldSegalSpace := by
  let E := prod.leftUnitorEquivalence.{0} (MultiSimplex n)ᵒᵖ
  let d : Single := single
  suffices ∀ m ≤ n, ∃ (U : Single × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})
      (η : U ⟶ E.functor ⋙ X), IsInjectivelyFibrant U ∧
      (∀ i : Fin n, (i : ℕ) < m → vertexProducts.IsConstantAbove U i) ∧
      (∀ W, (∀ i, vertexProducts.IsConstantAbove W i) →
        IsWeakEquivalence (mapSpace.postcomp W η)) ∧
      (∀ d, IsNUpleSegalSpace (Prod.sectR d _ ⋙ U)) ∧ HasCompleteLines U by
    obtain ⟨U, η, hU, ha, hu, hs, hl⟩ := this n le_rfl
    have hfold : IsNFoldSegalSpace (Prod.sectR d _ ⋙ U) :=
      ⟨hs d, fun i v hv => ha i i.isLt ⟨(d, op v), hv⟩⟩
    exact ⟨Prod.sectR d _ ⋙ U, Functor.whiskerLeft (Prod.sectR d _) η,
      { isNFold := hfold
        fibrant_source := hU.sectR d
        fibrant_target := hX
        universal := fun W hW => (mapSpace.isWeakEquivalence_postcomp_sectR_iff W η).2
          (hu _ fun i => vertexProducts.isConstantAbove_sliceSpread hW d i) }, hfold, hl⟩
  intro m
  induction m with
  | zero =>
    exact fun _ => ⟨E.functor ⋙ X, 𝟙 _, hX.comp_equivalence E,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun W _ => (mapSpace.postcomp_id W _).symm ▸ IsWeakEquivalence.id _, fun _ => hS, hc⟩
  | succ m ih =>
    intro hm
    obtain ⟨U, η, hU, ha, hu, hs, hl⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨U', ε, hU', -, -, hi, hlow, hu', hs', -, -⟩ :=
      vertexProducts.exists_step hU (⟨m, hm⟩ : Fin n)
    refine ⟨U', ε ≫ η, hU', fun i h => ?_, fun W hW => ?_, hs' hs,
      hasCompleteLines_step hU hU' hi hu' hl⟩
    · obtain h | h := (Nat.lt_succ_iff.1 h).lt_or_eq
      · exact hlow i h (ha i h)
      · exact (Fin.ext h : i = ⟨m, hm⟩) ▸ hi
    · rw [mapSpace.postcomp_comp]
      exact (hu' W (hW _)).comp (hu W hW)

/-- An underlying fold Segal space of an uple Segal space with complete lines is complete. -/
theorem isCompleteNFoldSegalSpace_of_isUnderlyingNFold {X U : MultiSimplicialSpace.{u} n}
    {ι : U ⟶ X} (hι : IsUnderlyingNFold ι) (hS : X.IsNUpleSegalSpace)
    (hc : ∀ (i : Fin n) (k : MultiSimplex n), (∀ l, i < l → k l = ⦋0⦌) →
      (X.direction i k).IsCompleteSegalSpace) : U.IsCompleteNFoldSegalSpace := by
  obtain ⟨V, κ, hκ, hV⟩ := exists_underlying_complete hι.fibrant_target hS hc
  obtain ⟨g, hg⟩ := exists_levelwise_of_universal hι.fibrant_target hι.fibrant_source
    hκ.fibrant_source (hι.universal _ hι.isNFold) (hι.universal _ hκ.isNFold)
    (hκ.universal _ hι.isNFold) (hκ.universal _ hκ.isNFold)
  exact hV.of_levelwise hg hι.fibrant_source.kanComplex_obj

end HigherFusion.Condensation
