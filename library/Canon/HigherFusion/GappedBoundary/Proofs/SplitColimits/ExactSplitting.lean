/-
Exact idempotents of a right adjoint split where bar diagrams have colimits.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.BarComposites
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.RetractSplitting
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.SplitArrows
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.StrictLegs
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.WitnessReading

/-!
# Exact idempotents of right adjoints split

In an injectively fibrant complete 3-fold Segal space let two strict adjunctions `aL`, `aP` have
one monad. Let `R` be a retract of the right adjoint of `aP`, whose idempotent gives the letter
of the monad the same endomorphism as an endomorphism `E` of the right adjoint of `aL` does. If
the bar diagrams of modules over the monad with the left module of `aL` have colimits, then `E`
is the idempotent of a retract of the right adjoint of `aL`.

## Main results

* `HigherFusion.SplitColimits.exists_exact_splitting`
-/

noncomputable section

open CategoryTheory Simplicial Opposite Limits HigherCat
open HigherCat.NUpleSimplicialSpace
open HigherFusion.BarResolution
open scoped Bicategory

namespace HigherFusion.SplitColimits

open AdjunctionCells (one two segCell triCell)

variable {X : NUpleSimplicialSpace.{0} 3}

/-- Reading arrows in the homotopy bicategory is fully faithful. -/
theorem full_and_faithful_readHom (hX : IsCompleteNFoldSegal X) (x y : X.Obj) :
    (readHom hX (𝟙 X) x y).Full ∧ (readHom hX (𝟙 X) x y).Faithful := by
  have e : hoCat.map (homSpaceMap (𝟙 X) x y) = 𝟭 (hoCat (X.homSpace x y)) :=
    (congrArg hoCat.map (homSpaceMap_id X x y)).trans (hoCat.map_id _)
  have : (hoCat.map (homSpaceMap (𝟙 X) x y)).IsEquivalence := by
    rw [e]
    exact (inferInstance : (𝟭 (hoCat (X.homSpace x y))).IsEquivalence)
  exact ⟨inferInstance, inferInstance⟩

/-- A transport of functors acts at an object by transport. -/
theorem exists_eqToIso_app {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (h : F = G)
    (x : C) : ∃ q, (eqToIso h).hom.app x = eqToHom q :=
  ⟨_, eqToHom_app h x⟩

/-- Evaluation after restriction is a transport. -/
theorem exists_restrictEvalIso_eq {Y : NUpleSimplicialSpace.{0} 2} {J : Type} [SmallCategory J]
    (j : J) : ∃ h, restrictEvalIso Y j = eqToIso h :=
  ⟨_, rfl⟩

/-- A retract of constant diagrams whose idempotent a split leg carries to `E` gives a retract
with idempotent `E`. -/
theorem exists_split_of_retract {A C Z Z' W : Type*} [Category A] [Category C] [Category Z]
    [Category Z'] [Category W] (Φ : A ⥤ W) [Φ.IsEquivalence] (G : C ⥤ W) {res : Z' ⥤ Z}
    {ev : Z ⥤ W} {evi evt : Z' ⥤ W} (ρ : res ⋙ ev ≅ evi) (leg : evi ⟶ evt) {c₀ : Z'} {F₀ : Z}
    (q : (res ⋙ ev).obj c₀ = evi.obj c₀) (hρ : ρ.hom.app c₀ = eqToHom q)
    (i : res.obj c₀ = F₀) (φ : F₀ ⟶ F₀) {a' a g : A} (h : a' = a) (v : a' ⟶ a') (f : a ⟶ g)
    (e' : ev.obj F₀ = Φ.obj a') (hφ : ev.map φ = eqToHom e' ≫ Φ.map v ≫ eqToHom e'.symm)
    (ha : evi.obj c₀ = Φ.obj a) (hb : evt.obj c₀ = Φ.obj g)
    (hleg : leg.app c₀ = eqToHom ha ≫ Φ.map f ≫ eqToHom hb.symm) {σ : g ⟶ a} (hσ : σ ≫ f = 𝟙 g)
    {E : g ⟶ g} (he : (eqToHom h.symm ≫ v ≫ eqToHom h) ≫ f = f ≫ E) {x₀ x₁ : C} (π : x₀ ⟶ x₁)
    (ι : x₁ ⟶ x₀) (hι : ι ≫ π = 𝟙 x₁) (t : evt.obj c₀ ≅ G.obj x₀)
    (hmain : ρ.inv.app c₀ ≫ ev.map ((eqToIso i).hom ≫ φ ≫ (eqToIso i).inv) ≫
      ρ.hom.app c₀ ≫ leg.app c₀ ≫ t.hom = leg.app c₀ ≫ t.hom ≫ G.map (π ≫ ι)) :
    ∃ (c : A) (π' : g ⟶ c) (ι' : c ⟶ g), ι' ≫ π' = 𝟙 c ∧ π' ≫ ι' = E := by
  subst h i
  have hρ' : ρ.inv.app c₀ = eqToHom q.symm :=
    (cancel_mono (ρ.hom.app c₀)).1 (by rw [Iso.inv_hom_id_app, hρ]; simp)
  refine exists_split_of_leg Φ G f hσ he π ι hι (eqToIso hb.symm ≪≫ t) ?_
  simp [hφ, hleg, hρ, hρ'] at hmain ⊢
  exact (cancel_epi (eqToHom ha)).1 hmain

/-- A retract of diagrams over a colimit cocone with a split leg at an index gives a retract
with the idempotent that the leg carries over. -/
theorem exists_split_of_colimits {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y)
    {J : Type} [SmallCategory J] {A : Type*} [Category A]
    (F : A ⥤ hoCat (coherentHom (𝟭 _) (chainShape J) Y)) {g r : A} (s : r ⟶ g) (p : g ⟶ r)
    (hsp : s ≫ p = 𝟙 r) {c₀ c₁ : CoherentMap (chainShape (WithTerminal J)) Y}
    (h₀ : IsColimitCocone (chainShapeMap (WithTerminal.incl (C := J))) c₀)
    (h₁ : IsColimitCocone (chainShapeMap (WithTerminal.incl (C := J))) c₁)
    (i₀ : (hoCat.map (restrictDiagrams (chainShapeMap (WithTerminal.incl (C := J))) Y)).obj
      (hoCat.mk (functorObj c₀)) = F.obj g)
    (i₁ : (hoCat.map (restrictDiagrams (chainShapeMap (WithTerminal.incl (C := J))) Y)).obj
      (hoCat.mk (functorObj c₁)) ≅ F.obj r)
    (j : J) {a' a b : hoCat Y} (h : a' = a) (v : a' ⟶ a') (f : a ⟶ b)
    (e' : (hoCat.map (evalChain j Y)).obj (F.obj g) =
      (hoCat.map (Canon.InjectiveReplacement.unit Y)).obj a')
    (hφ : (hoCat.map (evalChain j Y)).map (F.map (p ≫ s)) = eqToHom e' ≫
      (hoCat.map (Canon.InjectiveReplacement.unit Y)).map v ≫ eqToHom e'.symm)
    (ha : (hoCat.map (evalChain (WithTerminal.incl.obj j) Y)).obj (hoCat.mk (functorObj c₀)) =
      (hoCat.map (Canon.InjectiveReplacement.unit Y)).obj a)
    (hb : (hoCat.map (evalChain WithTerminal.star Y)).obj (hoCat.mk (functorObj c₀)) =
      (hoCat.map (Canon.InjectiveReplacement.unit Y)).obj b)
    (hleg : (chainArrow hY (WithTerminal.starTerminal.from (WithTerminal.incl.obj j))).app
        (hoCat.mk (functorObj c₀)) =
      eqToHom ha ≫ (hoCat.map (Canon.InjectiveReplacement.unit Y)).map f ≫ eqToHom hb.symm)
    {σ : b ⟶ a} (hσ : σ ≫ f = 𝟙 b) {E : b ⟶ b}
    (he : (eqToHom h.symm ≫ v ≫ eqToHom h) ≫ f = f ≫ E) :
    ∃ (c : hoCat Y) (π' : b ⟶ c) (ι' : c ⟶ b), ι' ≫ π' = 𝟙 c ∧ π' ≫ ι' = E := by
  obtain ⟨x₀, x₁, π, ι, E₀, -, hι, hret⟩ :=
    exists_retract_of_colimits hY F s p hsp h₀ h₁ (eqToIso i₀) i₁
  have := isEquivalence_map_unit hY
  obtain ⟨e, he'⟩ := exists_restrictEvalIso_eq (Y := Y) j
  obtain ⟨q, hq⟩ := exists_eqToIso_app e (hoCat.mk (functorObj c₀))
  rw [← he'] at hq
  exact exists_split_of_retract (hoCat.map (Canon.InjectiveReplacement.unit Y))
    (constantDiagrams hY (chainShape (WithTerminal J)) ⋙
      hoCat.map (evalChain WithTerminal.star Y)) (restrictEvalIso Y j)
    (chainArrow hY (WithTerminal.starTerminal.from (WithTerminal.incl.obj j))) q hq i₀
    (F.map (p ≫ s)) h v f e' hφ ha hb hleg hσ he π ι hι E₀ (hret j)

/-- A conjugation read through a fully faithful functor. -/
theorem exists_conj_preimage {A W : Type*} [Category A] [Category W] (F : A ⥤ W) [F.Full]
    [F.Faithful] {a g : A} (e : a ⟶ a) (f : a ⟶ g) (E : g ⟶ g) (θ : F.obj g ≅ F.obj g)
    (h : F.map e ≫ F.map f = F.map f ≫ θ.hom ≫ F.map E ≫ θ.inv) :
    ∃ θ' : g ≅ g, e ≫ f = f ≫ θ'.hom ≫ E ≫ θ'.inv :=
  ⟨F.preimageIso θ, F.map_injective (by simp [h])⟩

section Witness

variable {aL aP : adjunctionShape ⟶ X}
  {H : MonoidalCategoryStruct.tensorObj (rowShape₀ (Δ[1] : SSet.{0})) moduleShape ⟶ X}
  {z P u : X.Obj}

/-- The vertices of the crossing cell. -/
theorem cellEnd_crossingCell
    (hcut : levelSection LevelChoice.cut ≫ H =
      moduleToLeftModule ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL)
    (hT : HasVertices (appendWitness H) z P u) (huL : objMap aL one = u)
    (j : Fin 4) :
    cellEnd X j (crossingCell H) = objVertex X (![z, u, P, u] j) (op (zeroIndex 2)) := by
  have k : ∀ (i : Fin 4) (m : Fin 3),
      cellEnd X m (((X.curry.δ i).app (op (zeroIndex 2))).app (op ⦋0⦌) (crossingCell H)) =
        cellEnd X (i.succAbove m) (crossingCell H) := fun i m =>
    cellEnd_map X (SimplexCategory.δ i) m _
  have h₁ : ∀ m : Fin 3, cellEnd X ((1 : Fin 4).succAbove m) (crossingCell H) =
      objVertex X (![z, P, u] m) (op (zeroIndex 2)) := fun m =>
    (k 1 m).symm.trans ((congrArg (cellEnd X m) (crossingCell_δ_one H)).trans
      (hT.cellEnd_app _ m))
  fin_cases j
  · exact h₁ 0
  · refine (k 2 1).symm.trans ((congrArg (cellEnd X 1) (crossingCell_δ_two H hcut)).trans
      ((cellEnd_imageCell aL 1 (cellEnd_triCell 1 2 4 (by decide) (by decide) 1)).trans ?_))
    exact congrArg (fun o => objVertex X o _) huL
  · exact h₁ 1
  · exact h₁ 2

/-- The composable triple over the crossing word. -/
theorem exists_crossingTriple
    (hr : MonoidalCategoryStruct.whiskerLeft _ rightModuleIncl ≫ H = levelsToAdjunction ≫ aP)
    (hcut : levelSection LevelChoice.cut ≫ H =
      moduleToLeftModule ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL)
    (hT : HasVertices (appendWitness H) z P u) (hzL : objMap aL two = z) (huL : objMap aL one = u)
    (hP : objMap aP two = P) (huP : objMap aP one = u) :
    ∃ σ : (X.tripleSpace z u P u).Obj,
      objMap (X.tripleFace₁ z u P u) σ = witnessAt
        (((appendWitness H).app (op (zeroIndex 2))).app (op ⦋0⦌) zeroChain) (hT.cellEnd_app _) ∧
      objMap (X.tripleFace₂ z u P u) σ = wordWitness aL huL hzL ∧
      objMap (X.tripleFace₀ z u P u) σ = letterWitness aP huP hP :=
  ⟨tripleAt (crossingCell H) (cellEnd_crossingCell hcut hT huL),
    (tripleFace₁_tripleAt _ _).trans (witnessAt_congr (crossingCell_δ_one H) _ _),
    (tripleFace₂_tripleAt _ _).trans (witnessAt_congr (crossingCell_δ_two H hcut) _ _),
    (tripleFace₀_tripleAt _ _).trans (witnessAt_congr (crossingCell_δ_zero H hr) _ _)⟩

/-- An endomorphism of the composite with the other right adjoint, over an identity, that gives
the letter the endomorphism of `E`, is carried by the counit to a conjugate of `E`. -/
theorem exists_conj_of_crossing (hX : IsCompleteNFoldSegal X)
    (hμ : monadToAdjunction ≫ aL = monadToAdjunction ≫ aP) (hzL : objMap aL two = z)
    (huL : objMap aL one = u) (hP : objMap aP two = P) (huP : objMap aP one = u)
    (σ : (X.tripleSpace z u P u).Obj) {w₀ : (X.compSpace z P u).Obj}
    (k₁ : objMap (X.tripleFace₁ z u P u) σ = w₀)
    (k₂ : objMap (X.tripleFace₂ z u P u) σ = wordWitness aL huL hzL)
    (k₀ : objMap (X.tripleFace₀ z u P u) σ = letterWitness aP huP hP)
    (hw₂ : objMap (X.compSecond z P u) w₀ = rightArrow aP huP hP)
    (w : hoCat.mk w₀ ⟶ hoCat.mk w₀) (hw₁ : (hoCat.map (X.compFirst z P u)).map w = 𝟙 _)
    (b : hoCat.mk (rightArrow aP huP hP) ⟶ hoCat.mk (rightArrow aP huP hP))
    (hw₂' : (hoCat.map (X.compSecond z P u)).map w =
      eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hw₂)) ≫ b ≫
        eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hw₂)).symm)
    (E : hoCat.mk (rightArrow aL huL hzL) ⟶ hoCat.mk (rightArrow aL huL hzL))
    (hE : (readIso₃ hX (letterWitness aP huP hP) (compFirst_triWitness aP 0 1 2 _ _ huP hP huP)
          (compSecond_triWitness aP 0 1 2 _ _ huP hP huP)
          ((compComposite_triWitness aP 0 1 2 _ _ huP hP huP).trans
            (letterArrow_eq hμ huL huP))).hom ≫
        _ ◁ (readHom hX (𝟙 X) P u).map b ≫
          (readIso₃ hX (letterWitness aP huP hP) (compFirst_triWitness aP 0 1 2 _ _ huP hP huP)
            (compSecond_triWitness aP 0 1 2 _ _ huP hP huP)
            ((compComposite_triWitness aP 0 1 2 _ _ huP hP huP).trans
              (letterArrow_eq hμ huL huP))).inv =
      (readIso₃ hX (letterWitness aL huL hzL) (compFirst_triWitness aL 0 1 2 _ _ huL hzL huL)
          (compSecond_triWitness aL 0 1 2 _ _ huL hzL huL)
          (compComposite_triWitness aL 0 1 2 _ _ huL hzL huL)).hom ≫
        _ ◁ (readHom hX (𝟙 X) z u).map E ≫
          (readIso₃ hX (letterWitness aL huL hzL) (compFirst_triWitness aL 0 1 2 _ _ huL hzL huL)
            (compSecond_triWitness aL 0 1 2 _ _ huL hzL huL)
            (compComposite_triWitness aL 0 1 2 _ _ huL hzL huL)).inv) :
    ∃ (hd : objMap (X.compComposite z P u) w₀ = wordArrow aL huL hzL)
      (θ : (readHom hX (𝟙 X) z u).obj (hoCat.mk (rightArrow aL huL hzL)) ≅
        (readHom hX (𝟙 X) z u).obj (hoCat.mk (rightArrow aL huL hzL))),
      (readHom hX (𝟙 X) z u).map
          (eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hd)).symm ≫
            (hoCat.map (X.compComposite z P u)).map w ≫
              eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hd))) ≫
          (readHom hX (𝟙 X) z u).map (counitHom aL huL hzL) =
        (readHom hX (𝟙 X) z u).map (counitHom aL huL hzL) ≫
          θ.hom ≫ (readHom hX (𝟙 X) z u).map E ≫ θ.inv := by
  have hd : objMap (X.compComposite z P u) w₀ = wordArrow aL huL hzL :=
    (congrArg _ k₁.symm).trans ((congrArg (fun φ : _ ⟶ _ => objMap φ σ)
      (X.tripleFace_total z u P u)).trans ((congrArg _ k₂).trans
        (compComposite_triWitness aL 1 2 4 _ _ hzL huL huL)))
  have h₃a : objMap (X.compFirst z u P) (objMap (X.tripleFace₃ z u P u) σ) =
      rightArrow aL huL hzL :=
    (congrArg (fun φ : _ ⟶ _ => objMap φ σ) (X.tripleFace_first z u P u)).trans
      ((congrArg _ k₂).trans (compFirst_triWitness aL 1 2 4 _ _ hzL huL huL))
  have h₃b : objMap (X.compSecond z u P) (objMap (X.tripleFace₃ z u P u) σ) =
      leftArrow aP huP hP :=
    (congrArg (fun φ : _ ⟶ _ => objMap φ σ) (X.tripleFace_second z u P u)).trans
      ((congrArg _ k₀).trans (compFirst_triWitness aP 0 1 2 _ _ huP hP huP))
  have h₃d : objMap (X.compComposite z u P) (objMap (X.tripleFace₃ z u P u) σ) =
      objMap (X.compFirst z P u) w₀ :=
    (congrArg (fun φ : _ ⟶ _ => objMap φ σ) (X.tripleFace_left z u P u)).trans (congrArg _ k₁)
  refine Exists.elim (exists_conj_of_counit aL huL hzL hX rfl rfl rfl rfl rfl rfl
    (compFirst_triWitness aL 1 2 4 _ _ hzL huL huL) (compSecond_wordWitness aL huL hzL)
    (compComposite_triWitness aL 1 2 4 _ _ hzL huL huL)
    (compFirst_triWitness aL 0 1 2 _ _ huL hzL huL)
    (compSecond_triWitness aL 0 1 2 _ _ huL hzL huL)
    (compComposite_triWitness aL 0 1 2 _ _ huL hzL huL)
    (f := counitHom aL huL hzL) (by simp)) fun θ hθ => ⟨hd, θ, Eq.trans ?_
      (hθ ((readHom hX (𝟙 X) z u).map E))⟩
  refine congrArg (· ≫ _) ((readHom_map_class₃ hX rfl hw₂ hd w hw₁ b hw₂').trans ?_)
  refine Eq.trans ?_ (congrArg (fun q => _ ≫ _ ◁ q ≫ _) hE)
  have h₂a := compFirst_triWitness aL 1 2 4 (by decide) (by decide) hzL huL huL
  have h₂s := compSecond_wordWitness aL huL hzL
  have h₂n := compComposite_triWitness aL 1 2 4 (by decide) (by decide) hzL huL huL
  have h₀b := compFirst_triWitness aP 0 1 2 (by decide) (by decide) huP hP huP
  have h₀c := compSecond_triWitness aP 0 1 2 (by decide) (by decide) huP hP huP
  have h₀s := (compComposite_triWitness aP 0 1 2 (by decide) (by decide) huP hP huP).trans
    (letterArrow_eq hμ huL huP)
  with_reducible
    exact comp_eq_of_triple hX (n := 0) σ rfl k₂ k₁ k₀ h₃a h₃b h₃d h₂a h₂s h₂n rfl hw₂ hd
      h₀b h₀c h₀s ((readHom hX (𝟙 X) P u).map b)

end Witness

/-- **Exact idempotents of right adjoints split.** A retract of the right adjoint of the second
adjunction whose idempotent agrees on the letter with `E` gives a retract of the right adjoint of
the first with idempotent `E`, once the bar diagrams over the monad have colimits. -/
theorem exists_exact_splitting (hB : Canon.IsInjectivelyFibrant X) (hX : IsCompleteNFoldSegal X)
    (aL aP : adjunctionShape ⟶ X) (hμ : monadToAdjunction ≫ aL = monadToAdjunction ≫ aP)
    {z P u : X.Obj} (hzL : objMap aL two = z) (huL : objMap aL one = u) (hP : objMap aP two = P)
    (huP : objMap aP one = u) {R : (X.homSpace P u).Obj}
    (s : hoCat.mk R ⟶ hoCat.mk (rightArrow aP huP hP))
    (p : hoCat.mk (rightArrow aP huP hP) ⟶ hoCat.mk R) (hsp : s ≫ p = 𝟙 _)
    (E : hoCat.mk (rightArrow aL huL hzL) ⟶ hoCat.mk (rightArrow aL huL hzL))
    (hE : (readIso₃ hX (letterWitness aP huP hP) (compFirst_triWitness aP 0 1 2 _ _ huP hP huP)
          (compSecond_triWitness aP 0 1 2 _ _ huP hP huP)
          ((compComposite_triWitness aP 0 1 2 _ _ huP hP huP).trans
            (letterArrow_eq hμ huL huP))).hom ≫
        _ ◁ (readHom hX (𝟙 X) P u).map (p ≫ s) ≫
          (readIso₃ hX (letterWitness aP huP hP) (compFirst_triWitness aP 0 1 2 _ _ huP hP huP)
            (compSecond_triWitness aP 0 1 2 _ _ huP hP huP)
            ((compComposite_triWitness aP 0 1 2 _ _ huP hP huP).trans
              (letterArrow_eq hμ huL huP))).inv =
      (readIso₃ hX (letterWitness aL huL hzL) (compFirst_triWitness aL 0 1 2 _ _ huL hzL huL)
          (compSecond_triWitness aL 0 1 2 _ _ huL hzL huL)
          (compComposite_triWitness aL 0 1 2 _ _ huL hzL huL)).hom ≫
        _ ◁ (readHom hX (𝟙 X) z u).map E ≫
          (readIso₃ hX (letterWitness aL huL hzL) (compFirst_triWitness aL 0 1 2 _ _ huL hzL huL)
            (compSecond_triWitness aL 0 1 2 _ _ huL hzL huL)
            (compComposite_triWitness aL 0 1 2 _ _ huL hzL huL)).inv)
    (hcol : ∀ GR : moduleShape ⟶ X,
      monadToRightModule ≫ rightModuleIncl ≫ GR = monadToAdjunction ≫ aP →
      leftModuleIncl ≫ GR = leftModuleIncl ≫ moduleToAdjunction ≫ aL →
      targetObject (Set.mem_univ 2) GR = u →
      ∀ h : HasEnds (barIncl ≫ Functor.whiskerLeft arrowIndexFunctor GR) z u,
        ∃ c, IsColimitOf barConeIncl (coherentNat.ofNatTrans (arrowsLift _ h)) c) :
    ∃ (c : hoCat (X.homSpace z u)) (π : hoCat.mk (rightArrow aL huL hzL) ⟶ c)
      (ι : c ⟶ hoCat.mk (rightArrow aL huL hzL)), ι ≫ π = 𝟙 c ∧ π ≫ ι = E := by
  -- the witnesses over the bar diagram
  obtain ⟨H, hl, hr, hcut⟩ := exists_levels_cut aL aP hB hX.1.1 hμ
  obtain ⟨v, hv, hvR⟩ := exists_cell_of_arrow hB R
  obtain ⟨TR, GR, hTR, hTR₂, hTR₀, hTR₁, hGm, hGl, hGt⟩ :=
    exists_moved_witness hB hX.1.1 hl hr hzL hP v hv
  have hT := hasVertices_levels hl hr hcut hzL hP huL
  have hY := isCompleteNFoldSegal_homSpace hX z u
  let T := appendWitness H
  let K := chainShape BarIndex
  let D := coherentNat.ofNatTrans (arrowsLift (T ≫ X.curry.δ 2) hT.face.1)
  let W₀ := coherentNat.ofNatTrans (witnessLift T hT)
  let W₁ := coherentNat.ofNatTrans (witnessLift TR hTR)
  let g := rightArrow aP huP hP
  let w₀ : (X.compSpace z P u).Obj :=
    witnessAt ((T.app (op (zeroIndex 2))).app (op ⦋0⦌) zeroChain) (hT.cellEnd_app _)
  -- the first and second sides
  have hr₀ : ∀ j, cellEnd X j (rightValue aP) = objVertex X (![P, u] j) (op (zeroIndex 2)) :=
    fun j => (cellEnd_rightValue aP j).trans
      (congrArg (fun o => objVertex X o _) (by fin_cases j <;> assumption))
  have h₀ : (coherentNat.postcomp K (X.compFirst z P u)).app (op ⦋0⦌) W₀ = D :=
    (coherentNat.postcomp_ofNatTrans _ _).trans
      (congrArg coherentNat.ofNatTrans (witnessLift_compFirst T hT))
  have h₁ : (coherentNat.postcomp K (X.compFirst z P u)).app (op ⦋0⦌) W₁ = D :=
    (coherentNat.postcomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans
      ((witnessLift_compFirst TR hTR).trans (arrowsLift_congr hTR₂ _ _)))
  have h₀' : (coherentNat.postcomp K (X.compSecond z P u)).app (op ⦋0⦌) W₀ =
      constDiagram K (X.homSpace P u) g :=
    ((coherentNat.postcomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans
      ((witnessLift_compSecond T hT).trans
        (arrowsLift_congr (appendWitness_δ_zero hr) _ ((hasEnds_pointMap _ hr₀).comp _))))).trans
      ((arrowsLift_constant (rightValue aP) hr₀ _).trans
        (congrArg (constDiagram K _) (arrowAt_rightValue aP huP hP hr₀)))
  have h₁' : (coherentNat.postcomp K (X.compSecond z P u)).app (op ⦋0⦌) W₁ =
      constDiagram K (X.homSpace P u) (arrowAt v hv) :=
    ((coherentNat.postcomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans
      ((witnessLift_compSecond TR hTR).trans
        (arrowsLift_congr hTR₀ _ ((hasEnds_pointMap _ hv).comp _))))).trans
      (arrowsLift_constant v hv _)
  have hw : objMap (evalChain barZero (X.compSpace z P u)) (functorObj W₀) =
      objMap (Canon.InjectiveReplacement.unit (X.compSpace z P u)) w₀ :=
    objMap_evalChain_ofNatTrans _ _ (witnessLift_app T hT zeroChain _)
  have hw₂ : objMap (X.compSecond z P u) w₀ = g := by
    refine ((compSecond_witnessAt _ _).trans (arrowAt_congr ?_ _ hr₀)).trans
      (arrowAt_rightValue aP huP hP hr₀)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (appendWitness_δ_zero hr) (op (zeroIndex 2))) (op ⦋0⦌)) zeroChain).trans ?_
    refine (const_app_vertex _ _).trans ?_
    rw [toZero_zeroIndex, op_id, (X.curry _⦋1⦌).map_id]
    rfl
  -- the retract of diagrams
  have := kanComplex_homSpace_obj (fun K => hB.kanComplex_obj K) P u (op (zeroIndex 2))
  obtain ⟨eR⟩ := nonempty_edge_of_π₀_mk_eq _ hvR
  obtain ⟨iR⟩ := hoCat.nonempty_iso_of_edge eR
  obtain ⟨sW, pW, w, hW, hw₁, hw₂', hw₃⟩ := exists_witness_transformations hX barZero D h₀ h₀' h₁
    h₁' hw hw₂ (iR.hom ≫ s) (p ≫ iR.inv) (by
      rw [Category.assoc, reassoc_of% hsp, Iso.hom_inv_id])
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at hw₂'
  -- the colimit cocones
  let α := splitCocone aL huL hzL
  have hc₀ : IsColimitCocone barConeIncl (coherentNat.ofNatTrans α) :=
    isColimitCocone_of_reverse hY _
      (coherentNat.ofNatTrans (arrowsLift (splitArrows aL) (hasEnds_splitArrows aL huL hzL)))
      (congrArg SSet.π₀.mk (coherentNat.precomp_ofNatTrans _ _))
  obtain ⟨c₁, hc₁, hc₁'⟩ := hcol GR hGm hGl hGt (hTR₁ ▸ hTR.face.2.2)
  let F := hoCat.map (coherentHom.map (𝟭 _) rfl (𝟙 K) (X.compComposite z P u) :
    coherentHom (𝟭 _) K (X.compSpace z P u) ⟶ coherentHom (𝟭 _) K (X.homSpace z u))
  have hres : ∀ c : CoherentMap (chainShape (WithTerminal BarIndex)) (X.homSpace z u),
      (hoCat.map (restrictDiagrams barConeIncl (X.homSpace z u))).obj (hoCat.mk (functorObj c)) =
        hoCat.mk (functorObj ((coherentNat.precomp barConeIncl _).app (op ⦋0⦌) c)) := fun c =>
    (hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk ((objMap_coherentHom_map _ _ c).trans
      (congrArg functorObj (by rw [coherentNat.postcomp_id]; rfl))))
  have hF : ∀ {U : chainShape BarIndex ⟶ X.curry _⦋2⦌} (hU : HasVertices U z P u),
      F.obj (hoCat.mk (functorObj (coherentNat.ofNatTrans (witnessLift U hU)))) =
        hoCat.mk (functorObj (coherentNat.ofNatTrans (arrowsLift (U ≫ X.curry.δ 1) hU.face.2.2))) :=
    fun {U} hU => (hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk
      ((objMap_coherentHom_map _ _ _).trans (congrArg functorObj (by
        rw [coherentNat.precomp_id]
        exact (coherentNat.postcomp_ofNatTrans _ _).trans
          (congrArg coherentNat.ofNatTrans (witnessLift_compComposite U hU))))))
  have i₀ : (hoCat.map (restrictDiagrams barConeIncl (X.homSpace z u))).obj
      (hoCat.mk (functorObj (coherentNat.ofNatTrans α))) =
        F.obj (hoCat.mk (functorObj W₀)) := by
    refine (hres _).trans (Eq.trans (congrArg (fun t => hoCat.mk (functorObj t))
      ((coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)))
      (hF hT).symm)
    rw [show barConeIncl ≫ α = chainShapeMap (BarIndex.reverse ⋙ SplitIndex.forgetFirst) ≫
      arrowsLift (splitArrows aL) (hasEnds_splitArrows aL huL hzL) from
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (chainShapeMap_comp _ _).symm)]
    exact (comp_arrowsLift _ _ _).trans
      (arrowsLift_congr (appendWitness_δ_one_eq hcut).symm _ _)
  have := kanComplex_coherentHom hY K (op (zeroIndex 2))
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq _ (π₀_mk_functorObj hc₁)
  obtain ⟨i₁⟩ := hoCat.nonempty_iso_of_edge e₁
  have eW₁ : F.obj (hoCat.mk (functorObj W₁)) =
      hoCat.mk (functorObj (coherentNat.ofNatTrans (arrowsLift
        (barIncl ≫ Functor.whiskerLeft arrowIndexFunctor GR) (hTR₁ ▸ hTR.face.2.2)))) :=
    (hF hTR).trans (congrArg (fun t => hoCat.mk (functorObj (coherentNat.ofNatTrans t)))
      (arrowsLift_congr hTR₁ _ _))
  -- the values and the leg
  obtain ⟨σ, k₁, k₂, k₀⟩ := exists_crossingTriple hr hcut hT hzL huL hP huP
  obtain ⟨hd, hread⟩ := exists_conj_of_crossing hX hμ hzL huL hP huP σ k₁ k₂ k₀ hw₂ w hw₁ (p ≫ s)
    (hw₂'.trans (by rw [Category.assoc])) E hE
  let ew : hoCat.mk (wordArrow aL huL hzL) ⟶ hoCat.mk (wordArrow aL huL hzL) :=
    eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hd)).symm ≫
      (hoCat.map (X.compComposite z P u)).map w ≫
        eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hd))
  obtain ⟨θ, hθ⟩ : ∃ θ, _ := hread
  obtain ⟨hfull, hfaith⟩ := full_and_faithful_readHom hX z u
  obtain ⟨θ', hew⟩ := exists_conj_preimage (readHom hX (𝟙 X) z u) ew (counitHom aL huL hzL) E θ hθ
  -- the equation of the retract, at the first index
  have ha := objMap_evalChain_ofNatTrans α (WithTerminal.incl.obj barZero)
    (splitCocone_app_zero aL huL hzL)
  have hb := objMap_evalChain_ofNatTrans α WithTerminal.star (splitCocone_app_star aL huL hzL)
  have hleg := chainArrow_app_ofNatTrans hY α
    (WithTerminal.starTerminal.from (WithTerminal.incl.obj barZero)) _
    (splitCocone_app_edge aL huL hzL) (counitEdge_ends aL huL hzL).1
    (counitEdge_ends aL huL hzL).2 ha hb
  obtain ⟨ee, hev⟩ := evalChain_map_postcomp (X.compComposite z P u) barZero hw hw₃
  obtain ⟨τ, hτ⟩ := exists_section_counitHom aL huL hzL
  obtain ⟨c, π', ι', hπι', hE'⟩ := exists_split_of_colimits hY F sW pW hW hc₀ hc₁' i₀
    (eqToIso (hres c₁) ≪≫ i₁ ≪≫ (eqToIso eW₁).symm) barZero
    ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hd))
    ((hoCat.map (X.compComposite z P u)).map w) (counitHom aL huL hzL) ee hev
    (map_obj_mk_eq ha) (map_obj_mk_eq hb) hleg hτ hew
  refine ⟨c, θ'.inv ≫ π', ι' ≫ θ'.hom, ?_, ?_⟩
  · simp [hπι']
  · rw [Category.assoc, reassoc_of% hE']
    simp

end HigherFusion.SplitColimits
