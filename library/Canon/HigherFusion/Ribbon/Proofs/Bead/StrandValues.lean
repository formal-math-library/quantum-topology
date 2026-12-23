import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CoherentCurry
import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandPoints
import Canon.Lemmas.HigherFusion.Ribbon.ColourLevels
import Canon.TangleGeneral.Assembly.Proofs.CubeBoundary
import Canon.TangleGeneral.Local.Proofs.Replacement

/-!
# The values of the configurations coloured by chains of zones

For a connected triple Segal space `Y` and separated colours, coherent transformations out of
the configurations coloured by chains of zones are the families over the colours of the level
`(1, 1, c)`: evaluation at the standard strands is a weak equivalence.

## Main definitions

* `HigherFusion.Bead.strandPoint S c s`: the standard strand with a colour.

## Main results

* `HigherFusion.Bead.isWeakEquivalence_pi_lift_evalAt_strandPoint`: evaluation at the strands.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local Canon.MultiSimplicialSpace

noncomputable section

namespace HigherFusion.Bead

/-- The products with a simplex in a last direction commute with products with a space. -/
def timesLastTensor {N : ℕ} (v : SimplexCategory) (A : Diagram N) (K : SSet.{0}) :
    (timesLast v).obj (A ⋙ tensorRight K) ⟶ (timesLast v).obj A ⋙ tensorRight K where
  app _ := lift (fst _ _ ▷ _) (fst _ _ ≫ snd _ _)
  naturality _ _ _ := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The commutation is bijective. -/
theorem isIso_timesLastTensor {N : ℕ} (v : SimplexCategory) (A : Diagram N) (K : SSet.{0}) :
    IsIso (timesLastTensor v A K) :=
  isIso_of_bijective _ fun _ _ ↦ Function.bijective_iff_has_inverse.2
    ⟨fun z ↦ ((z.1.1, z.2), z.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Maps out of a product with a simplex are maps into the restriction. -/
def timesLastMapIso {N : ℕ} (v : SimplexCategory) (A : Diagram N) (Z : Diagram (N + 1)) :
    Canon.mapSpace ((timesLast v).obj A) Z ≅ Canon.mapSpace A ((snocFunctor v).op ⋙ Z) :=
  NatIso.ofComponents
    (fun l ↦
      have := isIso_timesLastTensor v A (SSet.stdSimplex.obj l.unop)
      let β := asIso (timesLastTensor v A (SSet.stdSimplex.obj l.unop))
      (({ toFun := fun φ ↦ β.hom ≫ φ
          invFun := fun φ ↦ β.inv ≫ φ
          left_inv := fun φ ↦ β.inv_hom_id_assoc φ
          right_inv := fun φ ↦ β.hom_inv_id_assoc φ } :
            ((timesLast v).obj A ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Z) ≃
              ((timesLast v).obj (A ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) ⟶ Z)).trans
        ((timesLastAdjunction v).homEquiv (A ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) Z)).toIso)
    fun {l l'} a ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ by
      refine Eq.trans ?_ ((timesLastAdjunction v).homEquiv_naturality_left _ _)
      exact congrArg ((timesLastAdjunction v).homEquiv _ Z) rfl

/-- A vertex of the extended singular complex of a space. -/
abbrev colourVertex {S : Type} [TopologicalSpace S] (s : S) :
    (ContinuousMap.yonedaPresheaf extSimplexTop S) _⦋0⦌ :=
  (extSing.vertexEquiv S).symm s

variable (S : Type) [TopologicalSpace S]

/-- **Families over separated colours are their members.** -/
theorem isIso_pi_lift_evVertex [DiscreteTopology S] (Y : SSet.{0}) :
    IsIso (Pi.lift fun s : S ↦ evVertex (colourVertex s) Y :
      (ihom (ContinuousMap.yonedaPresheaf extSimplexTop S)).obj Y ⟶ ∏ᶜ fun _ : S ↦ Y) := by
  let K := ContinuousMap.yonedaPresheaf extSimplexTop S
  let value : ∀ {L : SimplexCategoryᵒᵖ}, K.obj L → S :=
    fun {L} k ↦ (show C(ExtSimplex L.unop.len, S) from k) (ExtSimplex.vertex 0)
  have hval : ∀ {L : SimplexCategoryᵒᵖ} (k : K.obj L) (x : ExtSimplex L.unop.len),
      (show C(ExtSimplex L.unop.len, S) from k) x = value k := fun {L} k x ↦ by
    have : PathConnectedSpace (ExtSimplex L.unop.len) := ExtSimplex.pathConnectedSpace _
    exact PreconnectedSpace.constant inferInstance
      (show C(ExtSimplex L.unop.len, S) from k).continuous
  let F : K ⊗ (∏ᶜ fun _ : S ↦ Y) ⟶ Y :=
    { app := fun L ↦ ↾fun z ↦ (Pi.π (fun _ : S ↦ Y) (value z.1)).app L z.2
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        change (Pi.π (fun _ : S ↦ Y) (value (K.map f z.1))).app L' ((∏ᶜ fun _ : S ↦ Y).map f z.2) =
          Y.map f ((Pi.π (fun _ : S ↦ Y) (value z.1)).app L z.2)
        rw [show value (K.map f z.1) = value z.1 from hval z.1 _, NatTrans.naturality_apply] }
  refine ⟨curry F, uncurry_injective ?_, Pi.hom_ext _ _ fun s ↦ ?_⟩
  · rw [uncurry_natural_left, uncurry_curry]
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have e : z.1 = (SSet.const (colourVertex (value z.1)) :
        (ihom K).obj Y ⟶ K).app L z.2 := ContinuousMap.ext fun x ↦ hval z.1 x
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Pi.lift_π (fun s : S ↦ evVertex (colourVertex s) Y) (value z.1)) L) z.2).trans ?_
    refine congrArg ((uncurry (𝟙 ((ihom K).obj Y))).app L) ?_
    exact Prod.ext e.symm rfl
  · rw [Category.assoc, Pi.lift_π, Category.id_comp, comp_evVertex, uncurry_curry]
    exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun w ↦ rfl

variable (c : ℕ)

/-- The first two places of the index of one colour. -/
theorem colourIndex_castSucc (i : Fin (2 + 0)) :
    colourIndex ⦋c⦌ i.castSucc = cellIndex (2 + 0) 2 i := by
  fin_cases i <;> rfl

/-- The first two places of the index of one colour are those of the cell. -/
def colourPlace : (initFunctor 2).obj (colourIndex ⦋c⦌) ⟶ cellIndex (2 + 0) 2 :=
  fun i ↦ eqToHom (colourIndex_castSucc c i)

/-- The universal simplex of the cell of the first two directions times the simplex of zones. -/
def colourCell : (((timesLast ⦋c⦌).obj (representable.{0} (cellIndex (2 + 0) 2))).obj
    (op (colourIndex ⦋c⦌))) _⦋0⦌ :=
  ((ULift.up (colourPlace c), ULift.up (𝟙 ⦋c⦌)) : _ × _)

/-- A map to the index of one colour is a map to the cell and a chain. -/
theorem bijective_colourPlace_comp (K : Fin (2 + 1) → SimplexCategory) :
    Function.Bijective fun f : ULift.{0} (K ⟶ colourIndex ⦋c⦌) ↦
      (((ULift.up ((initFunctor 2).map f.down ≫ colourPlace c),
        ULift.up (f.down (Fin.last 2) ≫ 𝟙 ⦋c⦌)) :
          ULift.{0} ((initFunctor 2).obj K ⟶ cellIndex (2 + 0) 2) ×
            ULift.{0} (K (Fin.last 2) ⟶ ⦋c⦌))) := by
  constructor
  · intro f g h
    refine ULift.ext _ _ (funext fun j ↦ ?_)
    induction j using Fin.lastCases with
    | last =>
      exact (Category.comp_id _).symm.trans
        ((congrArg (fun z ↦ z.2.down) h :).trans (Category.comp_id _))
    | cast i =>
      have hi : f.down i.castSucc ≫ colourPlace c i = g.down i.castSucc ≫ colourPlace c i :=
        congrArg (fun z ↦ z.1.down i) h
      exact (cancel_mono (eqToHom (colourIndex_castSucc c i))).1 hi
  · rintro ⟨⟨u⟩, ⟨θ⟩⟩
    let θ' : K (Fin.last 2) ⟶ colourIndex ⦋c⦌ (Fin.last 2) := θ
    let f : K ⟶ colourIndex ⦋c⦌ :=
      Fin.lastCases (motive := fun j : Fin (2 + 1) ↦ K j ⟶ colourIndex ⦋c⦌ j) θ'
        fun i ↦ u i ≫ eqToHom (colourIndex_castSucc c i).symm
    refine ⟨ULift.up f, Prod.ext (ULift.ext _ _ (funext fun i ↦ ?_)) (ULift.ext _ _ ?_)⟩
    · have h : f i.castSucc = u i ≫ eqToHom (colourIndex_castSucc c i).symm :=
        Fin.lastCases_castSucc i
      change f i.castSucc ≫ colourPlace c i = u i
      refine (congrArg (· ≫ colourPlace c i) h).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg (u i ≫ ·) (eqToHom_trans _ _))).trans
        (Category.comp_id _)
    · have h : f (Fin.last 2) = θ' := Fin.lastCases_last
      exact (congrArg (· ≫ 𝟙 ⦋c⦌) h).trans (Category.comp_id _)

/-- The cell of the first two directions times the simplex of zones is the cell of one colour. -/
theorem isIso_desc_colourCell : IsIso (representable.desc (colourCell c)) :=
  isIso_of_bijective _ fun K _ ↦ bijective_colourPlace_comp c K.unop

/-- **The standard strand with a colour**: the point at the origin whose chain is the identity
chain of the zones. -/
def strandPoint (s : S) : ((chainColoured S c).obj (op (colourIndex ⦋c⦌))) _⦋0⦌ :=
  ((strand S c).app (op (colourIndex ⦋c⦌))).app (op ⦋0⦌)
    ((colourCell c, colourVertex s) : _ × _)

variable {Y : NUpleSimplicialSpace.{0} 3} (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)

include hY hc

/-- Transformations out of the boundary of the cells of the strands are weakly contractible. -/
theorem isWeakEquivalence_toUnit_strandBoundary :
    IsWeakEquivalence (toUnit (coherentNat
      ((timesLast ⦋c⦌).obj (representableBoundary.{0} (cellIndex (2 + 0) 2))) Y)) := by
  let A := representableBoundary.{0} (cellIndex (2 + 0) 2)
  have hK : ∀ L, SSet.KanComplex (Y.obj L) := fun L ↦ hY.1.kanComplex_obj 0 L.unop
  let R := Canon.InjectiveReplacement.obj Y
  have hR : IsTarget R := isTarget_replacement hY.1 hK
  let W : Diagram (2 + 0) := (snocFunctor ⦋c⦌).op ⋙ R
  have hW : IsTarget W := hR.comp_snocFunctor
  have hWK : ∀ S, SSet.KanComplex (W.obj (op S)) := fun S ↦ hW.segal.isKan _
  have hWC : ∀ S, TangleGeneral.CubeBoundary.IsProperFace 2 S →
      IsWeakEquivalence (toUnit (W.obj (op S))) := fun S hS ↦ by
    let k : Fin 3 → SimplexCategory := (snocFunctor ⦋c⦌).obj S
    have hk : ∀ i : Fin (2 + 0), k i.castSucc = S i := snocFunctor_obj_castSucc ⦋c⦌ S
    have hy : IsWeakEquivalence (toUnit (Y.obj (op k))) := by
      obtain ⟨hj, i, -, hi⟩ := hS
      fin_cases i
      · exact isWeakEquivalence_toUnit_zero hY hc ((hk 0).trans hi)
      · rcases hj 0 with h0 | ⟨-, h1⟩
        · exact isWeakEquivalence_toUnit_zero hY hc ((hk 0).trans h0)
        · exact isWeakEquivalence_toUnit_one_zero hc ((hk 0).trans h1) ((hk 1).trans hi)
    refine IsWeakEquivalence.of_comp_left
      ((Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y (op k)) :
          IsWeakEquivalence ((Canon.InjectiveReplacement.unit Y).app (op k))) ?_
    exact (congrArg IsWeakEquivalence (toUnit_unique (toUnit (Y.obj (op k))) _)).mp hy
  have h₁ := TangleGeneral.CubeBoundary.isWeakEquivalence_toUnit_boundary hWK hWC
  have hu := (Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit W) hW.fibrant
      (Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ hWK d.unop) A)
  let u := Canon.InjectiveReplacement.unit W
  rw [toUnit_unique (toUnit (coherentNat ((timesLast ⦋c⦌).obj A) Y))
    (((Bridge.coherentNatIso _ Y).hom ≫ (timesLastMapIso ⦋c⦌ A R).hom ≫
      Canon.mapSpace.postcomp A u ≫ (Bridge.coherentNatIso A W).inv) ≫ toUnit _)]
  exact ((isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_of_isIso _).comp
    (hu.comp (isWeakEquivalence_of_isIso _)))).comp h₁

/-- Transformations out of the empty configurations are weakly contractible. -/
theorem isWeakEquivalence_toUnit_emptyChains :
    IsWeakEquivalence (toUnit (coherentNat ((initFunctor 2).op ⋙ IntN (2 + 0)) Y)) := by
  have hK : ∀ L, SSet.KanComplex (Y.obj L) := fun L ↦ hY.1.kanComplex_obj 0 L.unop
  let E : Diagram (2 + 1) := (initFunctor 2).op ⋙ IntN (2 + 0)
  have h : IsWeakEquivalence (coherentNat.precomp (TangleGeneral.Local.toPoint E) Y) :=
    Bridge.isWeakEquivalence_precomp (fun m ↦ IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_toUnit_representable_zero m)
      ((congrArg IsWeakEquivalence (toUnit_unique (toUnit (E.obj m)) _)).mp
        (IntN.isWeakEquivalence_toUnit (2 + 0) ((initFunctor 2).op.obj m)))) hK
  refine h.of_comp_left ?_
  rw [toUnit_unique (_ ≫ _) (coherentNat.evalAt (F := representable.{0} (zeroIndex (2 + 1)))
    (G := Y) (op (zeroIndex (2 + 1))) (ULift.up (𝟙 _)) ≫ toUnit _)]
  exact (isWeakEquivalence_evalAt_representable _ Y).comp
    (isWeakEquivalence_toUnit_zero hY hc rfl)

/-- **Evaluation at the standard strands.** For separated colours, the coherent
transformations out of the configurations coloured by chains of zones into a connected triple
Segal space are the families over the colours of the level `(1, 1, c)`. -/
theorem isWeakEquivalence_pi_lift_evalAt_strandPoint [DiscreteTopology S] :
    IsWeakEquivalence (Pi.lift fun s : S ↦
      coherentNat.evalAt (F := chainColoured S c) (G := Y) (op (colourIndex ⦋c⦌))
        (strandPoint S c s)) := by
  have hK : ∀ L, SSet.KanComplex (Y.obj L) := fun L ↦ hY.1.kanComplex_obj 0 L.unop
  let Q := ContinuousMap.yonedaPresheaf extSimplexTop S
  let B := (timesLast ⦋c⦌).obj (representableBoundary.{0} (cellIndex (2 + 0) 2))
  let M := (timesLast ⦋c⦌).obj (representable.{0} (cellIndex (2 + 0) 2))
  have := Bridge.kanComplex_coherentNat B hK
  have := Bridge.kanComplex_coherentNat (B ⋙ tensorRight Q) hK
  have := Bridge.kanComplex_coherentNat ((initFunctor 2).op ⋙ IntN (2 + 0)) hK
  have := Bridge.kanComplex_coherentNat M hK
  have := mono_whiskerRight
    ((timesLast ⦋c⦌).map (representableBoundaryι.{0} (cellIndex (2 + 0) 2))) Q
  have := Bridge.fibration_precomp (strandBoundaryι S c) hK
  -- restriction to the strands
  have hB : IsWeakEquivalence (toUnit (coherentNat (B ⋙ tensorRight Q) Y)) := by
    rw [toUnit_unique (toUnit _) ((coherentTensorIso B Y Q).hom ≫ toUnit _)]
    exact (isWeakEquivalence_of_isIso _).comp
      (CobordismProgram.Oriented.isWeakEquivalence_toUnit_ihom
        (isWeakEquivalence_toUnit_strandBoundary c hY hc) Q)
  have hbase : IsWeakEquivalence (coherentNat.precomp (strandBase S c) Y) :=
    hB.of_comp_right ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
      (isWeakEquivalence_toUnit_emptyChains hY hc))
  let ψ := pushout.desc (emptyChains S c) (strand S c) (boundary_strand S c)
  have hstrand : IsWeakEquivalence (coherentNat.precomp (strand S c) Y) := by
    have sq := IsPushout.of_hasPushout (strandBase S c) (strandBoundaryι S c)
    have hinr := (Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isPullback
      ((Bridge.isWeakEquivalence_iff _).2 hbase) (isPullback_coherentNat_precomp sq Y).flip)
    have e : coherentNat.precomp ψ Y ≫ coherentNat.precomp
        (pushout.inr (strandBase S c) (strandBoundaryι S c)) Y =
        coherentNat.precomp (strand S c) Y := by
      rw [← coherentNat.precomp_comp]
      exact congrArg (fun φ ↦ coherentNat.precomp φ Y) (pushout.inr_desc _ _ _)
    exact e ▸ ((isLocal_strandStage S c).isWeakEquivalence_coherentNat_precomp hY.1 hK).comp hinr
  -- values at the universal simplex
  let ev : coherentNat M Y ⟶ Y.obj (op (colourIndex ⦋c⦌)) :=
    coherentNat.evalAt (op (colourIndex ⦋c⦌)) (colourCell c)
  have hev : IsWeakEquivalence ev := by
    have := isIso_desc_colourCell c
    have h := (Bridge.isWeakEquivalence_precomp (α := representable.desc (colourCell c))
      (fun m ↦ isWeakEquivalence_of_isIso ((representable.desc (colourCell c)).app m)) hK).comp
        (isWeakEquivalence_evalAt_representable (colourIndex ⦋c⦌) Y)
    refine (congrArg IsWeakEquivalence ((coherentNat.precomp_evalAt _ _ _).trans ?_)).mp h
    refine congrArg (coherentNat.evalAt (op (colourIndex ⦋c⦌))) ?_
    exact (congrArg (fun φ ↦ φ.app (op ⦋0⦌) (colourCell c)) (M.map_id _) :)
  -- families
  have hpow : IsWeakEquivalence ((ihom Q).map ev) :=
    (Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_ihom_map Q
      ((Bridge.isWeakEquivalence_iff _).2 hev))
  have := isIso_pi_lift_evVertex S (Y.obj (op (colourIndex ⦋c⦌)))
  refine (congrArg IsWeakEquivalence ?_).mp (hstrand.comp ((isWeakEquivalence_of_isIso
    (coherentTensorIso M Y Q).hom).comp (hpow.comp (isWeakEquivalence_of_isIso
      (Pi.lift fun s : S ↦ evVertex (colourVertex s) (Y.obj (op (colourIndex ⦋c⦌))))))))
  refine Pi.hom_ext _ _ fun s ↦ ?_
  rw [Category.assoc, Category.assoc, Category.assoc, Pi.lift_π, Pi.lift_π, map_evVertex,
    ← Category.assoc (coherentTensorIso M Y Q).hom, coherentTensorIso_hom_evVertex]
  rw [coherentNat.precomp_evalAt, coherentNat.precomp_evalAt]
  rfl

end HigherFusion.Bead
