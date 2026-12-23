import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.ClassValues
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.ModelDual
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Natural
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.StrandArrow
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Power
import Canon.CobordismLow.DimensionOne.Proofs.Power.Duals
import Canon.CobordismLow.DimensionOne.Proofs.Restriction

/-!
# The two pairing data of a good pairing are universal in every power

A good pairing among straight components and caps has, in every power of the cobar construction,
a universal cap on a dualizable point.  So the arrow of the cap datum is universal there, and so
is that of the cap beside a strand.

## Main results

* `CobordismLow.DimensionOne.isUniversalArrow_capDatum`
* `CobordismLow.DimensionOne.isUniversalArrow_capStrandDatum`
* `CobordismLow.DimensionOne.isUniversalArrow_power_of_isGoodData`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

open Lists Cells

/-- An isomorphism between renamed objects is one. -/
theorem isIso_eqToHom_comp_eqToHom {D : Type*} [Category* D] {X Y : D} {f : X ⟶ Y} (h : IsIso f)
    {X' Y' : D} (p : X' = X) (q : Y = Y') : IsIso (eqToHom p ≫ f ≫ eqToHom q) := by
  subst p q
  simpa using h

section Conjugate

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} {T T' : hoCat (A.obj (2 : ℕ))}
  {U U' : hoCat (A.obj (1 : ℕ))}
  {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶ U}

/-- Universality is invariant under renaming by equalities. -/
theorem IsUniversalArrow.of_eq (hf : IsUniversalArrow A f) (hT : T' = T) (hU : U = U')
    {f' : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T' ⟶ U'}
    (h : f' = eqToHom (congrArg _ hT) ≫ f ≫ eqToHom hU) : IsUniversalArrow A f' :=
  hf.of_iso (eqToIso hT) (eqToIso hU) (by simp [h, eqToHom_map])

/-- The two ways around a square of maps of labels carry an object to the same one. -/
theorem hoLabels_obj_obj_eq {l m₁ m₂ m' : SegalGamma} (f : l ⟶ m₁) (g : m₁ ⟶ m') (f' : l ⟶ m₂)
    (g' : m₂ ⟶ m') (h : f ≫ g = f' ≫ g') (T : hoCat (A.obj l)) :
    (hoLabels A g).obj ((hoLabels A f).obj T) = (hoLabels A g').obj ((hoLabels A f').obj T) := by
  change (hoLabels A f ⋙ hoLabels A g).obj T = (hoLabels A f' ⋙ hoLabels A g').obj T
  rw [← hoCat.map_comp, ← hoCat.map_comp, ← A.map_comp, ← A.map_comp, h]

/-- The comparison of the two ways around a square of maps of labels is an equality. -/
theorem hoGammaCompIso_inv_comp_hom {l m₁ m₂ m' : SegalGamma} (f : l ⟶ m₁) (g : m₁ ⟶ m')
    (f' : l ⟶ m₂) (g' : m₂ ⟶ m') {c : l ⟶ m'} (h : f ≫ g = c) (h' : f' ≫ g' = c)
    (T : hoCat (A.obj l)) :
    (hoGammaCompIso A f g h T).inv ≫ (hoGammaCompIso A f' g' h' T).hom =
      eqToHom (hoLabels_obj_obj_eq f g f' g' (h.trans h'.symm) T) := by
  simp [hoGammaCompIso]

end Conjugate

variable {G : Diagram}

/-- The edge at a label in the two forms. -/
theorem levelEdge_eq_sliceSimplex (e : (G.obj (Index.mk 1 1)) _⦋0⦌) :
    levelEdge e = sliceSimplex e :=
  congrArg (fun u : Index.mk 1 1 ⟶ _ => (G.map u).app (op ⦋0⦌) e) (Prod.ext rfl
    (Quiver.Hom.unop_inj (funext fun i => Fin.cases rfl (fun j => j.elim0) i)))

/-- An end of an arrow is a vertex of the interval. -/
theorem endArrow_eq_vertexIndex (i : Fin 2) :
    endArrow i = vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ (i.succAbove 0)) :=
  Prod.ext rfl (Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x => by
      obtain rfl := Subsingleton.elim (α := Fin 1) x 0
      rfl))))

/-- A vertex of the interval as a face. -/
theorem toOrderHom_const_eq_faceLevels (i : Fin 2) :
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ (i.succAbove 0)).toOrderHom = faceLevels 0 i :=
  OrderHom.ext _ _ (funext fun x => by
    obtain rfl := Subsingleton.elim (α := Fin 1) x 0
    rfl)

/-- The end of the arrow of a pairing is the unit. -/
theorem edgeEnd_pairingArrow (p : (mapSpace dualBase G) _⦋0⦌) :
    edgeEnd (pairingArrow p) =
      objMap ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![])) (pairingUnit p) :=
  (congrArg (fun u => (G.map u).app (op ⦋0⦌) (pairingArrow p))
    (endArrow_eq_vertexIndex 0).symm).trans (map_endArrow_zero_pairingArrow p)

/-- The arrow of a pairing starts at the fold of its points. -/
theorem edgeStart_pairingArrow (p : (mapSpace dualBase G) _⦋0⦌) :
    edgeStart (pairingArrow p) =
      objMap ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1])) (pairingPoints p) :=
  (congrArg (fun u => (G.map u).app (op ⦋0⦌) (pairingArrow p))
    (endArrow_eq_vertexIndex 1).symm).trans (map_endArrow_one_pairingArrow p)

/-- The arrow of a pairing is the morphism of its edge. -/
theorem pairingHom_eq_edgeMorphism (p : (mapSpace dualBase G) _⦋0⦌) :
    pairingHom p = eqToHom (congrArg hoCat.mk (edgeStart_pairingArrow p).symm) ≫
      edgeMorphism (pairingArrow p) ≫ eqToHom (congrArg hoCat.mk (edgeEnd_pairingArrow p)) :=
  homOfEdge_eq_eqToHom_comp_of_eq (levelEdge_eq_sliceSimplex _) (edgeStart_pairingArrow p).symm
    (edgeEnd_pairingArrow p) _ _ _ _

/-- The morphism of a pairing datum is that of its edge. -/
theorem datumHom_eq_edgeMorphism (p : (mapSpace (outerCell 0).toDiagram G) _⦋0⦌) :
    datumHom p = eqToHom (congrArg hoCat.mk (edgeStart_datumEdge p).symm) ≫
      edgeMorphism (datumEdge p) ≫ eqToHom rfl :=
  edgeClass_eq_eqToHom_comp _ _ _

/-- Universality passes between arrows out of equal folds which are morphisms of equal edges. -/
theorem IsUniversalArrow.of_edge {T T' : hoCat (atLabels G 2)} {U U' : hoCat (atLabels G 1)}
    {f : (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶ U}
    {f' : (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T' ⟶ U'}
    (hf : IsUniversalArrow (levelsOf G) f) (hT : T' = T)
    {e e' : (G.obj (Index.mk 1 1)) _⦋0⦌} (he : e = e')
    {p : (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T =
      hoCat.mk (edgeStart e)} {q : hoCat.mk (edgeEnd e) = U}
    {p' : (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T' =
      hoCat.mk (edgeStart e')} {q' : hoCat.mk (edgeEnd e') = U'}
    (h : f = eqToHom p ≫ edgeMorphism e ≫ eqToHom q)
    (h' : f' = eqToHom p' ≫ edgeMorphism e' ≫ eqToHom q') : IsUniversalArrow (levelsOf G) f' := by
  subst hT he q q' h h'
  exact hf.of_eq rfl rfl (by simp)

/-- A map of labels carries a renamed morphism of an edge to that of its image. -/
theorem map_eqToHom_comp_edgeMorphism {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m')
    (e : (G.obj (Index.mk m 1)) _⦋0⦌) {X : hoCat (atLabels G m)}
    (p : X = hoCat.mk (edgeStart e)) {W : hoCat (atLabels G m')}
    (w : W = (hoCat.map ((levelsOf G).map f)).obj X) :
    eqToHom w ≫ (hoCat.map ((levelsOf G).map f)).map (eqToHom p ≫ edgeMorphism e) =
      eqToHom (w.trans ((congrArg (hoCat.map ((levelsOf G).map f)).obj p).trans
          (congrArg hoCat.mk (map_vertexIndex_labelsIndex f 0 e).symm))) ≫
        edgeMorphism ((G.map (labelsIndex f 1)).app (op ⦋0⦌) e) ≫
          eqToHom (congrArg hoCat.mk (map_vertexIndex_labelsIndex f 1 e)) := by
  subst p w
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  exact map_edgeMorphism f e

/-- A map of labels carries a renamed morphism of an edge to an isomorphism when the image of
the edge gives one. -/
theorem isIso_map_eqToHom_comp_edgeMorphism {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m')
    (e : (G.obj (Index.mk m 1)) _⦋0⦌) {X : hoCat (atLabels G m)}
    (p : X = hoCat.mk (edgeStart e))
    (h : IsIso (edgeMorphism ((G.map (labelsIndex f 1)).app (op ⦋0⦌) e))) :
    IsIso ((hoCat.map ((levelsOf G).map f)).map (eqToHom p ≫ edgeMorphism e)) := by
  subst p
  rw [eqToHom_refl, Category.id_comp, map_edgeMorphism]
  exact isIso_eqToHom_comp_eqToHom h _ _

variable (ψ : (mapSpace baseClass.sub.toDiagram G) _⦋0⦌)

/-- The cap datum is universal when the pairing is. -/
theorem isUniversalArrow_capDatum
    (h : IsUniversalArrow (levelsOf G)
      (pairingHom ((mapSpace.precomp baseToBase G).app (op ⦋0⦌) ψ))) :
    IsUniversalArrow (levelsOf G)
      (datumHom ((mapSpace.precomp capDatum G).app (op ⦋0⦌) ψ)) := by
  set p := (mapSpace.precomp baseToBase G).app (op ⦋0⦌) ψ with hp
  set d := (mapSpace.precomp capDatum G).app (op ⦋0⦌) ψ with hd
  have key : ∀ {i : Index} {f : corep i ⟶ (outerCell 0).toDiagram} {f' : corep i ⟶ dualBase}
      (_ : f ≫ capDatum = f' ≫ baseToBase),
      (mapSpace.precomp f G ≫ (evalLevel G i).hom).app (op ⦋0⦌) d =
        (mapSpace.precomp f' G ≫ (Canon.mapSpace.evalCorep i G).hom).app (op ⦋0⦌) p := by
    intro i f f' e
    have e' : mapSpace.precomp capDatum G ≫ mapSpace.precomp f G =
        mapSpace.precomp baseToBase G ≫ mapSpace.precomp f' G := by
      rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, e]
    exact congrArg (((evalLevel G i).hom).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app e' (op ⦋0⦌)) ψ)
  have hT : datumPoint d = pairingPoints p := key cellPoint_capDatum
  have hE : datumEdge d = pairingArrow p := key cellEdge_capDatum
  exact h.of_edge (congrArg hoCat.mk hT) hE.symm (pairingHom_eq_edgeMorphism p)
      (datumHom_eq_edgeMorphism d)

/-- The cap and the strand over two labels lie among straight components and caps. -/
theorem baseClass_mem_upUpper : baseClass.Mem
    (upUpper posName_ne_negName posName_ne_strandName negName_ne_strandName) := fun i l hl => by
  refine LowerSet.mem_Iic_iff.2 ?_
  obtain rfl := Finset.mem_singleton.1 hl
  fin_cases i
  · exact le_of_eq rfl
  · exact mkStage_zero_le _

open Labels in
/-- The cap beside a strand ends on its first label at the empty family. -/
theorem map_pr₀_edgeEnd_upUpper :
    (hoLabels (levelsOf G) pr₀).obj (hoCat.mk (edgeEnd (classValue ψ
        (upUpper posName_ne_negName posName_ne_strandName negName_ne_strandName)
        baseClass_mem_upUpper))) =
      (hoLabels (levelsOf G) (SegalGamma.unitHom (1 : ℕ))).obj
        (hoCat.mk (X := (levelsOf G).obj (0 : ℕ))
          (classValue ψ (Family.empty 0 0) (baseClass_mem_zero _))) := by
  have m₀ : ∀ {j : ℕ} (F : Family j 0), baseClass.Mem F := fun F => baseClass_mem_zero F
  let P₂ := upUpper posName_ne_negName posName_ne_strandName negName_ne_strandName
  have mP := baseClass_mem_upUpper
  refine congrArg hoCat.mk ?_
  have h₀ : P₂.pull some (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom =
      P₂.pull some (faceLevels 0 0) :=
    congrArg (fun θ => P₂.pull some θ) (toOrderHom_const_eq_faceLevels 0)
  refine (congrArg ((G.map (labelsIndex pr₀ 0)).app (op ⦋0⦌))
    (map_vertexIndex_classValue ψ _ mP (m₀ _) h₀)).trans ?_
  refine (map_labelsIndex_classValue ψ pr₀ (m₀ _) (m₀ (Family.empty 1 0)) ?_).trans
    (map_labelsIndex_classValue ψ (SegalGamma.unitHom (1 : ℕ)) (m₀ _) (m₀ _)
      (Family.pull_empty _ _)).symm
  simp only [P₂, upUpper, Family.pull_pull]
  exact Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl)

open Labels in
/-- The cap beside a strand is universal when the cap is and its first point is dualizable. -/
theorem isUniversalArrow_capStrandDatum (hA : IsSymmetricMonoidal (levelsOf G))
    (hu : IsUniversalArrow (levelsOf G)
      (datumHom ((mapSpace.precomp capDatum G).app (op ⦋0⦌) ψ)))
    (hd : IsDualizable hA (objMap ((levelsOf G).map pr₀)
      (datumPoint ((mapSpace.precomp capDatum G).app (op ⦋0⦌) ψ)))) :
    IsUniversalArrow (levelsOf G)
      (datumHom ((mapSpace.precomp capStrandDatum G).app (op ⦋0⦌) ψ)) := by
  let m := (hoSymmMonoidal hA).1
  let s := (hoSymmMonoidal hA).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hA
  let U₃ := upPoints posName_ne_negName posName_ne_strandName negName_ne_strandName
  let P₂ := upUpper posName_ne_negName posName_ne_strandName negName_ne_strandName
  have m₀ : ∀ {j : ℕ} (F : Family j 0), baseClass.Mem F := fun F => baseClass_mem_zero F
  have mP := baseClass_mem_upUpper
  let e := classValue ψ P₂ mP
  let T : hoCat (atLabels G 3) := hoCat.mk (classValue ψ U₃ (m₀ _))
  have hs : objMap ((levelsOf G).map first) (classValue ψ U₃ (m₀ _)) = edgeStart e :=
    (map_labelsIndex_classValue ψ first (m₀ _) (m₀ _) rfl).trans
      (map_vertexIndex_classValue ψ _ mP (m₀ _)
        ((congrArg (fun θ => P₂.pull some θ) (toOrderHom_const_eq_faceLevels 1)).trans
          upUpper_source)).symm
  let S : hoCat (atLabels G 2) := hoCat.mk (edgeEnd e)
  let g : (hoLabels (levelsOf G) first).obj T ⟶ S :=
    eqToHom (congrArg hoCat.mk hs) ≫ edgeMorphism e
  have hstrand : (G.map (labelsIndex pr₁ 1)).app (op ⦋0⦌) e =
      (G.map (vertexIndex 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
        (classValue ψ (singlePoint true strandName) (m₀ _)) := by
    have hθ : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom = degLevels :=
      OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
    exact (map_labelsIndex_classValue ψ pr₁ mP (baseClass.mem_pull _ _ mP) rfl).trans
      ((map_vertexIndex_classValue ψ _ (m₀ _) (baseClass.mem_pull _ _ mP)
        ((congrArg (fun θ => (singlePoint true strandName).pull some θ) hθ).trans
          ((singlePoint_pull_degLevels true).trans upUpper_second.symm))).symm)
  have : IsIso ((hoLabels (levelsOf G) pr₁).map g) := by
    have := isIso_edgeMorphism_degenerate hstrand
    exact isIso_map_eqToHom_comp_edgeMorphism pr₁ e (congrArg hoCat.mk hs) this
  have hcap : (G.map (labelsIndex pr₀ 1)).app (op ⦋0⦌) e =
      datumEdge ((mapSpace.precomp capDatum G).app (op ⦋0⦌) ψ) := by
    refine (map_labelsIndex_classValue ψ pr₀ mP baseClass_mem_cap upUpper_first).trans ?_
    refine (eval_precomp_eq_classValue (f := cellEdge ≫ capDatum) ψ baseClass_mem_cap ?_).symm.trans
      ?_
    · rw [Category.assoc, capDatum_ι, cellEdge_outerMap]
    · rw [Canon.mapSpace.precomp_comp]
      rfl
  have hpt : objMap ((levelsOf G).map pair) (classValue ψ U₃ (m₀ _)) =
      datumPoint ((mapSpace.precomp capDatum G).app (op ⦋0⦌) ψ) := by
    refine (map_labelsIndex_classValue ψ pair (m₀ _) (m₀ pointPair) upPoints_pair).trans ?_
    refine (eval_precomp_eq_classValue (f := cellPoint ≫ capDatum) ψ (m₀ _) ?_).symm.trans ?_
    · rw [Category.assoc, capDatum_ι, cellPoint_outerMap]
    · rw [Canon.mapSpace.precomp_comp]
      rfl
  have hpt' : objMap ((levelsOf G).map last) (classValue ψ U₃ (m₀ _)) =
      datumPoint ((mapSpace.precomp capStrandDatum G).app (op ⦋0⦌) ψ) := by
    refine (map_labelsIndex_classValue ψ last (m₀ _) (m₀ strandPoints) rfl).trans ?_
    refine (eval_precomp_eq_classValue (f := cellPoint ≫ capStrandDatum) ψ (m₀ _) ?_).symm.trans ?_
    · rw [Category.assoc, capStrandDatum_ι, cellPoint_outerMap]
    · rw [Canon.mapSpace.precomp_comp]
      rfl
  have hedge : (G.map (labelsIndex gammaFold 1)).app (op ⦋0⦌) e =
      datumEdge ((mapSpace.precomp capStrandDatum G).app (op ⦋0⦌) ψ) := by
    refine (map_labelsIndex_classValue ψ gammaFold mP baseClass_mem_strandCell
      (congrArg (fun φ => P₂.pull φ OrderHom.id)
        (funext fun β => by fin_cases β <;> rfl : Lists.labelMap gammaFold = foldLabels))).trans ?_
    refine (eval_precomp_eq_classValue (f := cellEdge ≫ capStrandDatum) ψ
      baseClass_mem_strandCell ?_).symm.trans ?_
    · rw [Category.assoc, capStrandDatum_ι, cellEdge_outerMap]
    · rw [Canon.mapSpace.precomp_comp]
      rfl
  let υ := eqToIso (map_pr₀_edgeEnd_upUpper ψ) ≪≫ (h.unitIso.app _).symm
  have hd' : Nonempty (HasRightDual ((hoLabels (levelsOf G) pr₀).obj
      ((hoLabels (levelsOf G) pair).obj T))) := by
    rw [show (hoLabels (levelsOf G) pair).obj T = hoCat.mk _ from congrArg hoCat.mk hpt]
    exact hd
  have hu' : IsUniversalArrow (levelsOf G)
      ((hoGammaCompIso (levelsOf G) pair gammaFold pair_fold T).inv ≫
        (hoGammaCompIso (levelsOf G) first pr₀ first_pr₀ T).hom ≫
          (hoLabels (levelsOf G) pr₀).map g) :=
    hu.of_edge (congrArg hoCat.mk hpt) hcap.symm (datumHom_eq_edgeMorphism _)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (hoGammaCompIso_inv_comp_hom pair gammaFold first pr₀ pair_fold first_pr₀ T))).trans
        (map_eqToHom_comp_edgeMorphism pr₀ e (congrArg hoCat.mk hs) _))
  exact (isUniversalArrow_beside h hA T g υ hd' hu').of_edge (congrArg hoCat.mk hpt'.symm) hedge
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (hoGammaCompIso_inv_comp_hom last gammaFold first gammaFold last_fold first_fold T))).trans
      (map_eqToHom_comp_edgeMorphism gammaFold e (congrArg hoCat.mk hs) _))
    (datumHom_eq_edgeMorphism _)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- The first point of a good pairing is dualizable in the cobar construction. -/
theorem isDualizable_pairingPoints (hC : IsSymmetricMonoidalComplete C)
    (Z : (coherentNat dualBase (Functor.uncurry.obj C)) _⦋0⦌) (hZ : IsGoodPairing hC Z) :
    IsDualizable (isSymmetricMonoidal_model hC)
      (objMap ((levelsOf (model C)).map Labels.pr₀)
        (pairingPoints
          ((Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).hom.app _ Z))) := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_model hC)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_model hC)).2
  obtain ⟨i⟩ := nonempty_iso_pairingPoints Z
  exact (nonempty_hasRightDual_congr i).1
    (isDualizable_objMap hC.1 (isSymmetricMonoidal_model hC) (modelUnit C) hZ.1)

/-- A map of diagrams carries a universal pairing with dualizable first point to two universal
pairing data. -/
theorem isUniversalArrow_data_postcomp {G G' : Diagram} (F : G ⟶ G')
    (q : (mapSpace baseClass.sub.toDiagram G) _⦋0⦌) (hA : IsSymmetricMonoidal (levelsOf G))
    (hA' : IsSymmetricMonoidal (levelsOf G'))
    (hu : IsUniversalArrow (levelsOf G)
      (pairingHom ((mapSpace.precomp baseToBase G).app (op ⦋0⦌) q)))
    (hd : IsDualizable hA (objMap ((levelsOf G).map Labels.pr₀)
      (pairingPoints ((mapSpace.precomp baseToBase G).app (op ⦋0⦌) q)))) :
    IsUniversalArrow (levelsOf G') (datumHom ((mapSpace.precomp capDatum G').app (op ⦋0⦌)
        ((mapSpace.postcomp _ F).app (op ⦋0⦌) q))) ∧
      IsUniversalArrow (levelsOf G') (datumHom ((mapSpace.precomp capStrandDatum G').app (op ⦋0⦌)
        ((mapSpace.postcomp _ F).app (op ⦋0⦌) q))) := by
  let p := (mapSpace.precomp baseToBase G).app (op ⦋0⦌) q
  let q' := (mapSpace.postcomp _ F).app (op ⦋0⦌) q
  have hp : (mapSpace.postcomp dualBase F).app (op ⦋0⦌) p =
      (mapSpace.precomp baseToBase G').app (op ⦋0⦌) q' := rfl
  have hu' : IsUniversalArrow (levelsOf G')
      (datumHom ((mapSpace.precomp capDatum G').app (op ⦋0⦌) q')) :=
    isUniversalArrow_capDatum q' (hp ▸ isUniversalArrow_postcomp F p hA hA' hu hd)
  refine ⟨hu', isUniversalArrow_capStrandDatum q' hA' hu' ?_⟩
  refine Eq.mp (congrArg (IsDualizable hA') ?_)
    (isDualizable_objMap hA hA' (Functor.curry.map F) hd)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality (pointArrow 0)) (op ⦋0⦌))
    (pairingPoints p)).trans (congrArg ((G'.map (pointArrow 0)).app (op ⦋0⦌)) ?_)
  refine Eq.trans ?_ (congrArg ((evalLevel G' (Index.mk 2 0)).hom.app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Canon.mapSpace.precomp_comp cellPoint capDatum G') (op ⦋0⦌)) q'))
  rw [cellPoint_capDatum, Canon.mapSpace.precomp_comp]
  rfl

/-- The two pairing data of a good pairing are universal in every power. -/
theorem isUniversalArrow_power_of_isGoodData (hC : IsSymmetricMonoidalComplete C)
    (q : (mapSpace baseClass.sub.toDiagram (model C)) _⦋0⦌) (hq : IsGoodData hC baseToBase q)
    (L : SSet.{0}) :
    IsUniversalArrow (levelsOf (model C ⋙ ihom L))
        (datumHom ((mapSpace.postcomp _ (constPower (model C) L)).app (op ⦋0⦌)
          ((mapSpace.precomp capDatum (model C)).app (op ⦋0⦌) q))) ∧
      IsUniversalArrow (levelsOf (model C ⋙ ihom L))
        (datumHom ((mapSpace.postcomp _ (constPower (model C) L)).app (op ⦋0⦌)
          ((mapSpace.precomp capStrandDatum (model C)).app (op ⦋0⦌) q))) := by
  obtain ⟨hd, hu⟩ : IsDualizable (isSymmetricMonoidal_model hC)
        (objMap ((levelsOf (model C)).map Labels.pr₀)
          (pairingPoints ((mapSpace.precomp baseToBase (model C)).app (op ⦋0⦌) q))) ∧
      IsUniversalArrow (levelsOf (model C))
        (pairingHom ((mapSpace.precomp baseToBase (model C)).app (op ⦋0⦌) q)) := by
    have hp := ConcreteCategory.congr_hom (NatTrans.congr_app
      (Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).inv_hom_id (op ⦋0⦌))
      ((mapSpace.precomp baseToBase (model C)).app (op ⦋0⦌) q)
    have hd := isDualizable_pairingPoints hC _ hq
    have hu := hq.2
    refine ⟨?_, ?_⟩
    · exact hp ▸ hd
    · exact hp ▸ hu
  exact isUniversalArrow_data_postcomp (constPower (model C) L) q
    (isSymmetricMonoidal_model hC) ((isTarget_model hC).power L).isSymmetricMonoidal hu hd

end CobordismLow.DimensionOne
