/-
The balanced functor of the cocone of end points.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.EndCocone

/-!
# The balanced functor of the cocone of end points

The composite of the cocone of end points and a 1-cell `g` to a category is, on pairs of successive
cells, the functor of `g` at their composite, and its balancing is the associativity of composition.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.endCompose`: the composite of the cocone of end points and a 1-cell.
* `ComparisonTheorems.TCPresentation.outerFunctor`: the functor of the cells between the ends that a
  1-cell is.
* `ComparisonTheorems.TCPresentation.endPair`: the value of the composite at a pair of cells.
* `ComparisonTheorems.TCPresentation.legBalancing_endPair`: its balancing is associativity.
-/

universe w

open CategoryTheory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation

/-- The image of an equation for the values of a natural transformation. -/
theorem map_comp_comp_eq {A C E : Type*} [Category A] [Category C] [Category E] {L M : A ⥤ C}
    (N : L ⟶ M) (G : C ⥤ E) {p s : A} (a : p ⟶ s) {v w : C} {l : L.obj s ⟶ w} {P : w ⟶ v}
    {c : M.obj s ⟶ v} {c' : M.obj p ⟶ v} (h : l ≫ P = N.app s ≫ c) (hc : M.map a ≫ c = c') :
    (G.map (L.map a) ≫ G.map l) ≫ G.map P = G.map (N.app p) ≫ G.map c' := by
  rw [Category.assoc, ← G.map_comp, ← G.map_comp, ← G.map_comp, h, ← hc, N.naturality_assoc]

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as)
  {D : RexCat.{w, w, w + 1} k} (g : X.as.obj (chainVertex ends) ⟶ RexOp.one D)

/-- The functor of the cells between the ends that a 1-cell is. -/
def outerFunctor : B.Cell 0 2 (by decide) ⥤ D :=
  endTotal ρ ⋙ g.functor ⋙ Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0

/-- The composite of the cocone of end points and a 1-cell. -/
noncomputable abbrev endCompose :
    Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape (RexOp.one D) :=
  endCocone X ≫ Diagrams.constMap _ g

variable (B) in
/-- The composites of pairs of cells. -/
abbrev pairMul : B.Cell 0 1 (by decide) × B.Cell 1 2 (by decide) ⥤ B.Cell 0 2 (by decide) :=
  Functor.uncurry.obj (B.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide))

/-- The value of the composite at a pair of cells is that of the 1-cell at their composite. -/
noncomputable def endPair : pairLeg ρ (endCompose g) ≅ pairMul B ⋙ outerFunctor ρ g :=
  Functor.isoWhiskerLeft (pairSpine B) (Functor.isoWhiskerRight (endMul ρ isBarChain_id)
    (g.functor ⋙ Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0))

variable {r : ℕ} {x : Fin (r + 1) →o Fin 3}

/-- The comparison of the value at a point over a chain with the value at a pair of cells of the
point is the comparison of their composite with the cell between the ends. -/
theorem cut_outerCellValue (hx : IsBarChain x) (u : Fin 3 →o Fin (r + 1))
    (h : x.comp u = OrderHom.id) (h₀ : u 0 = 0) (h₁ : u 2 = Fin.last r)
    (h' : x.comp (u.comp ends) = ends)
    (h₀' : u.comp ends 0 = 0) (h₁' : u.comp ends 1 = Fin.last r) (e : CollagePoint (B.restrict x)) :
    (cut ρ (endCompose g) hx u h h₀ h₁).hom.app e ≫
        g.functor.map ((outerCellValue ρ hx (u.comp ends) h' h₀' h₁').hom.app e) (0 : Fin 1) =
      (endPair ρ g).hom.app ((cutPair B u h).obj e) ≫
        (outerFunctor ρ g).map (castMulTo B (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
          (DFunLike.congr_fun h 2) rfl rfl (by decide) (by decide) (by decide)
          (e.compIso (i := u 0) (j := u 1) (l := u 2) (u.monotone (by decide))
            (u.monotone (by decide))).hom) := by
  have h₂ := legIso_endMul ρ hx u h isBarChain_id h₀ h₁ h' h₀' h₁' e
  have h₃ : (cut ρ (endCompose g) hx u h h₀ h₁).hom.app e =
      (stepLeg ρ (endCompose g) isBarChain_id).map ((cutPairIso B u h).hom.app e) (0 : Fin 1) ≫
        g.functor.map ((legIso ρ (endCocone X) hx isBarChain_id u h h₀ h₁).hom.app e) (0 : Fin 1) :=
    congrArg (fun f => _ ≫ f (0 : Fin 1))
      (legIso_comp_constMap ρ (endCocone X) g hx isBarChain_id u h h₀ h₁ e)
  rw [h₃]
  have h₄ : (mulCell B isBarChain_id).map ((cutPairIso B u h).hom.app e) = 𝟙 _ :=
    (pairMul B).map_id ((cutPair B u h).obj e)
  refine map_comp_comp_eq (endMul ρ isBarChain_id).hom
    (g.functor ⋙ Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0)
    ((cutPairIso B u h).hom.app e) h₂ ?_
  exact (congrArg (fun f => (endTotal ρ).map f ≫ _) h₄).trans
    ((congrArg (· ≫ _) ((endTotal ρ).map_id _)).trans (Category.id_comp _))

/-- The compatibility of two natural transformations with associativity, from the cells of a
point. -/
theorem comp_eq_comp_of_cells {E : Type*} [Category E] {L₁ L₂ L₁' L₂' W G₁ G₂ G₁' G₂' G₃ : E}
    {b : L₁ ⟶ L₂} {f : L₁ ⟶ L₁'} {h : L₂ ⟶ L₂'} {C₁ : L₁' ⟶ W} {C₂ : L₂' ⟶ W} {P : W ⟶ G₃}
    {η₁ : L₁ ⟶ G₁} {η₂ : L₂ ⟶ G₂} {η₁' : L₁' ⟶ G₁'} {η₂' : L₂' ⟶ G₂'} {a : G₁ ⟶ G₂} {f' : G₁ ⟶ G₁'}
    (h' : G₂ ≅ G₂') {c₁ : G₁' ⟶ G₃} (c₂ : G₂' ≅ G₃) (hb : b ≫ h ≫ C₂ = f ≫ C₁)
    (n₁ : η₁ ≫ f' = f ≫ η₁') (n₂ : η₂ ≫ h'.hom = h ≫ η₂') (p₁ : C₁ ≫ P = η₁' ≫ c₁)
    (p₂ : C₂ ≫ P = η₂' ≫ c₂.hom) (as : f' ≫ c₁ = a ≫ h'.hom ≫ c₂.hom) : b ≫ η₂ = η₁ ≫ a := by
  rw [← cancel_mono (h'.hom ≫ c₂.hom), Category.assoc, Category.assoc, ← as, reassoc_of% n₁, ← p₁,
    ← reassoc_of% hb, p₂, reassoc_of% n₂]

/-- The image of an equation of three composites, for other names of two of the morphisms. -/
theorem map_comp_eq_map_comp_comp {A E : Type*} [Category A] [Category E] (G : A ⥤ E)
    {x y z t v : A} {f f' : x ⟶ y} {c : y ⟶ v} {a : x ⟶ z} {h h' : z ⟶ t} {c' : t ⟶ v}
    (hf : f = f') (hh : h = h') (H : f' ≫ c = a ≫ h' ≫ c') :
    G.map f ≫ G.map c = G.map a ≫ G.map h ≫ G.map c' := by
  rw [hf, hh, ← G.map_comp, ← G.map_comp, ← G.map_comp, H]

/-- The value at the ends for two names of the ends. -/
theorem outerCellValue_heq (hx : IsBarChain x) {v v' : Fin 2 →o Fin (r + 1)} (hv : v = v')
    (h : x.comp v = ends) (h₀ : v 0 = 0) (h₁ : v 1 = Fin.last r) (h' : x.comp v' = ends)
    (h₀' : v' 0 = 0) (h₁' : v' 1 = Fin.last r) (e : CollagePoint (B.restrict x)) :
    (outerCellValue ρ hx v h h₀ h₁).hom.app e ≍ (outerCellValue ρ hx v' h' h₀' h₁').hom.app e := by
  subst hv
  rfl

/-- The balancing of the cocone of end points is associativity. -/
theorem legBalancing_endPair (e : CollagePoint (B.restrict barOne)) :
    (legBalancing ρ (endCompose g)).hom.app ((triple B).obj e) ≫
        (endPair ρ g).hom.app ((mulSnd B).obj ((triple B).obj e)) =
      (endPair ρ g).hom.app ((mulFst B).obj ((triple B).obj e)) ≫
        (outerFunctor ρ g).map (B.assoc _ _ _ (e.cell 0 1 (by decide)) (e.cell 1 2 (by decide))
            (e.cell 2 3 (by decide))).hom := by
  have hv : cutFst.comp ends = cutSnd.comp ends := by
    ext i; fin_cases i <;> rfl
  have h₁ : barOne.comp (cutFst.comp ends) = ends := by
    ext i; fin_cases i <;> rfl
  have h₂ : barOne.comp (cutSnd.comp ends) = ends := by
    ext i; fin_cases i <;> rfl
  have hP : (outerCellValue ρ isBarChain_barOne (cutFst.comp ends) h₁ rfl rfl).hom.app e =
      (outerCellValue ρ isBarChain_barOne (cutSnd.comp ends) h₂ rfl rfl).hom.app e :=
    eq_of_heq (outerCellValue_heq ρ isBarChain_barOne hv h₁ rfl rfl h₂ rfl rfl e)
  have p₁ := cut_outerCellValue ρ g isBarChain_barOne cutSnd barOne_comp_cutSnd rfl rfl h₂ rfl rfl e
  have p₂ := cut_outerCellValue ρ g isBarChain_barOne cutFst barOne_comp_cutFst rfl rfl h₁ rfl rfl e
  rw [hP] at p₂
  have h₃ : (pointBalancing ρ (endCompose g)).hom ≫
      (Functor.isoWhiskerRight (mulSndIso B) (pairLeg ρ (endCompose g)) ≪≫
        cut ρ (endCompose g) isBarChain_barOne cutFst barOne_comp_cutFst rfl rfl).hom =
          (Functor.isoWhiskerRight (mulFstIso B) (pairLeg ρ (endCompose g)) ≪≫
            cut ρ (endCompose g) isBarChain_barOne cutSnd barOne_comp_cutSnd rfl rfl).hom := by
    rw [pointBalancing, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact comp_eq_comp_of_cells (f := (pairLeg ρ (endCompose g)).map ((mulFstIso B).hom.app e))
    (h := (pairLeg ρ (endCompose g)).map ((mulSndIso B).hom.app e))
    ((pairMul B ⋙ outerFunctor ρ g).mapIso ((mulSndIso B).app e))
    ((outerFunctor ρ g).mapIso (e.compIso (i := 0) (j := 1) (l := 3) (by decide) (by decide)))
    ((congrArg (· ≫ _) (legBalancing_app ρ (endCompose g) e)).trans
      (congrArg (fun η => NatTrans.app η e) h₃))
    ((endPair ρ g).hom.naturality ((mulFstIso B).hom.app e)).symm
    ((endPair ρ g).hom.naturality ((mulSndIso B).hom.app e)).symm p₁ p₂
    (map_comp_eq_map_comp_comp (outerFunctor ρ g) (uncurry_map_left _ _ _)
      (uncurry_map_right _ _ _)
      (e.compIso_assoc (i := 0) (j := 1) (l := 2) (p := 3) (by decide) (by decide) (by decide)))

end ComparisonTheorems.TCPresentation
