/-
The values of a cocone under the bar construction on pairs of cells, and their balancing.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.BarPoints
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Cells

/-!
# Cocones under the bar construction and pairs of cells

Let `B` be a collage on `[2]`.  The value of a cocone under the bar construction at a point over a
chain is, for every place where the chain is cut, its value on two cells of the point: the one from
the start of the chain to the cut and the one from there to the end.  So the value `F (m, n)` of a
cocone on pairs of cells comes with isomorphisms `F (m ⊗ c, n) ≅ F (m, c ⊗ n)`.

## Main definitions

* `ComparisonTheorems.TCPresentation.pairLeg`: the value of a cocone on pairs of cells.
* `ComparisonTheorems.TCPresentation.cut`: the value at a point is the value on the cells of a cut.
* `ComparisonTheorems.TCPresentation.legBalancing`: the balancing, with its values on the cells of points
  in `ComparisonTheorems.TCPresentation.legBalancing_restrict`.
-/

universe w

open CategoryTheory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k]

/-! ### Cutting a chain -/

section Cut

variable (B : Collage k (Fin 3))

/-- A pair of cells, as a family over the steps of the chain `0, 1, 2`. -/
def pairSpine : B.Cell 0 1 (by decide) × B.Cell 1 2 (by decide) ⥤ Spine B :=
  Functor.pi' fun i => match i with
    | 0 => CategoryTheory.Prod.fst _ _
    | 1 => CategoryTheory.Prod.snd _ _

variable {q r : ℕ} {x : Fin (r + 1) →o Fin 3}

/-- The two cells of a point that belong to a cut of its chain. -/
def cutPair (u : Fin 3 →o Fin (r + 1)) (h : x.comp u = OrderHom.id) :
    CollagePoint (B.restrict x) ⥤ B.Cell 0 1 (by decide) × B.Cell 1 2 (by decide) :=
  Functor.prod' (cellFunctor (B.restrict x) (u 0) (u 1) (u.monotone (by decide)) ⋙
      castCell B (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1) _ _)
    (cellFunctor (B.restrict x) (u 1) (u 2) (u.monotone (by decide)) ⋙
      castCell B (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 2) _ _)

/-- The two cells that belong to a cut are the cells over the steps of the restriction of the
point. -/
def cutPairIso (u : Fin 3 →o Fin (r + 1)) (h : x.comp u = OrderHom.id) :
    cutPair B u h ⋙ pairSpine B ≅ stepsAlong B u h :=
  NatIso.ofComponents (fun e => Pi.isoMk fun i => match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _) (by
      intro e e' f
      funext i
      match i with
      | 0 =>
        exact (Category.comp_id ((cutPair B u h).map f).1).trans
          (Category.id_comp ((cutPair B u h).map f).1).symm
      | 1 =>
        exact (Category.comp_id ((cutPair B u h).map f).2).trans
          (Category.id_comp ((cutPair B u h).map f).2).symm)

variable {B} {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as)
  {D : RexCat.{w, w, w + 1} k}
  (F : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape (RexOp.one D))

/-- The value of a cocone on pairs of cells. -/
def pairLeg : B.Cell 0 1 (by decide) × B.Cell 1 2 (by decide) ⥤ D :=
  pairSpine B ⋙ stepLeg ρ F isBarChain_id ⋙ Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0

/-- The value of a cocone at a point over a chain. -/
abbrev pointLeg (hx : IsBarChain x) : CollagePoint (B.restrict x) ⥤ D :=
  spine (B.restrict x) ⋙ stepLeg ρ F hx ⋙ Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0

/-- The value of a cocone at a point over a chain is its value on the two cells that belong to a
cut. -/
def cut (hx : IsBarChain x) (u : Fin 3 →o Fin (r + 1)) (h : x.comp u = OrderHom.id) (h₀ : u 0 = 0)
    (h₁ : u 2 = Fin.last r) : cutPair B u h ⋙ pairLeg ρ F ≅ pointLeg ρ F hx :=
  Functor.isoWhiskerRight (cutPairIso B u h) (stepLeg ρ F isBarChain_id ⋙ Pi.eval _ 0) ≪≫
    Functor.isoWhiskerRight (legIso ρ F hx isBarChain_id u h h₀ h₁) (Pi.eval _ 0)

/-- Cuts of a point and of its restriction. -/
theorem cut_comp (hx : IsBarChain x) (t : Fin (q + 1) →o Fin (r + 1)) (hy : IsBarChain (x.comp t))
    (u : Fin 3 →o Fin (q + 1)) (h : (x.comp t).comp u = OrderHom.id) (h₀ : t 0 = 0)
    (h₁ : t (Fin.last q) = Fin.last r) (h₀' : u 0 = 0) (h₁' : u 2 = Fin.last q)
    (h₀'' : t.comp u 0 = 0) (h₁'' : t.comp u 2 = Fin.last r) (e : CollagePoint (B.restrict x)) :
    (cut ρ F hx (t.comp u) h h₀'' h₁'').hom.app e =
      (cut ρ F hy u h h₀' h₁').hom.app (e.restrict t) ≫
        (legIso ρ F hx hy t rfl h₀ h₁).hom.app e 0 :=
  (congrArg (fun f => (stepLeg ρ F isBarChain_id).map ((cutPairIso B (t.comp u) h).hom.app e) 0 ≫
    f 0) (legIso_comp ρ F hx isBarChain_id t hy u h h₀ h₁ h₀' h₁' h₀'' h₁'' e)).trans
      (Category.assoc _ _ _).symm

/-- Equal cuts give the same comparison. -/
theorem cut_heq (hx : IsBarChain x) {u u' : Fin 3 →o Fin (r + 1)} (hu : u = u')
    (h : x.comp u = OrderHom.id) (h₀ : u 0 = 0) (h₁ : u 2 = Fin.last r)
    (h' : x.comp u' = OrderHom.id) (h₀' : u' 0 = 0) (h₁' : u' 2 = Fin.last r)
    (e : CollagePoint (B.restrict x)) :
    (cut ρ F hx u h h₀ h₁).hom.app e ≍ (cut ρ F hx u' h' h₀' h₁').hom.app e := by
  subst hu
  rfl

end Cut

/-! ### Triples of cells -/

section Triple

variable (B : Collage k (Fin 3))

/-- The triples of cells over the steps of the chain `0, 1, 1, 2`. -/
abbrev Triple : Type w :=
  B.Cell 0 1 (by decide) × B.Cell 1 1 le_rfl × B.Cell 1 2 (by decide)

/-- The triple of cells of a point over the chain `0, 1, 1, 2`. -/
def triple : CollagePoint (B.restrict barOne) ⥤ Triple B :=
  Functor.prod' (cellFunctor (B.restrict barOne) 0 1 (by decide))
    (Functor.prod' (cellFunctor (B.restrict barOne) 1 2 (by decide))
      (cellFunctor (B.restrict barOne) 2 3 (by decide)))

/-- The composite of the first two cells of a triple. -/
def mulFst : Triple B ⥤ B.Cell 0 1 (by decide) × B.Cell 1 2 (by decide) :=
  Functor.prod' (Functor.prod' (CategoryTheory.Prod.fst _ _)
      (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _) ⋙
        Functor.uncurry.obj (B.comp _ _))
    (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _)

/-- The composite of the last two cells of a triple. -/
def mulSnd : Triple B ⥤ B.Cell 0 1 (by decide) × B.Cell 1 2 (by decide) :=
  Functor.prod' (CategoryTheory.Prod.fst _ _)
    (CategoryTheory.Prod.snd _ _ ⋙ Functor.uncurry.obj (B.comp _ _))

/-- The cells of the second cut of a point are composites of the first two cells over the steps. -/
def mulFstIso : triple B ⋙ mulFst B ≅ cutPair B cutSnd barOne_comp_cutSnd :=
  NatIso.ofComponents
    (fun e => Iso.prod (e.compIso (i := 0) (j := 1) (l := 2) (by decide) (by decide)) (Iso.refl _))
    fun f => Prod.ext (f.comp_comm (i := 0) (j := 1) (l := 2) (by decide) (by decide)).symm
      ((Category.comp_id (f.app 2 3 _)).trans (Category.id_comp (f.app 2 3 _)).symm)

/-- The cells of the first cut of a point are composites of the last two cells over the steps. -/
def mulSndIso : triple B ⋙ mulSnd B ≅ cutPair B cutFst barOne_comp_cutFst :=
  NatIso.ofComponents
    (fun e => Iso.prod (Iso.refl _) (e.compIso (i := 1) (j := 2) (l := 3) (by decide) (by decide)))
    fun f => Prod.ext ((Category.comp_id (f.app 0 1 _)).trans (Category.id_comp (f.app 0 1 _)).symm)
      (f.comp_comm (i := 1) (j := 2) (l := 3) (by decide) (by decide)).symm

/-- Families over the three steps of the chain `0, 1, 1, 2` are triples. -/
def tripleSpine : Spine (B.restrict barOne) ⥤ Triple B :=
  Functor.prod' (Pi.eval _ 0) (Functor.prod' (Pi.eval _ 1) (Pi.eval _ 2))

instance : (tripleSpine B).IsEquivalence where
  faithful := ⟨fun {s s' f g} h => funext fun i => by
    fin_cases i
    · exact congrArg (fun p => p.1) h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2) h⟩
  full := ⟨fun {s s'} f => ⟨fun i => match i with
    | 0 => f.1
    | 1 => f.2.1
    | 2 => f.2.2, rfl⟩⟩
  essSurj := Functor.essSurj_of_surj fun p => ⟨fun i => match i with
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2, rfl⟩

instance : (triple B).IsEquivalence :=
  inferInstanceAs (spine (B.restrict barOne) ⋙ tripleSpine B).IsEquivalence

end Triple

/-! ### The balancing -/

section Balancing

variable {B : Collage k (Fin 3)} {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)}
  (ρ : PointReading B X.as) {D : RexCat.{w, w, w + 1} k}
  (F : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape (RexOp.one D))

/-- The balancing of the value of a cocone, on the cells of a point over the chain `0, 1, 1, 2`. -/
def pointBalancing : triple B ⋙ mulFst B ⋙ pairLeg ρ F ≅ triple B ⋙ mulSnd B ⋙ pairLeg ρ F :=
  (Functor.isoWhiskerRight (mulFstIso B) (pairLeg ρ F) ≪≫
    cut ρ F isBarChain_barOne cutSnd barOne_comp_cutSnd rfl rfl) ≪≫
      (Functor.isoWhiskerRight (mulSndIso B) (pairLeg ρ F) ≪≫
        cut ρ F isBarChain_barOne cutFst barOne_comp_cutFst rfl rfl).symm

/-- The balancing of the value of a cocone on pairs of cells. -/
noncomputable def legBalancing : mulFst B ⋙ pairLeg ρ F ≅ mulSnd B ⋙ pairLeg ρ F :=
  ((Functor.whiskeringLeft _ _ D).obj (triple B)).preimageIso (pointBalancing ρ F)

/-- The balancing on the cells of a point. -/
theorem legBalancing_app (e : CollagePoint (B.restrict barOne)) :
    (legBalancing ρ F).hom.app ((triple B).obj e) = (pointBalancing ρ F).hom.app e :=
  congrArg (fun η => NatTrans.app η e)
    (((Functor.whiskeringLeft _ _ D).obj (triple B)).map_preimage (pointBalancing ρ F).hom)

/-- A morphism from a composite of cells, for other names of the indices. -/
def castMul {P : Type} [Preorder P] (B : Collage k P) {i i' j j' l l' : P} (hi : i = i')
    (hj : j = j') (hl : l = l') {h : i ≤ j} {h' : j ≤ l} (h₁ : i' ≤ j') (h₁' : j' ≤ l')
    {X : B.Cell i j h} {Y : B.Cell j l h'} {Z : B.Cell i l (h.trans h')}
    (f : B.mul h h' X Y ⟶ Z) :
    B.mul h₁ h₁' ((castCell B hi hj h h₁).obj X) ((castCell B hj hl h' h₁').obj Y) ⟶
      (castCell B hi hl (h.trans h') (h₁.trans h₁')).obj Z := by
  subst hi hj hl
  exact f

/-- The value of a cocone on pairs of cells, as a functor of two variables. -/
abbrev legFunctor : B.Cell 0 1 (by decide) ⥤ B.Cell 1 2 (by decide) ⥤ D :=
  Functor.curry.obj (pairLeg ρ F)

/-- The balancing compares the two cuts of a point over the chain `0, 1, 1, 2`, for another name of
the chain. -/
theorem legBalancing_point {x : Fin 4 →o Fin 3} (h : x = barOne) (hx : IsBarChain x)
    (h₁ : x.comp cutFst = OrderHom.id) (h₂ : x.comp cutSnd = OrderHom.id)
    (e : CollagePoint (B.restrict x)) :
    (legBalancing ρ F).hom.app
        ((castCell B (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1) _ _).obj
            (e.cell 0 1 (by decide)),
          (castCell B (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 2) _ _).obj
            (e.cell 1 2 (by decide)),
          (castCell B (DFunLike.congr_fun h 2) (DFunLike.congr_fun h 3) _ _).obj
            (e.cell 2 3 (by decide))) ≫
      ((legFunctor ρ F).obj _).map (castMul B (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 2)
          (DFunLike.congr_fun h 3) _ _
          (e.compIso (i := 1) (j := 2) (l := 3) (by decide) (by decide)).hom) ≫
        (cut ρ F hx cutFst h₁ rfl rfl).hom.app e =
    ((legFunctor ρ F).map (castMul B (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
          (DFunLike.congr_fun h 2) _ _
          (e.compIso (i := 0) (j := 1) (l := 2) (by decide) (by decide)).hom)).app _ ≫
        (cut ρ F hx cutSnd h₂ rfl rfl).hom.app e := by
  subst h
  have h₃ : (pointBalancing ρ F).hom ≫ (Functor.isoWhiskerRight (mulSndIso B) (pairLeg ρ F) ≪≫
      cut ρ F isBarChain_barOne cutFst barOne_comp_cutFst rfl rfl).hom =
        (Functor.isoWhiskerRight (mulFstIso B) (pairLeg ρ F) ≪≫
          cut ρ F isBarChain_barOne cutSnd barOne_comp_cutSnd rfl rfl).hom := by
    rw [pointBalancing, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact (congrArg (· ≫ _) (legBalancing_app ρ F e)).trans (congrArg (fun η => NatTrans.app η e) h₃)

/-- Composition of both sides of an equation with a morphism. -/
theorem comp_eq_comp {C : Type*} [Category C] {a b b' c d e : C} {f : a ⟶ b} {g : b ⟶ c}
    {h : c ⟶ d} {f' : a ⟶ b'} {h' : b' ⟶ d} (H : f ≫ g ≫ h = f' ≫ h') (i : d ⟶ e) :
    f ≫ g ≫ h ≫ i = f' ≫ h' ≫ i := by
  rw [← Category.assoc f' h' i, ← H, Category.assoc, Category.assoc]

/-- The balancing compares the cuts of a point at two places, `t 1` and `t 2`, with the same
value. -/
theorem legBalancing_restrict {r : ℕ} {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x)
    (t : Fin 4 →o Fin (r + 1)) (h : x.comp t = barOne) (h₀ : t 0 = 0) (h₃ : t 3 = Fin.last r)
    (h₁ : x.comp (t.comp cutFst) = OrderHom.id) (h₂ : x.comp (t.comp cutSnd) = OrderHom.id)
    (h₀₁ : t.comp cutFst 0 = 0) (h₀₂ : t.comp cutSnd 0 = 0) (h₃₁ : t.comp cutFst 2 = Fin.last r)
    (h₃₂ : t.comp cutSnd 2 = Fin.last r) (e : CollagePoint (B.restrict x)) :
    (legBalancing ρ F).hom.app
        ((castCell B (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1) _ _).obj
            (e.cell (t 0) (t 1) (t.monotone (by decide))),
          (castCell B (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 2) _ _).obj
            (e.cell (t 1) (t 2) (t.monotone (by decide))),
          (castCell B (DFunLike.congr_fun h 2) (DFunLike.congr_fun h 3) _ _).obj
            (e.cell (t 2) (t 3) (t.monotone (by decide)))) ≫
      ((legFunctor ρ F).obj _).map (castMul B (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 2)
          (DFunLike.congr_fun h 3) _ _ (e.compIso (i := t 1) (j := t 2) (l := t 3)
            (t.monotone (by decide)) (t.monotone (by decide))).hom) ≫
        (cut ρ F hx (t.comp cutFst) h₁ h₀₁ h₃₁).hom.app e =
    ((legFunctor ρ F).map (castMul B (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
          (DFunLike.congr_fun h 2) _ _ (e.compIso (i := t 0) (j := t 1) (l := t 2)
            (t.monotone (by decide)) (t.monotone (by decide))).hom)).app _ ≫
        (cut ρ F hx (t.comp cutSnd) h₂ h₀₂ h₃₂).hom.app e := by
  have hy : IsBarChain (x.comp t) := h ▸ isBarChain_barOne
  have key := legBalancing_point ρ F h hy h₁ h₂ (e.restrict t)
  rw [cut_comp ρ F hx t hy cutFst h₁ h₀ h₃ rfl rfl h₀₁ h₃₁ e,
    cut_comp ρ F hx t hy cutSnd h₂ h₀ h₃ rfl rfl h₀₂ h₃₂ e]
  exact comp_eq_comp key _

end Balancing

end ComparisonTheorems.TCPresentation
