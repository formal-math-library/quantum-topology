/-
The coherence of attaching three discs in turn, from one homotopy.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachSites

/-!
# Three discs attached in turn

At a site where a disc attaches, the two ways from three discs attached in turn to their product
attached agree as soon as the two composite isotopies are homotopic.

* `DiskFunctor.AttachSite.ThriceData`: the object and three discs, with the paths.
* `DiskFunctor.AttachSite.ThriceData.assocDisc`: associativity of the product of discs.
* `DiskFunctor.AttachSite.ThriceData.pentagon`: the coherence.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}

namespace AttachSite

variable (O : AttachSite D) (x : F.obj O.base) (a b : F.obj D.disc)

/-- A comparison of objects beside a disc, attached, is the map of the two comparisons. -/
theorem pathCompare_attach {W : F.Elements} {y y' : F.obj O.base} {c c' : F.obj D.disc}
    {n : W ⟶ O.pair.pt y c} {n' : W ⟶ O.pair.pt y' c'} [IsIso (Hom.fibre n)]
    [IsIso (Hom.fibre n')] (Γ : Path (Hom.base n) (Hom.base (Y := O.pair.pt y' c') n'))
    {f : y ⟶ y'} {g : c ⟶ c'}
    (h₁ : move n Γ ≫ O.pair.proj₁ y c ≫ lift f = n' ≫ O.pair.proj₁ y' c')
    (h₂ : move n Γ ≫ O.pair.proj₂ y c ≫ lift g = n' ≫ O.pair.proj₂ y' c') :
    (pathCompare (n ≫ O.toAct y c) (n' ≫ O.toAct y' c')
        (pathPostcomp hC Γ O.attach rfl rfl)).hom =
      (O.act.obj c).map f ≫ (O.act.map g).app y' :=
  O.pair.pathCompare_toAlong Γ O.attach _ (fun t => pathPostcomp_apply hC _ _ _ _ t) h₁ h₂

/-- Associativity is the comparison along the path lifted to an element over that of the pairs. -/
theorem assoc_hom_eq {W : F.Elements} (l : W ⟶ O.twicePt x a b)
    {n : W ⟶ ⟨O.base, (O.act.obj b).obj ((O.act.obj a).obj x)⟩}
    {n' : W ⟶ ⟨O.base, (O.act.obj ((D.mul.obj a).obj b)).obj x⟩} [IsIso (Hom.fibre n)]
    [IsIso (Hom.fibre n')]
    (γ : Path (Hom.base n) (Hom.base (Y := ⟨O.base, (O.act.obj ((D.mul.obj a).obj b)).obj x⟩) n'))
    (hn : n = l ≫ O.firstMor x a b ≫ O.toAct _ b)
    (hn' : n' = l ≫ O.productMor x a b ≫ O.toAct x _)
    (ht : ∀ t, γ t = Hom.base l ≫ O.assocPath t) :
    (pathCompare n n' γ).hom = (O.assoc x a b).hom :=
  (congrArg Iso.hom (pathCompare_precomp l γ O.assocPath hn hn' ht) :)

end AttachSite

/-- An object beside three discs, with their products and the isotopies between them. -/
structure AttachSite.ThriceData (O : AttachSite D) where
  /-- Three discs. -/
  three : {D : C // P D}
  /-- They stand for two discs and a further one. -/
  pairThree : F.Pairing D.two D.disc three
  /-- The first two multiplied. -/
  mulFirst : three.1 ⟶ D.two.1
  /-- The last two. -/
  lastTwo : three.1 ⟶ D.two.1
  /-- The last two multiplied. -/
  mulLast : three.1 ⟶ D.two.1
  mulFirst_fst : mulFirst ≫ D.pair.fst = pairThree.fst ≫ D.mulMap
  mulFirst_snd : mulFirst ≫ D.pair.snd = pairThree.snd
  lastTwo_fst : lastTwo ≫ D.pair.fst = pairThree.fst ≫ D.pair.snd
  lastTwo_snd : lastTwo ≫ D.pair.snd = pairThree.snd
  mulLast_fst : mulLast ≫ D.pair.fst = pairThree.fst ≫ D.pair.fst
  mulLast_snd : mulLast ≫ D.pair.snd = lastTwo ≫ D.mulMap
  /-- The product is associative. -/
  assocDiscPath : Path (mulFirst ≫ D.mulMap) (mulLast ≫ D.mulMap)
  /-- The object and three discs. -/
  withThree : {D : C // P D}
  /-- They stand for the object beside two discs, and a further disc. -/
  thrice : F.Pairing O.withTwo D.disc withThree
  /-- The three discs alone. -/
  threeDiscs : withThree.1 ⟶ three.1
  /-- The first disc attached. -/
  firstThree : withThree.1 ⟶ O.withTwo.1
  /-- The first two discs multiplied. -/
  productFirst : withThree.1 ⟶ O.withTwo.1
  /-- The last two discs multiplied. -/
  productLast : withThree.1 ⟶ O.withTwo.1
  threeDiscs_fst : threeDiscs ≫ pairThree.fst = thrice.fst ≫ O.discs
  threeDiscs_snd : threeDiscs ≫ pairThree.snd = thrice.snd
  firstThree_fst : firstThree ≫ O.twice.fst = thrice.fst ≫ O.first
  firstThree_snd : firstThree ≫ O.twice.snd = thrice.snd
  productFirst_fst : productFirst ≫ O.twice.fst = thrice.fst ≫ O.product
  productFirst_snd : productFirst ≫ O.twice.snd = thrice.snd
  productLast_fst : productLast ≫ O.twice.fst = thrice.fst ≫ O.twice.fst
  productLast_snd : productLast ≫ O.twice.snd = threeDiscs ≫ lastTwo ≫ D.mulMap
  /-- The isotopy of the first two discs, beside the last. -/
  besidePath : Path (firstThree ≫ O.first) (productFirst ≫ O.first)
  besidePath_fst : ∀ t, besidePath t ≫ O.pair.fst = thrice.fst ≫ O.assocPath t
  besidePath_snd : ∀ t, besidePath t ≫ O.pair.snd = thrice.snd
  /-- The isotopy of the three discs, beside the object. -/
  multipliedPath : Path (productFirst ≫ O.product) (productLast ≫ O.product)
  multipliedPath_fst : ∀ t, multipliedPath t ≫ O.pair.fst = thrice.fst ≫ O.twice.fst ≫ O.pair.fst
  multipliedPath_snd : ∀ t, multipliedPath t ≫ O.pair.snd = threeDiscs ≫ assocDiscPath t

namespace AttachSite.ThriceData

variable {O : AttachSite D} (T : O.ThriceData)

theorem firstThree_discs : T.firstThree ≫ O.discs = T.threeDiscs ≫ T.lastTwo := by
  refine D.pair.base_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, O.discs_fst, T.lastTwo_fst, reassoc_of% T.firstThree_fst,
      O.first_snd, reassoc_of% T.threeDiscs_fst, O.discs_snd]
  · rw [Category.assoc, Category.assoc, O.discs_snd, T.lastTwo_snd, T.firstThree_snd,
      T.threeDiscs_snd]

theorem firstThree_product : T.firstThree ≫ O.product = T.productLast ≫ O.first := by
  refine O.pair.base_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, O.product_fst, O.first_fst,
      reassoc_of% T.firstThree_fst, O.first_fst, reassoc_of% T.productLast_fst]
  · rw [Category.assoc, Category.assoc, O.product_snd, O.first_snd, T.productLast_snd,
      reassoc_of% T.firstThree_discs]

/-- The first two discs attached and then multiplied with the last, all beside one another. -/
def leftPath :
    Path ((T.firstThree ≫ O.first) ≫ O.attach) ((T.productLast ≫ O.product) ≫ O.attach) :=
  (pathPostcomp hC T.besidePath O.attach rfl rfl).trans
    ((pathPrecomp hC T.productFirst O.assocPath (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm).trans
      (pathPostcomp hC T.multipliedPath O.attach rfl rfl))

/-- The last two discs multiplied after the first is attached, and then with the first. -/
def rightPath :
    Path ((T.firstThree ≫ O.first) ≫ O.attach) ((T.productLast ≫ O.product) ≫ O.attach) :=
  (pathPrecomp hC T.firstThree O.assocPath (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm).trans
    ((pathPrecomp hC T.productLast O.assocPath (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm).cast (by rw [T.firstThree_product]) rfl)

variable (x : F.obj O.base) (a b c : F.obj D.disc)

/-- Three discs, as an element. -/
abbrev threePt : F.Elements :=
  T.pairThree.pt (D.pair.value.obj (a, b)) c

/-- The first two of three discs multiplied. -/
def mulFirstMor : T.threePt a b c ⟶ D.pair.pt ((D.mul.obj a).obj b) c :=
  D.pair.toPair _ c (T.pairThree.proj₁ _ c ≫ D.toMul a b) (T.pairThree.proj₂ _ c) T.mulFirst
    T.mulFirst_fst T.mulFirst_snd

/-- The last two of three discs. -/
def lastTwoMor : T.threePt a b c ⟶ D.pair.pt b c :=
  D.pair.toPair b c (T.pairThree.proj₁ _ c ≫ D.pair.proj₂ a b) (T.pairThree.proj₂ _ c) T.lastTwo
    T.lastTwo_fst T.lastTwo_snd

instance isIso_lastTwoMor : IsIso (Hom.fibre (T.lastTwoMor a b c)) :=
  D.pair.isIso_toPair _ _ _ _ _ _ _

/-- The last two of three discs multiplied. -/
def mulLastMor : T.threePt a b c ⟶ D.pair.pt a ((D.mul.obj b).obj c) :=
  D.pair.toPair a _ (T.pairThree.proj₁ _ c ≫ D.pair.proj₁ a b)
    (T.lastTwoMor a b c ≫ D.toMul b c) T.mulLast T.mulLast_fst T.mulLast_snd

instance isIso_mulFirstMor : IsIso (Hom.fibre (T.mulFirstMor a b c)) :=
  D.pair.isIso_toPair _ _ _ _ _ _ _

instance isIso_mulLastMor : IsIso (Hom.fibre (T.mulLastMor a b c)) :=
  D.pair.isIso_toPair _ _ _ _ _ _ _

/-- Associativity of the product of discs. -/
def assocDisc : (D.mul.obj ((D.mul.obj a).obj b)).obj c ≅ (D.mul.obj a).obj ((D.mul.obj b).obj c) :=
  pathCompare (T.mulFirstMor a b c ≫ D.toMul _ c) (T.mulLastMor a b c ≫ D.toMul a _)
    T.assocDiscPath

/-- An object beside three discs. -/
abbrev thricePt : F.Elements :=
  T.thrice.pt (O.twice.value.obj (O.pair.value.obj (x, a), b)) c

/-- The first disc attached, as a morphism of elements. -/
def firstThreeMor : T.thricePt x a b c ⟶ O.twicePt ((O.act.obj a).obj x) b c :=
  O.twice.toPair _ c (T.thrice.proj₁ _ c ≫ O.firstMor x a b) (T.thrice.proj₂ _ c) T.firstThree
    T.firstThree_fst T.firstThree_snd

/-- The three discs alone, as elements. -/
def threeDiscsMor : T.thricePt x a b c ⟶ T.threePt a b c :=
  T.pairThree.toPair _ c (T.thrice.proj₁ _ c ≫ O.discsMor x a b) (T.thrice.proj₂ _ c) T.threeDiscs
    T.threeDiscs_fst T.threeDiscs_snd

instance isIso_threeDiscsMor : IsIso (Hom.fibre (T.threeDiscsMor x a b c)) :=
  T.pairThree.isIso_toPair _ _ _ _ _ _ _

/-- The first two discs multiplied, as elements. -/
def productFirstMor : T.thricePt x a b c ⟶ O.twicePt x ((D.mul.obj a).obj b) c :=
  O.twice.toPair _ c (T.thrice.proj₁ _ c ≫ O.productMor x a b) (T.thrice.proj₂ _ c) T.productFirst
    T.productFirst_fst T.productFirst_snd

/-- The last two discs multiplied, as elements. -/
def productLastMor : T.thricePt x a b c ⟶ O.twicePt x a ((D.mul.obj b).obj c) :=
  O.twice.toPair _ _ (T.thrice.proj₁ _ c ≫ O.initPart x a b)
    (T.threeDiscsMor x a b c ≫ T.lastTwoMor a b c ≫ D.toMul b c) T.productLast
    T.productLast_fst T.productLast_snd

instance isIso_firstThreeMor : IsIso (Hom.fibre (T.firstThreeMor x a b c)) :=
  O.twice.isIso_toPair _ _ _ _ _ _ _

instance isIso_productFirstMor : IsIso (Hom.fibre (T.productFirstMor x a b c)) :=
  O.twice.isIso_toPair _ _ _ _ _ _ _

instance isIso_productLastMor : IsIso (Hom.fibre (T.productLastMor x a b c)) :=
  O.twice.isIso_toPair _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem mulFirstMor_proj₁ :
    T.mulFirstMor a b c ≫ D.pair.proj₁ _ c = T.pairThree.proj₁ _ c ≫ D.toMul a b :=
  D.pair.toPair_proj₁ ..

@[reassoc (attr := simp)]
theorem mulFirstMor_proj₂ :
    T.mulFirstMor a b c ≫ D.pair.proj₂ _ c = T.pairThree.proj₂ _ c :=
  D.pair.toPair_proj₂ ..

@[reassoc (attr := simp)]
theorem lastTwoMor_proj₁ :
    T.lastTwoMor a b c ≫ D.pair.proj₁ b c = T.pairThree.proj₁ _ c ≫ D.pair.proj₂ a b :=
  D.pair.toPair_proj₁ ..

@[reassoc (attr := simp)]
theorem lastTwoMor_proj₂ :
    T.lastTwoMor a b c ≫ D.pair.proj₂ b c = T.pairThree.proj₂ _ c :=
  D.pair.toPair_proj₂ ..

@[reassoc (attr := simp)]
theorem mulLastMor_proj₁ :
    T.mulLastMor a b c ≫ D.pair.proj₁ a _ = T.pairThree.proj₁ _ c ≫ D.pair.proj₁ a b :=
  D.pair.toPair_proj₁ ..

@[reassoc (attr := simp)]
theorem mulLastMor_proj₂ :
    T.mulLastMor a b c ≫ D.pair.proj₂ a _ = T.lastTwoMor a b c ≫ D.toMul b c :=
  D.pair.toPair_proj₂ ..

@[reassoc (attr := simp)]
theorem firstThreeMor_proj₁ :
    T.firstThreeMor x a b c ≫ O.twice.proj₁ _ c = T.thrice.proj₁ _ c ≫ O.firstMor x a b :=
  O.twice.toPair_proj₁ ..

@[reassoc (attr := simp)]
theorem firstThreeMor_proj₂ :
    T.firstThreeMor x a b c ≫ O.twice.proj₂ _ c = T.thrice.proj₂ _ c :=
  O.twice.toPair_proj₂ ..

@[reassoc (attr := simp)]
theorem threeDiscsMor_proj₁ :
    T.threeDiscsMor x a b c ≫ T.pairThree.proj₁ _ c = T.thrice.proj₁ _ c ≫ O.discsMor x a b :=
  T.pairThree.toPair_proj₁ ..

@[reassoc (attr := simp)]
theorem threeDiscsMor_proj₂ :
    T.threeDiscsMor x a b c ≫ T.pairThree.proj₂ _ c = T.thrice.proj₂ _ c :=
  T.pairThree.toPair_proj₂ ..

@[reassoc (attr := simp)]
theorem productFirstMor_proj₁ :
    T.productFirstMor x a b c ≫ O.twice.proj₁ _ c = T.thrice.proj₁ _ c ≫ O.productMor x a b :=
  O.twice.toPair_proj₁ ..

@[reassoc (attr := simp)]
theorem productFirstMor_proj₂ :
    T.productFirstMor x a b c ≫ O.twice.proj₂ _ c = T.thrice.proj₂ _ c :=
  O.twice.toPair_proj₂ ..

@[reassoc (attr := simp)]
theorem productLastMor_proj₁ :
    T.productLastMor x a b c ≫ O.twice.proj₁ _ _ = T.thrice.proj₁ _ c ≫ O.initPart x a b :=
  O.twice.toPair_proj₁ ..

@[reassoc (attr := simp)]
theorem productLastMor_proj₂ :
    T.productLastMor x a b c ≫ O.twice.proj₂ _ _ =
      T.threeDiscsMor x a b c ≫ T.lastTwoMor a b c ≫ D.toMul b c :=
  O.twice.toPair_proj₂ ..

theorem firstThreeMor_discsMor :
    T.firstThreeMor x a b c ≫ O.discsMor _ b c = T.threeDiscsMor x a b c ≫ T.lastTwoMor a b c := by
  refine (D.pair.isPairing b c).hom_ext ?_ ?_ <;>
    simp [discsMor_proj₁, discsMor_proj₂, firstMor_proj₂]

theorem productFirstMor_discsMor :
    T.productFirstMor x a b c ≫ O.discsMor x _ c =
      T.threeDiscsMor x a b c ≫ T.mulFirstMor a b c := by
  refine (D.pair.isPairing _ c).hom_ext ?_ ?_ <;> simp [discsMor_proj₁, discsMor_proj₂,
    productMor_proj₂]

theorem productLastMor_discsMor :
    T.productLastMor x a b c ≫ O.discsMor x a _ =
      T.threeDiscsMor x a b c ≫ T.mulLastMor a b c := by
  refine (D.pair.isPairing a _).hom_ext ?_ ?_ <;> simp [discsMor_proj₁, discsMor_proj₂]

theorem firstThreeMor_productMor :
    T.firstThreeMor x a b c ≫ O.productMor _ b c =
      T.productLastMor x a b c ≫ O.firstMor x a _ := by
  refine (O.pair.isPairing _ _).hom_ext ?_ ?_
  · simp [productMor_proj₁, firstMor_proj₁]
  · simp [productMor_proj₂, firstMor_proj₂, reassoc_of% T.firstThreeMor_discsMor]

/-- Attaching the third disc after the product of the first two are compared. -/
theorem map_assoc :
    (pathCompare ((T.firstThreeMor x a b c ≫ O.firstMor _ b c) ≫ O.toAct _ c)
      ((T.productFirstMor x a b c ≫ O.firstMor x ((D.mul.obj a).obj b) c) ≫ O.toAct _ c)
      (pathPostcomp hC T.besidePath O.attach rfl rfl)).hom =
      (O.act.obj c).map (O.assoc x a b).hom := by
  have h := O.pathCompare_attach (n := T.firstThreeMor x a b c ≫ O.firstMor _ b c)
    (n' := T.productFirstMor x a b c ≫ O.firstMor x ((D.mul.obj a).obj b) c) T.besidePath
    (f := (O.assoc x a b).hom) (g := 𝟙 c) ?_ ?_
  · exact h.trans (by rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id])
  · rw [← Category.assoc]
    refine ((congrArg (· ≫ lift _) (move_comp_of_eq
      (q := T.firstThreeMor x a b c ≫ O.firstMor _ b c) (O.pair.proj₁ _ c) (T.thrice.proj₁ _ c)
      (m := O.firstMor x a b ≫ O.toAct _ b) ?_ T.besidePath O.assocPath T.besidePath_fst)).trans
        (Category.assoc _ _ _)).trans ?_
    swap
    · refine (congrArg (T.thrice.proj₁ _ c ≫ ·) (move_comp_lift_pathCompare
        (n := O.firstMor x a b ≫ O.toAct _ b) (n' := O.productMor x a b ≫ O.toAct x _)
        O.assocPath)).trans ?_
      rw [Category.assoc, firstMor_proj₁, ← Category.assoc (T.productFirstMor x a b c)]
      refine Eq.trans ?_ (congrArg (· ≫ O.toAct x _) (T.productFirstMor_proj₁ x a b c)).symm
      rw [Category.assoc]
    · rw [Category.assoc, firstMor_proj₁, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ O.toAct _ b) (T.firstThreeMor_proj₁ x a b c)
  · rw [lift_id, Category.comp_id]
    refine (move_comp_of_eq (q := T.firstThreeMor x a b c ≫ O.firstMor _ b c)
      (O.pair.proj₂ _ c) (T.thrice.proj₂ _ c) (m := 𝟙 _) ?_ T.besidePath (Path.refl _)
      fun t => (T.besidePath_snd t).trans (Category.comp_id _).symm).trans ?_
    swap
    · rw [move_refl, Category.comp_id, Category.assoc, firstMor_proj₂]
      exact (T.productFirstMor_proj₂ x a b c).symm
    · rw [Category.assoc, firstMor_proj₂, Category.comp_id]
      exact T.firstThreeMor_proj₂ x a b c

/-- Attaching the two products of three discs compared. -/
theorem map_assocDisc :
    (pathCompare
      ((T.productFirstMor x a b c ≫ O.productMor x ((D.mul.obj a).obj b) c) ≫ O.toAct _ _)
      ((T.productLastMor x a b c ≫ O.productMor x a ((D.mul.obj b).obj c)) ≫ O.toAct _ _)
      (pathPostcomp hC T.multipliedPath O.attach rfl rfl)).hom =
      (O.act.map (T.assocDisc a b c).hom).app x := by
  have h := O.pathCompare_attach
    (n := T.productFirstMor x a b c ≫ O.productMor x ((D.mul.obj a).obj b) c)
    (n' := T.productLastMor x a b c ≫ O.productMor x a ((D.mul.obj b).obj c)) T.multipliedPath
    (f := 𝟙 x) (g := (T.assocDisc a b c).hom) ?_ ?_
  · exact h.trans (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
  · rw [lift_id, Category.comp_id]
    refine (move_comp_of_eq
      (q := T.productFirstMor x a b c ≫ O.productMor x ((D.mul.obj a).obj b) c)
      (O.pair.proj₁ x _) (T.thrice.proj₁ _ c ≫ O.initPart x a b ≫ O.pair.proj₁ x a) (m := 𝟙 _) ?_
      T.multipliedPath (Path.refl _)
      fun t => (T.multipliedPath_fst t).trans (Category.comp_id _).symm).trans ?_
    swap
    · rw [move_refl, Category.comp_id, Category.assoc, productMor_proj₁,
        ← Category.assoc (T.productLastMor x a b c)]
      refine Eq.trans ?_ (congrArg (· ≫ O.pair.proj₁ x a) (T.productLastMor_proj₁ x a b c)).symm
      rw [Category.assoc]
    · rw [Category.assoc, productMor_proj₁, Category.comp_id, ← Category.assoc]
      refine (congrArg (· ≫ O.pair.proj₁ x _) (T.productFirstMor_proj₁ x a b c)).trans ?_
      rw [Category.assoc, productMor_proj₁]
  · rw [← Category.assoc]
    refine ((congrArg (· ≫ lift _) (move_comp_of_eq
      (q := T.productFirstMor x a b c ≫ O.productMor x ((D.mul.obj a).obj b) c)
      (O.pair.proj₂ x _) (T.threeDiscsMor x a b c) (m := T.mulFirstMor a b c ≫ D.toMul _ c) ?_
      T.multipliedPath T.assocDiscPath T.multipliedPath_snd)).trans (Category.assoc _ _ _)).trans ?_
    swap
    · refine (congrArg (T.threeDiscsMor x a b c ≫ ·) (move_comp_lift_pathCompare
        (n := T.mulFirstMor a b c ≫ D.toMul _ c) (n' := T.mulLastMor a b c ≫ D.toMul a _)
        T.assocDiscPath)).trans ?_
      rw [Category.assoc, productMor_proj₂, ← Category.assoc (T.productLastMor x a b c),
        ← Category.assoc, T.productLastMor_discsMor]
    · rw [Category.assoc, productMor_proj₂, ← Category.assoc, T.productFirstMor_discsMor,
        Category.assoc]

/-- The two discs attached after the first, as one comparison. -/
theorem assoc_first :
    (pathCompare ((T.firstThreeMor x a b c ≫ O.firstMor _ b c) ≫ O.toAct _ c)
      ((T.firstThreeMor x a b c ≫ O.productMor _ b c) ≫ O.toAct _ _)
      (pathPrecomp hC T.firstThree O.assocPath (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm)).hom = (O.assoc ((O.act.obj a).obj x) b c).hom :=
  O.assoc_hom_eq _ b c (T.firstThreeMor x a b c) _ (Category.assoc _ _ _) (Category.assoc _ _ _)
    fun t => pathPrecomp_apply hC _ _ _ _ t

/-- The third disc attached after the first two multiplied, as one comparison. -/
theorem assoc_productFirst :
    (pathCompare ((T.productFirstMor x a b c ≫ O.firstMor x ((D.mul.obj a).obj b) c) ≫ O.toAct _ c)
      ((T.productFirstMor x a b c ≫ O.productMor x ((D.mul.obj a).obj b) c) ≫ O.toAct _ _)
      (pathPrecomp hC T.productFirst O.assocPath (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm)).hom = (O.assoc x ((D.mul.obj a).obj b) c).hom :=
  O.assoc_hom_eq x _ c (T.productFirstMor x a b c) _ (Category.assoc _ _ _) (Category.assoc _ _ _)
    fun t => pathPrecomp_apply hC _ _ _ _ t

/-- The first disc attached before the last two multiplied, as one comparison. -/
theorem assoc_productLast :
    (pathCompare ((T.firstThreeMor x a b c ≫ O.productMor _ b c) ≫ O.toAct _ _)
      ((T.productLastMor x a b c ≫ O.productMor x a ((D.mul.obj b).obj c)) ≫ O.toAct _ _)
      ((pathPrecomp hC T.productLast O.assocPath (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm).cast (congrArg (· ≫ O.attach) T.firstThree_product) rfl)).hom =
      (O.assoc x a ((D.mul.obj b).obj c)).hom :=
  O.assoc_hom_eq x a _ (T.productLastMor x a b c) _
    ((congrArg (· ≫ O.toAct _ _) (T.firstThreeMor_productMor x a b c)).trans (Category.assoc _ _ _))
    (Category.assoc _ _ _) fun t => pathPrecomp_apply hC T.productLast O.assocPath
      (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm t

/-- **Two discs in turn and then a third agree with their product in either order.** -/
theorem pentagon (h : T.leftPath.Homotopic T.rightPath) :
    (O.act.obj c).map (O.assoc x a b).hom ≫ (O.assoc x ((D.mul.obj a).obj b) c).hom ≫
        (O.act.map (T.assocDisc a b c).hom).app x =
      (O.assoc ((O.act.obj a).obj x) b c).hom ≫ (O.assoc x a ((D.mul.obj b).obj c)).hom := by
  rw [← T.map_assoc x a b c, ← T.map_assocDisc x a b c, ← T.assoc_first x a b c,
    ← T.assoc_productFirst x a b c, ← T.assoc_productLast x a b c]
  refine ((congrArg (_ ≫ ·) (pathCompare_trans _ _)).trans (pathCompare_trans _ _)).trans
    (Eq.trans ?_ (pathCompare_trans _ _).symm)
  exact congrArg Iso.hom (pathCompare_homotopic h)

end AttachSite.ThriceData

end FactorizationHomology.Bridge.DiskFunctor

end
