import Canon.HigherCat.PointedMorita.Witnesses.LabelledCells
import Canon.Lemmas.HigherCat.EndomorphismPointedPowers
import Canon.Lemmas.HigherCat.EndomorphismPowers
import Canon.Lemmas.HigherCat.EndomorphismRows
import Canon.Lemmas.HigherCat.UnitSectionRows
import Canon.Lemmas.InfinityCat.EndomorphismPointings

/-!
# A symmetric monoidal `(∞, 2)`-category in which pointings forget the 2-cells

One object with one endomorphism and a 2-cell from it to itself for every natural number, with
addition for the compositions and the tensor product, forms a symmetric monoidal 2-category.
Its row `[k]` is the category of endomorphisms of a unit object by the differences along `[k]`.
A pointing of a cell of shape `[k]` is such a difference, and a map of pointings is determined
by its source and its target.  So in every row the only algebra of pointed objects is the unit,
with only identity maps: for every number of multiplications the pointed Morita category is
the point, although the 2-cells are as many as the natural numbers.

## Main definitions and results

* `HigherCat.endomorphismCells`: the 2-category, with discrete levels.
* `HigherCat.isPointedMoritaGamma_endomorphismCells`
* `HigherCat.exists_cells_endomorphismCells`
* `HigherCat.not_isPointedMoritaRows_id_endomorphismRows`,
  `HigherCat.not_isPointedMoritaRows_zero_endomorphismRows`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

open InfinityCat

/-- A chain of endomorphisms is determined by its steps. -/
theorem endomorphismChain_ext {A : Type} [AddCommMonoid A] {N p : ℕ}
    {x y : ComposableArrows (EndFam.Fibre A N) p}
    (h : ∀ (r : ℕ) (hr : r < p),
      (x.map' r (r + 1) : Fin N → A) = (y.map' r (r + 1) : Fin N → A)) : x = y :=
  ComposableArrows.ext (fun _ => Subsingleton.elim _ _) fun r hr => by
    have key : ∀ {a a' b b' : EndFam.Fibre A N} (ha : a = a') (hb : b = b') (f : a ⟶ b)
        (g : a' ⟶ b'), (f : Fin N → A) = (g : Fin N → A) →
          f = eqToHom ha ≫ g ≫ eqToHom hb.symm := by
      intro a a' b b' ha hb f g hfg
      subst ha hb
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      exact hfg
    exact key (Subsingleton.elim _ _) (Subsingleton.elim _ _) _ _ (h r hr)

/-- At `([a], [b])`, the chains of `a` endomorphisms of `N` units by differences along `[b]`. -/
def endomorphismCellsType (N : ℕ) : (Fin (0 + 1 + 1) → SimplexCategory)ᵒᵖ ⥤ Type where
  obj K := ComposableArrows (EndFam.Fibre (Differences (K.unop 1)) N) (K.unop 0).len
  map {K K'} f := (nerve (EndFam.Fibre (Differences (K.unop 1)) N)).map (f.unop 0).op ≫
    (nerveMap (EndFam.mapFibre (Differences.restrict (f.unop 1)) N)).app (op (K'.unop 0))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- In the direction of the 2-cells a chain is determined by the consecutive differences and
every sequence of them occurs. -/
theorem isStrictSegal_endomorphismCells_one (N : ℕ) (K : Fin (0 + 1 + 1) → SimplexCategory) :
    SSet.IsStrictSegal ((sliceFunctor 1 K).op ⋙ endomorphismCellsType N) := by
  refine ⟨fun q => ⟨fun x y h => ?_, fun g => ?_⟩⟩
  · refine endomorphismChain_ext fun r hr => funext fun n => Differences.ext_succ fun i => ?_
    exact congrArg (fun g : SSet.Path _ q => ((((g.arrow i :) :
      ComposableArrows (EndFam.Fibre (Differences ⦋1⦌) N) (K 0).len).map' r (r + 1) :
        Fin N → Differences ⦋1⦌) n).1 0 1) h
  · let w : Fin q → ComposableArrows (EndFam.Fibre (Differences ⦋1⦌) N) (K 0).len := g.arrow
    let x : ComposableArrows (EndFam.Fibre (Differences ⦋q⦌) N) (K 0).len :=
      ComposableArrows.mkOfObjOfMapSucc (fun _ => ⟨⟩) fun r n =>
        Differences.ofSteps fun i => ((w i).map' r.val (r.val + 1) : Fin N → Differences ⦋1⦌) n
    refine ⟨x, SSet.Path.ext (funext fun _ => endomorphismChain_ext fun _ _ => funext fun _ =>
      Subsingleton.elim (α := Differences ⦋0⦌) _ _)
      (funext fun i => endomorphismChain_ext fun r hr => funext fun n => ?_)⟩
    refine (congrArg (Differences.restrict (SimplexCategory.mkOfSucc i))
      (congrFun (show (x.map' r (r + 1) : Fin N → Differences ⦋q⦌) = _ from
        ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ r hr) n)).trans ?_
    exact Differences.restrict_ofSteps _ i

/-- The discrete levels of chains form a complete 2-fold Segal space: no difference but `0` has
a negative. -/
theorem isCompleteNFoldSegal_endomorphismCellsType (N : ℕ) :
    IsCompleteNFoldSegal (endomorphismCellsType N ⋙ discrete) := by
  have hc : ∀ (i : Fin (0 + 1 + 1)) (K : Fin (0 + 1 + 1) → SimplexCategory),
      IsCompleteSegalSpace (((sliceFunctor i K).op ⋙ endomorphismCellsType N) ⋙ discrete) := by
    refine Fin.forall_fin_two.2 ⟨fun K => ?_, fun K => ?_⟩
    · exact IsCompleteSegalSpace.of_iso
        (Functor.isoWhiskerRight (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl :
          nerve (EndFam.Fibre (Differences (K 1)) N) ≅
            (sliceFunctor 0 K).op ⋙ endomorphismCellsType N) discrete)
        ((isCompleteSegalSpace_nerve_comp_discrete_iff _).2 fun a b f hf =>
          EndFam.fibre_iso_eq_eqToHom Differences.eq_zero_of_add_eq_zero a b f hf)
    · refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible _).2
        ⟨isStrictSegal_endomorphismCells_one N K, fun e => ⟨fun h => ?_, ?_⟩⟩
      · obtain ⟨g, ⟨c⟩⟩ := ((isInvertible_comp_discrete_iff_exists_compStruct _ e).1 h).1
        refine ⟨((sliceFunctor 1 K).op ⋙ endomorphismCellsType N).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e,
          endomorphismChain_ext fun r hr => funext fun n => ?_⟩
        let t : ComposableArrows (EndFam.Fibre (Differences ⦋2⦌) N) (K 0).len := c.simplex
        let D := (t.map' r (r + 1) : Fin N → Differences ⦋2⦌) n
        have h₁ : Differences.restrict (SimplexCategory.δ 1) D = 0 :=
          (congrArg (fun z : ComposableArrows (EndFam.Fibre (Differences ⦋1⦌) N) (K 0).len =>
            (z.map' r (r + 1) : Fin N → Differences ⦋1⦌) n) c.d₁).trans
            ((congrArg _ (Subsingleton.elim _ (0 : Differences ⦋0⦌))).trans (map_zero _))
        have h₂ : Differences.restrict (SimplexCategory.δ 2) D =
            (((e :) : ComposableArrows (EndFam.Fibre (Differences ⦋1⦌) N) (K 0).len).map'
              r (r + 1) : Fin N → Differences ⦋1⦌) n :=
          congrArg (fun z : ComposableArrows (EndFam.Fibre (Differences ⦋1⦌) N) (K 0).len =>
            (z.map' r (r + 1) : Fin N → Differences ⦋1⦌) n) c.d₂
        exact ((congrArg _ (Subsingleton.elim _ (0 : Differences ⦋0⦌))).trans (map_zero _)).trans
          ((Differences.restrict_δ_two_eq_zero _ h₁).symm.trans h₂)
      · rintro ⟨v, rfl⟩
        exact isInvertible_σ_zero
          (((sliceFunctor 1 K).op ⋙ endomorphismCellsType N) ⋙ discrete) v
  refine ⟨(isNFoldSegal_comp_discrete_iff _).2 ⟨fun i K =>
      ((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible _).1 (hc i K)).1, ?_⟩,
    fun K => discrete_kanComplex _, fun i =>
      (satisfiesCSS_comp_discrete_iff _ i).2 fun K => hc i (zeroAfter i K)⟩
  refine Fin.forall_fin_two.2 ⟨fun K L => ?_, fun K L => ?_⟩
  · refine ⟨fun x y _ => endomorphismChain_ext fun r hr => absurd hr (Nat.not_lt_zero r),
      fun y => ⟨ComposableArrows.mk₀ ⟨⟩,
        endomorphismChain_ext fun r hr => absurd hr (Nat.not_lt_zero r)⟩⟩
  · have : IsIso ((freezeFunctor 1 K).map (toZero L)) :=
      (isIso_pi_iff _).2 (Fin.forall_fin_two.2
        ⟨(inferInstance : IsIso (𝟙 (K 0))), (inferInstance : IsIso (𝟙 (⦋0⦌ : SimplexCategory)))⟩)
    exact (isIso_iff_bijective _).1 inferInstance

/-- The rows of pointed objects. -/
def pointedEndomorphismRowsFunctor : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj l := nerve (EndFam.Pointed (Differences (l.unop 0)))
  map f := nerveMap (EndFam.mapPointed (Differences.restrict (f.unop 0)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The maps of the rows of pointed objects to pointed finite sets. -/
def pointedEndomorphismRows :
    pointedEndomorphismRowsFunctor ⟶ (Functor.const _).obj NFin.{0} where
  app l := EndFam.pointedProj (Differences (l.unop 0))
  naturality _ _ _ := rfl

/-- The forgetful maps of the rows of pointed objects. -/
def forgetPointings : pointedEndomorphismRowsFunctor ⟶ endomorphismRowsFunctor where
  app l := nerveMap (CategoryOfElements.π (EndFam.pointings (Differences (l.unop 0))))
  naturality _ _ _ := rfl

/-- The pointings `0` in all rows. -/
def zeroPointings : (Functor.const _).obj NFin.{0} ⟶ pointedEndomorphismRowsFunctor where
  app l := nerveMap (EndFam.zeroSection (Differences (l.unop 0)))
  naturality _ _ _ := rfl

/-- The powers of the rows of endomorphisms, with discrete levels. -/
noncomputable def endomorphismCells : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1 + 1) :=
  rowsDiscrete endomorphismRows isCoCartesianEdge_endomorphismRows

/-- The powers with discrete levels form the `Γ`-object of composite algebras in the rows. -/
theorem isAlgRows_endomorphismCells : IsAlgRows endomorphismRows 0 endomorphismCells :=
  isAlgRows_rowsDiscrete endomorphismRows isCoCartesianEdge_endomorphismRows
    (fun _ _ a b f hf => EndFam.fibre_iso_eq_eqToHom Differences.eq_zero_of_add_eq_zero a b f hf)
    (fun _ k => (EndFam.powerIso k Differences.eq_zero_of_add_eq_zero).symm)
    fun l k _ => by
      let e := EndFam.powerIso (A := Differences (l 0)) k Differences.eq_zero_of_add_eq_zero
      let x := (EndFam.powerIso (A := Differences ⦋0⦌) k Differences.eq_zero_of_add_eq_zero).inv.app
        (op ⦋0⦌) (ComposableArrows.mk₀ ⟨⟩)
      refine ⟨x, ((isIso_iff_bijective (e.hom.app (op ⦋0⦌))).1 inferInstance).1 ?_⟩
      exact ComposableArrows.ext₀ (Subsingleton.elim _ _)

/-- The rows present the 2-category. -/
theorem isRowPresentation_endomorphismCells :
    IsRowPresentation (m := 1) endomorphismRows endomorphismCells :=
  isRowPresentation_of_isAlgRows (fun _ => EndFam.isSymmetricMonoidal_proj)
    isAlgRows_endomorphismCells

/-- The point is a Morita `Γ`-object of the rows of pointed objects. -/
theorem isMoritaRows_pointedEndomorphismRows (n : ℕ) :
    IsMoritaRows pointedEndomorphismRows n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + 1) (Δ[0] : SSet.{0}))) :=
  haveI : IsIso (pointedEndomorphismRows.app (op (zeroIndex 1))) :=
    EndFam.isIso_pointedProj (A := Differences ⦋0⦌)
  have hU : ∀ l, zeroPointings.app l ≫ pointedEndomorphismRows.app l = 𝟙 NFin.{0} :=
    fun _ => (nerveMap_comp' _ _).symm.trans (congrArg nerveMap EndFam.zeroSection_comp_index)
  have hc : ∀ l e, IsCoCartesianEdge (pointedEndomorphismRows.app l)
      ((zeroPointings.app l).app (op ⦋1⦌) e) :=
    fun _ => EndFam.isCoCartesianEdge_zeroSection _
  isMoritaRows_const_point_of_section hU hc
    (fun n k l e => by
      refine EndFam.isCoCartesianEdge_deltaPower_pointedProj Differences.eq_zero_of_add_eq_zero _ ?_
      let U := nerveMap (EndFam.zeroSection (Differences (l.unop 0)))
      let x : (gammaUnder.{0}.obj (op k) ⊗ NDelta.{0} n : SSet.{0}) _⦋1⦌ :=
        ((SSet.const (PropFam.underInitVertex.{0} k) : NDelta.{0} n ⟶ _).app (op ⦋1⦌) e, e)
      have h : MonoidalClosed.uncurry (rowSect n zeroPointings k l ≫ fst _ _) =
          InfinityCat.gammaBase.{0} n k ≫ U := by
        rw [rowSect, Category.assoc, whiskerRight_fst, deltaPower.sect]
        refine (congrArg MonoidalClosed.uncurry (lift_fst_assoc _ _ _)).trans ?_
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
        rfl
      refine Eq.mpr (congrArg (IsCoCartesianEdge _) ?_)
        (EndFam.isCoCartesianEdge_zeroSection (Differences (l.unop 0))
          ((InfinityCat.gammaBase.{0} n k).app (op ⦋1⦌) x))
      refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋1⦌) x) h)
      rw [← rowSectLift_ι hU hc k l, Category.assoc, MonoidalClosed.uncurry_natural_left]
      rfl)
    fun _ _ f g => EndFam.pointed_hom_ext_of_vertices f g

/-- For every number of multiplications the pointed Morita category of the 2-category is the
point. -/
theorem isPointedMoritaGamma_endomorphismCells (n : ℕ) :
    IsPointedMoritaGamma (m := 1) endomorphismCells n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + 1) (Δ[0] : SSet.{0}))) :=
  ⟨_, _, endomorphismRows, pointedEndomorphismRows, forgetPointings,
    isRowPresentation_endomorphismCells,
    fun _ => EndFam.isPointedObjects_pointedProj Differences.eq_zero_of_add_eq_zero,
    isMoritaRows_pointedEndomorphismRows n⟩

/-- The values of the 2-category are complete 2-fold Segal spaces. -/
theorem isCompleteNFoldSegal_endomorphismCells (k : SegalGamma) :
    IsCompleteNFoldSegal (endomorphismCells.obj k) := by
  let e : ∀ q : SimplexCategory, (deltaPower (EndFam.proj (Differences q)) 0 k : SSet.{0}) ≅
      nerve (EndFam.Fibre (Differences q) (LabFam.powerCard k)) :=
    fun q => EndFam.powerIso k Differences.eq_zero_of_add_eq_zero
  refine (isCompleteNFoldSegal_endomorphismCellsType (LabFam.powerCard k)).of_iso
    (NatIso.ofComponents
      (fun K : (Fin (0 + 1 + 1) → SimplexCategory)ᵒᵖ =>
        discrete.mapIso ((e (K.unop 1)).app (op (K.unop 0)))) fun {K K'} f => ?_).symm
  let l := op ((dropFunctor (0 + 1) 1).obj K.unop)
  let l' := op ((dropFunctor (0 + 1) 1).obj K'.unop)
  change (discrete.map ((((rowPower endomorphismRows isCoCartesianEdge_endomorphismRows).map
      ((dropFunctor (0 + 1) 1).map f.unop).op).app k).app (op (K.unop 0))) ≫
      discrete.map ((deltaPower (endomorphismRows.app l') 0 k : SSet.{0}).map (f.unop 0).op)) ≫
      discrete.map ((e (K'.unop 1)).hom.app (op (K'.unop 0))) =
    discrete.map ((e (K.unop 1)).hom.app (op (K.unop 0))) ≫
      discrete.map ((endomorphismCellsType (LabFam.powerCard k)).map f)
  refine ((congrArg (· ≫ _) (discrete.map_comp _ _).symm).trans
    (discrete.map_comp _ _).symm).trans ((congrArg discrete.map
      (ConcreteCategory.hom_ext _ _ fun x => ?_)).trans (discrete.map_comp _ _))
  refine (NatTrans.naturality_apply (e (K'.unop 1)).hom (f.unop 0).op _).trans ?_
  refine (congrArg ((nerve _).map (f.unop 0).op) (congrArg
    (fun φ => φ.app (op (K.unop 0)) x)
    (EndFam.deltaPowerPush_fromPower (Differences.restrict (f.unop 1)) k
      Differences.eq_zero_of_add_eq_zero))).trans ?_
  exact (NatTrans.naturality_apply
    (nerveMap (EndFam.mapFibre (Differences.restrict (f.unop 1)) (LabFam.powerCard k)))
      (f.unop 0).op _).symm

/-- With no multiplication the 2-category is its own Morita category. -/
theorem isMoritaRows_endomorphismCells : IsMoritaRows endomorphismRows 0 endomorphismCells :=
  ⟨fun D r ⟨t, sq⟩ => by
      have : IsIso (endomorphismRows.app (op (zeroIndex 1))) :=
        isIso_nerveMap_of_bijective (EndFam.index (Differences ⦋0⦌))
          ⟨fun x y h => EndFam.ext (congrArg ULift.down h), fun c => ⟨⟨c.down⟩, rfl⟩⟩
          fun x y => ⟨fun f g h => EndFam.hom_ext h (Subsingleton.elim _ _),
            fun α => ⟨EndFam.ofMap α, rfl⟩⟩
      have : IsIso r := sq.isIso_snd_of_isIso
      exact hasGoodRelativeTensorProducts_of_isIso r,
    endomorphismCells, Functor.whiskerLeft endomorphismCells (underlyingSegalCounit (0 + 1 + 1)),
    isAlgRows_endomorphismCells, fun k =>
      isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_endomorphismCells k)⟩

/-- With no multiplication the 2-category is its own Morita category. -/
theorem isEvenHigherMoritaGamma_endomorphismCells :
    IsEvenHigherMoritaGamma (m := 1) endomorphismCells 0 endomorphismCells :=
  ⟨_, endomorphismRows, isRowPresentation_endomorphismCells, isMoritaRows_endomorphismCells⟩

/-- Over the one morphism there is a different 2-cell for every natural number, all with the
same boundary. -/
theorem exists_cells_endomorphismCells :
    ∃ c : ℕ → (((endomorphismCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌) _⦋1⦌) _⦋0⦌,
      Function.Injective c ∧ ∀ (a b : ℕ) (i : Fin 2),
        (((endomorphismCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ i).app (op ⦋0⦌) (c a) =
          (((endomorphismCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ i).app (op ⦋0⦌) (c b) := by
  let k : SegalGamma := (1 : ℕ)
  let e : ∀ q : SimplexCategory, (deltaPower (EndFam.proj (Differences q)) 0 k : SSet.{0}) ≅
      nerve (EndFam.Fibre (Differences q) (LabFam.powerCard k)) :=
    fun q => EndFam.powerIso k Differences.eq_zero_of_add_eq_zero
  let c : ℕ → (((endomorphismCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌) _⦋1⦌) _⦋0⦌ := fun a =>
    (e ⦋1⦌).inv.app (op ⦋1⦌) (ComposableArrows.mk₁ (X₀ := ⟨⟩) (X₁ := ⟨⟩)
      (fun _ => constantDifference a : Fin (LabFam.powerCard k) → Differences ⦋1⦌))
  refine ⟨c, fun a b h => ?_, fun a b i => ?_⟩
  · have h' := ((isIso_iff_bijective ((e ⦋1⦌).inv.app (op ⦋1⦌))).1 inferInstance).1 h
    have h₂ := congrArg (fun z : ComposableArrows
      (EndFam.Fibre (Differences ⦋1⦌) (LabFam.powerCard k)) 1 =>
        (z.map' 0 1 : Fin (LabFam.powerCard k) → Differences ⦋1⦌) ⟨0, Nat.one_pos⟩) h'
    exact constantDifference_injective h₂
  · apply ((isIso_iff_bijective ((e ⦋0⦌).hom.app (op ⦋1⦌))).1 inferInstance).1
    exact ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (funext fun _ => Subsingleton.elim (α := Differences ⦋0⦌) _ _)

/-- The rows of endomorphisms are not their own rows of pointed objects, although the row at
`0` is: the unit has two endomorphisms in the row `[1]`. -/
theorem not_isPointedMoritaRows_id_endomorphismRows (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 1)) :
    ¬ IsPointedMoritaRows endomorphismRows endomorphismRows (𝟙 _) n B := by
  rintro ⟨h, -⟩
  obtain ⟨-, x, -, -, -, hx⟩ := (h (op fun _ : Fin 1 => ⦋1⦌)).2.2.2.2
  let e := EndFam.fibreIso (A := Differences ⦋1⦌) 1
  obtain ⟨y, rfl⟩ := ((isIso_iff_bijective (e.hom.app (op ⦋0⦌))).1 inferInstance).2 x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  have h2 := hom_ext_of_nerve_boundary_two_extension
    (fun σ hσ => (isStronglyInitial_app_iff_of_isIso e.hom _).1 hx 1 σ hσ)
    (Y := y) (fun _ : Fin 1 => constantDifference 0) (fun _ => constantDifference 1)
  exact Nat.zero_ne_one (constantDifference_injective (congrFun h2 0))

/-- The trivial rows, the pointed objects of the row at `0`, are not rows of pointed objects of
the rows of endomorphisms: the section without endomorphisms is not a left fibration in the
row `[1]`. -/
theorem not_isPointedMoritaRows_zero_endomorphismRows (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 1)) :
    ¬ IsPointedMoritaRows endomorphismRows (constRows 1 (𝟙 NFin.{0})) zeroEndomorphisms n B := by
  rintro ⟨h, -⟩
  let x : EndFam (Differences ⦋1⦌) := ⟨1⟩
  let f : x ⟶ x := ⟨some, fun _ => constantDifference 1⟩
  have hx : (nerveMap (EndFam.ofPtd (Differences ⦋1⦌))).app (op ⦋0⦌) (NFin.pt.{0} 1) =
      ComposableArrows.mk₀ x := nerveMap_app_mk₀ _ _
  obtain ⟨e, -, he, -⟩ := (h (op fun _ : Fin 1 => ⦋1⦌)).2.2.1.2 (NFin.pt.{0} 1)
    (ComposableArrows.mk₁ f) ((show (nerve (EndFam (Differences ⦋1⦌))).δ 1
      (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ x from ComposableArrows.ext₀ rfl).trans
        hx.symm)
  obtain ⟨c, d, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h₁, h₂, hα⟩ := (mk₁_eq_mk₁_iff _ _).1
    ((nerveMap_app_mk₁ (EndFam.ofPtd (Differences ⦋1⦌)) α).symm.trans he)
  have h₀ : ∀ {y z : EndFam (Differences ⦋1⦌)} (hy : y = x) (hz : z = x) (g : y ⟶ z),
      g = eqToHom hy ≫ f ≫ eqToHom hz.symm → g.lab = 0 → False := by
    intro y z hy hz g hg hl
    subst hy hz
    rw [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
    exact Nat.zero_ne_one (constantDifference_injective
      ((congrFun (hl.symm.trans (congrArg EndFam.Hom.lab hg)) (0 : Fin 1)).symm.trans
        (Subtype.ext (funext fun i => funext fun j => by simp [constantDifference]))).symm)
  exact h₀ h₁ h₂ _ hα rfl

end HigherCat
