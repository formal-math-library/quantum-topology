/-
The levels of a presentation and the fibres of the images of the row at `(0, …, 0)`.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.ImageRows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.PowerEvaluation
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.RowChains
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibreMaps

/-!
# Levels as chains of maps in fibres

Let `Y` be the `Γ`-object of composite algebras with no tensor products of symmetric monoidal
rows.  Its level `([j], l)` at `⟨k⟩` is, by evaluation at the identity of `⟨k⟩`, weakly equivalent
to the core of the maps from `Δ[j]` to the fibre over `⟨k⟩` of the images of the row at
`(0, …, 0)` in the row `l`, naturally in `l`.

## Main definitions and results

* `HigherCat.Bridge.rowEval`, `HigherCat.Bridge.levelEval`
* `HigherCat.Bridge.exists_levelEquiv`, `HigherCat.Bridge.levelEval_naturality`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- The identity of `⟨k⟩` among the pointed finite sets under it. -/
abbrev gammaIdentity (k : SegalGamma) : (gammaUnder.{u}.obj (op k)) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k)))

/-- The one vertex of the shape with no tensor products. -/
abbrev overIdentity (I : Fin 0 → SimplexCategory) : (NDelta.over.{u} I) _⦋0⦌ :=
  nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} I))))

/-- Evaluation of a family at the identity of `⟨k⟩`. -/
noncomputable def rowEval (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) {n : ℕ}
    (k : SegalGamma) (l : Fin m → SimplexCategory) : rowBase 𝒱 n k l ⟶ 𝒱.obj (op l) :=
  fst _ _ ≫ evalAt (gammaIdentity k) _

/-- Evaluation is natural in the row. -/
theorem rowEval_naturality {n : ℕ} (k : SegalGamma) {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n ≫
      rowEval 𝒱 k l = rowEval 𝒱 k l' ≫ 𝒱.map w.op := by
  simp only [rowEval, CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc,
    evalAt_naturality]

/-- The fibre over `⟨k⟩` of the images of the row at `(0, …, 0)` in a row. -/
noncomputable abbrev imageFibre (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : ℕ)
    (l : Fin m → SimplexCategory) : ((imageRow 𝒱).obj (op l)).Subcomplex :=
  fibre (S := NFin.{u}) ((imageRowProj π).app (op l) : (imageRow 𝒱).obj (op l) ⟶ NFin.{u})
    (NFin.pt k)

/-- The fibre of the images inside the row. -/
noncomputable abbrev imageFibreIncl (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : ℕ)
    (l : Fin m → SimplexCategory) : (imageFibre π k l : SSet.{u}) ⟶ 𝒱.obj (op l) :=
  (imageFibre π k l).ι ≫ (imageRowIncl 𝒱).app (op l)

instance (k : ℕ) (l : Fin m → SimplexCategory) : Mono (imageFibreIncl π k l) :=
  have : Mono ((imageRowIncl 𝒱).app (op l)) :=
    inferInstanceAs (Mono (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 (op l))).ι)
  mono_comp _ _

/-- The fibres of the images are quasicategories. -/
theorem quasicategory_imageFibre (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (k : ℕ)
    (l : Fin m → SimplexCategory) : Quasicategory (imageFibre π k l : SSet.{u}) :=
  have := innerFibration_imageRowProj (fun l => (hπ l).1) (op l)
  quasicategory_fibre _ _

/-- With no tensor products the algebras of a row are, by evaluation, the fibre of the images of
the row at `(0, …, 0)`. -/
theorem exists_rowAlgEquiv (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)} (hY : IsAlgRows π 0 Y) (k : ℕ)
    (I : Fin 0 → SimplexCategory) (l : Fin m → SimplexCategory) :
    ∃ T : (rowAlg π 0 (k : SegalGamma) I l : SSet.{u}) ⟶ (imageFibre π k l : SSet.{u}),
      IsCategoricalEquivalence_o T ∧ T ≫ imageFibreIncl π k l =
        (rowAlg π 0 (k : SegalGamma) I l).ι ≫ rowIncl π 0 (k : SegalGamma) I l ≫
          evalAt (overIdentity I) _ ≫ rowEval 𝒱 k l := by
  let O := NDelta.over.{u} I
  let D := fun l : Fin m → SimplexCategory =>
    (deltaPower (π.app (op l)) 0 (k : SegalGamma) : SSet.{u})
  let F := fun l : Fin m → SimplexCategory =>
    (fibre (S := NFin.{u}) (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) (NFin.pt k) : SSet.{u})
  have hE : ∀ l : Fin m → SimplexCategory, ∃ E : (ihom O).obj (D l) ⟶ F l,
      (MorphismProperty.monomorphisms SSet.{u}).rlp E ∧
      E ≫ (fibre (S := NFin.{u}) (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) (NFin.pt k)).ι =
        rowIncl π 0 (k : SegalGamma) I l ≫ evalAt (overIdentity I) _ ≫ rowEval 𝒱 k l := by
    intro l
    obtain ⟨e, he, he'⟩ := exists_trivialFibration_deltaPower_fibre _ (hπ (op l)).1 k
    have := isIso_constMaps_over I (D l)
    have : IsIso (constMaps O (D l) ≫ evalAt (overIdentity I) (D l)) := by
      rw [constMaps_evalAt]
      infer_instance
    have := IsIso.of_isIso_comp_left (constMaps O (D l)) (evalAt (overIdentity I) (D l))
    refine ⟨evalAt (overIdentity I) (D l) ≫ e,
      MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) he, ?_⟩
    have hev : (deltaPower (π.app (op l)) 0 (k : SegalGamma)).ι ≫ rowEval 𝒱 k l =
        e ≫ (fibre (S := NFin.{u}) (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) (NFin.pt k)).ι := by
      refine Eq.trans ?_ he'.symm
      rw [rowEval, evalAt, ← Category.assoc _ (fst _ _), comp_lift_const_assoc,
        ← MonoidalClosed.uncurry_natural_left, Category.comp_id]
      rfl
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hev.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    exact (evalAt_naturality (overIdentity I) (deltaPower (π.app (op l)) 0 (k : SegalGamma)).ι).symm
  choose E hE₁ hE₂ using hE
  let Q : (F l) _⦋0⦌ → Prop := fun x => x.1 ∈ imageObjects 𝒱 (op l)
  let P : ((ihom O).obj (D l)) _⦋0⦌ → Prop :=
    fun x => x ∈ (rowAlg π 0 (k : SegalGamma) I l).obj (op ⦋0⦌)
  have hw : ∀ z, (π.app (op l)).app _ ((𝒱.map (toZero l).op).app (op ⦋0⦌) z) =
      (π.app (op (zeroIndex m))).app _ z := fun z => ConcreteCategory.congr_hom
    (NatTrans.congr_app ((π.naturality (toZero l).op).trans (Category.comp_id _)) _) z
  have hdeg : (ihom O).map (rowDegeneracy 𝒱 0 (k : SegalGamma) l) ≫
      evalAt (overIdentity I) (rowBase 𝒱 0 (k : SegalGamma) l) ≫ rowEval 𝒱 k l =
        (evalAt (overIdentity I) (rowBase 𝒱 0 (k : SegalGamma) (zeroIndex m)) ≫
          rowEval 𝒱 k (zeroIndex m)) ≫ 𝒱.map (toZero l).op :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (evalAt_naturality (overIdentity I)
      (rowDegeneracy 𝒱 0 (k : SegalGamma) l))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (rowEval_naturality k (toZero l))).trans (Category.assoc _ _ _).symm)))
  have hsq : ∀ (a : ((ihom O).obj (D l)) _⦋0⦌) (c : ((ihom O).obj (D (zeroIndex m))) _⦋0⦌),
      (rowIncl π 0 (k : SegalGamma) I l).app _ a = ((ihom O).map (rowDegeneracy 𝒱 0 (k :
        SegalGamma) l)).app _ ((rowIncl π 0 (k : SegalGamma) I (zeroIndex m)).app _ c) →
      ((E l).app _ a).1 = (𝒱.map (toZero l).op).app _ ((E (zeroIndex m)).app _ c).1 := by
    intro a c h
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hE₂ l) _) a).trans ?_
    refine (congrArg ((evalAt (overIdentity I) (rowBase 𝒱 0 (k : SegalGamma) l) ≫
      rowEval 𝒱 k l).app (op ⦋0⦌)) h).trans ?_
    refine Eq.trans ?_ (congrArg ((𝒱.map (toZero l).op).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hE₂ (zeroIndex m)) _) c)).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hdeg (op ⦋0⦌))
      ((rowIncl π 0 (k : SegalGamma) I (zeroIndex m)).app (op ⦋0⦌) c)
  have hPQ : ∀ a, P a → Q ((E l).app _ a) := fun a ha => by
    obtain ⟨c, hc⟩ := exists_compositeAlg_of_rowAlg ⟨a, ha⟩
    exact ⟨_, (hsq a c.1 hc).symm⟩
  have hs : ∀ x, Q x → ∃ (a : ((ihom O).obj (D l)) _⦋0⦌) (e : Edge ((E l).app _ a) x),
      P a ∧ IsEquivalenceEdge_o e := by
    rintro x ⟨z, hz⟩
    have hz₀ : (π.app (op (zeroIndex m))).app _ z = NFin.pt k := by
      rw [← hw, hz]
      exact (vertex_mem_fibre_iff _ _ _).1 x.2
    let z' : (F (zeroIndex m)) _⦋0⦌ := ⟨z, (vertex_mem_fibre_iff _ _ _).2 hz₀⟩
    obtain ⟨c, hc⟩ := exists_hom_of_rlp (hE₁ (zeroIndex m)) (SSet.yonedaEquiv.symm z')
    have hc' : (E (zeroIndex m)).app _ (SSet.yonedaEquiv c) = z' := by
      rw [← SSet.yonedaEquiv_comp, hc, Equiv.apply_symm_apply]
    obtain ⟨b, hb⟩ := exists_rowAlg_vertex (rowDegeneracy 𝒱 0 (k : SegalGamma) l)
      (fun u => hY.image_rowLevel_row_le u (toZero l) (k : SegalGamma))
      ⟨SSet.yonedaEquiv c, (rowAlg_zeroIndex_eq_top hπ (k : SegalGamma) I).symm ▸ trivial⟩
    have e : (E l).app _ b.1 = x := Subtype.ext ((hsq b.1 _ hb).trans (by rw [hc']; exact hz))
    refine ⟨b.1, e ▸ Edge.id _, b.2, ?_⟩
    subst e
    exact ⟨Edge.InvStruct.invStructId _⟩
  have : ∀ l, InnerFibration (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) := fun l => (hπ (op l)).1.1
  have : ∀ l, Quasicategory (F l) := fun l => quasicategory_fibre _ _
  have := innerFibration_deltaPower_proj (hπ (op l)) (n := 0) (k : SegalGamma)
  have : Quasicategory (NDelta.{u} 0) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 0)ᵒᵖ))
  have : Quasicategory (D l) :=
    SSet.quasicategory_of_innerFibration (deltaPower.proj (π.app (op l)) 0 (k : SegalGamma))
  have hcat := SSet.isCategoricalEquivalence_fullPartMap
    (SSet.isCategoricalEquivalence_of_rlp (hE₁ l)) hPQ hs
  let j : ((F l).fullSubcomplex_o Q : SSet.{u}) ⟶ (imageFibre π k l : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.lift (((F l).fullSubcomplex_o Q).ι ≫
      (fibre (S := NFin.{u}) (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) (NFin.pt k)).ι)
        (InfinityCat.range_le_fullSubcomplex _ fun y => SSet.prop_of_mem_fullSubcomplex y.2))
      (range_le_fibre _ _ _ (by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
          ((Category.assoc _ _ _).trans ?_))
        exact (congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)))
  let j' : (imageFibre π k l : SSet.{u}) ⟶ ((F l).fullSubcomplex_o Q : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.lift (imageFibreIncl π k l) (range_le_fibre _ _ _ (by
        rw [Category.assoc]
        exact fibre_ι_comp _ _))) (by
      rintro Δ _ ⟨x, rfl⟩ i
      exact x.1.2 (SimplexCategory.const ⦋0⦌ Δ.unop i))
  have : IsIso j := ⟨j', rfl, rfl⟩
  let i : (rowAlg π 0 (k : SegalGamma) I l : SSet.{u}) ⟶
      (((ihom O).obj (D l)).fullSubcomplex_o P : SSet.{u}) :=
    Subcomplex.homOfLE (rowAlg_zero_eq_fullSubcomplex (k : SegalGamma) I l).le
  have : IsIso i :=
    ⟨Subcomplex.homOfLE (rowAlg_zero_eq_fullSubcomplex (k : SegalGamma) I l).ge, rfl, rfl⟩
  have := SSet.quasicategory_fullSubcomplex (X := (ihom O).obj (D l)) P
  have := SSet.quasicategory_fullSubcomplex (X := F l) Q
  have := quasicategory_rowAlg hπ (k : SegalGamma) I l
  have := quasicategory_imageFibre hπ k l
  refine ⟨i ≫ SSet.fullPartMap (E l) hPQ ≫ j, (SSet.isCategoricalEquivalence_of_rlp
    (MorphismProperty.of_isIso _ i)).comp (hcat.comp_isIso j), ?_⟩
  have hj : j ≫ imageFibreIncl π k l = ((F l).fullSubcomplex_o Q).ι ≫
      (fibre (S := NFin.{u}) (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) (NFin.pt k)).ι := rfl
  have hp : SSet.fullPartMap (E l) hPQ ≫ ((F l).fullSubcomplex_o Q).ι =
      (((ihom O).obj (D l)).fullSubcomplex_o P).ι ≫ E l := rfl
  have hi : i ≫ (((ihom O).obj (D l)).fullSubcomplex_o P).ι =
      (rowAlg π 0 (k : SegalGamma) I l).ι := rfl
  rw [Category.assoc, Category.assoc, hj, ← Category.assoc (SSet.fullPartMap (E l) hPQ), hp,
    Category.assoc, hE₂, ← Category.assoc i, hi]

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)}

/-- A level among all chains of maps into the row. -/
noncomputable def levelInto (ι : Y ⟶ rowsAmbient 𝒱 0) (k : ℕ)
    (K : Fin (0 + 1 + m) → SimplexCategory) : (Y.obj (k : SegalGamma)).obj (op K) ⟶
      ((algAmbient 0).obj (rowBase 𝒱 0 (k : SegalGamma) ((dropFunctor (0 + 1) m).obj K))).obj
        (op ((takeFunctor (0 + 1) m).obj K)) :=
  (ι.app (k : SegalGamma)).app (op K)

/-- The levels among all chains are natural. -/
theorem levelInto_naturality (ι : Y ⟶ rowsAmbient 𝒱 0) (k : ℕ)
    {K K' : Fin (0 + 1 + m) → SimplexCategory} (g : K ⟶ K') :
    (Y.obj (k : SegalGamma)).map g.op ≫ levelInto ι k K = levelInto ι k K' ≫
      ((algAmbient 0).map ((ihom (gammaUnder.{u}.obj (op (k : SegalGamma)))).map
        (𝒱.map ((dropFunctor (0 + 1) m).map g).op) ▷ NDelta.{u} 0)).app
          (op ((takeFunctor (0 + 1) m).obj K')) ≫
      ((algAmbient 0).obj (rowBase 𝒱 0 (k : SegalGamma) ((dropFunctor (0 + 1) m).obj K))).map
        ((takeFunctor (0 + 1) m).map g).op :=
  ((ι.app (k : SegalGamma)).naturality g.op).trans
    (congrArg (_ ≫ ·) (rowsAmbient_obj_map 𝒱 0 (k : SegalGamma) g))

/-- The map from a level to the maps from a simplex into a row, by evaluation. -/
noncomputable def levelEval (ι : Y ⟶ rowsAmbient 𝒱 0) (k : ℕ)
    {K : Fin (0 + 1 + m) → SimplexCategory} {u : Fin (0 + 1) → SimplexCategory}
    {l : Fin m → SimplexCategory} (hu : (takeFunctor (0 + 1) m).obj K = u)
    (hl : (dropFunctor (0 + 1) m).obj K = l) :
    (Y.obj (k : SegalGamma)).obj (op K) ⟶
      (ihom (SSet.stdSimplex.{u}.obj (u (Fin.last 0)))).obj (𝒱.obj (op l)) :=
  levelInto ι k K ≫
    ((algAmbient 0).obj (rowBase 𝒱 0 (k : SegalGamma) ((dropFunctor (0 + 1) m).obj K))).map
      (eqToHom hu.symm).op ≫
    (ihom (SSet.stdSimplex.{u}.obj (u (Fin.last 0)))).map
      (evalAt (overIdentity _) _ ≫ rowEval 𝒱 k _ ≫ 𝒱.map (eqToHom hl.symm).op)

/-- Evaluation of a level, with nothing moved. -/
theorem levelEval_rfl (ι : Y ⟶ rowsAmbient 𝒱 0) (k : ℕ) (K : Fin (0 + 1 + m) → SimplexCategory) :
    levelEval ι k (K := K) rfl rfl = levelInto ι k K ≫
      (ihom (SSet.stdSimplex.{u}.obj ((takeFunctor (0 + 1) m).obj K (Fin.last 0)))).map
        (evalAt (overIdentity _) _ ≫ rowEval 𝒱 k _) :=
  congrArg (_ ≫ ·) ((congrArg₂ (· ≫ ·) (CategoryTheory.Functor.map_id _ _)
    (congrArg _ (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _))))).trans (Category.id_comp _))

/-- A level is weakly equivalent to the core of maps into the fibre of the images. -/
theorem exists_levelEquiv (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    {ι : Y ⟶ rowsAmbient 𝒱 0} (hι : ∀ (k : SegalGamma) (K : Fin (0 + 1 + m) → SimplexCategory),
      Mono ((ι.app k).app (op K)) ∧ Subcomplex.range ((ι.app k).app (op K)) =
        rowLevel π 0 k ((takeFunctor (0 + 1) m).obj K) ((dropFunctor (0 + 1) m).obj K))
    (k : ℕ) {K : Fin (0 + 1 + m) → SimplexCategory} {u : Fin (0 + 1) → SimplexCategory}
    {l : Fin m → SimplexCategory} (hu : (takeFunctor (0 + 1) m).obj K = u)
    (hl : (dropFunctor (0 + 1) m).obj K = l) :
    ∃ E : (Y.obj (k : SegalGamma)).obj (op K) ⟶ (SSet.core ((ihom (SSet.stdSimplex.{u}.obj
        (u (Fin.last 0)))).obj (imageFibre π k l : SSet.{u})) : SSet.{u}),
      IsWeakEquivalence E ∧ E ≫ (SSet.core _).ι ≫
        (ihom (SSet.stdSimplex.{u}.obj (u (Fin.last 0)))).map (imageFibreIncl π k l) =
          levelEval ι k hu hl := by
  subst hu hl
  let u := (takeFunctor (0 + 1) m).obj K
  let l := (dropFunctor (0 + 1) m).obj K
  let b : (Y.obj (k : SegalGamma)).obj (op K) ⟶
      ((algAmbient 0).obj (rowBase 𝒱 0 (k : SegalGamma) l)).obj (op u) :=
    (ι.app (k : SegalGamma)).app (op K)
  have : Mono b := (hι _ K).1
  obtain ⟨e, _, he⟩ := exists_isIso_chains hπ b (hι _ K).2
  obtain ⟨T, hT, hT'⟩ := exists_rowAlgEquiv hπ ⟨ι, hι⟩ k ((initFunctor 0).obj u) l
  have := quasicategory_rowAlg hπ (k : SegalGamma) ((initFunctor 0).obj u) l
  have := quasicategory_imageFibre hπ k l
  refine ⟨e ≫ SSet.coreMap ((ihom _).map T), (isWeakEquivalence_of_isIso e).comp
    ((isWeakEquivalence_iff _).1 (SSet.isWeakEquivalence_coreMap hT)), ?_⟩
  rw [levelEval_rfl]
  refine ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) ?_)).trans
    ((Category.assoc e _ _).symm.trans (congrArg (· ≫ _) he))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (SSet.Subcomplex.lift_ι _ _)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  rw [← CategoryTheory.Functor.map_comp, hT']
  exact ((ihom _).map_comp _ _)

/-- Evaluation at the vertex of the shape commutes with moves along equal multi-indices. -/
theorem algAmbient_map_eqToHom_eval {A B X : SSet.{u}} (ψ : A ⟶ B) (f : B ⟶ X)
    {u u' : Fin (0 + 1) → SimplexCategory} (h : u = u') :
    ((algAmbient 0).map ψ).app (op u') ≫ ((algAmbient 0).obj B).map (eqToHom h).op ≫
      (ihom (SSet.stdSimplex.{u}.obj (u (Fin.last 0)))).map (evalAt (overIdentity _) B ≫ f) =
    ((algAmbient 0).obj A).map (eqToHom h).op ≫
      (ihom (SSet.stdSimplex.{u}.obj (u (Fin.last 0)))).map
        (evalAt (overIdentity _) A ≫ ψ ≫ f) := by
  subst h
  refine ((congrArg (_ ≫ ·) ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.id_comp _))).trans ?_).trans ((congrArg (· ≫ _)
      (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).symm
  refine ((ihom _).map_comp _ _).symm.trans (congrArg _ ?_)
  rw [← Category.assoc, evalAt_naturality, Category.assoc]

/-- Evaluation of levels is natural in maps of the last indices. -/
theorem levelEval_naturality (ι : Y ⟶ rowsAmbient 𝒱 0) (k : ℕ)
    {K K' : Fin (0 + 1 + m) → SimplexCategory} {u : Fin (0 + 1) → SimplexCategory}
    {l l' : Fin m → SimplexCategory} {hu : (takeFunctor (0 + 1) m).obj K = u}
    {hu' : (takeFunctor (0 + 1) m).obj K' = u} {hl : (dropFunctor (0 + 1) m).obj K = l}
    {hl' : (dropFunctor (0 + 1) m).obj K' = l'} {g : K ⟶ K'} {w : l ⟶ l'}
    (hgu : (takeFunctor (0 + 1) m).map g = eqToHom (hu.trans hu'.symm))
    (hgl : (dropFunctor (0 + 1) m).map g = eqToHom hl ≫ w ≫ eqToHom hl'.symm) :
    (Y.obj (k : SegalGamma)).map g.op ≫ levelEval ι k hu hl =
      levelEval ι k hu' hl' ≫
        (ihom (SSet.stdSimplex.{u}.obj (u (Fin.last 0)))).map (𝒱.map w.op) := by
  subst hl hl' hu
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hgl
  subst hgl
  refine ((congrArg (_ ≫ ·) (levelEval_rfl ι k K)).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (levelInto_naturality ι k g))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))).trans (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg (· ≫ _)
    (congrArg _ (congrArg Quiver.Hom.op hgu)))).trans
      ((algAmbient_map_eqToHom_eval _ (rowEval 𝒱 k _) hu'.symm).trans ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ((congrArg _ ?_).trans ((ihom _).map_comp _ _))
  rw [rowEval_naturality, eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.assoc]

end HigherCat.Bridge
