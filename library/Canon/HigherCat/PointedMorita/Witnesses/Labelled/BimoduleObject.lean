import Canon.HigherCat.PointedMorita.Witnesses.Labelled.RowAlgebras
import Canon.Lemmas.HigherCat.GauntChains

/-!
# The `Γ`-object of bimodules of the labelled rows

At `⟨k⟩` and at `(I, [j], l)` the chains of `j` morphisms of families of natural numbers indexed
by the pairs of a point of `⟨k⟩` and a cell of `I`, labelled by differences along `l`, form the
`Γ`-object of composite algebras of the labelled rows.

## Main definitions and results

* `HigherCat.bimoduleChains n`, `HigherCat.labelledBimodules n`
* `HigherCat.isAlgRows_labelledBimodules`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.LabFam

namespace HigherCat

variable (n : ℕ)

/-- The pointed sets of pairs of a point of `⟨k⟩` and a cell. -/
abbrev bimoduleShapes : SegalGamma × (Fin (n + 1 + 1) → SimplexCategory)ᵒᵖ ⥤ FinPtd.{0} :=
  FinPtd.ofGamma.{0}.prod ((takeFunctor (n + 1) 1).op ⋙ (initFunctor n).op ⋙
    (DeltaN.lift.{0} n).op ⋙ DeltaN.cut.{0} n) ⋙ FinPtd.smash

/-- The chains of morphisms of labelled families indexed by the pairs of a point and a cell. -/
noncomputable abbrev bimoduleDiagram : SegalGamma × (Fin (n + 1 + 1) → SimplexCategory)ᵒᵖ ⥤ Type :=
  Functor.prod'
      (Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ (dropFunctor (n + 1) 1).op ⋙
        (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op) (bimoduleShapes n) ⋙
          Functor.uncurry.obj fibreNerve)
      (CategoryTheory.Prod.snd _ _ ⋙ (takeFunctor (n + 1) 1).op ⋙
        (Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n)).op) ⋙
    Functor.uncurry.obj (𝟭 SSet.{0})

/-- The chains, as a functor of `⟨k⟩` to the levels. -/
noncomputable def bimoduleChains :
    SegalGamma ⥤ (Fin (n + 1 + 1) → SimplexCategory)ᵒᵖ ⥤ Type :=
  Functor.curry.obj (bimoduleDiagram n)

/-- The bimodules of families of natural numbers with labelled equalities: the chains, as
discrete spaces. -/
noncomputable def labelledBimodules : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 1) :=
  bimoduleChains n ⋙ (Functor.whiskeringRight _ _ _).obj discrete

variable {n}

/-- The shape of the bimodules at a multi-index. -/
abbrev bimoduleShape (K : Fin (n + 1 + 1) → SimplexCategory) : Fin n → SimplexCategory :=
  (initFunctor n).obj ((takeFunctor (n + 1) 1).obj K)

/-- The chain of algebras of pushforwards of a chain of families. -/
noncomputable def labelledBimoduleVertex (k : SegalGamma) (K : Fin (n + 1 + 1) → SimplexCategory)
    (σ : ((bimoduleChains n).obj k).obj (op K)) :
    (((rowsAmbient labelledRowsFunctor n).obj k).obj (op K)) _⦋0⦌ :=
  homVertexEquiv _ _ (SSet.yonedaEquiv.symm σ ≫ MonoidalClosed.curry
    (shapeAmbient (rowLabels ((dropFunctor (n + 1) 1).obj K)) n k (bimoduleShape K)))

/-- If a simplicial subset is the image of the nerve of a category in which every isomorphism
is an identity, the equivalences of its chains are identities: the spaces of chains are the
images of the chains in the category. -/
theorem range_discreteVertexMap_gaunt {C : Type} [Category.{0} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) {W X : SSet.{0}}
    {R : W.Subcomplex} (S : nerve C ⟶ W) [Mono S] (hR : R = Subcomplex.range S)
    (j : SimplexCategory) (φ : (ihom (SSet.stdSimplex.{0}.obj j)).obj W ⟶ X) :
    Subcomplex.range (discreteVertexMap fun σ : (nerve C).obj (op j) =>
        φ.app (op ⦋0⦌) (homVertexEquiv _ _ (SSet.yonedaEquiv.symm σ ≫ S))) =
      (Subcomplex.range
        ((InfinityCat.core ((ihom (SSet.stdSimplex.{0}.obj j)).obj (R : SSet.{0}))).ι ≫
        (ihom (SSet.stdSimplex.{0}.obj j)).map R.ι)).image φ := by
  subst hR
  let Δj : SSet.{0} := SSet.stdSimplex.{0}.obj j
  let W₁ := (ihom Δj).obj W
  let θ := Subcomplex.toRange S
  have hθ : θ ≫ (Subcomplex.range S).ι = S := Subcomplex.toRange_ι S
  have : Mono θ := mono_of_mono_fac hθ
  have : IsIso θ := isIso_of_mono_of_epi θ
  apply le_antisymm
  · rintro Δ _ ⟨σ, rfl⟩
    let v := homVertexEquiv Δj _ (SSet.yonedaEquiv.symm σ ≫ θ)
    refine ((Subcomplex.range
      ((InfinityCat.core ((ihom Δj).obj (Subcomplex.range S : SSet.{0}))).ι ≫
        (ihom Δj).map (Subcomplex.range S).ι)).image φ).map _
        ⟨_, ⟨⟨v, vertex_mem_core _ _⟩, rfl⟩, ?_⟩
    refine congrArg (φ.app (op ⦋0⦌)) ?_
    exact (homVertexEquiv_comp _ _).symm.trans (by rw [Category.assoc, hθ])
  · rintro Δ _ ⟨_, ⟨s, rfl⟩, rfl⟩
    let v := (ihom Δj).map (inv θ)
    let x := v.app Δ s.1
    have hd := eq_map_const_of_mem_core_ihom_nerve hC x ((InfinityCat.coreMap v).app Δ s).2
    obtain ⟨h, hh⟩ := (homVertexEquiv Δj (nerve C)).surjective
      (((ihom Δj).obj (nerve C)).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x)
    refine ⟨(SSet.yonedaEquiv (X := nerve C) (n := j) h : _), ?_⟩
    have hs : ((ihom Δj).map (Subcomplex.range S).ι).app Δ s.1 = ((ihom Δj).map S).app Δ x := by
      have e : v ≫ (ihom Δj).map S = (ihom Δj).map (Subcomplex.range S).ι := by
        rw [← Functor.map_comp]
        exact congrArg _ ((congrArg (inv θ ≫ ·) hθ.symm).trans (IsIso.inv_hom_id_assoc _ _))
      exact congrArg (fun ψ => ψ.app Δ s.1) e.symm
    have hx : ((ihom Δj).map S).app Δ x = W₁.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
        (homVertexEquiv Δj W (SSet.yonedaEquiv.symm (SSet.yonedaEquiv h) ≫ S)) := by
      rw [hd, NatTrans.naturality_apply, Equiv.symm_apply_apply, homVertexEquiv_comp, hh]
    exact (NatTrans.naturality_apply φ _ _).symm.trans
      (congrArg (φ.app Δ) (hx.symm.trans hs.symm))

/-- A restricted chain followed by a map is the chain of the restricted image. -/
theorem map_comp_yonedaEquiv_symm_comp {X Y Z : SSet.{0}} {j j' : SimplexCategory} (φ : j' ⟶ j)
    (σ : X.obj (op j)) (F : X ⟶ Y) (G : Y ⟶ Z) :
    SSet.stdSimplex.map φ ≫ SSet.yonedaEquiv.symm σ ≫ F ≫ G =
      SSet.yonedaEquiv.symm (Y.map φ.op (F.app _ σ)) ≫ G := by
  rw [SSet.yonedaEquiv_symm_naturality_left_assoc, ← Category.assoc _ F G]
  refine congrArg (· ≫ G) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact NatTrans.naturality_apply F φ.op σ

/-- The maps of the levels send the chain of algebras to that of the image. -/
theorem map_labelledBimoduleVertex (k : SegalGamma) {K K' : Fin (n + 1 + 1) → SimplexCategory}
    (g : K' ⟶ K) (σ : ((bimoduleChains n).obj k).obj (op K)) :
    (((rowsAmbient labelledRowsFunctor n).obj k).map g.op).app _ (labelledBimoduleVertex k K σ) =
      labelledBimoduleVertex k K' (((bimoduleChains n).obj k).map g.op σ) := by
  let gI := (DeltaN.lift.{0} n).map ((initFunctor n).map ((takeFunctor (n + 1) 1).map g))
  let gj := (takeFunctor (n + 1) 1).map g (Fin.last n)
  let gl := (dropFunctor (n + 1) 1).map g
  have h1 : (((rowsAmbient labelledRowsFunctor n).obj k).map g.op).app _
        (labelledBimoduleVertex k K σ) =
      homVertexEquiv _ _ (SSet.stdSimplex.map gj ≫
        ((SSet.yonedaEquiv.symm σ ≫ MonoidalClosed.curry
          (shapeAmbient (rowLabels ((dropFunctor (n + 1) 1).obj K)) n k (bimoduleShape K))) ≫
          (ihom (NDelta.over.{0} (bimoduleShape K))).map
            ((ihom (gammaUnder.{0}.obj (op k))).map (labelledRowsFunctor.map gl.op) ▷
              NDelta.{0} n)) ≫
        (MonoidalClosed.pre (nerveMap (Over.map gI).op)).app _) := rfl
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  let cA' := MonoidalClosed.curry
    (shapeAmbient (rowLabels ((dropFunctor (n + 1) 1).obj K')) n k (bimoduleShape K'))
  let L := nerveMap (mapFibre (Differences.restrict (gl 0)) (shapeCard n k (bimoduleShape K)))
  let P (α : FinPtd.of.{0} (shapeCard n k (bimoduleShape K)) ⟶
      FinPtd.of (shapeCard n k (bimoduleShape K'))) :=
    nerveMap (pushFunctor (A := rowLabels ((dropFunctor (n + 1) 1).obj K')) α)
  let cK' := MonoidalClosed.curry
    (shapeAmbient (rowLabels ((dropFunctor (n + 1) 1).obj K')) n k (bimoduleShape K))
  have hI : P (shapeOverMap k gI) ≫ cA' = _ :=
    curry_shapeAmbient_over (rowLabels ((dropFunctor (n + 1) 1).obj K')) (k := k) gI
  have e : SSet.stdSimplex.map gj ≫ SSet.yonedaEquiv.symm σ ≫ (L ≫ P (shapeOverMap k gI)) ≫ cA' =
      SSet.yonedaEquiv.symm
        ((nerve (Fibre _ _)).map gj.op ((L ≫ P (shapeOverMap k gI)).app _ σ)) ≫ cA' :=
    map_comp_yonedaEquiv_symm_comp _ _ _ _
  have hα : FinPtd.smash.{0}.map (CategoryTheory.Prod.mkHom (FinPtd.ofGamma.{0}.map (𝟙 k))
      ((DeltaN.cut.{0} n).map gI.op)) = (cutSmash n (FinPtd.ofGamma.{0}.obj k)).map gI.op :=
    congrArg FinPtd.smash.map (Prod.ext (FinPtd.ofGamma.{0}.map_id k) rfl)
  refine Eq.trans ?_ (e.trans (congrArg (fun α => SSet.yonedaEquiv.symm
    ((nerve (Fibre _ _)).map gj.op ((L ≫ P α).app _ σ)) ≫ cA') hα.symm))
  refine congrArg (SSet.stdSimplex.map gj ≫ ·) ?_
  rw [Category.assoc L, hI]
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc L cK' _))
  refine congrArg (· ≫ _) ?_
  exact (curry_shapeAmbient_mapLab (Differences.restrict (gl 0))).symm

/-- The maps of `Γ` send the chain of algebras to that of the pushforward. -/
theorem gamma_labelledBimoduleVertex {k k' : SegalGamma} (f : k ⟶ k')
    (K : Fin (n + 1 + 1) → SimplexCategory) (σ : ((bimoduleChains n).obj k).obj (op K)) :
    (((rowsAmbient labelledRowsFunctor n).map f).app (op K)).app _ (labelledBimoduleVertex k K σ) =
      labelledBimoduleVertex k' K (((bimoduleChains n).map f).app (op K) σ) := by
  have h1 : (((rowsAmbient labelledRowsFunctor n).map f).app (op K)).app _
        (labelledBimoduleVertex k K σ) =
      homVertexEquiv _ _ ((SSet.yonedaEquiv.symm σ ≫ MonoidalClosed.curry
          (shapeAmbient (rowLabels ((dropFunctor (n + 1) 1).obj K)) n k (bimoduleShape K))) ≫
          (ihom (NDelta.over.{0} (bimoduleShape K))).map
            ((MonoidalClosed.pre (gammaUnder.{0}.map f.op)).app
              (labelledRowsFunctor.obj (op ((dropFunctor (n + 1) 1).obj K))) ▷ NDelta.{0} n)) :=
    rfl
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  let cA' := MonoidalClosed.curry
    (shapeAmbient (rowLabels ((dropFunctor (n + 1) 1).obj K)) n k' (bimoduleShape K))
  let P (α : FinPtd.of.{0} (shapeCard n k (bimoduleShape K)) ⟶
      FinPtd.of (shapeCard n k' (bimoduleShape K))) :=
    nerveMap (pushFunctor (A := rowLabels ((dropFunctor (n + 1) 1).obj K)) α)
  let j := K (Fin.castAdd 1 (Fin.last n))
  have hα : FinPtd.smash.{0}.map (CategoryTheory.Prod.mkHom (FinPtd.ofGamma.{0}.map f)
      ((DeltaN.cut.{0} n).map (𝟙 (op (DeltaN.of (bimoduleShape K)))))) =
      shapeGammaMap (bimoduleShape K) f :=
    congrArg FinPtd.smash.map (Prod.ext rfl ((DeltaN.cut.{0} n).map_id _))
  have e : SSet.stdSimplex.map (𝟙 j) ≫ SSet.yonedaEquiv.symm σ ≫
      P (shapeGammaMap (bimoduleShape K) f) ≫ cA' =
      SSet.yonedaEquiv.symm ((nerve (Fibre _ _)).map (𝟙 j).op
        ((P (shapeGammaMap (bimoduleShape K) f)).app _ σ)) ≫ cA' :=
    map_comp_yonedaEquiv_symm_comp _ _ _ _
  refine Eq.trans ?_ (e.trans (congrArg (fun α => SSet.yonedaEquiv.symm
    ((nerve (Fibre _ _)).map (𝟙 j).op ((P α).app _ σ)) ≫ cA') hα.symm))
  rw [CategoryTheory.Functor.map_id SSet.stdSimplex j, Category.id_comp]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (curry_shapeAmbient_gamma _ (bimoduleShape K) f).symm

variable (n) in
/-- The chains of algebras of pushforwards, as a natural map. -/
noncomputable def labelledBimoduleEmbedding :
    labelledBimodules n ⟶ rowsAmbient labelledRowsFunctor n where
  app k :=
    { app := fun K => discreteVertexMap (labelledBimoduleVertex k K.unop)
      naturality := fun K K' g => discrete_source_hom_ext fun c => by
        exact (discreteVertexMap_app_zero _ _).trans (((congrArg
          ((((rowsAmbient labelledRowsFunctor n).obj k).map g).app (op ⦋0⦌))
            (discreteVertexMap_app_zero _ _)).trans (map_labelledBimoduleVertex k g.unop c)).symm) }
  naturality k k' f := by
    ext K : 2
    exact discrete_source_hom_ext fun c => (discreteVertexMap_app_zero _ _).trans
      (((congrArg ((((rowsAmbient labelledRowsFunctor n).map f).app K).app (op ⦋0⦌))
        (discreteVertexMap_app_zero _ _)).trans (gamma_labelledBimoduleVertex f K.unop c)).symm)

/-- The chain of algebras of a chain, as the image of one in the power. -/
theorem labelledBimoduleVertex_eq (k : SegalGamma) (K : Fin (n + 1 + 1) → SimplexCategory)
    (σ : (nerve (Fibre (rowLabels ((dropFunctor (n + 1) 1).obj K))
      (shapeCard n k (bimoduleShape K)))).obj (op ((takeFunctor (n + 1) 1).obj K (Fin.last n)))) :
    labelledBimoduleVertex k K σ =
      ((ihom (SSet.stdSimplex.{0}.obj ((takeFunctor (n + 1) 1).obj K (Fin.last n)))).map
        ((ihom (NDelta.over.{0} (bimoduleShape K))).map
          (deltaPower (LabFam.proj (rowLabels ((dropFunctor (n + 1) 1).obj K))) n k).ι)).app
        (op ⦋0⦌) (homVertexEquiv _ _ (SSet.yonedaEquiv.symm σ ≫
          shapeAlg (rowLabels ((dropFunctor (n + 1) 1).obj K)) n k (bimoduleShape K))) := by
  rw [← homVertexEquiv_comp, Category.assoc, shapeAlg_ι]
  rfl

variable (n) in
/-- The chains of labelled families are the `Γ`-object of composite algebras of the labelled
rows. -/
theorem isAlgRows_labelledBimodules : IsAlgRows labelledRows n (labelledBimodules n) := by
  refine ⟨labelledBimoduleEmbedding n, fun k K => ?_⟩
  let A := rowLabels ((dropFunctor (n + 1) 1).obj K)
  let I := bimoduleShape K
  let j := (takeFunctor (n + 1) 1).obj K (Fin.last n)
  have hmono := mono_shapeAlg A n k I
  have hv : labelledBimoduleVertex k K = fun σ : (nerve (Fibre A (shapeCard n k I))).obj (op j) =>
      ((ihom (SSet.stdSimplex.{0}.obj j)).map ((ihom (NDelta.over.{0} I)).map
        (deltaPower (LabFam.proj A) n k).ι)).app (op ⦋0⦌)
        (homVertexEquiv _ _ (SSet.yonedaEquiv.symm σ ≫ shapeAlg A n k I)) :=
    funext (labelledBimoduleVertex_eq k K)
  refine ⟨mono_discreteVertexMap fun σ τ h => ?_, ?_⟩
  · have h' := (homVertexEquiv _ _).injective h
    have : Mono (MonoidalClosed.curry (shapeAmbient A n k I)) := by
      rw [← shapeAlg_ι]
      infer_instance
    exact SSet.yonedaEquiv.symm.injective
      ((cancel_mono (MonoidalClosed.curry (shapeAmbient A n k I))).1 h')
  · refine Eq.trans (congrArg (fun g => Subcomplex.range (discreteVertexMap g)) hv) ?_
    exact range_discreteVertexMap_gaunt
      (fun a b f hf => fibre_iso_eq_eqToHom Differences.eq_zero_of_add_eq_zero a b f hf)
      (shapeAlg A n k I) (rowAlg_labelledRows n k I _) j _

end HigherCat
