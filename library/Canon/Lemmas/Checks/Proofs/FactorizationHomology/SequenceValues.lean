/-
Sequences of chains on the components of surfaces, as a functor with excision.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Main
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.FactorizationHomology.Models.SurfaceMonoid
import Canon.Lemmas.Checks.FactorizationHomology.CollarChains
import Canon.Lemmas.FactorizationHomology.AssocRL.InertFamilies
import Canon.Lemmas.FactorizationHomology.SurfaceSymMon
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Models.FurtherTheory.SetCentres.Total

/-!
# Sequences of chains on surfaces

For a commutative monoid `A` the factorization homology of a surface in sets is the set of finitely
supported functions to `A` on its components.  The functor of sequences keeps finite products, so
the sequences of such functions are a symmetric monoidal functor on surfaces as well.  For an
abelian group it has the three properties of the excision theorem, because the colimits of sets that
compute the value at a collar-gluing are absolute.

## Main definitions and results

* `Checks.SequenceValues.sequencesOf`: the functor on surfaces.
* `Checks.SequenceValues.hasDiskValues_sequencesOf`,
  `Checks.SequenceValues.hasProductAlgebras_sequencesOf`,
  `Checks.SequenceValues.hasCollarExcision_sequencesOf`: the three properties.
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat FactorizationHomology
open FactorizationHomology.IntervalOp ComparisonTheorems Checks.CollarChains Checks.ComponentsExact

noncomputable section

namespace Checks.SequenceValues

/-- The functor of sequences. -/
def sequences : Type ⥤ Type where
  obj X := ℕ → X
  map f := ↾fun x n => f (x n)

/-- The functor of sequences on finite families of types. -/
def famSequences : TypeProd ⥤ TypeProd where
  obj X := ⟨X.card, fun i => ℕ → X.mem i⟩
  map f := ⟨f.index, fun j x n => f.map j fun i hi => x i hi n⟩

/-- Sequences are symmetric monoidal: a sequence in a product is a family of sequences. -/
theorem isSymMonFunctor_famSequences :
    IsSymMonFunctor TypeProd.proj TypeProd.proj (nerveMap famSequences) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hf := (TypeProd.isCoCartesianEdge_mk₁_iff f).1 he
  refine (congrArg (IsCoCartesianEdge TypeProd.proj) (nerveMap_app_mk₁ famSequences f)).mpr ?_
  refine TypeProd.isCoCartesianEdge_of_bijective _ fun j => ⟨fun x y h => ?_, fun y => ?_⟩
  · funext i hi n
    exact congrFun (congrFun ((hf j).1 (congrFun h n)) i) hi
  · choose x hx using fun n => (hf j).2 (y n)
    exact ⟨fun i hi n => x n i hi, funext hx⟩

/-- Natural equivalence is kept by sequences. -/
theorem comp_sequences {B : SSet.{1}} {F G : B ⟶ nerve TypeProd}
    (h : AreNaturallyEquivalentOver TypeProd.proj F G) :
    AreNaturallyEquivalentOver TypeProd.proj (F ≫ nerveMap famSequences)
      (G ≫ nerveMap famSequences) :=
  h.postcomp_of_quasicategory (nerveMap famSequences) isSymMonFunctor_famSequences.1

/-- Algebras on an interval are kept by sequences. -/
theorem isAlgebra_comp {J : Set ℝ} {T : (IntervalOp.{0} J).1 ⟶ nerve TypeProd}
    (hT : IsAlgebra J TypeProd.proj T) :
    IsAlgebra J TypeProd.proj (T ≫ nerveMap famSequences) :=
  ⟨hT.1, ⟨(Category.assoc _ _ _).trans ((congrArg (T ≫ ·) isSymMonFunctor_famSequences.1).trans
    hT.2.1.1), fun e he => isSymMonFunctor_famSequences.2 _ (hT.2.1.2 e he)⟩,
    fun U U' h => isInvertibleEdge_of_edge_eq rfl
      ((hT.2.2 U U' h).map (nerveMap famSequences))⟩

/-- Pairs of modules are kept by sequences. -/
theorem isModulePair_comp {B : (IntervalOp.{0} Set.univ).1 ⟶ nerve TypeProd}
    {T : (IntervalOp.{0} (Set.Icc (-1 : ℝ) 1)).1 ⟶ nerve TypeProd}
    (h : IsModulePair TypeProd.proj B T) :
    IsModulePair TypeProd.proj (B ≫ nerveMap famSequences) (T ≫ nerveMap famSequences) :=
  ⟨isAlgebra_comp h.1, isAlgebra_comp h.2.1, h.2.2.imp fun _ hφ => comp_sequences hφ⟩

variable {s : Bool}

/-- The surfaces as families with one member. -/
abbrev singleFam (s : Bool) : Surface.{0} s ⥤
    OperadicNerve.Fam (Surface.forget.{0} s) (Surface.continuous_comp.{0} s) :=
  OperadicNerve.Fam.single fun _ _ f => Surface.Hom.injective f

/-- The cocone of the preimages, at the disc-like subsets with both end points, comes from the
cocone in the category of surfaces. -/
theorem nerveCocone_preimages (M : Surface.{0} s) (f : C(M, ℝ))
    (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) : nerveMap Disc.containsEnds.{0}.ι ▷ Δ[1] ≫
      nerveCocone (Mfld2Op.preimage.cocone M f hf) =
        nerveCocone (preimagesCocone M f hf) ≫ nerveMap (singleFam s) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨U, t⟩ ↦ ?_
  let τ := fun i ↦ (stdSimplex.objEquiv t).toOrderHom i
  let P := transformationFunctor (Mfld2Op.preimage.cocone M f hf).ι
  let Q := transformationFunctor (preimagesCocone M f hf).ι
  have hobj : ∀ (V : Ends) j, P.obj (j, V.obj) = (singleFam s).obj (Q.obj (j, V)) := fun V j ↦ by
    fin_cases j <;> rfl
  have hmap : ∀ {V V' : Ends} (g : V ⟶ V') {j j'} (hj : j ⟶ j'),
      P.map ((hj, g.hom) : (j, V.obj) ⟶ (j', V'.obj)) ≍
        (singleFam s).map (Q.map ((hj, g) : (j, V) ⟶ (j', V'))) := by
    intro V V' g j j' hj
    fin_cases j <;> fin_cases j'
    · refine heq_of_eq ((Category.id_comp _).trans (Eq.trans ?_
        (congrArg (singleFam s).map (Category.id_comp ((preimages M f hf).map g)).symm)))
      refine Subtype.ext (funext fun i ↦ ?_)
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      exact M.preimageComponent_of_eq_some f hf ((Disc.single _).map g.hom)
        (i := (0 : Fin 1)) (j := (0 : Fin 1)) rfl
    · refine heq_of_eq ((Category.comp_id ((Mfld2Op.preimage.cocone M f hf).ι.app V.obj)).trans
        (Eq.trans ?_ (congrArg (singleFam s).map
          (Category.comp_id ((preimagesCocone M f hf).ι.app V)).symm)))
      refine Subtype.ext (funext fun i ↦ ?_)
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom hj) (by decide)
    · refine heq_of_eq ((Category.id_comp (𝟙 (Mfld2Op.preimage.cocone M f hf).pt)).trans
        (Eq.trans ?_ (congrArg (singleFam s).map
          (Category.id_comp (𝟙 (preimagesCocone M f hf).pt)).symm)))
      exact ((singleFam s).map_id _).symm
  exact CategoryTheory.Functor.hext (fun i ↦ hobj (U.obj i) (τ i)) fun i i' φ ↦
    hmap (U.map φ) (homOfLE ((stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom φ)))

variable (A : Type) [AddCommMonoid A]

/-- On single surfaces the functor of a commutative monoid gives the chains. -/
theorem ofNerve_comp_ofMonoid (s : Bool) : nerveMap (singleFam s) ≫ Mfld2Op.ofNerve s ≫
    Mfld2Op.ofMonoid s A =
      nerveMap ((Surface.planeComponents s ⋙ finsuppFunctor A) ⋙ TypeProd.single) := by
  have h₁ : singleFam s ⋙ OperadicNerve.Fam.typeFunctor (U := Surface.forget.{0} s)
      (hC := Surface.continuous_comp.{0} s) (Surface.planeComponents s) =
        Surface.planeComponents s ⋙ TypeFam.single :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun M N g => heq_of_eq (TypeFam.hom_ext rfl rfl)
  have h₂ : nerveMap (singleFam s) ≫ Mfld2Op.ofNerve s ≫
      OperadicNerve.toNerve (isConstantOnEdges_planeComponents s) =
        nerveMap (Surface.planeComponents s ⋙ TypeFam.single) := by
    rw [← h₁]
    ext d x
    exact CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_planeComponents s)
      d.unop.len _
  have h₃ : TypeFam.single ⋙ TypeProd.free A = finsuppFunctor A ⋙ TypeProd.single :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g =>
      heq_of_eq (TypeProd.free_map_single_map A g)
  refine (congrArg (· ≫ nerveMap (TypeProd.free A)) h₂).trans ?_
  change nerveMap ((Surface.planeComponents s ⋙ TypeFam.single) ⋙ TypeProd.free A) = _
  rw [Functor.assoc, h₃]
  rfl

/-- The functor on surfaces of the sequences of chains. -/
def sequencesOf (s : Bool) : (Mfld2Op.{0} s).1 ⟶ nerve TypeProd :=
  Mfld2Op.ofMonoid s A ≫ nerveMap famSequences

/-- The sequences of chains of a surface. -/
abbrev values (s : Bool) : Surface.{0} s ⥤ Type :=
  (Surface.planeComponents s ⋙ finsuppFunctor A) ⋙ sequences

/-- On single surfaces the functor gives the sequences of chains. -/
theorem ofNerve_comp_sequencesOf (s : Bool) : nerveMap (singleFam s) ≫ Mfld2Op.ofNerve s ≫
    sequencesOf A s = nerveMap (values A s ⋙ TypeProd.single) := by
  rw [sequencesOf, ← Category.assoc (Mfld2Op.ofNerve s), ← Category.assoc,
    ofNerve_comp_ofMonoid]
  rfl

variable {A}

/-- The cocone of the preimages is a colimit cocone for the functor when it is one in sets. -/
theorem isColimitCocone_sequencesOf {M : Surface.{0} s} {f : C(M, ℝ)}
    {hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1}
    (hc : Nonempty (Limits.IsColimit ((values A s).mapCocone (preimagesCocone M f hf))))
    {h : nerve (Disc.{0} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying TypeProd.proj : SSet.{1})}
    {x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌}
    (hh : h ≫ (underlying TypeProd.proj).ι =
      (Mfld2Op.preimage M (Set.Icc (-1) 1) f hf).2.1 ≫ sequencesOf A s)
    (hx : ι₁ ≫ h = SSet.const x) :
    IsColimitCocone (nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ h) x := by
  have key : nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ h =
      nerveCocone ((values A s).mapCocone (preimagesCocone M f hf)) ≫
        TypeProd.underlyingIso.hom := by
    refine (cancel_mono (underlying TypeProd.proj).ι).1 ?_
    rw [Category.assoc, hh, Category.assoc, TypeProd.underlyingIso_hom_ι,
      nerveCocone_comp_nerveMap]
    refine (congrArg (· ≫ Mfld2Op.ofNerve s ≫ sequencesOf A s)
      (nerveCocone_preimages M f hf)).trans ?_
    rw [Category.assoc, ofNerve_comp_sequencesOf, nerveCocone_comp_nerveMap]
    rfl
  have hx' : x = TypeProd.underlyingIso.hom.app (op ⦋0⦌)
      (nerveEquiv.symm ((values A s).obj M)) := by
    let k : (nerve Ends) _⦋0⦌ := nerveEquiv.symm (ends (gap 0 0 (by norm_num) le_rfl (by norm_num))
      (.inl ⟨le_rfl, by norm_num⟩) (.inr ⟨by norm_num, le_rfl⟩))
    have h₁ : (const x : nerve Ends ⟶ _) = const (nerveEquiv.symm ((values A s).obj M)) ≫
        TypeProd.underlyingIso.hom := by
      refine Eq.trans ?_ ((congrArg (ι₁ ≫ ·) key).trans (ι₁_nerveCocone_assoc _ _))
      rw [ι₁_comp_assoc, hx, comp_const]
    exact ((InfinityCat.const_app_vertex x k).symm.trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) k) h₁)).trans ((congrArg (fun φ => φ.app (op ⦋0⦌) k)
        (const_comp _ _)).trans (InfinityCat.const_app_vertex _ k))
  rw [key, hx']
  exact ((isColimitCocone_nerveCocone_iff _).2 hc).comp_iso TypeProd.underlyingIso

variable (A) in
/-- The functor of a commutative monoid at an inclusion of preimages pushes chains. -/
theorem app_inclEdge (M : Surface.{0} s) (f : C(M, ℝ)) (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1)
    {U U' : DiscSet} (h : U.1 ⊆ U'.1) :
    ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf).1.1 ≫ Mfld2Op.ofMonoid s A).app (op ⦋1⦌)
        (inclEdge.{0} U.2 U'.2 h).edge =
      ComposableArrows.mk₁ (TypeProd.single.map
        ((Surface.planeComponents s ⋙ finsuppFunctor A).map (incl (M := M) (hf := hf) h))) := by
  let g : Fam.single.{0} U.2 ⟶ Fam.single U'.2 :=
    Fam.homMk some (Fam.isAdmissible_some_single U.2 U'.2 h)
  have h₁ : (Mfld2Op.preimage.functor M f hf).map g =
      (singleFam s).map (incl (M := M) (hf := hf) h) := Subtype.ext (funext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    exact M.preimageComponent_of_eq_some f hf g (i := (0 : Fin 1)) (j := (0 : Fin 1)) rfl)
  have h₂ : (nerveMap (Mfld2Op.preimage.functor M f hf)).app (op ⦋1⦌)
      (inclEdge.{0} U.2 U'.2 h).edge = (nerveMap (singleFam s)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (incl (M := M) (hf := hf) h)) :=
    (nerveMap_app_mk₁ _ _).trans ((congrArg ComposableArrows.mk₁ h₁).trans
      (nerveMap_app_mk₁ _ _).symm)
  exact (congrArg ((Mfld2Op.ofNerve s ≫ Mfld2Op.ofMonoid s A).app (op ⦋1⦌)) h₂).trans
    ((congrArg (fun φ : nerve (Surface.{0} s) ⟶ nerve TypeProd => φ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (incl (M := M) (hf := hf) h))) (ofNerve_comp_ofMonoid A s)).trans
        (nerveMap_app_mk₁ _ _))

/-- When the values on the preimages are locally constant, chains are pushed bijectively along the
inclusions that are isotopy equivalences. -/
theorem bijective_push_incl {M : Surface.{0} s} {f : C(M, ℝ)} {hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1}
    (hT : IsAlgebra (Set.Icc (-1 : ℝ) 1) TypeProd.proj
      ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf).1.1 ≫ Mfld2Op.ofMonoid s A))
    {U U' : DiscSet} (h : IsIsotopyEquivalence (Set.Icc (-1) 1) U.1 U'.1) :
    Function.Bijective (push A (incl (M := M) (hf := hf) h.subset)) := by
  let φ := TypeProd.single.map ((Surface.planeComponents s ⋙ finsuppFunctor A).map
    (incl (M := M) (hf := hf) h.subset))
  have h₁ : IsIso φ := isIso_of_isInvertibleEdge_edgeMk φ (by
    refine isInvertibleEdge_of_edge_eq ?_ (hT.2.2 _ _ h)
    exact app_inclEdge A M f hf h.subset)
  have h₂ := (isIso_iff_bijective (FurtherTheory.SetCentres.total.map φ)).1 inferInstance
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · exact congrFun (h₂.1 (a₁ := fun _ => x) (a₂ := fun _ => y) (funext fun _ => hxy)) (0 : Fin 1)
  · obtain ⟨x, hx⟩ := h₂.2 fun _ => y
    exact ⟨x (0 : Fin 1), congrFun hx (0 : Fin 1)⟩

/-- The intervals at the lower end are isotopic. -/
theorem isIsotopyEquivalence_Ico {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IsIsotopyEquivalence (Set.Icc (-1 : ℝ) 1) (Set.Ico (-1) a) (Set.Ico (-1) b) :=
  IntervalAlgebra.isIsotopyEquivalence_of_colour (isBasic_Ico ha (hab.trans hb))
    (isBasic_Ico (ha.trans_le hab) hb) (Set.Ico_subset_Ico_right hab)
    (((IntervalAlgebra.colour_eq_L_iff (I := Set.Ico (-1) a)).2
      ⟨-1, ⟨le_rfl, ha⟩, isLeast_Icc (by norm_num)⟩).trans
        ((IntervalAlgebra.colour_eq_L_iff (I := Set.Ico (-1) b)).2
          ⟨-1, ⟨le_rfl, ha.trans_le hab⟩, isLeast_Icc (by norm_num)⟩).symm)

/-- The intervals at the upper end are isotopic. -/
theorem isIsotopyEquivalence_Ioc {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    IsIsotopyEquivalence (Set.Icc (-1 : ℝ) 1) (Set.Ioc b 1) (Set.Ioc a 1) :=
  IntervalAlgebra.isIsotopyEquivalence_of_colour (isBasic_Ioc (ha.trans hab) hb)
    (isBasic_Ioc ha (hab.trans_lt hb)) (Set.Ioc_subset_Ioc_left hab)
    (((IntervalAlgebra.colour_eq_R_iff (isBasic_Ioc (ha.trans hab) hb)).2
      ⟨1, ⟨hb, le_rfl⟩, isGreatest_Icc (by norm_num)⟩).trans
        ((IntervalAlgebra.colour_eq_R_iff (isBasic_Ioc ha (hab.trans_lt hb))).2
          ⟨1, ⟨hab.trans_lt hb, le_rfl⟩, isGreatest_Icc (by norm_num)⟩).symm)

/-- The sequences of chains are an algebra on the disks and invert the embeddings of the plane in
contractible surfaces when the chains do. -/
theorem hasDiskValues_sequencesOf {B : (Disk2Op.{0} s false : SSet.{1}) ⟶ nerve TypeProd}
    (h : Bridge.HasDiskValues s TypeProd.proj B (Mfld2Op.ofMonoid s A)) :
    Bridge.HasDiskValues s TypeProd.proj ((Disk2Op.{0} s false).ι ≫ sequencesOf A s)
      (sequencesOf A s) :=
  ⟨areNaturallyEquivalentOver_self _ _, fun U hU => (h.2 U hU).imp id fun h' e he =>
    comp_sequences (h' e he)⟩

/-- The sequences of chains on the slices of a product are an algebra that does not depend on the
coordinates when the chains are. -/
theorem hasProductAlgebras_sequencesOf
    (h : Bridge.HasProductAlgebras s TypeProd.proj (Mfld2Op.ofMonoid s A)) :
    Bridge.HasProductAlgebras s TypeProd.proj (sequencesOf A s) :=
  fun M Y _ hY k => (h M Y hY k).imp isAlgebra_comp fun h' k' hk => comp_sequences (h' k' hk)

/-- Over the vertex `0` the image of the cocone of the preimages is the algebra of the preimages. -/
theorem ι₀_preimage_comp {V : SSet.{1}} (G : (Mfld2Op.{0} s).1 ⟶ V) (M : Surface.{0} s)
    {J : Set ℝ} (f : C(M, ℝ)) (hf : ∀ x, f x ∈ J) :
    ι₀ ≫ (Mfld2Op.preimage M J f hf).2.1 ≫ G =
      nerveMap (Disc.single J) ≫ (Mfld2Op.preimage M J f hf).1.1 ≫ G :=
  (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ G)
    (Mfld2Op.preimage.ι₀_cocone M f hf))).trans (Category.assoc _ _ _))

/-- **Excision for sequences of chains.**  For an abelian group, the sequences of chains take the
collar-gluings to relative tensor products when the chains do. -/
theorem hasCollarExcision_sequencesOf {A : Type} [AddCommGroup A]
    (h : Bridge.HasCollarExcision s TypeProd.proj (Mfld2Op.ofMonoid s A))
    (hG : IsSymMonFunctor (Mfld2Op.{0} s).2 TypeProd.proj (sequencesOf A s)) :
    Bridge.HasCollarExcision s TypeProd.proj (sequencesOf A s) := by
  intro M f hf Y _ g hg
  obtain ⟨h₁, -⟩ := h M f hf Y g hg
  have hpair := isModulePair_comp h₁
  have hcol := nonempty_isColimit (M := M) (f := f) (hf := hf.1) (A := A) (fun ha hab hb =>
    (bijective_push_incl h₁.2.1 (isIsotopyEquivalence_Ico ha hab hb)).2) (fun ha hab hb =>
      (bijective_push_incl h₁.2.1 (isIsotopyEquivalence_Ioc ha hab hb)).2) sequences
  refine ⟨hpair, Bridge.isRelativeTensorProduct_preimage hG M f hf.1 _ hpair fun c x hc hx =>
    Bridge.exists_bar_of_isColimitCocone hpair.2.1 ?_ hx (isColimitCocone_sequencesOf hcol hc hx)⟩
  rw [hc]
  exact ι₀_preimage_comp _ M f hf.1

end Checks.SequenceValues
