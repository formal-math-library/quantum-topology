/-
Forgetting the tags is left adjoint to the untagged unions, over pointed finite sets.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedNerve
import Canon.ChainFactorization.DefectTriple.Proofs.FunTensorDetection
import Canon.ChainFactorization.DefectTriple.Proofs.MarkedConservative
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.Monadicity.FamilyCalculus
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# The adjunction of forgetting tags

Forgetting the tags is left adjoint, over finite pointed sets, to the inclusion of the untagged
unions, with identity counit.  So restriction along forgetting the tags has at every functor on
tagged unions a universal arrow, at its restriction to the untagged ones.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.5.

## Main results

* `FieldTheoryResults.DefectTriple.exists_adjunction_forgetTags`
* `FieldTheoryResults.DefectTriple.exists_isUniversalArrow_forgetTags`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat InfinityCat.OperadicNerve ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A transformation by identities between equal functors is constant. -/
theorem transformation_eq_fst_of_eq {A B : Type u} [Category.{v} A] [SimplicialCategory A]
    [Category.{v} B] [SimplicialCategory B] {F₀ F₁ : EnrichedFunctor SSet.{v} A B} (e : F₀ = F₁)
    (θ : ∀ X : A, F₀.obj X ⟶ F₁.obj X) (h : CoherentNerve.IsNatural θ)
    (hθ : ∀ X, θ X = eqToHom (congrArg (fun G : EnrichedFunctor SSet.{v} A B => G.obj X) e)) :
    CoherentNerve.transformation θ h = fst _ _ ≫ CoherentNerve.mapOfEnriched F₀ := by
  subst e
  exact CoherentNerve.transformation_eq_fst_of_eq_id _ _ _ (funext hθ)

/-- An adjunction over finite pointed sets between symmetric monoidal functors gives universal
arrows to restriction of symmetric monoidal functors along the left adjoint. -/
theorem exists_isUniversalArrow_of_isOver {M N : SSet.QCat.{u}} {m : M.obj ⟶ NFin.{u}}
    {m' : N.obj ⟶ NFin.{u}} {V : SSet.{u}} {q : V ⟶ NFin.{u}} [InnerFibration q] {F : M ⟶ N}
    {G : N ⟶ M} {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver m m')
    (hF : IsSymMonFunctor m m' F.hom) (hG : IsSymMonFunctor m' m G.hom)
    {r : (FunTensor m' q : SSet.{u}) ⟶ (FunTensor m q : SSet.{u})}
    (hr : r ≫ (FunTensor m q).ι = (FunTensor m' q).ι ≫ (MonoidalClosed.pre F.hom).app V)
    (x : (FunTensor m q : SSet.{u}) _⦋0⦌) :
    ∃ (y : (FunTensor m' q : SSet.{u}) _⦋0⦌) (e : Edge x (r.app _ y)),
      (homVertexEquiv _ V).symm y.1 = G.hom ≫ (homVertexEquiv _ V).symm x.1 ∧
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge ≫ (FunTensor m q).ι) =
          adj.unit ≫ (homVertexEquiv _ V).symm x.1 ∧
        IsUniversalArrow r e := by
  have hF' : ∀ H, H ≫ q = m' → IsSymMonFunctor m' q H → IsSymMonFunctor m q (F.hom ≫ H) :=
    fun H _ h => ⟨(Category.assoc _ _ _).trans ((congrArg (F.hom ≫ ·) h.1).trans hF.1),
      fun a ha => h.2 _ (hF.2 a ha)⟩
  have hG' : ∀ H, H ≫ q = m → IsSymMonFunctor m q H → IsSymMonFunctor m' q (G.hom ≫ H) :=
    fun H _ h => ⟨(Category.assoc _ _ _).trans ((congrArg (G.hom ≫ ·) h.1).trans hG.1),
      fun a ha => h.2 _ (hG.2 a ha)⟩
  obtain rfl : r = sectionsPrecomposition (π := q) (P := IsSymMonFunctor m q)
      (Q := IsSymMonFunctor m' q) hadj.1 hF' :=
    (cancel_mono (FunTensor m q).ι).1 (hr.trans rfl)
  obtain ⟨e, he, hu⟩ := Adjunction.IsOver.exists_isUniversalArrow_restriction (π := q)
    (P := IsSymMonFunctor m q) (Q := IsSymMonFunctor m' q) hadj hF' hG' x
  exact ⟨_, e, rfl, hu, he⟩

variable (d n : ℕ)

/-- Families of tagged unions. -/
abbrev TaggedFam : Type 1 :=
  Fam (TaggedCubes.points d n) TaggedCubes.continuous_comp

/-- Forgetting the tags, as a simplicial functor on families. -/
abbrev forgetEnriched : EnrichedFunctor SSet.{0} (TaggedFam d n) (MarkedFam d n) :=
  familyEnrichedFunctor TaggedCubes.keepsDisjoint_forget TaggedCubes.continuous_forget_map

/-- Untagged unions, as a simplicial functor on families. -/
abbrev untaggedEnriched : EnrichedFunctor SSet.{0} (MarkedFam d n) (TaggedFam d n) :=
  familyEnrichedFunctor TaggedCubes.keepsDisjoint_untagged TaggedCubes.continuous_untagged_map

/-- Untagged unions with their tags forgotten are the given unions. -/
theorem untaggedEnriched_comp_forgetEnriched :
    (untaggedEnriched d n).comp SSet (forgetEnriched d n) = EnrichedFunctor.id SSet _ := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
  refine (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map ?_).trans
    (TopCat.toSSet.map_id _))
  ext F
  refine Subtype.ext (funext fun k => ?_)
  show componentMap (TaggedCubes.forget d n) (componentMap (TaggedCubes.untagged d n) (F.1 k)) =
    F.1 k
  rcases F.1 k with c | ⟨l, f⟩ <;> rfl

variable {d n}

/-- A union inside the same union without its tags. -/
def toUntagged (a : TaggedCubes d n) :
    a ⟶ (TaggedCubes.untagged d n).obj ((TaggedCubes.forget d n).obj a) :=
  (TaggedCubes.untaggedHomEquiv a a.toMarked).symm (𝟙 _)

/-- Inclusion in the untagged union is natural. -/
theorem toUntagged_naturality {a b : TaggedCubes d n} (f : a ⟶ b) :
    toUntagged a ≫ (TaggedCubes.untagged d n).map ((TaggedCubes.forget d n).map f) =
      f ≫ toUntagged b :=
  Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- A family inside the same family without its tags. -/
def familyToUntagged (X : TaggedFam d n) :
    X ⟶ (untaggedEnriched d n).obj ((forgetEnriched d n).obj X) :=
  ⟨fun i => Sum.inr ⟨i, toUntagged (X.2 i)⟩, fun i j f hf => by
    obtain ⟨rfl, hf⟩ := Sigma.mk.inj (Sum.inr.inj hf)
    obtain rfl := eq_of_heq hf
    exact fun x y hxy => hxy, fun i i' j f f' hne hf hf' =>
    absurd ((congrArg Sigma.fst (Sum.inr.inj hf)).trans
      (congrArg Sigma.fst (Sum.inr.inj hf')).symm) hne⟩

/-- The inclusion of families in untagged families is natural on morphisms. -/
theorem familyToUntagged_naturality {X Y : TaggedFam d n} (F : X ⟶ Y) :
    familyToUntagged X ≫ (familyFunctor TaggedCubes.keepsDisjoint_untagged).map
        ((familyFunctor (hC' := MarkedCubes.continuous_comp)
          TaggedCubes.keepsDisjoint_forget).map F) =
      F ≫ familyToUntagged Y := by
  refine Subtype.ext (funext fun i => ?_)
  show Fam.compComponent ((familyToUntagged X).1 i) _ = Fam.compComponent _ _
  rcases hF : F.1 i with c | ⟨j, f⟩
  · refine (Fam.compComponent_inr_of_eq_inl _ (c := c) ?_).trans rfl
    show componentMap _ (componentMap _ (F.1 i)) = _
    rw [hF]
    rfl
  · refine (Fam.compComponent_inr_of_eq_inr _
      (g := (TaggedCubes.untagged d n).map ((TaggedCubes.forget d n).map f)) ?_).trans ?_
    · show componentMap _ (componentMap _ (F.1 i)) = _
      rw [hF]
      rfl
    · refine Eq.trans ?_ (Fam.compComponent_inr_of_eq_inr _ (g := toUntagged (Y.2 j)) rfl).symm
      exact congrArg Sum.inr (congrArg (Sigma.mk j) (toUntagged_naturality f))

/-- The inclusion of families in untagged families is natural on simplices. -/
theorem isNatural_familyToUntagged :
    CoherentNerve.IsNatural (F₀ := EnrichedFunctor.id SSet.{0} (TaggedFam d n))
      (F₁ := (forgetEnriched d n).comp SSet (untaggedEnriched d n)) familyToUntagged := by
  intro X Y e x
  refine Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)
  refine (Fam.simplexMap_sComp _ _ t).trans (Eq.trans ?_ (Fam.simplexMap_sComp _ _ t).symm)
  refine (congrArg (fun a => a ≫ _) (Fam.simplexMap_constSimplex _ e t)).trans (Eq.trans ?_
    (congrArg (fun a => _ ≫ a) (Fam.simplexMap_constSimplex _ e t)).symm)
  exact familyToUntagged_naturality (Fam.simplexMap x t)

/-- A transformation with components over identities lies over the pointed finite sets. -/
theorem transformation_comp_proj_of_index {C C' : Type 1} [Category.{0} C] [Category.{0} C']
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
    {U : C ⥤ Type} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
    {U' : C' ⥤ Type} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
    {F₀ F₁ : EnrichedFunctor SSet.{0} (Fam U hC) (Fam U' hC')}
    (η : ∀ X, F₀.obj X ⟶ F₁.obj X) (hη : CoherentNerve.IsNatural η)
    {g : SimplicialNerve (Fam U hC) ⟶ NFin.{1}}
    (h₀ : CoherentNerve.mapOfEnriched F₀ ≫ proj U' hC' = g)
    (h₁ : CoherentNerve.mapOfEnriched F₁ ≫ proj U' hC' = g)
    (hi : ∀ X, (Fam.indexFunctor U' hC').map (η X) ≍ 𝟙 ((Fam.indexFunctor U' hC').obj (F₀.obj X))) :
    CoherentNerve.transformation η hη ≫ proj U' hC' = fst _ _ ≫ g := by
  have : (NFin.{1}).IsStrictSegal := inferInstanceAs (nerve FinPtd.{1}).IsStrictSegal
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CoherentNerve.ι₀_comp_transformation η hη)).trans (h₀.trans (ι₀_fst_assoc _ _).symm))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CoherentNerve.ι₁_comp_transformation η hη)).trans (h₁.trans (ι₁_fst_assoc _ _).symm))
  · refine Eq.trans ?_ ((congrArg (fun φ : SimplicialNerve (Fam U hC) ⟶ NFin.{1} => φ.app _
      ((SimplicialNerve (Fam U hC)).σ 0 x)) h₀.symm).symm)
    refine Eq.trans ?_ (NatTrans.naturality_apply (CoherentNerve.mapOfEnriched F₀ ≫ proj U' hC')
      (SimplexCategory.σ (0 : Fin 1)).op x).symm
    have e : (yonedaEquiv (𝟙 (Δ[1] : SSet.{1}))) = stdSimplex.objMk₁ 1 :=
      stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => by fin_cases i <;> rfl)))
    refine (congrArg (fun t => (proj U' hC').app _ ((CoherentNerve.transformation η hη).app _
      ((SimplicialNerve (Fam U hC)).σ 0 x, t))) e).trans ?_
    refine (congrArg ((proj U' hC').app _) (CoherentNerve.transformation_app_edge η hη x)).trans ?_
    refine (CoherentNerve.toNerveApp_ofNerve_mk₁ _ _).trans ?_
    refine ComposableArrows.ext₁ ?_ ?_ ?_
    · rfl
    · exact congrArg (fun φ : SimplicialNerve (Fam U hC) ⟶ NFin.{1} =>
        ((φ.app (op ⦋0⦌) x) : ComposableArrows FinPtd.{1} 0).obj 0) (h₁.trans h₀.symm)
    · refine eq_of_heq (HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)
      exact (hi _).trans (heq_of_eq
        (((proj U' hC').app (op ⦋0⦌) ((CoherentNerve.mapOfEnriched F₀).app _ x) :
          ComposableArrows FinPtd.{1} 0).map_id 0).symm)

/-- Forgetting the tags turns the inclusions in untagged families into identities. -/
theorem whisker_unit_forgetTags :
    CoherentNerve.transformation (F₀ := EnrichedFunctor.id SSet.{0} (TaggedFam d n))
        (F₁ := (forgetEnriched d n).comp SSet (untaggedEnriched d n)) familyToUntagged
        isNatural_familyToUntagged ≫ CoherentNerve.mapOfEnriched (forgetEnriched d n) =
      fst _ _ ≫ CoherentNerve.mapOfEnriched (forgetEnriched d n) := by
  rw [CoherentNerve.transformation_comp_mapOfEnriched isNatural_familyToUntagged]
  have e : (EnrichedFunctor.id SSet.{0} (TaggedFam d n)).comp SSet (forgetEnriched d n) =
      ((forgetEnriched d n).comp SSet (untaggedEnriched d n)).comp SSet (forgetEnriched d n) := by
    have e₁ : (EnrichedFunctor.id SSet.{0} (TaggedFam d n)).comp SSet (forgetEnriched d n) =
        (forgetEnriched d n).comp SSet (EnrichedFunctor.id SSet _) :=
      EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    have e₂ : (forgetEnriched d n).comp SSet
          ((untaggedEnriched d n).comp SSet (forgetEnriched d n)) =
        ((forgetEnriched d n).comp SSet (untaggedEnriched d n)).comp SSet (forgetEnriched d n) :=
      EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans
        (Category.assoc _ _ _).symm
    exact e₁.trans ((congrArg (fun G => EnrichedFunctor.comp SSet (forgetEnriched d n) G)
      (untaggedEnriched_comp_forgetEnriched d n).symm).trans e₂)
  refine (transformation_eq_fst_of_eq e _ _ fun X => ?_).trans (congrArg (fst _ _ ≫ ·)
    ((CoherentNerve.mapOfEnriched_comp _ _).trans
      ((congrArg (· ≫ _) CoherentNerve.mapOfEnriched_id).trans (Category.id_comp _))))
  refine (underlying_familyEnrichedFunctor_map _ _ _).trans ?_
  exact Subtype.ext (funext fun i => rfl)

/-- Untagged families lie inside themselves by identities. -/
theorem whisker_unit_withoutTags :
    CoherentNerve.mapOfEnriched (untaggedEnriched d n) ▷ Δ[1] ≫
        CoherentNerve.transformation (F₀ := EnrichedFunctor.id SSet.{0} (TaggedFam d n))
          (F₁ := (forgetEnriched d n).comp SSet (untaggedEnriched d n)) familyToUntagged
          isNatural_familyToUntagged =
      fst _ _ ≫ CoherentNerve.mapOfEnriched (untaggedEnriched d n) := by
  rw [CoherentNerve.whiskerRight_comp_transformation isNatural_familyToUntagged]
  have e : (untaggedEnriched d n).comp SSet (EnrichedFunctor.id SSet.{0} (TaggedFam d n)) =
      (untaggedEnriched d n).comp SSet
        ((forgetEnriched d n).comp SSet (untaggedEnriched d n)) := by
    refine Eq.trans ?_ (congrArg (fun G => EnrichedFunctor.comp SSet G (untaggedEnriched d n))
      (untaggedEnriched_comp_forgetEnriched d n).symm)
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine (transformation_eq_fst_of_eq e _ _ fun X => ?_).trans (congrArg (fst _ _ ≫ ·)
    ((CoherentNerve.mapOfEnriched_comp _ _).trans
      ((congrArg (_ ≫ ·) CoherentNerve.mapOfEnriched_id).trans (Category.comp_id _))))
  exact Subtype.ext (funext fun i => rfl)

variable (d n)

/-- The ∞-category of tagged unions, bundled. -/
abbrev taggedQCat : SSet.QCat.{1} :=
  CoherentNerve.qcat (TaggedFam d n)

/-- The ∞-category of marked unions, bundled. -/
abbrev markedQCat : SSet.QCat.{1} :=
  CoherentNerve.qcat (MarkedFam d n)

/-- **Forgetting the tags is left adjoint over finite pointed sets to the untagged unions.** -/
theorem exists_adjunction_forgetTags :
    ∃ adj : InfinityCat.Adjunction (C := taggedQCat d n) (D := markedQCat d n)
        (ObjectProperty.homMk (forgetTags d n)) (ObjectProperty.homMk (withoutTags d n)),
      adj.IsOver (taggedProj d n) (markedDiskOp.proj d n) ∧
        adj.unit ≫ forgetTags d n = fst _ _ ≫ forgetTags d n ∧
        adj.unit = CoherentNerve.transformation (F₀ := EnrichedFunctor.id SSet.{0} (TaggedFam d n))
          (F₁ := (forgetEnriched d n).comp SSet (untaggedEnriched d n)) familyToUntagged
          isNatural_familyToUntagged := by
  have hF : forgetTags d n ≫ markedDiskOp.proj d n = taggedProj d n :=
    operadicNerveMap_comp_proj _ _
  have hG : withoutTags d n ≫ taggedProj d n = markedDiskOp.proj d n :=
    operadicNerveMap_comp_proj _ _
  let u : taggedNerve d n ⊗ Δ[1] ⟶ taggedNerve d n :=
    CoherentNerve.transformation (F₀ := EnrichedFunctor.id SSet.{0} (TaggedFam d n))
      (F₁ := (forgetEnriched d n).comp SSet (untaggedEnriched d n)) familyToUntagged
      isNatural_familyToUntagged
  have hu : u ≫ taggedProj d n = fst _ _ ≫ taggedProj d n :=
    transformation_comp_proj_of_index _ isNatural_familyToUntagged
      ((congrArg (· ≫ taggedProj d n) CoherentNerve.mapOfEnriched_id).trans (Category.id_comp _))
      ((congrArg (· ≫ taggedProj d n) (CoherentNerve.mapOfEnriched_comp _ _)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (CoherentNerve.mapOfEnriched (forgetEnriched d n) ≫ ·) hG).trans hF)))
      fun X => heq_of_eq rfl
  have h₁ : u ≫ forgetTags d n = fst _ _ ≫ forgetTags d n := whisker_unit_forgetTags
  have h₂ : withoutTags d n ▷ Δ[1] ≫ u = fst _ _ ≫ withoutTags d n := whisker_unit_withoutTags
  refine ⟨{ unit := u
            counit := fst _ _
            ι₀_unit := (CoherentNerve.ι₀_comp_transformation _ _).trans
              CoherentNerve.mapOfEnriched_id
            ι₁_unit := (CoherentNerve.ι₁_comp_transformation _ _).trans
              (CoherentNerve.mapOfEnriched_comp _ _)
            ι₀_counit := (ι₀_fst _).trans (withoutTags_forgetTags d n).symm
            ι₁_counit := ι₁_fst _
            left_triangle := ⟨fst _ _ ≫ forgetTags d n, ?_, ?_, ?_⟩
            right_triangle := ⟨fst _ _ ≫ withoutTags d n, ?_, ?_, ?_⟩ },
    ⟨hF, hG, hu, rfl, ⟨fst _ _ ≫ forgetTags d n, ?_, ?_, ?_, ?_⟩,
      ⟨fst _ _ ≫ withoutTags d n, ?_, ?_, ?_, ?_⟩⟩, h₁, rfl⟩
  all_goals first
    | exact (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) hF)
    | exact (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) hG)
    | exact (whiskerLeft_fst_assoc _ _ _).trans h₁.symm
    | exact (whiskerLeft_fst_assoc _ _ _).trans h₂.symm
    | exact (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm

variable {d n}

/-- **Universal arrows to restriction along forgetting the tags.**  Every symmetric monoidal
functor on tagged unions has a universal arrow to restriction along forgetting the tags, at its
restriction to the untagged unions; its value at a family is the value of `x` at the inclusion
in the family without tags. -/
theorem exists_isUniversalArrow_forgetTags {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [InnerFibration q] {r : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
      (FunTensor (taggedProj d n) q : SSet.{1})}
    (hr : r ≫ (FunTensor (taggedProj d n) q).ι = (FunTensor (markedDiskOp.proj d n) q).ι ≫
      (MonoidalClosed.pre (forgetTags d n)).app V)
    (x : (FunTensor (taggedProj d n) q : SSet.{1}) _⦋0⦌) :
    ∃ (y : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) _⦋0⦌) (e : Edge x (r.app _ y)),
      (homVertexEquiv _ V).symm y.1 = withoutTags d n ≫ (homVertexEquiv _ V).symm x.1 ∧
        (∀ X : TaggedFam d n, (valueEdge e (OperadicNerve.vertex X)).edge =
          ((homVertexEquiv _ V).symm x.1).app _ (OperadicNerve.edge (familyToUntagged X))) ∧
        IsUniversalArrow r e := by
  obtain ⟨adj, hadj, -, hu⟩ := exists_adjunction_forgetTags d n
  obtain ⟨y, e, hy, he, hue⟩ := exists_isUniversalArrow_of_isOver hadj
    (isSymMonFunctor_forgetTags d n) (isSymMonFunctor_withoutTags d n) hr x
  refine ⟨y, e, hy, fun X => ?_, hue⟩
  have h := congrArg (fun φ : taggedNerve d n ⊗ Δ[1] ⟶ V =>
    φ.app _ ((taggedNerve d n).σ 0 (OperadicNerve.vertex X), stdSimplex.objMk₁ 1)) he
  rw [hu] at h
  refine Eq.trans ?_ (h.trans (congrArg (((homVertexEquiv _ V).symm x.1).app _)
    (CoherentNerve.transformation_app_edge _ _ _)))
  rw [MonoidalClosed.uncurry_natural_left]
  exact congrArg (fun z => (evalFun (taggedProj d n) q).app _
    ((taggedNerve d n).σ 0 (OperadicNerve.vertex X), z)) ((yonedaEquiv_symm_app_id e.edge).symm.trans
      (congrArg (fun t => (SSet.yonedaEquiv.symm e.edge).app _ t)
        (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i => by fin_cases i <;> rfl))))))

end FieldTheoryResults.DefectTriple

end
