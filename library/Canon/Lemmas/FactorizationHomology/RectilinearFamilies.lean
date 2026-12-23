import Canon.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.FramedOperadFibre
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# The rectilinear part as a homotopy coherent nerve

The families of unions of cubes with the rectilinear morphisms form a topological category, and
the families of unions of cubes in `FrOp n` are its homotopy coherent nerve.  So a morphism
that is strictly coCartesian in this category gives a coCartesian edge of the families of
unions of cubes.

## Main definitions and results

* `FactorizationHomology.RectFam`: the topological category.
* `FactorizationHomology.RectFam.nerveIso`: its nerve is `cubeFamilies n`.
* `FactorizationHomology.RectFam.isCoCartesianEdge_of_isStrictlyCoCartesian`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite Topology MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- Rectilinear morphisms of families compose. -/
theorem FrFam.Hom.IsRectilinear.comp {X Y Z : FrFam.{w} n} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : FrFam.Hom.IsRectilinear f) (hg : FrFam.Hom.IsRectilinear g) :
    FrFam.Hom.IsRectilinear (f ≫ g) := fun i => by
  have h1 := hf i
  rw [FrFam.comp_val]
  rcases hi : f.1 i with u | ⟨j, e⟩
  · rw [FrFam.Slot.comp_inl]
    exact trivial
  · rw [hi] at h1
    have h2 := hg j
    rcases hj : g.1 j with u | ⟨m, e'⟩
    · rw [FrFam.Slot.comp_inr_inl g.1 j e hj]
      exact trivial
    · rw [hj] at h2
      rw [FrFam.Slot.comp_inr_inr g.1 j e hj]
      exact (EmbClass.rect n).comp_mem h1 h2

/-- The families whose identity is rectilinear: the families of unions of cubes. -/
def RectFam (n : ℕ) : Type w := {X : FrFam.{w} n // FrFam.Hom.IsRectilinear (𝟙 X)}

namespace RectFam

instance instCategory : Category.{0} (RectFam.{w} n) where
  Hom a b := {f : a.1 ⟶ b.1 // FrFam.Hom.IsRectilinear f}
  id a := ⟨𝟙 a.1, a.2⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

instance instTopologicalSpaceHom (a b : RectFam.{w} n) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace {f : a.1 ⟶ b.1 // FrFam.Hom.IsRectilinear f})

theorem continuous_comp (a b c : RectFam.{w} n) :
    Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  Continuous.subtype_mk ((FrFam.continuous_comp _ _ _).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _

instance instEnrichedOrdinaryCategory : EnrichedOrdinaryCategory TopCat.{0} (RectFam.{w} n) where
  Hom a b := TopCat.of (a ⟶ b)
  id a := TopCat.ofHom ⟨fun _ => 𝟙 a, continuous_const⟩
  comp a b c := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, continuous_comp a b c⟩
  id_comp a b := by ext f; exact Category.id_comp (f : a ⟶ b)
  comp_id a b := by ext f; exact Category.comp_id (f : a ⟶ b)
  assoc a b c d := by ext f; exact Category.assoc (f.1 : a ⟶ b) f.2.1 f.2.2
  homEquiv {a b} :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun := fun g => g PUnit.unit
      left_inv := fun f => rfl
      right_inv := fun g => by ext; rfl }
  homEquiv_id a := rfl
  homEquiv_comp f g := rfl

instance instSimplicialCategory : SimplicialCategory (RectFam.{w} n) :=
  TransportEnrichment.enrichedOrdinaryCategory (C := RectFam.{w} n) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

theorem homEquiv'_eq {a b : RectFam.{w} n} (f : a ⟶ b) :
    SimplicialCategory.homEquiv' a b f = TopCat.toSSetObj₀Equiv.symm f := by
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change (TopCat.toSSet.map (eHomEquiv TopCat f)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit) = _
  rw [hs]
  rfl

theorem homEquiv'_symm_eq {a b : RectFam.{w} n} (s : (SimplicialCategory.sHom a b) _⦋0⦌) :
    (SimplicialCategory.homEquiv' a b).symm s = TopCat.toSSetObj₀Equiv s :=
  (SimplicialCategory.homEquiv' a b).symm_apply_eq.2
    (by rw [homEquiv'_eq, Equiv.symm_apply_apply])

/-- The functor to pointed finite sets. -/
def index (n : ℕ) : RectFam.{w} n ⥤ FinPtd.{w} where
  obj a := (FrFam.indexFunctor n).obj a.1
  map f := (FrFam.indexFunctor n).map f.1
  map_id a := (FrFam.indexFunctor n).map_id a.1
  map_comp f g := (FrFam.indexFunctor n).map_comp f.1 g.1

theorem isConstantOnEdges_index : CoherentNerve.IsConstantOnEdges (index.{w} n) := by
  intro a b e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact (((FrFam.isLocallyConstant_hom_index a.1 b.1).comp_continuous
    continuous_subtype_val).comp_continuous
      (TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b))
        (op ⦋1⦌) e).continuous).apply_eq_of_preconnectedSpace _ _

/-- The inclusion of the mapping spaces. -/
def homMap (a b : RectFam.{w} n) : TopCat.of (a ⟶ b) ⟶ TopCat.of (a.1 ⟶ b.1) :=
  TopCat.ofHom ⟨fun f => f.1, continuous_subtype_val⟩

theorem mono_homMap (a b : RectFam.{w} n) : Mono (homMap a b) :=
  (TopCat.mono_iff_injective _).2 Subtype.val_injective

/-- The inclusion as a simplicial functor. -/
def functor : EnrichedFunctor SSet.{0} (RectFam.{w} n) (FrFam.{w} n) where
  obj a := a.1
  map a b := TopCat.toSSet.map (homMap a b)
  map_id a := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    rfl
  map_comp a b c := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    rfl

/-- The map of nerves given by the inclusion. -/
def nerveMap : SimplicialNerve (RectFam.{w} n) ⟶ FrOp.{w} n where
  app d := ↾fun S => EnrichedFunctor.comp SSet S functor
  naturality d d' f := by
    ext S
    rfl

theorem nerveMap_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((nerveMap.{w} (n := n)).app d) := by
  rintro ⟨o₁, m₁, _, _⟩ ⟨o₂, m₂, _, _⟩ h
  have ho : o₁ = o₂ := funext fun i =>
    Subtype.ext (congrFun (congrArg EnrichedFunctor.obj h) i)
  subst ho
  have hm : m₁ = m₂ := funext fun i => funext fun j => by
    have := mono_homMap (o₁ i) (o₁ j)
    have h' := congrFun (congrFun (eq_of_heq (EnrichedFunctor.mk.inj h).2) i) j
    exact (cancel_mono (TopCat.toSSet.map (homMap (o₁ i) (o₁ j)))).1 h'
  subst hm
  rfl

theorem nerveMap_app_mem (d : SimplexCategoryᵒᵖ) (T : (SimplicialNerve (RectFam.{w} n)).obj d) :
    nerveMap.app d T ∈ (cubeFamilies.{w} n).obj d := fun i j d' e t =>
  (TopCat.toSSetObjEquiv _ d' ((T.map i j).app d' e) t).2

/-- Every simplex of families of unions of cubes comes from the nerve. -/
theorem exists_nerveMap_app_eq (d : SimplexCategoryᵒᵖ) (S : (FrOp.{w} n).obj d)
    (hS : S ∈ (cubeFamilies.{w} n).obj d) : ∃ T, nerveMap.app d T = S := by
  obtain ⟨o, m, hid, hcomp⟩ := S
  have hobj : ∀ i, FrFam.Hom.IsRectilinear (𝟙 (o i)) := fun i => by
    obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) :=
      ⟨stdSimplex.vertex 0⟩
    have h1 := hS i i _ (SimplicialCategory.homEquiv' i i (𝟙 i)) t
    have h2 : (m i i).app _ (SimplicialCategory.homEquiv' i i (𝟙 i)) =
        SimplicialCategory.homEquiv' (o i) (o i) (𝟙 (o i)) := by
      rw [CoherentNerve.homEquiv'_id, CoherentNerve.homEquiv'_id, ← hid i]
      rfl
    rw [h2, FrFam.simplexMap_homEquiv'] at h1
    exact h1
  let a : ∀ _ : SimplicialThickening (ULift (Fin (d.unop.len + 1))), RectFam.{w} n :=
    fun i => ⟨o i, hobj i⟩
  let E : ∀ (i j : SimplicialThickening (ULift (Fin (d.unop.len + 1)))) (d' : SimplexCategoryᵒᵖ),
      (i ⟶[SSet] j).obj d' → C(stdSimplex ℝ (Fin (d'.unop.len + 1)), TopCat.of (a i ⟶ a j)) :=
    fun i j d' e => ⟨fun t => ⟨FrFam.simplexMap ((m i j).app d' e) t, hS i j d' e t⟩,
      (FrFam.simplexMap ((m i j).app d' e)).continuous.subtype_mk _⟩
  let l : ∀ i j : SimplicialThickening (ULift (Fin (d.unop.len + 1))),
      (i ⟶[SSet] j) ⟶ TopCat.toSSet.obj (TopCat.of (a i ⟶ a j)) := fun i j =>
    { app := fun d' => ↾fun e => (TopCat.toSSetObjEquiv _ d').symm (E i j d' e)
      naturality := fun d' d'' f => by
        ext e
        apply (TopCat.toSSetObjEquiv _ d'').injective
        ext t
        refine Subtype.ext ?_
        change FrFam.simplexMap ((m i j).app d'' ((i ⟶[SSet] j).map f e)) t =
          FrFam.simplexMap ((m i j).app d' e) (stdSimplex.map f.unop t)
        rw [NatTrans.naturality_apply (m i j) f e]
        rfl }
  have hl : ∀ i j, l i j ≫ TopCat.toSSet.map (homMap (a i) (a j)) = m i j := fun i j => by
    ext d' e
    apply (TopCat.toSSetObjEquiv _ d').injective
    ext t
    rfl
  have hmono : ∀ i j, Mono (TopCat.toSSet.map (homMap (a i) (a j))) := fun i j =>
    have := mono_homMap (a i) (a j)
    inferInstance
  refine ⟨⟨a, l, fun i => ?_, fun i j k => ?_⟩, ?_⟩
  · have := hmono i i
    rw [← cancel_mono (TopCat.toSSet.map (homMap (a i) (a i))), Category.assoc, hl, hid]
    exact (functor.map_id (a i)).symm
  · have := hmono i k
    rw [← cancel_mono (TopCat.toSSet.map (homMap (a i) (a k))), Category.assoc, hl, hcomp,
      ← hl i j, ← hl j k, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
    exact congrArg _ (functor.map_comp (a i) (a j) (a k)).symm
  · exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans (hl i j)

/-- The map of nerves with values in the families of unions of cubes. -/
def toCubeFamilies : SimplicialNerve (RectFam.{w} n) ⟶ (cubeFamilies.{w} n : SSet.{w}) :=
  SSet.Subcomplex.lift nerveMap (by
    rintro d _ ⟨T, rfl⟩
    exact nerveMap_app_mem d T)

theorem isIso_toCubeFamilies : IsIso (toCubeFamilies.{w} (n := n)) := by
  have : ∀ d, IsIso ((toCubeFamilies.{w} (n := n)).app d) := fun d =>
    (isIso_iff_bijective _).2 ⟨fun T T' h => nerveMap_app_injective d (congrArg Subtype.val h),
      fun S => (exists_nerveMap_app_eq d S.1 S.2).imp fun T hT => Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

/-- The nerve of the topological category of families of unions of cubes is `cubeFamilies n`. -/
def nerveIso : SimplicialNerve (RectFam.{w} n) ≅ (cubeFamilies.{w} n : SSet.{w}) :=
  @asIso _ _ _ _ toCubeFamilies isIso_toCubeFamilies

/-- The map to the nerve of pointed finite sets. -/
def proj : SimplicialNerve (RectFam.{w} n) ⟶ NFin.{w} where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_index d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_index g.unop S

theorem underlying_functor_map {a b : RectFam.{w} n} (f : a ⟶ b) :
    (CoherentNerve.underlying functor).map f = f.1 := by
  rw [CoherentNerve.underlying_map, homEquiv'_eq]
  exact (FrFam.homEquiv'_symm_eq _).trans rfl

theorem nerveIso_hom_comp_proj :
    nerveIso.hom ≫ cubeFamilies.proj.{w} n = proj.{w} (n := n) := by
  ext d T
  change CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor n) d.unop.len
    (EnrichedFunctor.comp SSet T functor) =
      CoherentNerve.toNerveApp isConstantOnEdges_index d.unop.len T
  unfold CoherentNerve.toNerveApp
  refine congrArg (CoherentNerve.up d.unop.len ⋙ ·)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_)
  exact congrArg (FrFam.indexFunctor n).map
    ((CoherentNerve.underlying_comp_map T functor _).trans (underlying_functor_map _))

theorem nerveMap_app_edge {a b : RectFam.{w} n} (f : a ⟶ b) :
    nerveMap.app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) := by
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  refine congrArg (fun h => CoherentNerve.ofOrderFunctor (C := FrFam.{w} n)
    (CoherentNerve.down.{0} 1 ⋙ ComposableArrows.mk₁ h)) ?_
  refine (CoherentNerve.underlying_comp_map _ _ _).trans ?_
  refine (congrArg (CoherentNerve.underlying functor).map
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)).trans ?_
  exact underlying_functor_map f

/-- A strictly coCartesian morphism of families of unions of cubes gives a coCartesian edge. -/
theorem isCoCartesianEdge_of_isStrictlyCoCartesian {a b : RectFam.{w} n} (f : a ⟶ b)
    (hf : CoherentNerve.IsStrictlyCoCartesian (index.{w} n) f)
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌)) :
    IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, hm⟩ := by
  have : ∀ a b : RectFam.{w} n, KanComplex (SimplicialCategory.sHom a b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have h := CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (index.{w} n) isConstantOnEdges_index
    proj (fun _ _ => rfl) f hf
  have e : nerveIso.hom.app _
      ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (⟨_, hm⟩ : (cubeFamilies.{w} n : SSet.{w}) _⦋1⦌) := Subtype.ext (nerveMap_app_edge f)
  rw [← e]
  refine IsCoCartesianEdge.of_isPullback (p := proj) (t := nerveIso.inv) (g := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨?_⟩) ?_
  · rw [Category.comp_id, ← nerveIso_hom_comp_proj, Iso.inv_hom_id_assoc]
  · rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id]
    exact h

end RectFam

end FactorizationHomology
