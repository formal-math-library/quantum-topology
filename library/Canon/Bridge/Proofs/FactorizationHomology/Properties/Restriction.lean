import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceTerminal
import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Forget
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.BallSide
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Parts
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Singles
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Split
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.SlicePushFinal

/-!
# Numbers of cubes and their families

A section over cubes and families of pieces with colimit cocones on the cubes over every family
inverts the arrow from a number of cubes to the family of these cubes, since the maps from cubes
into both agree up to weak equivalence.  Algebras over the little cubes send projections of numbers
of cubes to coCartesian edges, and are determined by their restriction to the numbers of cubes,
which are the families of single cubes.

## Main definitions

* `FactorizationHomology.CubeCollage.forgetArrow`
* `FactorizationHomology.CubeCollage.toSingleCubes`

## Main results

* `FactorizationHomology.CubeCollage.isEquivalenceEdge_forgetArrow`
* `FactorizationHomology.CubeCollage.isCoCartesianEdge_cubesToFamilies_partProj`
* `FactorizationHomology.CubeCollage.areNaturallyEquivalentOver_cubeFamilies`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u w

noncomputable section

namespace FactorizationHomology.CubeCollage

open Canon Canon.coherentNerve Canon.RelativeExtension

variable {n : ℕ}

/-- The arrow from a number of cubes to the family of these cubes. -/
def forgetArrow (n k : ℕ) : cubesObj n k ⟶ familyObj (cubes n k) :=
  ⟨𝟙 (cubes n k), fun _ h ↦ absurd h (not_isCubes_familyObj _),
    fun h ↦ absurd h (not_isCubes_familyObj _)⟩

/-- Composition with the arrow from cubes to their family is a weak equivalence on the maps from
cubes. -/
theorem isWeakEquivalence_postcompHom_forgetArrow {B : CubeCollage n} (hB : IsCubes B) (k : ℕ) :
    Canon.IsWeakEquivalence (postcompHom B (homVertex (forgetArrow n k))) := by
  have h : postcompHom B (homVertex (forgetArrow n k)) ≫
      TopCat.toSSet.map (homMap B (familyObj (cubes n k))) =
        TopCat.toSSet.map (homMap B (cubesObj n k)) := by
    refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun f ↦ ?_)
    refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun t ↦ ?_)
    show (homAt (compAt f (constAt (homVertex (forgetArrow n k)) L)) t).1 = (homAt f t).1
    rw [homAt_comp, homAt_constAt]
    exact Category.comp_id _
  exact (Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_homMap hB _)).1
    ((congrArg Canon.IsWeakEquivalence h).mpr (isWeakEquivalence_homMap hB _))

/-- A section with colimit cocones on the cubes over every family inverts the arrows from numbers
of cubes to their families. -/
theorem isEquivalenceEdge_forgetArrow {F : SegalGamma ⥤ SSet.{u}}
    {Φ : PartialSection (upMap.{u} (toGamma n).toNerve) F fun {_} _ ↦ True}
    (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (hc : ∀ (X : FrFam.{0} n) (c : SegalGamma)
      (h : vertexObj (upMap.{u} (toGamma n).toNerve) (familyPoint X) ⟶ c),
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u} (toGamma n).toNerve) (P := IsCubesPoint) Φ (familyPoint X) h)
        (vertexValue (upMap.{u} (toGamma n).toNerve) Φ (familyPoint X) h))
    (k : ℕ) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (Φ.toNerveSection.app (m := op ⦋1⦌) (coherentEdge (homVertex (forgetArrow n k))))) := by
  let φ : (point (cubesVertex n k) ⟶[SSet.{0}] point (familyVertex (cubes n k))).obj (op ⦋0⦌) :=
    homVertex (forgetArrow n k)
  have hφ : coherentEdge φ = arrowEdge φ :=
    (Canon.edge_ext (σ := arrowEdge φ) (τ := coherentEdge φ)
      (congrArg Out.obj (dif_neg (show (0 : Fin 2) ≠ 1 by decide)))
      (objAt_pushed_of_last (φ := φ) rfl)
      ((edgeMap_arrowEdge φ).trans (heq_of_eq (Canon.edgeMap_coherentEdge _)).symm)).symm
  have key : ∀ {σ τ : (nerve n).obj (op ⦋1⦌)}, σ = τ →
      (∀ (c : SegalGamma) (g : (baseChain (upMap.{u} (toGamma n).toNerve) (m := op ⦋1⦌)
        ⟨σ⟩).obj (Fin.last 1) ⟶ c), SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
          (Φ.val c (Canon.RelativeExtension.mk _ (m := op ⦋1⦌) ⟨σ⟩ g) trivial))) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.toNerveSection.app (m := op ⦋1⦌) τ)) := by
    rintro σ _ rfl hσ
    exact hσ _ (𝟙 _)
  refine key hφ.symm fun c g ↦ ?_
  have := hF c
  have : SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{0} (CubeCollage n))) :=
    inferInstanceAs (SSet.Quasicategory (nerve n))
  refine isEquivalenceEdge_val_arrowEdge_of_slicePush IsCubes φ Φ g
    (fun g' ↦ isColimitCylinder_sliceCocone_of_prop Φ (isCubes_cubesObj k) g') fun g' _ ↦ ?_
  refine isColimitCylinder_slicePush_of_isWeakEquivalence IsCubes φ (fun z hz ↦ ?_) (hc _ c g')
  exact isWeakEquivalence_postcompHom_forgetArrow hz k

/-- The edge from a vertex of cubes to its family is the edge of the arrow to the family. -/
theorem exists_forgetEdge_eq {v : (nerve n) _⦋0⦌} (hv : IsCubesVertex v) :
    ∃ k, forgetEdge v = coherentEdge (homVertex (forgetArrow n k)) := by
  obtain ⟨k, hk⟩ : ∃ k, point v = cubesObj n k := by
    rcases hp : point v with k | X
    · exact ⟨k, rfl⟩
    · exact absurd (show IsCubes (point v) from hv) (by rw [hp]; exact not_isCubes_familyObj X)
  refine ⟨k, ?_⟩
  obtain rfl : v = cubesVertex n k := vertex_ext hk
  exact Canon.edge_ext rfl rfl (heq_of_eq ((homAt_ext fun _ => Subtype.ext rfl).trans
    (Canon.edgeMap_coherentEdge _).symm))

/-- A section with colimit cocones on the cubes over every family inverts the edges of the
homotopy forgetting the sides at the numbers of cubes. -/
theorem isEquivalenceEdge_forgetEdge {F : SegalGamma ⥤ SSet.{u}}
    {Φ : PartialSection (upMap.{u} (toGamma n).toNerve) F fun {_} _ ↦ True}
    (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (hc : ∀ (X : FrFam.{0} n) (c : SegalGamma)
      (h : vertexObj (upMap.{u} (toGamma n).toNerve) (familyPoint X) ⟶ c),
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u} (toGamma n).toNerve) (P := IsCubesPoint) Φ (familyPoint X) h)
        (vertexValue (upMap.{u} (toGamma n).toNerve) Φ (familyPoint X) h))
    {v : (nerve n) _⦋0⦌} (hv : IsCubesVertex v) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (Φ.toNerveSection.app (m := op ⦋1⦌) (forgetEdge v))) := by
  have key : ∀ {σ τ : (nerve n).obj (op ⦋1⦌)}, σ = τ →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.toNerveSection.app (m := op ⦋1⦌) τ)) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.toNerveSection.app (m := op ⦋1⦌) σ)) := by
    rintro σ _ rfl h
    exact h
  obtain ⟨k, hk⟩ := exists_forgetEdge_eq hv
  exact key hk (isEquivalenceEdge_forgetArrow hF hc k)

end FactorizationHomology.CubeCollage

namespace FactorizationHomology

open InfinityCat

variable {n : ℕ}

/-- An exact rectilinear morphism with a rectilinear section is strictly coCartesian among the
families of unions of cubes. -/
theorem RectFam.isStrictlyCoCartesian_of_isExact_of_section {a b : RectFam.{w} n} (f : a ⟶ b)
    (s : b ⟶ a) (hsf : s ≫ f = 𝟙 b) (hf : FrFam.Hom.IsExact f.1) :
    CoherentNerve.IsStrictlyCoCartesian (RectFam.index.{w} n) f := by
  intro Z β d x hx
  let X := TopCat.toSSetObjEquiv (TopCat.of (a ⟶ Z)) d x
  have hX := (RectFam.over_index_iff _ x).1 hx
  have hsf' : s.1 ≫ f.1 = 𝟙 b.1 := congrArg Subtype.val hsf
  obtain ⟨y', -, hyi, hyc⟩ := hf.exists_comp_eq (fun t => (X t).1)
    (continuous_subtype_val.comp X.continuous) β fun t i => congrFun (hX t) i
  have hy : ∀ t, (s ≫ X t).1 = y' t := fun t => by
    show s.1 ≫ (X t).1 = y' t
    rw [← hyc t, ← Category.assoc, hsf', Category.id_comp]
  let Y : C(stdSimplex ℝ (Fin (d.unop.len + 1)), b ⟶ Z) :=
    ⟨fun t => s ≫ X t, (RectFam.continuous_comp _ _ _).comp
      (continuous_const.prodMk X.continuous)⟩
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (b ⟶ Z)) d).symm Y, ⟨?_, ?_⟩, ?_⟩
  · refine (RectFam.over_index_iff β _).2 fun t => ?_
    rw [Equiv.apply_symm_apply]
    exact (congrArg FrFam.Hom.index (hy t)).trans (hyi t)
  · refine (TopCat.toSSetObjEquiv (TopCat.of (a ⟶ Z)) d).injective (ContinuousMap.ext fun t => ?_)
    rw [RectFam.toSSetObjEquiv_sComp, RectFam.toSSetObjEquiv_constSimplex, Equiv.apply_symm_apply]
    exact Subtype.ext ((congrArg (f.1 ≫ ·) (hy t)).trans (hyc t))
  · rintro y ⟨-, hy2⟩
    refine (TopCat.toSSetObjEquiv (TopCat.of (b ⟶ Z)) d).injective (ContinuousMap.ext fun t => ?_)
    rw [Equiv.apply_symm_apply]
    show _ = s ≫ TopCat.toSSetObjEquiv (TopCat.of (a ⟶ Z)) d x t
    rw [← hy2, RectFam.toSSetObjEquiv_sComp, RectFam.toSSetObjEquiv_constSimplex, ← Category.assoc,
      hsf, Category.id_comp]

namespace CubeCollage

open Canon InfinityCat.Rectification

/-- Forgetting the sides sends the edge of a morphism to that of its morphism of families. -/
theorem upToFrOp_app_upSimplex {A B : CubeCollage n} (f : A ⟶ B) :
    (upToFrOp.{w} n).app (op ⦋1⦌) (upSimplex (coherentEdge (homVertex f))) =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (X₀ := FrFam.of.{w} (family A).piece)
        (X₁ := FrFam.of.{w} (family B).piece) f.1) := by
  refine Canon.edge_ext (C := FrFam.{w} n) rfl rfl (heq_of_eq ?_)
  exact (congrArg (fun v => (TopCat.toSSet.map (liftHomMap _ _)).app _
    ((TopCat.toSSet.map (homMap A B)).app _ v)) (Canon.edgeMap_coherentEdge (homVertex f))).trans
      ((TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ => rfl))

/-- An algebra over the little cubes sends the projections of numbers of cubes to coCartesian
edges. -/
theorem isCoCartesianEdge_cubesToFamilies_partProj {V : SSet.{w}} {q : V ⟶ NFin.{w}}
    {𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V}
    (h𝔸 : IsSymMonFunctor (cubeFamilies.proj n) q 𝔸)
    {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e)
    (x : (cubesPart n : SSet.{0}) _⦋1⦌)
    (hx : x.1 = coherentEdge (homVertex (partProjHom (cubesObj n k) he))) :
    IsCoCartesianEdge q ((cubesToFamilies.{w} n ≫ 𝔸).app (op ⦋1⦌) (upSimplex x)) := by
  refine h𝔸.2 _ ?_
  let K : FrFam.{w} n := FrFam.of fun _ : Fin k => Sum.inl 1
  have hK : FrFam.Hom.IsRectilinear (𝟙 K) :=
    (FactorizationHomology.isRectilinear_id_iff _).2 fun _ => ⟨1, rfl⟩
  have hL : FrFam.Hom.IsRectilinear (𝟙 (FrFam.of.{w} (K.piece ∘ e))) :=
    (FactorizationHomology.isRectilinear_id_iff _).2 fun _ => ⟨1, rfl⟩
  let a : RectFam.{w} n := ⟨K, hK⟩
  let b : RectFam.{w} n := ⟨FrFam.of.{w} (K.piece ∘ e), hL⟩
  let f : a ⟶ b := ⟨FrFam.partProj K he, FrFam.isRectilinear_partProj K he hK⟩
  let s : b ⟶ a := ⟨FrFam.partIncl K he, FrFam.isRectilinear_partIncl K he hK⟩
  have hval : ((cubesToFamilies.{w} n).app (op ⦋1⦌) (upSimplex x)).1 =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) :=
    (congrArg (fun σ => (upToFrOp.{w} n).app (op ⦋1⦌) (upSimplex σ)) hx).trans
      (upToFrOp_app_upSimplex (partProjHom (cubesObj n k) he))
  have hm := hval ▸ ((cubesToFamilies.{w} n).app (op ⦋1⦌) (upSimplex x)).2
  refine (congrArg (IsCoCartesianEdge (cubeFamilies.proj.{w} n)) (Subtype.ext hval :
    (cubesToFamilies.{w} n).app (op ⦋1⦌) (upSimplex x) = ⟨_, hm⟩)).mpr ?_
  exact RectFam.isCoCartesianEdge_of_isStrictlyCoCartesian f
    (RectFam.isStrictlyCoCartesian_of_isExact_of_section f s
      (Subtype.ext (FrFam.partIncl_comp_partProj K he)) (FrFam.isExact_partProj he)) hm

/-- The inclusion of the mapping spaces of numbers of cubes in those of families, in the universe
`w`. -/
theorem mono_homMap_liftHomMap (A B : CubeCollage n) :
    Mono (homMap A B ≫ liftHomMap.{w} (family A) (family B)) :=
  (TopCat.mono_iff_injective _).2 fun _ _ h => Subtype.ext h

/-- The numbers of cubes are families of single cubes. -/
def toSingleCubes (n : ℕ) :
    SSet.uliftFunctor.{w, 0}.obj (cubesPart n : SSet.{0}) ⟶ (singleCubes.{w} n : SSet.{w}) :=
  SSet.Subcomplex.lift (cubesToFamilies.{w} n) (range_le_fullSubcomplex _ fun v i => by
    have hv : IsCubes ((show EnrichedFunctor SSet.{0}
      (SimplicialThickening (ULift.{0} (Fin 1))) (CubeCollage n) from v.down.1).obj ⟨⟨0⟩⟩) :=
      v.down.2 0
    have key : ∀ A : CubeCollage n, IsCubes A → ∀ j, (family A).piece j = Sum.inl 1 := by
      rintro (k | X) hA
      · exact fun _ => rfl
      · exact absurd hA (not_isCubes_familyObj X)
    exact key _ hv i)

theorem toSingleCubes_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((toSingleCubes.{w} n).app d) := by
  rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ h
  have h' : (upToFrOp.{w} n).app d ⟨S₁⟩ = (upToFrOp.{w} n).app d ⟨S₂⟩ :=
    congrArg (fun S => S.1.1) h
  obtain ⟨o₁, m₁, _, _⟩ := S₁
  obtain ⟨o₂, m₂, _, _⟩ := S₂
  have ho : o₁ = o₂ := funext fun i => by
    have e := congrFun (congrArg EnrichedFunctor.obj h') i
    have c₁ : IsCubes (o₁ i) := hS₁ i.as.down
    have c₂ : IsCubes (o₂ i) := hS₂ i.as.down
    rcases ha : o₁ i with k | X
    · rcases hb : o₂ i with l | Y
      · have e' : (FrFam.of.{w} (family (o₁ i)).piece).card =
            (FrFam.of.{w} (family (o₂ i)).piece).card := congrArg FrFam.card e
        rw [ha, hb] at e'
        exact congrArg Sum.inl e'
      · exact absurd c₂ (by rw [hb]; exact not_isCubes_familyObj Y)
    · exact absurd c₁ (by rw [ha]; exact not_isCubes_familyObj X)
  subst ho
  have hm : m₁ = m₂ := funext fun i => funext fun j => by
    have := mono_homMap_liftHomMap.{w} (o₁ i) (o₁ j)
    have e := congrFun (congrFun (eq_of_heq (EnrichedFunctor.mk.inj h').2) i) j
    refine (cancel_mono (TopCat.toSSet.map (homMap (o₁ i) (o₁ j) ≫ liftHomMap.{w} _ _))).1 ?_
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans (e.trans (Category.assoc _ _ _))
  subst hm
  rfl

theorem toSingleCubes_app_surjective (d : SimplexCategoryᵒᵖ) :
    Function.Surjective ((toSingleCubes.{w} n).app d) := by
  rintro ⟨⟨⟨o, m, hid, hcomp⟩, hS⟩, hv⟩
  have ho : ∀ i, ∃ k, o i = FrFam.of.{w} (fun _ : Fin k => Sum.inl 1) := fun i => by
    have h : ∀ j, (o i).piece j = Sum.inl 1 :=
      hv (SimplexCategory.const ⦋0⦌ d.unop i.as.down)
    obtain ⟨⟨⟨k⟩, P⟩, hP⟩ : ∃ X, o i = X := ⟨_, rfl⟩
    rw [hP] at h
    exact ⟨k, hP.trans (congrArg (Sigma.mk (⟨k⟩ : ULift ℕ)) (funext h))⟩
  choose k hk using ho
  obtain rfl : o = fun i => FrFam.of.{w} (fun _ : Fin (k i) => Sum.inl 1) := funext hk
  let a : SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))) → CubeCollage n :=
    fun i => cubesObj n (k i)
  let l : ∀ i j : SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))),
      (i ⟶[SSet] j) ⟶ TopCat.toSSet.obj (TopCat.of (a i ⟶ a j)) := fun i j =>
    { app := fun d' => ↾fun e => (TopCat.toSSetObjEquiv _ d').symm
        ⟨fun t => ⟨FrFam.simplexMap ((m i j).app d' e) t, fun _ _ => hS i j d' e t, fun _ => rfl⟩,
          (FrFam.simplexMap ((m i j).app d' e)).continuous.subtype_mk _⟩
      naturality := fun d' d'' f => by
        ext e
        apply (TopCat.toSSetObjEquiv _ d'').injective
        ext t
        refine Subtype.ext ?_
        change FrFam.simplexMap ((m i j).app d'' ((i ⟶[SSet] j).map f e)) t =
          FrFam.simplexMap ((m i j).app d' e) (stdSimplex.map f.unop t)
        rw [NatTrans.naturality_apply (m i j) f e]
        rfl }
  let T : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))))
      (CubeCollage n) :=
    { obj := a
      map := l
      map_id := fun i => by
        ext d' u
        refine (TopCat.toSSetObjEquiv (TopCat.of (a i ⟶ a i)) d').injective
          (ContinuousMap.ext fun t => Subtype.ext ?_)
        exact congrArg (fun e => (TopCat.toSSetObjEquiv _ d') e t)
          (congrArg (fun φ => φ.app d' u) (hid i))
      map_comp := fun i j l' => by
        ext d' u
        refine (TopCat.toSSetObjEquiv (TopCat.of (a i ⟶ a l')) d').injective
          (ContinuousMap.ext fun t => Subtype.ext ?_)
        refine (congrArg (fun e => (TopCat.toSSetObjEquiv _ d') e t)
          (congrArg (fun φ => φ.app d' u) (hcomp i j l'))).trans ?_
        exact (FrFam.simplexMap_sComp _ _ t).trans
          (congrArg Subtype.val (homAt_comp (X := a i) (Y := a j) (Z := a l')
            ((l i j).app d' u.1) ((l j l').app d' u.2) t)).symm }
  refine ⟨⟨T, fun i => isCubes_cubesObj _⟩, Subtype.ext (Subtype.ext ?_)⟩
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans (by
    ext d' e
    apply (TopCat.toSSetObjEquiv _ d').injective
    ext t
    rfl)

theorem isIso_toSingleCubes : IsIso (toSingleCubes.{w} n) := by
  have : ∀ d, IsIso ((toSingleCubes.{w} n).app d) := fun d =>
    (isIso_iff_bijective _).2 ⟨toSingleCubes_app_injective d, toSingleCubes_app_surjective d⟩
  exact NatIso.isIso_of_isIso_app _

/-- Two algebras over the little cubes that are naturally equivalent over the base on the numbers
of cubes are naturally equivalent over it. -/
theorem areNaturallyEquivalentOver_cubeFamilies {V : SSet.{w}} {q : V ⟶ NFin.{w}}
    (hq : InfinityCat.IsCoCartesianFibration q) {A B : (cubeFamilies.{w} n : SSet.{w}) ⟶ V}
    (hA : IsSymMonFunctor (cubeFamilies.proj n) q A)
    (hB : IsSymMonFunctor (cubeFamilies.proj n) q B)
    (h : AreNaturallyEquivalentOver q (cubesToFamilies n ≫ A) (cubesToFamilies n ≫ B)) :
    AreNaturallyEquivalentOver q A B := by
  have := hq.1
  have : SSet.Quasicategory NFin.{w} :=
    inferInstanceAs (SSet.Quasicategory (CategoryTheory.nerve FinPtd.{w}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  obtain ⟨H, h₁, hs, hH⟩ := exists_split.{w} n
  refine areNaturallyEquivalentOver_of_singleCubes hq hA hB H h₁ hs (fun v => ?_) ?_
  · refine (congrArg (IsCoCartesianEdge _) ?_).mpr (hH v)
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (H.app _) (Prod.ext (congrArg
      (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (cubeFamilies.{w} n : SSet.{w}).map g.op v)
      (SimplexCategory.isTerminalZero.hom_ext _ _)) (SSet.stdSimplex.objEquiv.injective (by
      ext i; fin_cases i <;> rfl)))
  · have := isIso_toSingleCubes.{w} (n := n)
    have e : inv (toSingleCubes.{w} n) ≫ cubesToFamilies n = (singleCubes n).ι :=
      (IsIso.inv_comp_eq _).2 rfl
    have e₂ := h.precomp_of_quasicategory (inv (toSingleCubes.{w} n))
    rwa [← Category.assoc, ← Category.assoc, e] at e₂

end CubeCollage

end FactorizationHomology
