/-
Forgetting the module point on small families over a parameter.
-/
import Canon.Lemmas.InfinityCat.AssociatedInvertible
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitEdge
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitTracks
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TransportInvertible

/-!
# Tracks on small families

On small families over a map `t : L ⟶ E` forgetting the module point is a homotopy of the
identity; with the projection to the module point it splits a symmetric monoidal ∞-category,
since this is so on split families (Lurie, *Higher algebra*, 4.2.2.9).  So a map on small
families sends a pair with an inert component to a coCartesian edge as soon as it does so after
forgetting the module point and at the module colour.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.smallPairs`, `FieldTheoryResults.DefectTriple.smallTracks`.
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_of_smallTracks`: the detection.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat ChainFactorization InfinityCat.LeftModulesCartesian
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct homMk_square)

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

/-- Forgetting the module points keeps small families. -/
theorem isSmall_dropModules {X : SplitFamily.{u}} (hX : isSmall X) :
    isSmall (dropModules.obj X) := by
  have : Subsingleton (AlgebraPoint X) :=
    ⟨fun a b => Subtype.ext (hX a.1 b.1 (iff_of_false a.2 b.2))⟩
  intro i j _
  exact Fin.ext (by
    have h : Fintype.card (AlgebraPoint X) ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 this
    have hi : i.val < Fintype.card (AlgebraPoint X) := i.isLt
    have hj : j.val < Fintype.card (AlgebraPoint X) := j.isLt
    omega)

/-- A chain of split families through small ones, as a chain of small families. -/
def liftSmall {K : SSet.{u}} (g : K ⟶ nerve SplitFamily.{u})
    (h : ∀ d (x : K.obj d) i,
      isSmall ((g.app d x : ComposableArrows SplitFamily.{u} d.unop.len).obj i)) :
    K ⟶ nerve SmallFamily.{u} where
  app d := ↾fun x => ObjectProperty.lift isSmall
    (g.app d x : ComposableArrows SplitFamily.{u} d.unop.len) (h d x)
  naturality _ d' f := ConcreteCategory.hom_ext _ _ fun x =>
    have : Mono (smallInclusion.{u}) := mono_nerveMap_ι _
    (mono_iff_injective (smallInclusion.app d')).1 inferInstance (NatTrans.naturality_apply g f x)

/-- The forgetting of the module point, as a cylinder on small families. -/
def smallDrop : Δ[1] ⊗ nerve SmallFamily.{u} ⟶ nerve SmallFamily.{u} :=
  liftSmall (lift (snd _ _ ≫ smallInclusion) (fst _ _) ≫ HigherCat.nerveHomotopyMap dropUnit)
    fun d x i => by
      change isSmall ((HigherCat.natTransCylinder dropUnit.{u}).obj
        (SSet.stdSimplex.asOrderHom x.1 i,
          ((x.2 : ComposableArrows SmallFamily.{u} d.unop.len).obj i).obj))
      generalize SSet.stdSimplex.asOrderHom x.1 i = s
      fin_cases s
      · exact ((x.2 : ComposableArrows SmallFamily.{u} d.unop.len).obj i).property
      · exact isSmall_dropModules
          ((x.2 : ComposableArrows SmallFamily.{u} d.unop.len).obj i).property

variable {E L V : SSet.{u}}

/-- The forgetting of the module point, as a homotopy on the pairs. -/
def smallTracks (L : SSet.{u}) :
    Δ[1] ⊗ (nerve SmallFamily.{u} ⊗ L) ⟶ nerve SmallFamily.{u} ⊗ L :=
  lift ((Δ[1] : SSet.{u}) ◁ fst _ _ ≫ smallDrop) (snd _ _ ≫ snd _ _)

/-- The small pairs over `t`, among all split pairs. -/
abbrev smallPairs (t : L ⟶ E) : nerve SmallFamily.{u} ⊗ L ⟶ nerve SplitFamily.{u} ⊗ E :=
  smallInclusion ⊗ₘ t

/-- The forgetting of the module point is the one on split pairs. -/
theorem smallTracks_smallPairs (t : L ⟶ E) :
    smallTracks L ≫ smallPairs t = (Δ[1] : SSet.{u}) ◁ smallPairs t ≫ dropTracks E := by
  ext d x <;> rfl

/-- The tracks start at the identity. -/
theorem endIncl_zero_smallTracks : endIncl 0 _ ≫ smallTracks L = 𝟙 _ := by
  have : Mono (smallPairs (𝟙 L)) := by
    have : Mono (smallInclusion.{u}) := mono_nerveMap_ι _
    exact SSet.IsFullInclusion.mono_tensorHom _ _
  refine (cancel_mono (smallPairs (𝟙 L))).1 ?_
  rw [Category.assoc, smallTracks_smallPairs, ← endIncl_naturality_assoc, endIncl_zero_dropTracks,
    Category.comp_id, Category.id_comp]

/-- The part of the small families of algebra colours. -/
def smallAlgebra : (nerve SmallFamily.{u}).Subcomplex :=
  InfinityCat.fullSubcomplex (nerve SmallFamily.{u}) {x | IsAlgebraFamily (nerveEquiv x).obj}

/-- A simplex is in the part of algebra colours when all its objects are. -/
theorem mem_smallAlgebra {d : SimplexCategoryᵒᵖ} {x : (nerve SmallFamily.{u}).obj d}
    (h : ∀ i, IsAlgebraFamily ((x : ComposableArrows SmallFamily.{u} d.unop.len).obj i).obj) :
    x ∈ smallAlgebra.obj d :=
  fun φ => h ((SimplexCategory.Hom.toOrderHom φ) 0)

/-- The tracks stay among the algebra colours. -/
theorem smallDrop_mem {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj d)
    {x : (nerve SmallFamily.{u}).obj d} (hx : x ∈ smallAlgebra.obj d) :
    smallDrop.app d (s, x) ∈ smallAlgebra.obj d := by
  refine mem_smallAlgebra fun i => ?_
  have hi : IsAlgebraFamily ((x : ComposableArrows SmallFamily.{u} d.unop.len).obj i).obj :=
    hx (SimplexCategory.const ⦋0⦌ d.unop i)
  change IsAlgebraFamily ((HigherCat.natTransCylinder dropUnit.{u}).obj
    (SSet.stdSimplex.asOrderHom s i, ((x : ComposableArrows SmallFamily.{u} d.unop.len).obj i).obj))
  generalize SSet.stdSimplex.asOrderHom s i = r
  fin_cases r
  · exact hi
  · exact isAlgebraFamily_dropModules _

/-- The tracks end among the algebra colours. -/
theorem smallDrop_end_mem {d : SimplexCategoryᵒᵖ} (x : (nerve SmallFamily.{u}).obj d) :
    smallDrop.app d ((SSet.const (stdSimplex.obj₀Equiv.symm 1) :
      nerve SmallFamily.{u} ⟶ Δ[1]).app d x, x) ∈ smallAlgebra.obj d :=
  mem_smallAlgebra fun _ => isAlgebraFamily_dropModules _

/-- The edge of forgetting the module point. -/
abbrev toSmallDrop (x : SmallFamily.{u}) : (nerve SmallFamily.{u}) _⦋1⦌ :=
  ComposableArrows.mk₁ (ObjectProperty.homMk (toDropModules x.obj) :
    x ⟶ (⟨dropModules.obj x.obj, isSmall_dropModules x.property⟩ : SmallFamily.{u}))

/-- The edge of forgetting the module point is inert. -/
theorem isCoCartesianEdge_toSmallDrop (x : SmallFamily.{u}) :
    IsCoCartesianEdge moduleEnvelope
      ((smallInclusion ≫ nerveMap splitInclusion).app _ (toSmallDrop x)) := by
  rw [NatTrans.comp_app_apply, CategoryTheory.nerveMap_app_mk₁, CategoryTheory.nerveMap_app_mk₁]
  exact isCoCartesianEdge_toDropModules x.obj

variable (t : L ⟶ E) (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- The base of small pairs over `t`. -/
abbrev smallProj : nerve SmallFamily.{u} ⊗ L ⟶ NFin.{u} :=
  nerve SmallFamily.{u} ◁ t ≫ smashProj smallEnvelope p

/-- Small pairs lie over the split ones. -/
theorem smallPairs_splitProj : smallPairs t ≫ splitProj p = smallProj t p := by
  ext d x
  rfl

/-- The track of a small pair, among the split ones. -/
theorem smallPairs_cylinderEdge (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) :
    (smallPairs t).app _ (cylinderEdge (smallTracks L) k) =
      cylinderEdge (dropTracks E) ((smallPairs t).app _ k) := by
  rw [← cylinderEdge_comp, smallTracks_smallPairs, cylinderEdge_eq_app, cylinderEdge_eq_app]
  exact congrArg ((dropTracks E).app (op ⦋1⦌))
    (Prod.ext rfl (σ_naturality_apply (smallPairs t) 0 k))

/-- The track of a small pair. -/
theorem cylinderEdge_smallTracks (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) :
    cylinderEdge (smallTracks L) k = (toSmallDrop (nerveEquiv k.1), L.σ 0 k.2) := by
  have : Mono (smallPairs (𝟙 L)) := by
    have : Mono (smallInclusion.{u}) := mono_nerveMap_ι _
    exact SSet.IsFullInclusion.mono_tensorHom _ _
  refine (mono_iff_injective ((smallPairs (𝟙 L)).app _)).1 inferInstance ?_
  rw [smallPairs_cylinderEdge, cylinderEdge_dropTracks]
  refine Prod.ext ?_ rfl
  exact (CategoryTheory.nerveMap_app_mk₁ isSmall.ι (ObjectProperty.homMk
    (toDropModules (nerveEquiv k.1).obj) : nerveEquiv k.1 ⟶
      (⟨dropModules.obj (nerveEquiv k.1).obj, isSmall_dropModules (nerveEquiv k.1).property⟩ :
        SmallFamily.{u}))).symm

/-- The vertex over the module colour. -/
abbrev smallModuleVertex (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) :
    (nerve SmallFamily.{u} ⊗ L) _⦋0⦌ :=
  (nerveEquiv.symm smallModule, k.2)

/-- The module points of a small pair. -/
abbrev SmallPoint (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) : Type u :=
  ULift.{u} {i : Fin (nerveEquiv k.1).obj.obj.points.1 // i ∈ (nerveEquiv k.1).obj.obj.points.2}

/-- The projection to the module point. -/
def smallPointEdge (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) (c : SmallPoint k) :
    Edge k (smallModuleVertex k) :=
  Edge.mk (ComposableArrows.mk₁ (ObjectProperty.homMk (toModule (nerveEquiv k.1).obj c.down.2) :
      nerveEquiv k.1 ⟶ smallModule), L.σ 0 k.2)
    (Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_succ_apply (0 : Fin 1) k.2))
    (Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_self_apply (0 : Fin 1) k.2))

/-- The projection to the module point is inert. -/
theorem isCoCartesianEdge_smallPointEdge (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) (c : SmallPoint k) :
    IsCoCartesianEdge moduleEnvelope
      ((smallInclusion ≫ nerveMap splitInclusion).app _ (smallPointEdge k c).edge.1) := by
  change IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion).app _
    (smallInclusion.app _ (ComposableArrows.mk₁ _)))
  rw [CategoryTheory.nerveMap_app_mk₁, CategoryTheory.nerveMap_app_mk₁]
  exact isCoCartesianEdge_toModule _ c.down.2

/-- Every module point of a small pair is one of the split pair. -/
theorem smallPairs_smallPointEdge (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) (c : SmallPoint k) :
    (smallPairs t).app _ (smallPointEdge k c).edge =
      (pointEdge ((smallPairs t).app _ k) c).edge :=
  Prod.ext (CategoryTheory.nerveMap_app_mk₁ isSmall.ι _) (σ_naturality_apply t 0 k.2)

/-- A point of a small pair gives a transport in the base. -/
theorem smallProj_smallPointEdge (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) (c : SmallPoint k) :
    (smallProj t p).app _ (smallPointEdge k c).edge =
      ((pointEdge ((smallPairs t).app _ k) c).map (splitProj p)).edge :=
  (congrArg (fun φ => φ.app (op ⦋1⦌) (smallPointEdge k c).edge)
    (smallPairs_splitProj t p)).symm.trans
    (congrArg ((splitProj p).app (op ⦋1⦌)) (smallPairs_smallPointEdge t k c))

/-- The module values of a small pair. -/
abbrev smallValues (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) : SSet.{u} :=
  moduleValues p q ((smallPairs t).app _ k)

/-- The second component of a small pair. -/
abbrev smallPoints [IsSymmetricMonoidal q] (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) :
    (fibre q ((smallProj t p).app _ k) : SSet.{u}) ⟶ smallValues t p q k :=
  modulePoints (p := p) q ((smallPairs t).app _ k)

/-- The splitting at every small pair. -/
theorem exists_isEquivalence_smallPoints [IsSymmetricMonoidal q]
    (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) :
    ∃ φ, IsAssociatedFunctor q
        (trackEdge (smallProj t p) (smallTracks L) endIncl_zero_smallTracks k) φ ∧
      IsEquivalence (lift φ (smallPoints t p q k)) := by
  obtain ⟨φ, hφ, he⟩ := exists_isEquivalence_modulePoints (p := p) (q := q) ((smallPairs t).app _ k)
  obtain ⟨H, hH, H₀, H₁⟩ := hφ
  refine ⟨φ, ⟨H, ?_, H₀, H₁⟩, he⟩
  have e : (trackEdge (smallProj t p) (smallTracks L) endIncl_zero_smallTracks k).edge =
      (trackEdge (splitProj p) (dropTracks E) (endIncl_zero_dropTracks E)
        ((smallPairs t).app _ k)).edge := by
    change cylinderEdge (smallTracks L ≫ smallProj t p) k =
      cylinderEdge (dropTracks E ≫ splitProj p) ((smallPairs t).app _ k)
    rw [cylinderEdge_comp, cylinderEdge_comp, ← smallPairs_splitProj, NatTrans.comp_app_apply]
    exact congrArg ((splitProj p).app _) (smallPairs_cylinderEdge t k)
  exact (congrArg (fun z => IsCoCartesianTransformation q z H) e).mpr hH

variable {t p q}

/-- **An edge between values at a small pair is invertible at the module point** if it has
invertible image at the module colour, compatibly with coCartesian projections. -/
theorem isInvertibleEdge_smallPoints [IsSymmetricMonoidal q]
    (F : Δ[1] ⊗ (nerve SmallFamily.{u} ⊗ L) ⟶ V) (hF : F ≫ q = snd _ _ ≫ smallProj t p)
    (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌)
    (hpoint : ∀ (c : SmallPoint k) (i : Fin 2),
      IsCoCartesianEdge q ((endIncl i _ ≫ F).app _ (smallPointEdge k c).edge))
    (hmod : SmallPoint k → V.IsInvertibleEdge (cylinderEdge F (smallModuleVertex k)))
    (h : cylinderEdge F k ∈ (fibre q ((smallProj t p).app _ k)).obj (op ⦋1⦌)) :
    (smallValues t p q k).IsInvertibleEdge ((smallPoints t p q k).app _ ⟨_, h⟩) := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let κ := (smallPairs t).app _ k
  have := quasicategory_moduleValues (p := p) (q := q) κ
  let Lk := Edge.mk' (X := (fibre q ((smallProj t p).app _ k) : SSet.{u})) ⟨_, h⟩
  refine (isInvertibleEdge_iff_edge (Lk.map (smallPoints t p q k))).1
    (isInvertibleEdge_pi _ fun c => ?_)
  let F₀ := (pairEdge unitArrow (Edge.id k)).map F
  let F₁ := (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 0)) (smallPointEdge k c)).map F
  let F₂ := (pairEdge unitArrow (Edge.id (smallModuleVertex k))).map F
  let F₃ := (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 1)) (smallPointEdge k c)).map F
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk F₀.toTruncated ≫ HomotopyCategory.homMk F₃.toTruncated)
  have hsq : HomotopyCategory.homMk F₁.toTruncated ≫ HomotopyCategory.homMk F₂.toTruncated =
      HomotopyCategory.homMk g.toTruncated := (homMk_square F unitArrow _).symm.trans hg.symm
  have he₁ : IsCoCartesianEdge q F₁.edge :=
    (congrArg (IsCoCartesianEdge q) (app_end F 0 (smallPointEdge k c).edge)).mpr (hpoint c 0)
  have he₃ : IsCoCartesianEdge q F₃.edge :=
    (congrArg (IsCoCartesianEdge q) (app_end F 1 (smallPointEdge k c).edge)).mpr (hpoint c 1)
  have he₂ : V.IsInvertibleEdge F₂.edge :=
    (congrArg V.IsInvertibleEdge (cylinderEdge_eq_app F _)).mp (hmod c)
  have hgc : IsCoCartesianEdge q g.edge :=
    IsCoCartesianEdge.comp_of_homMk_eq hq hsq he₁
      (isCoCartesianEdge_of_isInvertibleEdge hq F₂ he₂)
  have hl : F₀.edge = cylinderEdge F k := (cylinderEdge_eq_app F k).symm
  have hm₀ : ((fibre q ((smallProj t p).app _ k) : SSet.{u}).δ 1 Lk.edge).1 =
      F.app _ (stdSimplex.obj₀Equiv.symm 0, k) := (congrArg (V.δ 1) hl).symm.trans F₀.src_eq
  have hm₁ : ((fibre q ((smallProj t p).app _ k) : SSet.{u}).δ 0 Lk.edge).1 =
      F.app _ (stdSimplex.obj₀Equiv.symm 1, k) := (congrArg (V.δ 0) hl).symm.trans F₀.tgt_eq
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff F₀ F₃ g).2 hg.symm
  let e : Edge ((fibre q ((smallProj t p).app _ k) : SSet.{u}).δ 0 Lk.edge).1
      (F.app _ (stdSimplex.obj₀Equiv.symm 1, smallModuleVertex k)) :=
    Edge.mk F₃.edge (F₃.src_eq.trans hm₁.symm) F₃.tgt_eq
  let g' : Edge ((fibre q ((smallProj t p).app _ k) : SSet.{u}).δ 1 Lk.edge).1
      (F.app _ (stdSimplex.obj₀Equiv.symm 1, smallModuleVertex k)) :=
    Edge.mk g.edge (g.src_eq.trans hm₀.symm) g.tgt_eq
  have hsq' : HomotopyCategory.homMk (Lk.map (fibre q _).ι).toTruncated ≫
      HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk g'.toTruncated :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := Lk.map (fibre q _).ι) (e₁₂ := e)
      (e₀₂ := g') s.simplex (s.d₂.trans hl) s.d₀ s.d₁).toTruncated
  have hover : q.app _ e.edge = ((pointEdge κ c).map (splitProj p)).edge :=
    (congrArg (fun φ : _ ⟶ NFin.{u} => φ.app (op ⦋1⦌)
      (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 1)) (smallPointEdge k c)).edge) hF).trans
      (smallProj_smallPointEdge t p k c)
  exact (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_transport_of_comp hq
    (isAssociatedFunctor_modulePoints κ c) Lk (e := e) (g := g') he₃ hover hsq' hgc)

/-- An edge of maps on small pairs with invertible images at the module points is invertible at
the module colour. -/
theorem isInvertibleEdge_smallModule [IsSymmetricMonoidal q]
    (F : Δ[1] ⊗ (nerve SmallFamily.{u} ⊗ L) ⟶ V) (hF : F ≫ q = snd _ _ ≫ smallProj t p)
    (hinv : ∀ k (h : cylinderEdge F k ∈ (fibre q ((smallProj t p).app _ k)).obj (op ⦋1⦌)),
      (smallValues t p q k).IsInvertibleEdge ((smallPoints t p q k).app _ ⟨_, h⟩))
    (x : L _⦋0⦌) :
    V.IsInvertibleEdge (cylinderEdge F (nerveEquiv.symm smallModule, x)) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let mv : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌ := (nerveEquiv.symm smallModule, x)
  let c : SmallPoint mv := ⟨⟨(0 : Fin 1), Set.mem_univ _⟩⟩
  let κ := (smallPairs t).app _ mv
  have hpt : (smallPointEdge mv c).edge = (nerve SmallFamily.{u} ⊗ L).σ 0 mv := by
    have hm : (ObjectProperty.homMk (toModule (smallModule.{u}).obj c.down.2) :
        smallModule.{u} ⟶ smallModule) = 𝟙 _ :=
      ObjectProperty.hom_ext _ (toModule_moduleColour c.down.2)
    exact Prod.ext ((congrArg ComposableArrows.mk₁ hm).trans
      (congrArg Edge.edge (nerve.edgeMk_id (C := SmallFamily.{u}) smallModule))) rfl
  let l := (pairEdge unitArrow (Edge.id mv)).map F
  have hl : l.edge = cylinderEdge F mv := (cylinderEdge_eq_app F mv).symm
  have hbase : q.app _ l.edge = NFin.{u}.σ 0 ((smallProj t p).app _ mv) :=
    (congrArg (fun φ : _ ⟶ NFin.{u} => φ.app (op ⦋1⦌) (pairEdge unitArrow (Edge.id mv)).edge)
      hF).trans (σ_naturality_apply (smallProj t p) 0 mv)
  have hm : cylinderEdge F mv ∈ (fibre q ((smallProj t p).app _ mv)).obj (op ⦋1⦌) :=
    mem_fibre_of_app_eq (SimplexCategory.σ 0) ((congrArg (q.app _) hl.symm).trans hbase)
  let L' := Edge.mk' (X := (fibre q ((smallProj t p).app _ mv) : SSet.{u})) ⟨_, hm⟩
  have := quasicategory_moduleValues (p := p) (q := q) κ
  have hL : (fibre q ((splitProj p).app _ (moduleVertex κ)) : SSet.{u}).IsInvertibleEdge
      (L'.map (modulePoints (p := p) q κ ≫ Pi.π _ c)).edge :=
    InfinityCat.LocalizationExistence.isInvertibleEdge_app (Pi.π (fun _ : ModulePoint κ =>
      (fibre q ((splitProj p).app _ (moduleVertex κ)) : SSet.{u})) c) (hinv mv hm)
  let z := F.app _ (stdSimplex.obj₀Equiv.symm 1, mv)
  have hz : q.app _ z = (smallProj t p).app _ mv :=
    congrArg (fun φ : _ ⟶ NFin.{u} => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, mv)) hF
  have hc : IsCoCartesianEdge q l.edge := by
    refine (isAssociatedFunctor_modulePoints κ c).isCoCartesianEdge_of_compStruct hq L' hL
      (e := Edge.id _) hl (isCoCartesianEdge_σ hq.1 _) ?_ ⟨Edge.CompStruct.compId l⟩
    refine (σ_naturality_apply q 0 _).trans ((congrArg _ hz).trans ?_)
    refine Eq.trans ?_ (smallProj_smallPointEdge t p mv c)
    rw [hpt]
    exact (σ_naturality_apply (smallProj t p) 0 mv).symm
  obtain ⟨I⟩ := hc.invStruct_of_degenerate hbase
  have h := (isInvertibleEdge_iff_edge _).1 (CoreKan.isInvertibleEdge_of_invStruct I)
  rwa [hl] at h

/-- The projections to the module points at the start of such an edge are coCartesian when they
are so at its end. -/
theorem isCoCartesianEdge_smallPoint_start [IsSymmetricMonoidal q]
    (F : Δ[1] ⊗ (nerve SmallFamily.{u} ⊗ L) ⟶ V) (hF : F ≫ q = snd _ _ ≫ smallProj t p)
    (hinv : ∀ k (h : cylinderEdge F k ∈ (fibre q ((smallProj t p).app _ k)).obj (op ⦋1⦌)),
      (smallValues t p q k).IsInvertibleEdge ((smallPoints t p q k).app _ ⟨_, h⟩))
    (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌) (c : SmallPoint k)
    (hend : IsCoCartesianEdge q ((endIncl 1 _ ≫ F).app _ (smallPointEdge k c).edge)) :
    IsCoCartesianEdge q ((endIncl 0 _ ≫ F).app _ (smallPointEdge k c).edge) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let κ := (smallPairs t).app _ k
  let F₁ := (pairEdge unitArrow (Edge.id k)).map F
  let F₂ := (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 1)) (smallPointEdge k c)).map F
  let F₃ := (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 0)) (smallPointEdge k c)).map F
  let F₄ := (pairEdge unitArrow (Edge.id (smallModuleVertex k))).map F
  have hF₁ : F₁.edge = cylinderEdge F k := (cylinderEdge_eq_app F k).symm
  have hbase : q.app _ F₁.edge = NFin.{u}.σ 0 ((smallProj t p).app _ k) :=
    (congrArg (fun φ : _ ⟶ NFin.{u} => φ.app (op ⦋1⦌) (pairEdge unitArrow (Edge.id k)).edge)
      hF).trans (σ_naturality_apply (smallProj t p) 0 k)
  have hm : cylinderEdge F k ∈ (fibre q ((smallProj t p).app _ k)).obj (op ⦋1⦌) :=
    mem_fibre_of_app_eq (SimplexCategory.σ 0) ((congrArg (q.app _) hF₁.symm).trans hbase)
  let L' := Edge.mk' (X := (fibre q ((smallProj t p).app _ k) : SSet.{u})) ⟨_, hm⟩
  have := quasicategory_moduleValues (p := p) (q := q) κ
  have hL : (fibre q ((splitProj p).app _ (moduleVertex κ)) : SSet.{u}).IsInvertibleEdge
      (L'.map (modulePoints (p := p) q κ ≫ Pi.π _ c)).edge :=
    InfinityCat.LocalizationExistence.isInvertibleEdge_app (Pi.π (fun _ : ModulePoint κ =>
      (fibre q ((splitProj p).app _ (moduleVertex κ)) : SSet.{u})) c) (hinv k hm)
  have hF₂ : IsCoCartesianEdge q F₂.edge :=
    (congrArg (IsCoCartesianEdge q) (app_end F 1 (smallPointEdge k c).edge)).mpr hend
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk F₁.toTruncated ≫ HomotopyCategory.homMk F₂.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff F₁ F₂ g).2 hg.symm
  have hover : q.app _ F₂.edge = ((pointEdge κ c).map (splitProj p)).edge :=
    (congrArg (fun φ : _ ⟶ NFin.{u} => φ.app (op ⦋1⦌)
      (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 1)) (smallPointEdge k c)).edge) hF).trans
      (smallProj_smallPointEdge t p k c)
  have hgc : IsCoCartesianEdge q g.edge :=
    (isAssociatedFunctor_modulePoints κ c).isCoCartesianEdge_of_compStruct hq L' hL hF₁ hF₂ hover
      ⟨s⟩
  have hF₄ : V.IsInvertibleEdge F₄.edge :=
    (congrArg V.IsInvertibleEdge (cylinderEdge_eq_app F (smallModuleVertex k))).mp
      (isInvertibleEdge_smallModule F hF hinv k.2)
  exact (congrArg (IsCoCartesianEdge q) (app_end F 0 (smallPointEdge k c).edge)).mp
    (isCoCartesianEdge_of_comp_invertible hq.1 (e := F₃) (r := F₄) (k := g)
      ((homMk_square F unitArrow (smallPointEdge k c)).symm.trans hg.symm) hF₄ hgc)

/-- The fibre over a small pair is the product of its transports along the track and along the
projections to the module points. -/
theorem exists_smallTransports [IsSymmetricMonoidal q] (k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌)
    {s : NFin.{u} _⦋0⦌} (hs : s = (smallProj t p).app _ k) :
    ∃ (φs : ∀ c : Option (SmallPoint k), Edge s (Option.elim c
          ((endIncl 1 _ ≫ smallTracks L ≫ smallProj t p).app _ k)
          fun _ => (splitProj p).app _ (moduleVertex ((smallPairs t).app _ k))))
      (F : ∀ c : Option (SmallPoint k), (fibre q s : SSet.{u}) ⟶ fibre q (Option.elim c
          ((endIncl 1 _ ≫ smallTracks L ≫ smallProj t p).app _ k)
          fun _ => (splitProj p).app _ (moduleVertex ((smallPairs t).app _ k)))),
      (∀ c, IsAssociatedFunctor q (φs c) (F c)) ∧ IsEquivalence (Pi.lift F) ∧
      (φs none).edge = cylinderEdge (smallTracks L ≫ smallProj t p) k ∧
      ∀ c, (φs (some c)).edge =
        ((pointEdge ((smallPairs t).app _ k) c).map (splitProj p)).edge := by
  subst hs
  obtain ⟨φ, hφ, heq⟩ := exists_isEquivalence_smallPoints t p q k
  refine ⟨fun c => match c with
    | none => trackEdge (smallProj t p) (smallTracks L) endIncl_zero_smallTracks k
    | some c => (pointEdge ((smallPairs t).app _ k) c).map (splitProj p), fun c => match c with
    | none => φ
    | some c => modulePoints (p := p) q ((smallPairs t).app _ k) ≫ Pi.π _ c, ?_, ?_, rfl,
    fun _ => rfl⟩
  · rintro (_ | c)
    exacts [hφ, isAssociatedFunctor_modulePoints ((smallPairs t).app _ k) c]
  · refine isEquivalence_pi_lift_option _ ?_
    have : (Pi.lift fun c : SmallPoint k =>
        modulePoints (p := p) q ((smallPairs t).app _ k) ≫ Pi.π _ c) = smallPoints t p q k :=
      Pi.hom_ext _ _ fun c => Pi.lift_π _ _
    exact (congrArg (fun ψ => IsEquivalence (lift φ ψ)) this).mpr heq

/-- **Pairs with an inert component are detected by the tracks and the projections to the module
point.** -/
theorem isCoCartesianEdge_of_smallTracks [IsSymmetricMonoidal q] [Quasicategory L]
    (X : nerve SmallFamily.{u} ⊗ L ⟶ V) (hX : X ≫ q = smallProj t p)
    (A : Δ[1] ⊗ (nerve SmallFamily.{u} ⊗ L) ⟶ V) (hAq : A ≫ q = smallTracks L ≫ smallProj t p)
    (hA₀ : endIncl 0 _ ≫ A = X) (htrack : ∀ k, IsCoCartesianEdge q (cylinderEdge A k))
    (hpoint : ∀ k c, IsCoCartesianEdge q (X.app _ (smallPointEdge k c).edge))
    (e : (nerve SmallFamily.{u}) _⦋1⦌) (l : L _⦋1⦌)
    (he : IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e))
    (hdrop : IsCoCartesianEdge q ((endIncl 1 _ ≫ A).app _ (e, l)))
    (hline : IsCoCartesianEdge q
      (X.app _ ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm smallModule), l))) :
    IsCoCartesianEdge q (X.app _ (e, l)) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (nerve SmallFamily.{u} ⊗ L : SSet.{u}) := quasicategory_tensorObj _ L
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  change IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion).app _
    (smallInclusion.app _ (ComposableArrows.mk₁ f))) at he
  rw [CategoryTheory.nerveMap_app_mk₁, CategoryTheory.nerveMap_app_mk₁] at he
  let k : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌ := (nerveEquiv.symm x, L.δ 1 l)
  let k' : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌ := (nerveEquiv.symm y, L.δ 0 l)
  let fe : Edge k k' := pairEdge (nerve.edgeMk f) (Edge.mk' l)
  let le := fe.map X
  change IsCoCartesianEdge q le.edge
  have hbase : q.app _ (X.app _ k') = (smallProj t p).app _ k' :=
    congrArg (fun ψ : _ ⟶ NFin.{u} => ψ.app (op ⦋0⦌) k') hX
  obtain ⟨φs, F, hF, hFe, hnone, hsome⟩ :=
    exists_smallTransports (t := t) (p := p) (q := q) k' hbase
  refine isCoCartesianEdge_of_transports hq le φs F hF hFe fun c => ?_
  rcases c with _ | c
  · -- along the track
    let z₀ := (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
    let z₁ := (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)
    let A₀ := (pairEdge unitArrow (Edge.id k)).map A
    let A₁ := (pairEdge unitArrow (Edge.id k')).map A
    let A₂ := (pairEdge (Edge.id z₁) fe).map A
    let A₃ := (pairEdge (Edge.id z₀) fe).map A
    have hc : ∀ v, IsCoCartesianEdge q ((pairEdge unitArrow (Edge.id v)).map A).edge := fun v =>
      (congrArg (IsCoCartesianEdge q) (cylinderEdge_eq_app A v)).mp (htrack v)
    have hA₂ : IsCoCartesianEdge q A₂.edge :=
      (congrArg (IsCoCartesianEdge q) (app_end A 1 fe.edge)).mpr hdrop
    obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk A₀.toTruncated ≫ HomotopyCategory.homMk A₂.toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff A₃ A₁ g).2
      ((homMk_square A unitArrow fe).symm.trans hg.symm)
    have h₀ : A₃.edge = le.edge :=
      (app_end A 0 fe.edge).trans (congrArg (fun ψ : _ ⟶ V => ψ.app (op ⦋1⦌) fe.edge) hA₀)
    have hv : ∀ v, A.app _ (z₀, v) = X.app _ v := fun v =>
      (congrArg (fun a => A.app (op ⦋0⦌) (a, v)) (InfinityCat.const_app_vertex z₀ v).symm).trans
        (congrArg (fun ψ : _ ⟶ V => ψ.app (op ⦋0⦌) v) hA₀)
    let e₁ : Edge (X.app _ k') (A.app _ (z₁, k')) :=
      Edge.mk A₁.edge (A₁.src_eq.trans (hv k')) A₁.tgt_eq
    let g₁ : Edge (X.app _ k) (A.app _ (z₁, k')) :=
      Edge.mk g.edge (g.src_eq.trans (hv k)) g.tgt_eq
    refine ⟨_, e₁, g₁, hc k', ?_,
      (IsCoCartesianEdge.comp_of_homMk_eq hq.1 (f := A₀) (g := A₂) (k := g) hg.symm (hc k) hA₂ :),
      HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (e₀₁ := le) (e₁₂ := e₁) (e₀₂ := g₁) s.simplex (s.d₂.trans h₀) s.d₀
          s.d₁).toTruncated⟩
    refine Eq.trans ?_ hnone.symm
    rw [cylinderEdge_eq_app]
    exact congrArg (fun ψ : _ ⟶ NFin.{u} => ψ.app (op ⦋1⦌) (pairEdge unitArrow (Edge.id k')).edge)
      hAq
  · -- along the projection to the module point
    obtain ⟨i, hi, hfi⟩ := exists_comp_toModule f.hom he c.down.2
    let ci : SmallPoint k := ⟨⟨i, hi⟩⟩
    let m : x ⟶ smallModule.{u} := ObjectProperty.homMk (toModule x.obj hi)
    let ly : y ⟶ smallModule.{u} := ObjectProperty.homMk (toModule y.obj c.down.2)
    let d : Edge (X := nerve SmallFamily.{u} ⊗ L) k (smallModuleVertex k') :=
      pairEdge (nerve.edgeMk m) (Edge.mk' l)
    obtain ⟨t₁⟩ := (nerve.nonempty_compStruct_iff f ly m).2
      (ObjectProperty.hom_ext _ hfi)
    have hpc := (pairCompStruct t₁ (Edge.CompStruct.compId (Edge.mk' l))).map X
    obtain ⟨t₂⟩ := (nerve.nonempty_compStruct_iff m (𝟙 smallModule) m).2 (Category.comp_id _)
    have hpc₂ := (pairCompStruct t₂ (Edge.CompStruct.idComp (Edge.mk' l))).map X
    have hmod : IsCoCartesianEdge q
        ((pairEdge (nerve.edgeMk (𝟙 smallModule.{u})) (Edge.mk' l)).map X).edge :=
      (congrArg (fun z => IsCoCartesianEdge q (X.app (op ⦋1⦌) (z, l)))
        (congrArg Edge.edge (nerve.edgeMk_id (C := SmallFamily.{u}) smallModule))).mpr hline
    refine ⟨_, (smallPointEdge k' c).map X, d.map X, hpoint k' c, ?_,
      IsCoCartesianEdge.comp_of_homMk_eq hq.1
        (HomotopyCategory.homMk_comp_homMk hpc₂.toTruncated) (hpoint k ci) hmod,
      HomotopyCategory.homMk_comp_homMk hpc.toTruncated⟩
    refine Eq.trans ?_ (hsome c).symm
    exact (congrArg (fun ψ : _ ⟶ NFin.{u} => ψ.app (op ⦋1⦌) (smallPointEdge k' c).edge) hX).trans
      (smallProj_smallPointEdge t p k' c)

end FieldTheoryResults.DefectTriple

end
