import Canon.ClassicalLanglands.GraphsComplement
import Canon.ClassicalLanglands.MarkedPoints
import Canon.ClassicalLanglands.TorsorMap
import Canon.DerivedGeometry.ClassicalStack
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The Hecke stack

For a finite set `ι`, a point over an algebra `R` of the Hecke stack `Hk_ι` of a group scheme
`G` on a separated scheme `X` is a tuple `x` of `R`-points of `X`, two `G`-torsors on `X_R` and
an isomorphism between their restrictions to the complement of the graphs of `x`.

## Main definitions

* `LanglandsStatement.HeckePoint`: the category of points of the Hecke stack.
* `LanglandsStatement.heckeStack`: the Hecke stack as a prestack in groupoids on algebras.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands

namespace LanglandsStatement

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G] [IsSeparated X.hom]
  (ι : Type u) [Fintype ι]

/-- An `R`-point of the Hecke stack: an `ι`-tuple of `R`-points of `X`, two `G`-torsors on `X_R`
and an isomorphism of their restrictions off the graphs.  The base, `X` and `G` are as general as
for `heckeStack`.

See more: gaitsgory-outline-gl2 p.34; gaitsgory-contractibility-rational-maps p.59 -/
structure HeckePoint : Type (u + 1) where
  /-- The algebra over which the point is defined. -/
  algebra : CommAlgCat.{u} k
  /-- The tuple of points of the curve. -/
  points : ι → ((algSpec k).obj (op algebra) ⟶ X)
  /-- The torsor before the modification. -/
  source : SchemeTorsor G (X ⊗ (algSpec k).obj (op algebra))
  /-- The modified torsor. -/
  target : SchemeTorsor G (X ⊗ (algSpec k).obj (op algebra))
  /-- The modification: an isomorphism off the graphs of the points. -/
  modification :
    source.pullback (graphsComplementι points) ≅ target.pullback (graphsComplementι points)

namespace HeckePoint

variable {X G ι}

/-- A morphism of points of the Hecke stack over a map of algebras: the points correspond, and
cartesian maps of the two torsors commute with the modifications. -/
structure Hom (A C : HeckePoint X G ι) where
  /-- The map of algebras. -/
  map : A.algebra ⟶ C.algebra
  /-- The points of the target are the composed ones. -/
  points_eq : ∀ i, C.points i = (algSpec k).map map.op ≫ A.points i
  /-- The map of the torsors before the modification. -/
  source : SchemeTorsor.MapOver (X ◁ (algSpec k).map map.op) C.source A.source
  /-- The map of the modified torsors. -/
  target : SchemeTorsor.MapOver (X ◁ (algSpec k).map map.op) C.target A.target
  /-- The maps commute with the modifications. -/
  modification_comm :
    C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points) ≫ target.hom =
      (source.restrict (graphsComplementMap _ A.points C.points points_eq)
          (graphsComplementMap_ι _ A.points C.points points_eq)).hom ≫
        A.modification.hom.hom ≫ A.target.pullbackFst (graphsComplementι A.points)

/-- A morphism is determined by its three maps. -/
theorem Hom.ext {A C : HeckePoint X G ι} {m n : Hom A C} (h : m.map = n.map)
    (hs : m.source.hom = n.source.hom) (ht : m.target.hom = n.target.hom) : m = n := by
  obtain ⟨f, pf, S, T, w⟩ := m
  obtain ⟨f', pf', S', T', w'⟩ := n
  obtain rfl : f = f' := h
  obtain rfl : S = S' := SchemeTorsor.MapOver.ext hs
  obtain rfl : T = T' := SchemeTorsor.MapOver.ext ht
  rfl

/-- The identities of the torsors commute with the modification. -/
theorem id_modification_comm (A : HeckePoint X G ι) :
    A.modification.hom.hom ≫ A.target.pullbackFst (graphsComplementι A.points) ≫ 𝟙 A.target.tot =
      ((SchemeTorsor.MapOver.idMap A.source (f := X ◁ (algSpec k).map (𝟙 A.algebra).op)
        (by simp)).restrict _ (graphsComplementMap_ι _ A.points A.points fun i ↦ by simp)).hom ≫
          A.modification.hom.hom ≫ A.target.pullbackFst (graphsComplementι A.points) := by
  have h : graphsComplementMap ((algSpec k).map (𝟙 A.algebra).op) A.points A.points
      (fun i ↦ by simp) = 𝟙 _ := graphsComplement.hom_ext (by
    rw [graphsComplementMap_ι]
    simp)
  have hr : ((SchemeTorsor.MapOver.idMap A.source (f := X ◁ (algSpec k).map (𝟙 A.algebra).op)
      (by simp)).restrict _ (graphsComplementMap_ι _ A.points A.points fun i ↦ by simp)).hom =
        𝟙 _ := by
    apply (A.source.isPullback_pullbackFst _).hom_ext
    · rw [SchemeTorsor.MapOver.restrict_hom_fst]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [SchemeTorsor.MapOver.restrict_hom_proj, h]
      simp
  rw [hr, Category.id_comp]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- The identity morphism of a point. -/
def Hom.id (A : HeckePoint X G ι) : Hom A A where
  map := 𝟙 A.algebra
  points_eq i := by simp
  source := .idMap A.source (by simp)
  target := .idMap A.target (by simp)
  modification_comm := id_modification_comm A

/-- The composed maps of the torsors commute with the modifications. -/
theorem comp_modification_comm {A C D : HeckePoint X G ι} (m : Hom A C) (n : Hom C D)
    (h : ∀ i, D.points i = (algSpec k).map (m.map ≫ n.map).op ≫ A.points i) :
    D.modification.hom.hom ≫ D.target.pullbackFst (graphsComplementι D.points) ≫
        n.target.hom ≫ m.target.hom =
      ((n.source.compOver m.source (f' := X ◁ (algSpec k).map (m.map ≫ n.map).op)
        (by simp)).restrict _ (graphsComplementMap_ι _ A.points D.points h)).hom ≫
          A.modification.hom.hom ≫ A.target.pullbackFst (graphsComplementι A.points) := by
  rw [SchemeTorsor.MapOver.restrict_compOver n.source m.source (w := by simp)
    (gU := graphsComplementMap _ C.points D.points n.points_eq)
    (fU := graphsComplementMap _ A.points C.points m.points_eq)
    (hU := graphsComplement.hom_ext (by
      simp [graphsComplementMap_ι, graphsComplementMap_ι_assoc]))
    (wg := graphsComplementMap_ι ..) (wf := graphsComplementMap_ι ..),
    reassoc_of% n.modification_comm, m.modification_comm, Category.assoc]

/-- Composition of morphisms of points. -/
def Hom.comp {A C D : HeckePoint X G ι} (m : Hom A C) (n : Hom C D) : Hom A D where
  map := m.map ≫ n.map
  points_eq i := by rw [n.points_eq, m.points_eq, op_comp, Functor.map_comp, Category.assoc]
  source := n.source.compOver m.source (by simp)
  target := n.target.compOver m.target (by simp)
  modification_comm := comp_modification_comm m n _

instance category : Category.{u} (HeckePoint X G ι) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm
    (Category.assoc _ _ _).symm

variable (X G ι)

/-- The algebra under a point of the Hecke stack. -/
def toAlgebra : HeckePoint X G ι ⥤ CommAlgCat.{u} k where
  obj A := A.algebra
  map m := m.map
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X G ι}

/-- The point obtained by pushing a point forward along a map of algebras: the composed tuple,
the inverse images of the torsors and the restricted modification. -/
def push (A : HeckePoint X G ι) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    HeckePoint X G ι where
  algebra := R
  points i := (algSpec k).map f.op ≫ A.points i
  source := A.source.pullback (X ◁ (algSpec k).map f.op)
  target := A.target.pullback (X ◁ (algSpec k).map f.op)
  modification :=
    (SchemeTorsor.MapOver.ofPullback A.source (X ◁ (algSpec k).map f.op)).pullIso
      (SchemeTorsor.MapOver.ofPullback A.target (X ◁ (algSpec k).map f.op))
      (graphsComplementMap _ A.points _ fun _ ↦ rfl) (graphsComplementMap_ι _ _ _ _)
      A.modification

/-- The projections of the inverse images commute with the modifications. -/
theorem push_modification_comm (A : HeckePoint X G ι) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    (A.push f).modification.hom.hom ≫ (A.push f).target.pullbackFst (graphsComplementι _) ≫
        A.target.pullbackFst (X ◁ (algSpec k).map f.op) =
      ((SchemeTorsor.MapOver.ofPullback A.source (X ◁ (algSpec k).map f.op)).restrict _
        (graphsComplementMap_ι _ A.points (A.push f).points fun _ ↦ rfl)).hom ≫
          A.modification.hom.hom ≫ A.target.pullbackFst (graphsComplementι A.points) :=
  SchemeTorsor.MapOver.pullIso_hom_fst _ _ _ _ _

/-- The morphism from a point to its push forward. -/
def toPush (A : HeckePoint X G ι) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    A ⟶ A.push f where
  map := f
  points_eq _ := rfl
  source := .ofPullback _ _
  target := .ofPullback _ _
  modification_comm := push_modification_comm A f

theorem exists_lift (A : HeckePoint X G ι) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    ∃ (C : HeckePoint X G ι) (m : A ⟶ C), (toAlgebra X G ι).IsHomLift f m :=
  ⟨A.push f, A.toPush f, IsHomLift.map (toAlgebra X G ι) (A.toPush f)⟩

theorem isStronglyCocartesian {A C : HeckePoint X G ι} (m : A ⟶ C) :
    (toAlgebra X G ι).IsStronglyCocartesian ((toAlgebra X G ι).map m) m :=
  DerivedGeometry.ClassicalPrestack.isStronglyCocartesian_of_unique _ m
    fun {D} (g : C.algebra ⟶ D.algebra) n h => by
    replace h : n.map = m.map ≫ g := h
    have hp : ∀ i, D.points i = (algSpec k).map g.op ≫ C.points i := fun i ↦ by
      rw [n.points_eq, m.points_eq, h, op_comp, Functor.map_comp, Category.assoc]
    have hw : (X ◁ (algSpec k).map g.op) ≫ X ◁ (algSpec k).map m.map.op =
        X ◁ (algSpec k).map n.map.op := by simp [h]
    let χs := m.source.lift n.source _ hw
    let χt := m.target.lift n.target _ hw
    have hs : χs.compOver m.source hw = n.source :=
      SchemeTorsor.MapOver.ext (SchemeTorsor.MapOver.lift_hom_fst _ _ _ _)
    have hr := SchemeTorsor.MapOver.restrict_compOver χs m.source hw
      (graphsComplementMap _ C.points D.points hp)
      (graphsComplementMap _ A.points C.points m.points_eq)
      (graphsComplementMap _ A.points D.points n.points_eq)
      (graphsComplement.hom_ext (by
        rw [Category.assoc, graphsComplementMap_ι, graphsComplementMap_ι_assoc,
          graphsComplementMap_ι, hw]))
      (graphsComplementMap_ι _ _ _ _) (graphsComplementMap_ι _ _ _ _) (graphsComplementMap_ι _ _ _ _)
    rw [hs] at hr
    refine ⟨⟨g, hp, χs, χt, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
    · apply m.target.isPullback.hom_ext
      · simp only [Category.assoc, χt, SchemeTorsor.MapOver.lift_hom_fst]
        rw [n.modification_comm, hr, Category.assoc]
        exact congrArg (_ ≫ ·) m.modification_comm.symm
      · simp only [Category.assoc, χt.isPullback.w, SchemeTorsor.pullbackFst_proj_assoc,
          SchemeTorsor.pullbackFst_proj, SchemeTorsor.Hom.hom_proj_assoc,
          SchemeTorsor.MapOver.restrict_hom_proj_assoc, graphsComplementMap_ι]
    · exact Hom.ext h.symm (SchemeTorsor.MapOver.lift_hom_fst m.source n.source _ hw)
        (SchemeTorsor.MapOver.lift_hom_fst m.target n.target _ hw)
    · rintro χ ⟨hχ, hc⟩
      replace hχ : χ.map = g := hχ
      refine Hom.ext hχ (m.source.isPullback.hom_ext ?_ ?_) (m.target.isPullback.hom_ext ?_ ?_)
      · exact (congrArg (fun z => z.source.hom) hc).trans
          (SchemeTorsor.MapOver.lift_hom_fst m.source n.source _ hw).symm
      · rw [χ.source.isPullback.w, χs.isPullback.w]
        simp only [hχ]
      · exact (congrArg (fun z => z.target.hom) hc).trans
          (SchemeTorsor.MapOver.lift_hom_fst m.target n.target _ hw).symm
      · rw [χ.target.isPullback.w, χt.isPullback.w]
        simp only [hχ]

end HeckePoint

/-- The Hecke stack `Hk_ι` of `G` on `X`, with the tuple of points free to move in `X^ι`.

In the sources `G` is reductive, `X` is a smooth complete curve, the ground field is algebraically
closed of characteristic zero, and there are points over every test scheme.  Here the base is any
commutative ring, `G` any group scheme and `X` any separated scheme over it, and points are taken
over ordinary algebras alone.  The tuple consists of points of `X` over the algebra itself, as in
the second source; the first takes them over its reduced quotient.

See more: gaitsgory-outline-gl2 p.34; gaitsgory-contractibility-rational-maps p.59
Convention: the torsors are fppf torsors on `X_R` that are schemes. -/
def heckeStack : DerivedGeometry.ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (HeckePoint.toAlgebra X G ι)
  exists_lift A _ f := HeckePoint.exists_lift A f
  isStronglyCocartesian m := HeckePoint.isStronglyCocartesian m

/-- The prestack `X^ι` of `ι`-tuples of points of `X`, on algebras: a point over `R` is a family of
`R`-points of `X`, one for each label in `ι`. The Hecke stack `Hk_ι` lies over it.

See more: gaitsgory-outline-gl2 p.32; gaitsgory-contractibility-rational-maps p.12
Convention: X^ι is the value at ι of the functor X^fSet, taken for any set ι of labels; the diagonals Δ(φ) between these values are `pointsStackMap`. -/
abbrev pointsStack : DerivedGeometry.ClassicalPrestack k :=
  .ofFunctor ((algSpec k).rightOp ⋙ markedPoints X ι)

/-- The projection of the Hecke stack to the tuples of points. -/
def heckePoints : (heckeStack X G ι).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory where
  obj A := ⟨A.algebra, A.points⟩
  map m := ⟨m.map, (funext m.points_eq).symm⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl
  w := rfl

variable {ι} {κ : Type u} [Fintype κ]

/-- A point of `Hk_κ` as a point of `Hk_ι` along a surjection `φ : ι → κ`: the same torsors and
modification, the tuple composed with `φ`. -/
def HeckePoint.relabel (φ : ι → κ) (hφ : Function.Surjective φ) (A : HeckePoint X G κ) :
    HeckePoint X G ι where
  algebra := A.algebra
  points := A.points ∘ φ
  source := A.source
  target := A.target
  modification := (SchemeTorsor.MapOver.idMap A.source (f := 𝟙 _) rfl).pullIso
    (.idMap A.target rfl) (graphsComplementUnlabel φ hφ A.points)
    (by rw [graphsComplementUnlabel_ι, Category.comp_id]) A.modification

/-- A morphism of points commutes with the relabelled modifications. -/
theorem HeckePoint.relabel_modification_comm (φ : ι → κ) (hφ : Function.Surjective φ)
    {A C : HeckePoint X G κ} (m : HeckePoint.Hom A C) :
    (HeckePoint.relabel X G φ hφ C).modification.hom.hom ≫
        C.target.pullbackFst (graphsComplementι (C.points ∘ φ)) ≫ m.target.hom =
      (m.source.restrict _ (graphsComplementMap_ι _ (A.points ∘ φ) (C.points ∘ φ)
        fun i ↦ m.points_eq (φ i))).hom ≫ (HeckePoint.relabel X G φ hφ A).modification.hom.hom ≫
          A.target.pullbackFst (graphsComplementι (A.points ∘ φ)) :=
  SchemeTorsor.MapOver.pullIso_idMap_comm m.source m.target
    (graphsComplementMap _ A.points C.points m.points_eq)
    (graphsComplementMap _ (A.points ∘ φ) (C.points ∘ φ) fun i ↦ m.points_eq (φ i))
    (graphsComplementUnlabel φ hφ A.points) (graphsComplementUnlabel φ hφ C.points)
    (graphsComplementMap_ι _ _ _ _) (graphsComplementMap_ι _ _ _ _)
    (by rw [graphsComplementUnlabel_ι, Category.comp_id])
    (by rw [graphsComplementUnlabel_ι, Category.comp_id])
    (graphsComplement.hom_ext (by
      simp only [Category.assoc, graphsComplementUnlabel_ι, graphsComplementMap_ι,
        graphsComplementUnlabel_ι_assoc]))
    m.modification_comm

/-- A morphism of points as a morphism of the relabelled points. -/
def HeckePoint.relabelMap (φ : ι → κ) (hφ : Function.Surjective φ) {A C : HeckePoint X G κ}
    (m : HeckePoint.Hom A C) :
    HeckePoint.Hom (HeckePoint.relabel X G φ hφ A) (HeckePoint.relabel X G φ hφ C) where
  map := m.map
  points_eq i := m.points_eq (φ i)
  source := m.source
  target := m.target
  modification_comm := HeckePoint.relabel_modification_comm X G φ hφ m

/-- Relabelling as a morphism of Hecke stacks over the diagonal of `φ`. -/
def heckeDiagonal (φ : ι → κ) (hφ : Function.Surjective φ) :
    (heckeStack X G κ).toBasedCategory ⥤ᵇ (heckeStack X G ι).toBasedCategory where
  obj A := HeckePoint.relabel X G φ hφ A
  map m := HeckePoint.relabelMap X G φ hφ m
  map_id _ := HeckePoint.Hom.ext rfl rfl rfl
  map_comp _ _ := HeckePoint.Hom.ext rfl rfl rfl
  w := rfl

end LanglandsStatement
