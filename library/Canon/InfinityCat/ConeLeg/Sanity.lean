import Canon.InfinityCat.ConeLeg
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.DiscreteNerveProducts
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.FurtherNotions.HomotopyPrism
import Canon.Lemmas.FurtherNotions.JoinCones
import Canon.Lemmas.Quasicategory.NerveLimit
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.Quasicategory.SliceUnderNerve
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.HomSpaceTwoCocycles
import Canon.Lemmas.SSet.CoconeApexFixed
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.NerveColimitExists
import Canon.Models.NerveConeConverse
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.Data.ENat.Lattice

/-!
# Tests for the legs of cones and cocones

The leg of a cocone at a vertex is the component of its cylinder there.  In the nerve of a
category the cocone of a natural family of morphisms has these morphisms for legs and the cone
of a cone of the category has its projections for legs, so the legs are not determined by their
ends.  The limits and colimits of a diagram in the nerve of a preorder are its greatest lower
and least upper bounds, and the limits of the nerve of a functor are those of the functor, with
the same projections: in finite sets `j` copies of a set with `n` elements have a colimit with
`j * n` elements and a limit with `n ^ j`.  In a quasicategory two limits, or two colimits, of one
diagram differ by an invertible edge compatible with the legs, and the limit or colimit of a family
of objects is, with its legs, their product or coproduct in the homotopy category.  The limits and
colimits of one object are the invertible edges into it and out of it.  The colimits of an empty
diagram are the initial objects, so a simplicial set with connected but not contractible mapping
spaces has none.

The legs are compatible with the edges of the diagram and with functors.  A commutative square is a
cocone on its span and a cone on its cospan, and a map on the join of the shape with a point is a
cocone or a cone, with the same legs.  A colimit or limit of objects of a full simplicial subset
that lies there is a colimit or limit there.
-/

namespace InfinityCat.ConeLegSanity

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits

/-- A component is the value of the transposed natural transformation at the degenerate edge at
the vertex. -/
theorem legSimplex_eq {K X : SSet.{u}} (L : ((ihom K).obj ((ihom Δ[1]).obj X)) _⦋0⦌)
    (k : K _⦋0⦌) (t : (Δ[0] : SSet.{u}) _⦋1⦌) :
    legSimplex L k = (uncurry (uncurry (yonedaEquiv.symm L))).app (op ⦋1⦌)
      ((yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), (K.σ 0 k, t)) :
        ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) := by
  have ht : t = (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  subst ht
  have h1 : (yonedaEquiv.symm L).app (op ⦋1⦌)
      ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) =
      ((ihom K).obj ((ihom Δ[1]).obj X)).σ 0 L :=
    (SSet.σ_naturality_apply (yonedaEquiv.symm L) (n := 0) 0 _).trans
      (congrArg (fun z => ((ihom K).obj ((ihom Δ[1]).obj X)).σ 0 z)
        (InitialVertex.yonedaEquiv_symm_app L _))
  rw [legSimplex, uncurry_eq, uncurry_eq]
  refine congrArg (fun z => ((ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋1⦌) (_, z)) ?_
  refine (SSet.σ_naturality_apply ((ihom.ev K).app ((ihom Δ[1]).obj X)) (n := 0) 0
    (k, L)).symm.trans ?_
  exact congrArg (fun z => ((ihom.ev K).app ((ihom Δ[1]).obj X)).app (op ⦋1⦌) (_, z)) h1.symm

/-- Characterisation: the leg of a cocone at `k` is the component at `k` of its cylinder. -/
theorem coconeLeg_eq_coconeCylinder {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (k : K _⦋0⦌) :
    (coconeLeg c k).edge = (coconeCylinder c).app _
      ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) :=
  (legSimplex_eq (coconeLegs c) k ((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
    (Δ[1] : SSet.{u}) ⟶ Δ[0]).app _ (yonedaEquiv (𝟙 Δ[1])))).trans
      ((congrArg (fun M : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj ((ihom Δ[1]).obj X) =>
        (uncurry (uncurry M)).app (op ⦋1⦌) ((yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), (K.σ 0 k,
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[0]).app _
            (yonedaEquiv (𝟙 Δ[1])))) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
        (SSet.yonedaEquiv_symm_comp c (pullback.fst _ _)).symm).trans rfl)

/-- In the nerve of a category, not thin, every natural family of morphisms to an object is the
family of legs of a cocone with that apex. -/
theorem exists_coconeLeg_eq {D : Type u} [SmallCategory D] {K : SSet.{u}}
    (p : K ⟶ nerve D) (a : D) (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
    (hα : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k) :
    ∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = nerveEquiv.symm a ∧
      ∀ k, (coconeLeg c k).edge = ComposableArrows.mk₁ (α k) := by
  obtain ⟨h, h₀, h₁, hl⟩ := InfinityCat.exists_cocone_of_legs p a α hα
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq h (nerveEquiv.symm a) h₀ h₁
  exact ⟨c, hx, fun k => (coconeLeg_eq_coconeCylinder c k).trans (hc ▸ hl k)⟩

/-- In the nerve of a category the cone of a cone has its projections for legs. -/
theorem coneLeg_vertexOf {C J : Type u} [SmallCategory C] [SmallCategory J] {P : J ⥤ C}
    (s : Cone P) (j : J) :
    (coneLeg (NerveConeConverse.vertexOf s) (nerveEquiv.symm j)).edge =
      ComposableArrows.mk₁ (s.π.app j) :=
  ((legSimplex_eq _ _ _).trans rfl).trans (NerveConeConverse.legEdgeAt_vertexOf s j)

/-! ### Limits and colimits in nerves of preorders -/

variable {P : Type u} [Preorder P] {K : SSet.{u}} (p : K ⟶ nerve P)

/-- The colimit object in the nerve of a preorder is a least upper bound. -/
theorem isLUB_apex (c : DiagramColimit p) :
    IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) (nerveEquiv c.apex) :=
  (isColimitCocone_nerve_iff_isLUB p c.1).1 c.2

/-- A diagram in the nerve of a preorder has a colimit exactly when it has a least upper
bound. -/
theorem nonempty_diagramColimit_iff :
    Nonempty (DiagramColimit p) ↔
      ∃ b, IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) b := by
  rw [← NerveColimit.exists_isColimitCocone_iff]
  exact ⟨fun ⟨c⟩ => ⟨c.1, c.2⟩, fun ⟨c, hc⟩ => ⟨⟨c, hc⟩⟩⟩

/-- The limit object in the nerve of a preorder is a greatest lower bound. -/
theorem isGLB_apex (c : DiagramLimit p) :
    IsGLB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) (nerveEquiv c.apex) :=
  (NerveLimit.isLimitCone_iff_isGLB p c.1).1 c.2

/-- A diagram in the nerve of a preorder has a limit exactly when it has a greatest lower
bound. -/
theorem nonempty_diagramLimit_iff :
    Nonempty (DiagramLimit p) ↔
      ∃ b, IsGLB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) b := by
  refine ⟨fun ⟨c⟩ => ⟨_, isGLB_apex p c⟩, fun ⟨b, hb⟩ => ?_⟩
  obtain ⟨c, hc⟩ := (NerveLimit.exists_coneApex_eq_iff p (nerveEquiv.symm b)).2 fun k => by
    rw [Equiv.apply_symm_apply]
    exact hb.1 ⟨k, rfl⟩
  exact ⟨⟨c, (NerveLimit.isLimitCone_iff_isGLB p c).2
    (by rw [hc, Equiv.apply_symm_apply]; exact hb)⟩⟩

/-- Example: every diagram in the nerve of `ℕ∞` has a limit and a colimit. -/
theorem nonempty_diagram_enat {K : SSet.{0}} (p : K ⟶ nerve ℕ∞) :
    Nonempty (DiagramLimit p) ∧ Nonempty (DiagramColimit p) :=
  ⟨(nonempty_diagramLimit_iff p).2 ⟨_, isGLB_sInf _⟩,
    (nonempty_diagramColimit_iff p).2 ⟨_, isLUB_sSup _⟩⟩

/-- The empty diagram in the nerve of `ℕ`. -/
def emptyDiagram : DiscreteDiagram.sset PEmpty.{1} ⟶ nerve ℕ :=
  DiscreteDiagram.hom fun e => e.elim

/-- The diagram of all natural numbers in their nerve. -/
def allNaturals : DiscreteDiagram.sset (Set.univ : Set ℕ) ⟶ nerve ℕ :=
  NerveColimit.setDiagram Set.univ

/-- Non-example and example: in the nerve of `ℕ` the empty diagram has no limit and the colimit
`0`, and the diagram of all natural numbers has no colimit and the limit `0`. -/
theorem diagram_nat :
    IsEmpty (DiagramLimit emptyDiagram) ∧ Nonempty (DiagramColimit emptyDiagram) ∧
      (∀ c : DiagramColimit emptyDiagram, nerveEquiv c.apex = 0) ∧
      IsEmpty (DiagramColimit allNaturals) ∧ Nonempty (DiagramLimit allNaturals) ∧
      ∀ c : DiagramLimit allNaturals, nerveEquiv c.apex = 0 := by
  have h0 : IsLUB (Set.range fun k : (DiscreteDiagram.sset PEmpty.{1}) _⦋0⦌ =>
      nerveEquiv (emptyDiagram.app _ k)) 0 :=
    ⟨by rintro _ ⟨k, -⟩; exact (show PEmpty.{1} from k).elim, fun _ _ => Nat.zero_le _⟩
  have h1 : (Set.range fun k : (DiscreteDiagram.sset (Set.univ : Set ℕ)) _⦋0⦌ =>
      nerveEquiv (allNaturals.app _ k)) = Set.univ := NerveColimit.range_setDiagram _
  have h2 : IsGLB (Set.univ : Set ℕ) 0 :=
    ⟨fun _ _ => Nat.zero_le _, fun _ hb => hb (Set.mem_univ 0)⟩
  refine ⟨⟨fun c => ?_⟩, (nonempty_diagramColimit_iff _).2 ⟨0, h0⟩,
    fun c => (isLUB_apex _ c).unique h0, ⟨fun c => ?_⟩,
    (nonempty_diagramLimit_iff _).2 ⟨0, by rw [h1]; exact h2⟩, fun c => ?_⟩
  · exact Nat.not_succ_le_self _ ((isGLB_apex _ c).2 (show nerveEquiv c.apex + 1 ∈ _ from by
      rintro _ ⟨k, -⟩; exact (show PEmpty.{1} from k).elim))
  · exact Nat.not_succ_le_self _ ((isLUB_apex _ c).1 (show nerveEquiv c.apex + 1 ∈ _ from by
      rw [h1]; exact Set.mem_univ _))
  · have h := isGLB_apex _ c
    rw [h1] at h
    exact h.unique h2

/-- The limits of the nerve of a functor are the limits of the functor, with the same object and
projections. -/
theorem exists_diagramLimit_nerveMap {C J : Type u} [SmallCategory C] [SmallCategory J]
    {F : J ⥤ C} (s : Cone F) (hs : IsLimit s) :
    ∃ d : DiagramLimit (nerveMap F), d.apex = nerveEquiv.symm s.pt ∧
      ∀ j, (d.leg (nerveEquiv.symm j)).edge = ComposableArrows.mk₁ (s.π.app j) := by
  have hpt : s.pt = (HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic.coneOf
      (NerveConeConverse.vertexOf s)).pt :=
    ((congrArg nerveEquiv (NerveConeConverse.coneApex_vertexOf s)).trans
      (Equiv.apply_symm_apply _ _)).symm
  refine ⟨⟨NerveConeConverse.vertexOf s, ?_⟩, NerveConeConverse.coneApex_vertexOf s,
    coneLeg_vertexOf s⟩
  refine HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic.isLimitCone_of_isLimit
    _ (HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic.isLimit_of_arrow_eq hs
      hpt.symm fun j => ?_)
  exact (congrArg (fun A : ComposableArrows C 1 => Arrow.mk (A.map' 0 1))
    ((HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic.edge_eq_mk₁ _).symm.trans
      (NerveConeConverse.legEdgeAt_vertexOf s j)))

/-- The colimits of the nerve of a functor contain those of the functor, with the same object
and structure maps. -/
theorem exists_diagramColimit_nerveMap {C J : Type u} [SmallCategory C] [SmallCategory J]
    {F : J ⥤ C} (s : Cocone F) (hs : IsColimit s) :
    ∃ d : DiagramColimit (nerveMap F), d.apex = nerveEquiv.symm s.pt ∧
      ∀ j, (d.leg (nerveEquiv.symm j)).edge = ComposableArrows.mk₁ (s.ι.app j) := by
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (InfinityCat.nerveCocone s)
    (nerveEquiv.symm s.pt) (InfinityCat.ι₀_nerveCocone s) (InfinityCat.ι₁_nerveCocone s)
  refine ⟨⟨c, (isColimitCocone_nerve_iff_infinityCat c).2
    (by rw [hc, hx]; exact (InfinityCat.isColimitCocone_nerveCocone_iff s).2 ⟨hs⟩)⟩, hx,
      fun j => ?_⟩
  exact (coconeLeg_eq_coconeCylinder c _).trans (hc ▸
    (InfinityCat.component_eq_app_σ (InfinityCat.nerveCocone s) (nerveEquiv.symm j)).symm.trans
      (InfinityCat.component_nerveHomotopy s.ι j))

/-- Conversely every limit of the nerve of a functor is a limit of the functor: its object with
its projections is a limit cone in the category, not merely a weakly final one. -/
theorem exists_isLimit_of_diagramLimit {C J : Type u} [SmallCategory C] [SmallCategory J]
    {F : J ⥤ C} (d : DiagramLimit (nerveMap F)) :
    ∃ s : Cone F, Nonempty (IsLimit s) ∧ nerveEquiv.symm s.pt = d.apex ∧
      ∀ j, (d.leg (nerveEquiv.symm j)).edge = ComposableArrows.mk₁ (s.π.app j) :=
  ⟨HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic.coneOf d.1,
    NerveConeConverse.isLimit_coneOf_of_isLimitCone d.1 d.2, Equiv.symm_apply_apply _ _,
    fun j => ((legSimplex_eq _ _ _).trans rfl).trans
      (HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic.edge_eq_mk₁
        (HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic.legEdgeAt d.1
          (nerveEquiv.symm j)))⟩

/-- Conversely every colimit of the nerve of a functor is a colimit of the functor: its object
with its structure maps is a colimit cocone in the category, not merely a weakly initial one. -/
theorem exists_isColimit_of_diagramColimit {C J : Type u} [SmallCategory C] [SmallCategory J]
    {F : J ⥤ C} (d : DiagramColimit (nerveMap F)) :
    ∃ s : Cocone F, Nonempty (IsColimit s) ∧ nerveEquiv.symm s.pt = d.apex ∧
      ∀ j, (d.leg (nerveEquiv.symm j)).edge = ComposableArrows.mk₁ (s.ι.app j) := by
  obtain ⟨s, hs, hpt⟩ := InfinityCat.exists_nerveCocone_eq (coconeCylinder d.1) (coconeApex d.1)
    (ι₀_coconeCylinder d.1) (ι₁_coconeCylinder d.1)
  refine ⟨s, (InfinityCat.isColimitCocone_nerveCocone_iff s).1
    (by rw [hs, hpt]; exact (isColimitCocone_nerve_iff_infinityCat d.1).1 d.2), hpt, fun j => ?_⟩
  exact (coconeLeg_eq_coconeCylinder d.1 _).trans (hs ▸
    (InfinityCat.component_eq_app_σ (InfinityCat.nerveCocone s) (nerveEquiv.symm j)).symm.trans
      (InfinityCat.component_nerveHomotopy s.ι j))

/-! ### Sums and powers of finite sets -/

/-- The diagram in finite sets on `j` points, constant at the set of `n` elements. -/
def copies (j n : ℕ) : Discrete (Fin j) ⥤ FintypeCat.Skeleton.{0} :=
  (Functor.const _).obj (FintypeCat.Skeleton.mk n)

/-- The disjoint union of `j` copies of the set of `n` elements, with its inclusions. -/
def sum (j n : ℕ) : Cocone (copies j n) where
  pt := FintypeCat.Skeleton.mk (j * n)
  ι := Discrete.natTrans fun i x => ⟨finProdFinEquiv (i.as, x.down)⟩

/-- The disjoint union is a colimit. -/
def isColimitSum (j n : ℕ) : IsColimit (sum j n) where
  desc t := fun y => t.ι.app ⟨(finProdFinEquiv.symm y.down).1⟩ ⟨(finProdFinEquiv.symm y.down).2⟩
  fac t i := funext fun x => by
    change t.ι.app ⟨(finProdFinEquiv.symm (finProdFinEquiv (i.as, x.down))).1⟩
      ⟨(finProdFinEquiv.symm (finProdFinEquiv (i.as, x.down))).2⟩ = t.ι.app i x
    rw [Equiv.symm_apply_apply]
  uniq _ m hm := funext fun y => by
    have h := congrFun (hm ⟨(finProdFinEquiv.symm y.down).1⟩) ⟨(finProdFinEquiv.symm y.down).2⟩
    refine Eq.trans ?_ h
    exact congrArg m (ULift.ext _ _ (finProdFinEquiv.apply_symm_apply y.down).symm)

/-- The set of functions from `j` points to the set of `n` elements, with its evaluations. -/
def power (j n : ℕ) : Cone (copies j n) where
  pt := FintypeCat.Skeleton.mk (n ^ j)
  π := Discrete.natTrans fun i x => ⟨finFunctionFinEquiv.symm x.down i.as⟩

/-- The set of functions is a limit. -/
def isLimitPower (j n : ℕ) : IsLimit (power j n) where
  lift t := fun y => ⟨finFunctionFinEquiv fun i => (t.π.app ⟨i⟩ y).down⟩
  fac t i := funext fun x => ULift.ext _ _
    (congrFun (finFunctionFinEquiv.symm_apply_apply fun i => (t.π.app ⟨i⟩ x).down) i.as)
  uniq t _ hm := funext fun y => ULift.ext _ _ (finFunctionFinEquiv.symm.injective
    ((funext fun i => congrArg ULift.down (congrFun (hm ⟨i⟩) y)).trans
      (finFunctionFinEquiv.symm_apply_apply fun i => (t.π.app ⟨i⟩ y).down).symm))

/-- Example: the colimit of `j` copies of a set with `n` elements has `j * n` elements and their
limit has `n ^ j`. -/
theorem len_apex_copies (j n : ℕ) :
    Nonempty (DiagramColimit (nerveMap (copies j n))) ∧
      (∀ d : DiagramColimit (nerveMap (copies j n)), (nerveEquiv d.apex).len = j * n) ∧
      Nonempty (DiagramLimit (nerveMap (copies j n))) ∧
      ∀ d : DiagramLimit (nerveMap (copies j n)), (nerveEquiv d.apex).len = n ^ j := by
  refine ⟨?_, fun d => ?_, ?_, fun d => ?_⟩
  · obtain ⟨d, -⟩ := exists_diagramColimit_nerveMap _ (isColimitSum j n)
    exact ⟨d⟩
  · obtain ⟨s, ⟨hs⟩, h, -⟩ := exists_isColimit_of_diagramColimit d
    rw [← h, Equiv.apply_symm_apply]
    exact congrArg FintypeCat.Skeleton.len (FintypeCat.Skeleton.is_skeletal
      ⟨hs.coconePointUniqueUpToIso (isColimitSum j n)⟩)
  · obtain ⟨d, -⟩ := exists_diagramLimit_nerveMap _ (isLimitPower j n)
    exact ⟨d⟩
  · obtain ⟨s, ⟨hs⟩, h, -⟩ := exists_isLimit_of_diagramLimit d
    rw [← h, Equiv.apply_symm_apply]
    exact congrArg FintypeCat.Skeleton.len (FintypeCat.Skeleton.is_skeletal
      ⟨hs.conePointUniqueUpToIso (isLimitPower j n)⟩)

/-! ### Uniqueness, products and coproducts in a quasicategory -/

/-- In a quasicategory two colimits of a diagram differ by an invertible edge between their
objects that carries the structure maps of the one to those of the other. -/
theorem exists_isInvertibleEdge_diagramColimit {K X : SSet.{u}} [Quasicategory X] {p : K ⟶ X}
    (c c' : DiagramColimit p) :
    ∃ a : Edge c.apex c'.apex, IsInvertibleEdge a ∧ ∀ k : K _⦋0⦌, ∃ d : Edge (p.app _ k) c'.apex,
      Nonempty (Edge.CompStruct (c.leg k) a d) ∧
        Nonempty (Edge.CompStruct (Edge.id _) (c'.leg k) d) :=
  CatTransfer.exists_edge_of_diagramColimit c c'

/-- In a quasicategory two limits of a diagram differ by an invertible edge between their
objects that carries the projections of the one to those of the other. -/
theorem exists_isInvertibleEdge_diagramLimit {K X : SSet.{u}} [Quasicategory X] {p : K ⟶ X}
    (c c' : DiagramLimit p) :
    ∃ a : Edge c.apex c'.apex, IsInvertibleEdge a ∧ ∀ k : K _⦋0⦌, ∃ d : Edge c.apex (p.app _ k),
      Nonempty (Edge.CompStruct a (c'.leg k) d) ∧
        Nonempty (Edge.CompStruct (c.leg k) (Edge.id _) d) :=
  CatTransfer.exists_edge_of_diagramLimit c c'

/-- A colimit cylinder on a family of vertices is, with its edges, a coproduct in the homotopy
category. -/
theorem nonempty_isColimit_cofan_of_cylinder {S : Type u} {X : SSet.{u}} [Quasicategory X]
    {h : DiscreteDiagram.sset S ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x)
    {a : S → X _⦋0⦌} (e : ∀ s, Edge (a s) x) (ha : ∀ s, (ι₀ ≫ h).app (op ⦋0⦌) s = a s)
    (he : ∀ s : S, (e s).edge = h.app (op ⦋1⦌) (s, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :
    Nonempty (IsColimit (Cofan.mk (homotopyObj x) fun s => homotopyHom (e s))) := by
  obtain rfl : (fun s => (ι₀ ≫ h).app (op ⦋0⦌) s) = a := funext ha
  obtain rfl : (fun s => DiscreteDiagram.leg hh s) = e := funext fun s => Edge.ext (he s).symm
  exact DiscreteDiagram.nonempty_isColimit_cofan hh

/-- In a quasicategory the colimit of a family of objects is, with its structure maps, their
coproduct in the homotopy category. -/
theorem nonempty_isColimit_cofan {S : Type u} {X : SSet.{u}} [Quasicategory X]
    {p : DiscreteDiagram.sset S ⟶ X} (d : DiagramColimit p) :
    Nonempty (IsColimit (Cofan.mk (homotopyObj d.apex) fun s : S => homotopyHom (d.leg s))) :=
  nonempty_isColimit_cofan_of_cylinder (isColimitCocone_of_sset d.2) _
    (fun s => by rw [ι₀_coconeCylinder]) fun s => coconeLeg_edge_eq_coconeCylinder d.1 s

/-- In a quasicategory the limit of a family of objects is, with its projections, their product in
the homotopy category. -/
theorem nonempty_isLimit_fan {S : Type u} {X : SSet.{u}} [Quasicategory X]
    {p : DiscreteDiagram.sset S ⟶ X} (d : DiagramLimit p) :
    Nonempty (IsLimit (Fan.mk (homotopyObj d.apex) fun s : S => homotopyHom (d.leg s))) := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  refine (nonempty_isLimit_fan_iff_oppositeEdge _).2 ?_
  have h := isColimitCocone_of_sset ((isLimitCone_iff_isColimitCocone_coneOpIso _ p d.1).1 d.2)
  rw [coconeApex_coneOpIso, coconeCylinder_coneOpIso] at h
  refine nonempty_isColimit_cofan_of_cylinder (S := S) h _ (fun s => ?_) fun s => ?_
  · have e : ι₀ ≫ opCylinder _ ≫ opFunctor.map (coneCylinder d.1) = opFunctor.map p := by
      rw [reassoc_of% ι₀_opCylinder, ← Functor.map_comp, ι₁_coneCylinder]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) s) e
  · change opObjEquiv.symm (coneLeg d.1 s).edge = _
    rw [coneLeg_edge_eq_coneCylinder]
    refine congrArg (fun z => opObjEquiv.symm ((coneCylinder d.1).app (op ⦋1⦌) z))
      (Prod.ext rfl ?_)
    exact asOrderHom_injective fun i => (Fin.rev_rev i).symm

/-! ### Contractible, not merely connected, mapping spaces -/

/-- The colimit objects of an empty diagram, in any simplicial set, are the apexes of the
initial objects of the slice `sliceUnder p` defined with joins: its initial objects. -/
theorem exists_diagramColimit_empty_iff {K X : SSet.{u}} (hK : IsInitial K) (p : K ⟶ X)
    (x : X _⦋0⦌) :
    ((∃ c : DiagramColimit p, c.apex = x) ↔ IsHomInitial X x) ∧
      ((∃ c : DiagramColimit p, c.apex = x) ↔
        ∃ c' : (sliceUnder p) _⦋0⦌, sliceUnder.apex c' = x ∧
          IsHomInitial (sliceUnder p) c') := by
  have h : (∃ c : DiagramColimit p, c.apex = x) ↔ IsHomInitial X x := by
    refine ⟨fun ⟨c, hc⟩ => hc ▸ (isColimitCocone_iff_isHomInitial_of_isInitial hK p c.1).1 c.2,
      fun hx => ?_⟩
    obtain ⟨c, hc⟩ := (coconeApex_bijective_of_isInitial hK p).2 x
    exact ⟨⟨c, (isColimitCocone_iff_isHomInitial_of_isInitial hK p c).2 (hc ▸ hx)⟩, hc⟩
  refine ⟨h, h.trans ⟨fun hx => ?_, fun ⟨c', hc', hi⟩ =>
    hc' ▸ (sliceUnder.isHomInitial_iff_apex hK p c').1 hi⟩⟩
  obtain ⟨c', hc'⟩ := sliceUnder.exists_apex_eq hK p x
  exact ⟨c', hc', (sliceUnder.isHomInitial_iff_apex hK p c').2 (hc' ▸ hx)⟩

/-- The limit objects of an empty diagram, in any simplicial set, are its final objects. -/
theorem exists_diagramLimit_empty_iff {K X : SSet.{u}} (hK : IsInitial K) (p : K ⟶ X)
    (x : X _⦋0⦌) : (∃ c : DiagramLimit p, c.apex = x) ↔ IsHomTerminal X x := by
  refine ⟨fun ⟨c, hc⟩ => hc ▸ (isHomTerminal_coneSpace_iff_of_isInitial hK p c.1).1 c.2,
    fun hx => ?_⟩
  obtain ⟨c, hc⟩ := exists_coneApex_eq_of_isInitial hK p x
  exact ⟨⟨c, (isHomTerminal_coneSpace_iff_of_isInitial hK p c).2 (hc ▸ hx)⟩, hc⟩

/-- Non-example: in the infinity-category of `2`-cocycles, a model of `K(ℤ/2, 2)`, every mapping
space has exactly one vertex, so its only object is initial and final up to homotopy, and the
empty diagram has neither a colimit nor a limit. -/
theorem isEmpty_diagram_twoCocycles {K : SSet.{0}} (hK : IsInitial K)
    (p : K ⟶ (HigherCat.twoCocycles : SSet.{0})) :
    (∀ v w, Nonempty (Unique ((homSpace (HigherCat.twoCocycles : SSet.{0}) v w) _⦋0⦌))) ∧
      IsEmpty (DiagramColimit p) ∧ IsEmpty (DiagramLimit p) :=
  ⟨HigherCat.nonempty_unique_homSpace_twoCocycles_vertex,
    ⟨fun c => HigherCat.not_trivialFibrations_toUnit_homSpace_twoCocycles _ _
      ((exists_diagramColimit_empty_iff hK p c.apex).1.1 ⟨c, rfl⟩ c.apex)⟩,
    ⟨fun c => HigherCat.not_trivialFibrations_toUnit_homSpace_twoCocycles _ _
      ((exists_diagramLimit_empty_iff hK p c.apex).1 ⟨c, rfl⟩ c.apex)⟩⟩

/-- In a quasicategory the colimits of a diagram form a contractible space: the full simplicial
subset of cocones on the colimit cocones is contractible as soon as there is one. -/
theorem trivialFibrations_toUnit_colimits {K X : SSet.{u}} [Quasicategory X] {p : K ⟶ X}
    (c : DiagramColimit p) :
    trivialFibrations (toUnit
      (fullSubcomplex (coconeSpace p) {d | SSet.IsColimitCocone d} : SSet.{u})) := by
  have := quasicategory_coconeSpace p
  have hP : {d : (coconeSpace p) _⦋0⦌ | SSet.IsColimitCocone d} = {d | IsStronglyInitial d} :=
    Set.ext fun d => ⟨fun h => isStronglyInitial_of_isHomInitial h, fun h => h.isHomInitial⟩
  rw [hP, trivialFibrations_toUnit_iff_boundary]
  rintro (_ | n) σ
  · exact ⟨SSet.yonedaEquiv.symm ⟨c.1,
      (vertex_mem_fullSubcomplex_iff _).2 (isStronglyInitial_of_isHomInitial c.2)⟩, by ext⟩
  · exact exists_boundary_extension_stronglyInitial _ n σ

/-- In a quasicategory the limits of a diagram form a contractible space: the full simplicial
subset of cones on the limit cones is contractible as soon as there is one. -/
theorem trivialFibrations_toUnit_limits {K X : SSet.{u}} [Quasicategory X] {p : K ⟶ X}
    (c : DiagramLimit p) :
    trivialFibrations (toUnit
      (fullSubcomplex (coneSpace p) {d | IsLimitOfDiagram p d} : SSet.{u})) := by
  have := quasicategory_coneSpace p
  rw [trivialFibrations_toUnit_iff_boundary]
  rintro (_ | n) σ
  · exact ⟨SSet.yonedaEquiv.symm ⟨c.1, (vertex_mem_fullSubcomplex_iff _).2 c.2⟩, by ext⟩
  have hv : ∀ b : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌,
      IsLimitOfDiagram p ((σ ≫ Subcomplex.ι _).app _ b) := fun b =>
    (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ b).2
  obtain ⟨τ, hτ⟩ := (isStronglyFinal_iff_isHomTerminal _).2 (hv (boundaryVertex n (Fin.last _)))
    n (σ ≫ Subcomplex.ι _) rfl
  refine ⟨Subcomplex.lift τ (range_le_fullSubcomplex τ fun b => ?_), ?_⟩
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    have h := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ coneSpace p =>
      φ.app (op ⦋0⦌) (boundaryVertex n i)) hτ
    exact h ▸ hv (boundaryVertex n i)
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hτ]

/-- Agreement with the slice defined with joins, for every functor between categories: the
colimit objects are the apexes of the colimit vertices of `sliceUnder`. -/
theorem exists_diagramColimit_nerveMap_iff_sliceUnder {C J : Type u} [SmallCategory C]
    [SmallCategory J] {F : J ⥤ C} (x : C) :
    (∃ d : DiagramColimit (nerveMap F), d.apex = nerveEquiv.symm x) ↔
      ∃ c : (sliceUnder (nerveMap F)) _⦋0⦌,
        sliceUnder.apex c = nerveEquiv.symm x ∧ IsColimitVertex c := by
  rw [sliceUnder.exists_isColimitVertex_nerveMap_iff]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨s, hs, hpt, -⟩ := exists_isColimit_of_diagramColimit d
    exact ⟨s, nerveEquiv.symm.injective (hpt.trans hd), hs⟩
  · rintro ⟨s, rfl, ⟨hs⟩⟩
    obtain ⟨d, hd, -⟩ := exists_diagramColimit_nerveMap s hs
    exact ⟨d, hd⟩

/-! ### Cones as natural transformations, as squares and as maps on a join -/

section Legs

open FurtherNotions

variable {K X Y : SSet.{u}}

/-- Characterisation: the leg of a cone at `k` is the component at `k` of its cylinder. -/
theorem coneLeg_eq_coneCylinder {p : K ⟶ X} (c : ConeOver p) (k : K _⦋0⦌) :
    (coneLeg c k).edge = (coneCylinder c).app _
      ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) :=
  (legSimplex_eq (coneLegs c) k ((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
    (Δ[1] : SSet.{u}) ⟶ Δ[0]).app _ (yonedaEquiv (𝟙 Δ[1])))).trans
      ((congrArg (fun M : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj ((ihom Δ[1]).obj X) =>
        (uncurry (uncurry M)).app (op ⦋1⦌) ((yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), (K.σ 0 k,
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[0]).app _
            (yonedaEquiv (𝟙 Δ[1])))) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
        (SSet.yonedaEquiv_symm_comp c (pullback.fst _ _)).symm).trans rfl)

/-- The projections of every limit are the components of the cylinder of its cone. -/
theorem diagramLimit_leg_eq_coneCylinder {p : K ⟶ X} (d : DiagramLimit p) (k : K _⦋0⦌) :
    (d.leg k).edge = (coneCylinder d.1).app _
      ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) :=
  coneLeg_eq_coneCylinder d.1 k

/-- The structure maps of every colimit are the components of the cylinder of its cocone. -/
theorem diagramColimit_leg_eq_coconeCylinder {p : K ⟶ X} (d : DiagramColimit p) (k : K _⦋0⦌) :
    (d.leg k).edge = (coconeCylinder d.1).app _
      ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) :=
  coconeLeg_eq_coconeCylinder d.1 k

/-- The structure maps of a cocone are compatible with the diagram: for an edge `e` of `K` from
`k` to `k'` the map `p e` followed by the leg at `k'` is the leg at `k`. -/
theorem exists_compStruct_coconeLeg {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) {k k' : K _⦋0⦌}
    (e : Edge k k') : ∃ d : Edge (p.app _ k) (coconeApex c),
      Nonempty (Edge.CompStruct (e.map p) (coconeLeg c k') d) ∧
        Nonempty (Edge.CompStruct (coconeLeg c k) (Edge.id _) d) := by
  obtain ⟨⟨h₀, h₁⟩, hk, hk'⟩ := HomotopyPrism.app_intervalEdge (coconeCylinder c) e
  rw [ι₀_coconeCylinder] at h₀
  rw [ι₁_coconeCylinder] at h₁
  exact CatTransfer.exists_compStruct_square _ (e₀ := e.map p) (f₁ := Edge.id (coconeApex c)) h₀
    (hk'.trans (coconeLeg_eq_coconeCylinder c k').symm)
    (hk.trans (coconeLeg_eq_coconeCylinder c k).symm)
    (h₁.trans (CatTransfer.const_app_one _ _))

/-- The projections of a cone are compatible with the diagram: for an edge `e` of `K` from `k` to
`k'` the leg at `k` followed by the map `p e` is the leg at `k'`. -/
theorem exists_compStruct_coneLeg {p : K ⟶ X} (c : ConeOver p) {k k' : K _⦋0⦌}
    (e : Edge k k') : ∃ d : Edge (coneApex c) (p.app _ k'),
      Nonempty (Edge.CompStruct (coneLeg c k) (e.map p) d) ∧
        Nonempty (Edge.CompStruct (Edge.id _) (coneLeg c k') d) := by
  obtain ⟨⟨h₀, h₁⟩, hk, hk'⟩ := HomotopyPrism.app_intervalEdge (coneCylinder c) e
  rw [ι₀_coneCylinder] at h₀
  rw [ι₁_coneCylinder] at h₁
  obtain ⟨d, hd, hd'⟩ := CatTransfer.exists_compStruct_square _ (e₀ := Edge.id (coneApex c))
    (f₁ := e.map p) (h₀.trans (CatTransfer.const_app_one _ _))
    (hk'.trans (coneLeg_eq_coneCylinder c k').symm)
    (hk.trans (coneLeg_eq_coneCylinder c k).symm) h₁
  exact ⟨d, hd', hd⟩

/-- The three vertices of the span `y ← x → z`, in the order `x`, `y`, `z`. -/
noncomputable def spanVertex : Fin 3 → (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
  ![horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 0), horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1),
    horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1)]

/-- The three vertices of the cospan `x → z ← y`, in the order `x`, `y`, `z`. -/
noncomputable def cospanVertex : Fin 3 → (Λ[2, 2] : SSet.{u}) _⦋0⦌ :=
  ![horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0), horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0),
    horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1)]

/-- Example: a commutative square is a cocone on its span.  Its last corner is the apex, and the
structure maps are its last two sides and, at the first corner, its diagonal. -/
theorem exists_coconeLeg_square (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X) :
    ∃ c : (coconeSpace (hornSpan ((unitSquareEdge 0 0 1 0).map z)
        ((unitSquareEdge 0 0 0 1).map z))) _⦋0⦌,
      coconeApex c = z.app _ (unitSquareVertex 1 1) ∧
        (coconeLeg c (spanVertex 1)).edge = ((unitSquareEdge 1 0 1 1).map z).edge ∧
        (coconeLeg c (spanVertex 2)).edge = ((unitSquareEdge 0 1 1 1).map z).edge ∧
        (coconeLeg c (spanVertex 0)).edge = ((unitSquareEdge 0 0 1 1).map z).edge := by
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (spanCollapse ≫ z) _ (ι₀_spanCollapse_comp z)
    (ι₁_spanCollapse_comp z)
  have h₁ : ∀ i : Fin 2, (coconeLeg c (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm i))).edge =
      z.app _ ((lift squareMax (snd _ _) : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _).app (op ⦋1⦌)
        ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i), yonedaEquiv (𝟙 Δ[1]))) := fun i => by
    rw [coconeLeg_eq_coconeCylinder, hc, ← ι₀₁_spanCollapse, ← σ_naturality_apply]
    rfl
  have h₂ : (coconeLeg c (horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1))).edge =
      z.app _ ((lift (snd _ _) squareMax : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _).app (op ⦋1⦌)
        ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 1), yonedaEquiv (𝟙 Δ[1]))) := by
    rw [coconeLeg_eq_coconeCylinder, hc, ← ι₀₂_spanCollapse, ← σ_naturality_apply]
    rfl
  refine ⟨c, hx, (h₁ 1).trans ?_, h₂.trans ?_, (h₁ 0).trans ?_⟩ <;>
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- Example: a commutative square is a cone on its cospan.  Its first corner is the apex, and the
projections are its first two sides and, at the last corner, its diagonal. -/
theorem exists_coneLeg_square (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X) :
    ∃ c : ConeOver (hornCospan ((unitSquareEdge 1 0 1 1).map z) ((unitSquareEdge 0 1 1 1).map z)),
      coneApex c = z.app _ (unitSquareVertex 0 0) ∧
        (coneLeg c (cospanVertex 0)).edge = ((unitSquareEdge 0 0 1 0).map z).edge ∧
        (coneLeg c (cospanVertex 1)).edge = ((unitSquareEdge 0 0 0 1).map z).edge ∧
        (coneLeg c (cospanVertex 2)).edge = ((unitSquareEdge 0 0 1 1).map z).edge := by
  obtain ⟨c, hc, hx⟩ := exists_coneCylinder_eq (p := hornCospan _ _) (cospanCollapse ≫ z) _
    (ι₀_cospanCollapse_comp z) (ι₁_cospanCollapse_comp z)
  have h₁ : ∀ i : Fin 2, (coneLeg c (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm i))).edge =
      z.app _ ((lift (snd _ _) squareMin : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _).app (op ⦋1⦌)
        ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i), yonedaEquiv (𝟙 Δ[1]))) := fun i => by
    rw [coneLeg_eq_coneCylinder, hc, ← ι₀₂_cospanCollapse, ← σ_naturality_apply]
    rfl
  have h₂ : (coneLeg c (horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0))).edge =
      z.app _ ((lift squareMin (snd _ _) : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _).app (op ⦋1⦌)
        ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), yonedaEquiv (𝟙 Δ[1]))) := by
    rw [coneLeg_eq_coneCylinder, hc, ← ι₁₂_cospanCollapse, ← σ_naturality_apply]
    rfl
  refine ⟨c, hx, (h₁ 0).trans ?_, h₂.trans ?_, (h₁ 1).trans ?_⟩ <;>
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- Agreement with the slice defined with joins: every vertex of `sliceUnder p`, a map on the join
of `K` and a point that extends `p`, is a cocone with the same apex and structure maps. -/
theorem exists_coconeLeg_of_sliceUnder {p : K ⟶ X} (v : (sliceUnder p) _⦋0⦌) :
    ∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = sliceUnder.apex v ∧
      ∀ k : K _⦋0⦌, (coconeLeg c k).edge = v.1.app (op (WithInitial.of ⦋0⦌)) k := by
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (JoinCones.sliceUnderCylinder v)
    (sliceUnder.apex v) (JoinCones.ι₀_sliceUnderCylinder v) (JoinCones.ι₁_sliceUnderCylinder v)
  exact ⟨c, hx, fun k => (coconeLeg_eq_coconeCylinder c k).trans
    (hc ▸ JoinCones.sliceUnderCylinder_app_edge v k)⟩

/-- Agreement with the slice defined with joins: every vertex of `sliceOver p`, a map on the join
of a point and `K` that extends `p`, is a cone with the same apex and projections. -/
theorem exists_coneLeg_of_sliceOver {p : K ⟶ X} (v : (sliceOver p) _⦋0⦌) :
    ∃ c : ConeOver p, coneApex c = JoinCones.overApex v ∧
      ∀ k : K _⦋0⦌, (coneLeg c k).edge = v.1.app (op (WithInitial.of ⦋0⦌)) k := by
  obtain ⟨c, hc, hx⟩ := exists_coneCylinder_eq (JoinCones.sliceOverCylinder v)
    (JoinCones.overApex v) (JoinCones.ι₀_sliceOverCylinder v) (JoinCones.ι₁_sliceOverCylinder v)
  exact ⟨c, hx, fun k => (coneLeg_eq_coneCylinder c k).trans
    (hc ▸ JoinCones.sliceOverCylinder_app_edge v k)⟩

/-- A component is carried along by a map of simplicial sets. -/
theorem legSimplex_map (F : X ⟶ Y) (L : ((ihom K).obj ((ihom Δ[1]).obj X)) _⦋0⦌) (k : K _⦋0⦌) :
    legSimplex (((ihom K).map ((ihom Δ[1]).map F)).app _ L) k = F.app _ (legSimplex L k) := by
  have h₁ := congrArg (fun φ : K ⊗ (ihom K).obj ((ihom Δ[1]).obj X) ⟶ (ihom Δ[1]).obj Y =>
    φ.app (op ⦋0⦌) (k, L)) (ihom.ev_naturality K ((ihom Δ[1]).map F))
  have h₂ := congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (ihom Δ[1]).obj X ⟶ Y =>
    φ.app (op ⦋1⦌) (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), ((ihom Δ[1]).obj X).σ 0
      (((ihom.ev K).app ((ihom Δ[1]).obj X)).app (op ⦋0⦌) (k, L))))
        (ihom.ev_naturality (Δ[1] : SSet.{u}) F)
  refine Eq.trans ?_ h₂
  change ((ihom.ev (Δ[1] : SSet.{u})).app Y).app (op ⦋1⦌) (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
      ((ihom Δ[1]).obj Y).σ 0 (((ihom.ev K).app ((ihom Δ[1]).obj Y)).app (op ⦋0⦌)
        (k, ((ihom K).map ((ihom Δ[1]).map F)).app (op ⦋0⦌) L))) =
    ((ihom.ev (Δ[1] : SSet.{u})).app Y).app (op ⦋1⦌) (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
      ((ihom Δ[1]).map F).app (op ⦋1⦌) (((ihom Δ[1]).obj X).σ 0
        (((ihom.ev K).app ((ihom Δ[1]).obj X)).app (op ⦋0⦌) (k, L))))
  rw [σ_naturality_apply]
  exact congrArg (fun z => ((ihom.ev (Δ[1] : SSet.{u})).app Y).app (op ⦋1⦌)
    (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), ((ihom Δ[1]).obj Y).σ 0 z)) h₁

/-- A functor carries the structure maps of a cocone to those of its image. -/
theorem coconeLeg_coconeSpaceMap (F : X ⟶ Y) {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    (coconeLeg ((SSet.coconeSpaceMap F p).app _ c) k).edge = F.app _ (coconeLeg c k).edge :=
  (congrArg (fun L => legSimplex L k) (coconeLegs_coconeSpaceMap F p c)).trans
    (legSimplex_map F _ k)

/-- A functor carries the projections of a cone to those of its image. -/
theorem coneLeg_coneSpaceMap (F : X ⟶ Y) {p : K ⟶ X} (c : ConeOver p) (k : K _⦋0⦌) :
    (coneLeg ((SSet.coneSpaceMap F p).app _ c) k).edge = F.app _ (coneLeg c k).edge :=
  (congrArg (fun L => legSimplex L k) (coneLegs_coneSpaceMap F p c)).trans (legSimplex_map F _ k)

/-- If the object of a colimit in `X` of a diagram in a full simplicial subset lies there, the
colimit is one in the subset. -/
theorem exists_diagramColimit_fullSubcomplex {A : Set (X _⦋0⦌)}
    {p : K ⟶ (fullSubcomplex X A : SSet.{u})} (d : DiagramColimit (p ≫ (fullSubcomplex X A).ι))
    (hd : d.apex ∈ A) : ∃ d' : DiagramColimit p, d'.apex.1 = d.apex ∧
      ∀ k, (d'.leg k).edge.1 = (d.leg k).edge := by
  obtain ⟨c, hc, hx, hc'⟩ := (isFullInclusion_infinityCat_fullSubcomplex A).exists_isColimitCocone p
    d.2 (x := ⟨d.apex, (vertex_mem_fullSubcomplex_iff _).2 hd⟩) rfl
  refine ⟨⟨c, hc'⟩, congrArg Subtype.val hx, fun k => ?_⟩
  exact (coconeLeg_coconeSpaceMap (fullSubcomplex X A).ι c k).symm.trans
    (congrArg (fun e => legSimplex (coconeLegs e) k) hc)

/-- If the object of a limit in `X` of a diagram in a full simplicial subset lies there, the limit
is one in the subset. -/
theorem exists_diagramLimit_fullSubcomplex {A : Set (X _⦋0⦌)}
    {p : K ⟶ (fullSubcomplex X A : SSet.{u})} (d : DiagramLimit (p ≫ (fullSubcomplex X A).ι))
    (hd : d.apex ∈ A) : ∃ d' : DiagramLimit p, d'.apex.1 = d.apex ∧
      ∀ k, (d'.leg k).edge.1 = (d.leg k).edge := by
  obtain ⟨c, hc, hx, hc'⟩ := (isFullInclusion_infinityCat_fullSubcomplex A).exists_isLimitCone p
    d.2 (x := ⟨d.apex, (vertex_mem_fullSubcomplex_iff _).2 hd⟩) rfl
  refine ⟨⟨c, hc'⟩, congrArg Subtype.val hx, fun k => ?_⟩
  exact (coneLeg_coneSpaceMap (fullSubcomplex X A).ι c k).symm.trans
    (congrArg (fun e => legSimplex (coneLegs e) k) hc)

end Legs

/-! ### Limits and colimits of one object -/

/-- A map from the cylinder of a point is determined by its edge. -/
theorem eq_constEdge {X : SSet.{u}} {x y : X _⦋0⦌} (h : (Δ[0] ⊗ Δ[1] : SSet.{u}) ⟶ X)
    (e : Edge x y) (k : (Δ[0] : SSet.{u}) _⦋0⦌)
    (he : h.app (op ⦋1⦌) ((Δ[0] : SSet.{u}).σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = e.edge) :
    h = constEdge (Δ[0] : SSet.{u}) e := by
  have h' : h = snd _ _ ≫ yonedaEquiv.symm (h.app (op ⦋1⦌)
      ((Δ[0] : SSet.{u}).σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) := by
    have : yonedaEquiv.symm (h.app (op ⦋1⦌)
        ((Δ[0] : SSet.{u}).σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
          lift (SSet.const k) (𝟙 Δ[1]) ≫ h := by
      rw [Equiv.symm_apply_eq]
      refine congrArg (h.app (op ⦋1⦌)) (Prod.ext ?_ rfl)
      exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
    rw [this]
    ext d ⟨a, b⟩
    refine congrArg (h.app d) (Prod.ext ?_ rfl)
    exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  rw [h', he, constEdge]

/-- An edge is a colimit cocone on its source exactly when it is invertible. -/
theorem isColimitCocone_constEdge_iff {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (e : Edge x y) :
    InfinityCat.IsColimitCocone (constEdge (Δ[0] : SSet.{u}) e) y ↔ IsInvertibleEdge e := by
  have h : MapEdge.cls (SSet.const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) (comp_const _ _)
      (comp_const _ _) = 𝟙 _ := by
    rw [← MapEdge.cls_fst (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _)]
    congr 1
  obtain ⟨v, hv⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq (p := SSet.const x)
    (comp_const _ _) (comp_const _ _) (ι₀_constEdge e) (ι₁_constEdge e) e (by
      rw [h, Category.id_comp]
      rfl)
  rw [(isColimitCocone_const_stdSimplex_zero x).iff_isInvertibleEdge (comp_const _ _)
    (ι₀_constEdge e) (ι₁_constEdge e) (Edge.mk v.edge (v.src_eq.trans rfl) v.tgt_eq)]
  exact ⟨isInvertibleEdge_of_edge_eq hv, isInvertibleEdge_of_edge_eq hv.symm⟩

/-- In a quasicategory the colimits of one object are the invertible edges out of it. -/
theorem exists_diagramColimit_point_iff {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (e : Edge x y) :
    (∃ d : DiagramColimit (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X), d.apex = y ∧
      ∀ k, (d.leg k).edge = e.edge) ↔ IsInvertibleEdge e := by
  rw [← isColimitCocone_constEdge_iff]
  constructor
  · rintro ⟨d, rfl, hd⟩
    rw [← eq_constEdge (coconeCylinder d.1) e (stdSimplex.obj₀Equiv.symm 0)
      ((coconeLeg_eq_coconeCylinder d.1 _).symm.trans (hd _))]
    exact isColimitCocone_of_sset d.2
  · intro he
    obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (constEdge (Δ[0] : SSet.{u}) e) y
      (ι₀_constEdge e) (ι₁_constEdge e)
    refine ⟨⟨c, IsColimitCocone.sset (by rw [hc, hx]; exact he)⟩, hx, fun k => ?_⟩
    refine (coconeLeg_eq_coconeCylinder c k).trans (hc ▸ ?_)
    exact Equiv.apply_symm_apply SSet.yonedaEquiv e.edge

/-- In a quasicategory the limits of one object are the invertible edges into it. -/
theorem exists_diagramLimit_point_iff {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (e : Edge y x) :
    (∃ d : DiagramLimit (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X), d.apex = y ∧
      ∀ k, (d.leg k).edge = e.edge) ↔ IsInvertibleEdge e := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have key (c : ConeOver (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (hc : coneCylinder c = constEdge (Δ[0] : SSet.{u}) e) (hx : coneApex c = y) :
      IsLimitOfDiagram _ c ↔ IsInvertibleEdge e := by
    have he : opCylinder Δ[0] ≫ opFunctor.map (constEdge (Δ[0] : SSet.{u}) e) =
        (stdSimplex.opIso ⦋0⦌).hom ▷ Δ[1] ≫ constEdge (Δ[0] : SSet.{u}) (opEdge e) := by
      ext m ⟨a, t⟩
      rfl
    rw [← isInvertibleEdge_opEdge_iff, ← isColimitCocone_constEdge_iff,
      ← isColimitCocone_whiskerRight_iff (stdSimplex.opIso ⦋0⦌) _ _ (ι₁_constEdge _), ← he]
    refine (isLimitCone_iff_isColimitCocone_coneOpIso _ _ c).trans
      (Iff.trans ⟨isColimitCocone_of_sset, IsColimitCocone.sset⟩ ?_)
    rw [coconeApex_coneOpIso, coconeCylinder_coneOpIso, hc, hx]
    rfl
  constructor
  · rintro ⟨d, rfl, hd⟩
    refine (key d.1 (eq_constEdge _ e (stdSimplex.obj₀Equiv.symm 0) ?_) rfl).1 d.2
    exact (coneLeg_eq_coneCylinder d.1 _).symm.trans (hd _)
  · intro he
    obtain ⟨c, hc, hx⟩ := exists_coneCylinder_eq (constEdge (Δ[0] : SSet.{u}) e) y
      (ι₀_constEdge e) (ι₁_constEdge e)
    refine ⟨⟨c, (key c hc hx).2 he⟩, hx, fun k => ?_⟩
    refine (coneLeg_eq_coneCylinder c k).trans (hc ▸ ?_)
    exact Equiv.apply_symm_apply SSet.yonedaEquiv e.edge

end InfinityCat.ConeLegSanity
