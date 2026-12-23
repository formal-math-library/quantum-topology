/-
Tests of the comparison on boxes.
-/
import Canon.FactorizationHomology.BoxComparison
import Canon.FactorizationHomology.LocallyConstant
import Canon.Lemmas.FactorizationHomology.BoxOperad.Algebras
import Canon.Lemmas.FactorizationHomology.MembersTop
import Canon.Lemmas.FactorizationHomology.SuperadditiveValues
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.FactorizationHomology.PointMap
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveMapping

/-!
# Tests of the comparison on boxes

The locally constant algebra that records whether an open is non-empty is compared with the
`E_n`-algebra with that value; for algebras a comparison has the properties in Lurie's theorem.
The values need only be equivalent: maps constant at two equivalent objects are compared.

Read over pointed finite sets, the structure map of opens is compared on boxes with that of
`E_n`, and not with the map that forgets every member.  A comparison gives an invertible edge
from the value at every box, wherever it lies in `ℝⁿ`, and from `F(ℝⁿ)` to the value of `Φ F` at
the one cube; agreeing on boxes or at the whole space alone is not enough, though for a locally
constant algebra a box has the value of the whole space; nor are equivalences at each `F` that
are not natural in `F`, be it only at `ℝⁿ`.  For locally constant algebras the clause on boxes
gives the one at `ℝⁿ` (`isComparedOnBoxes_of_boxes`).  The boxes are the images of the cube under
the rectilinear maps, the unit box being the cube; the left half of the interval is read as the
left little interval.  A map of indices is a morphism exactly when boxes lie in the boxes they go
to and are disjoint over one box: two halves of the interval map to it, two copies of it do not.
Read in `boxTuples`, the vertices are the sequences of boxes, the edges these maps of indices and
the composition that of maps.
-/

namespace FactorizationHomology

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed TopologicalSpace Opposite
open InfinityCat CartesianMonoidalCategory

universe u

variable {n : ℕ} {V : SSet.{u}}

/-- Naturally equivalent maps have equivalent values. -/
theorem exists_edge_component {A B : SSet.{u}} {f g : A ⟶ B} (h : AreNaturallyEquivalent f g)
    (x : A _⦋0⦌) : ∃ e : Edge (f.app _ x) (g.app _ x), IsInvertibleEdge e := by
  obtain ⟨H, h0, h1, hH⟩ := h
  refine ⟨Edge.mk (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H)) ?_ ?_,
    isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H)))
      (Eq.refl _) (hH x)⟩
  · rw [δ_one_component, h0]
  · rw [δ_zero_component, h1]

/-- Two single maps that agree on boxes and at the whole space are compared on boxes. -/
theorem isComparedOnBoxes_pointMap (F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V)
    (G : LittleCubesOperad.lift.{u} n ⟶ V)
    (hbox : boxTupleToOpens.{u} n ≫ F = boxTupleToCubes.{u} n ≫ G)
    (htop : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj ⊤)) =
      G.app (op ⦋0⦌) (ULift.up (LittleCubesOperad.vertex n 1))) :
    IsComparedOnBoxes n (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ V F)))
      (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ V G))) (pointMap F G) := by
  have h : ∀ {P : SSet.{u}} (a : P ⟶ nerve (OpenFam (ULift.{u} (Fin n → ℝ))))
      (b : P ⟶ LittleCubesOperad.lift.{u} n), a ≫ F = b ≫ G →
      AreNaturallyEquivalent
        ((Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ V F))).ι ≫
          (pre a).app V)
        (pointMap F G ≫ (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ V G))).ι ≫
          (pre b).app V) := by
    intro P a b hab
    have h' : ((pre a).app V).app _ (homVertexEquiv _ V F) =
        ((pre b).app V).app _ (homVertexEquiv _ V G) := congrArg (homVertexEquiv P V) hab
    rw [range_const_ι, range_const_ι, SSet.const_comp, SSet.const_comp, SSet.comp_const, h']
    exact areNaturallyEquivalent_refl _
  exact ⟨h _ _ hbox, h _ _ ((SSet.const_comp _ F).trans
    ((congrArg SSet.const htop).trans (SSet.const_comp _ G).symm))⟩

/-- The maps constant at two equivalent objects are compared on boxes: the values need only be
equivalent. -/
theorem isComparedOnBoxes_const {x y : V _⦋0⦌} (e : Edge x y) (he : IsInvertibleEdge e) :
    IsComparedOnBoxes n
      (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ V (SSet.const x))))
      (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ V (SSet.const y))))
      (pointMap (SSet.const x) (SSet.const y)) := by
  have h : ∀ {P : SSet.{u}} (a : P ⟶ nerve (OpenFam (ULift.{u} (Fin n → ℝ))))
      (b : P ⟶ LittleCubesOperad.lift.{u} n),
      AreNaturallyEquivalent
        ((Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ V (SSet.const x)))).ι ≫
          (pre a).app V)
        (pointMap (SSet.const x) (SSet.const y) ≫
          (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ V (SSet.const y)))).ι ≫
            (pre b).app V) := by
    intro P a b
    have hc : ∀ {L : SSet.{u}} (c : P ⟶ L) (z : V _⦋0⦌),
        ((pre c).app V).app _ (homVertexEquiv L V (SSet.const z)) = (curry (snd P V)).app _ z := by
      intro L c z
      refine Functor.functorHom_ext fun Y f => ?_
      ext p
      exact congrArg (V.map · z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    rw [range_const_ι, range_const_ι, SSet.const_comp, SSet.const_comp, SSet.comp_const, hc, hc]
    let e' := e.map (curry (snd P V))
    refine ⟨snd _ Δ[1] ≫ SSet.yonedaEquiv.symm e'.edge, ?_, ?_, fun k =>
      isInvertibleEdge_of_edge_eq (f := e') (by simp) (he.map _)⟩
    · rw [← Category.assoc, ι₀_snd, SSet.const_comp, ← stdSimplex_δ_one_id, SSet.δ_naturality_apply]
      exact congrArg SSet.const
        ((congrArg _ (SSet.yonedaEquiv.apply_symm_apply e'.edge)).trans e'.src_eq)
    · rw [← Category.assoc, ι₁_snd, SSet.const_comp, ← stdSimplex_δ_zero_id,
        SSet.δ_naturality_apply]
      exact congrArg SSet.const
        ((congrArg _ (SSet.yonedaEquiv.apply_symm_apply e'.edge)).trans e'.tgt_eq)
  exact ⟨h _ _, h _ _⟩

/-- Boxes have as many members read as opens as read in `E_n`. -/
theorem boxTupleToOpens_proj :
    boxTupleToOpens.{u} n ≫ OpenFam.proj _ =
      boxTupleToCubes.{u} n ≫ LittleCubesOperad.liftProj.{u} n :=
  (boxTupleToCubes_comp_liftProj n).symm

/-- Over pointed finite sets the structure maps are compared on boxes. -/
theorem isComparedOnBoxes_proj :
    IsComparedOnBoxes n
      (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ _ (OpenFam.proj _))))
      (Subcomplex.range
        (SSet.const (X := Δ[0]) (homVertexEquiv _ _ (LittleCubesOperad.liftProj.{u} n))))
      (pointMap (OpenFam.proj _) (LittleCubesOperad.liftProj.{u} n)) :=
  isComparedOnBoxes_pointMap _ _ boxTupleToOpens_proj (ComposableArrows.ext₀ rfl)

/-- A comparison gives at each `F` an invertible edge from `F(ℝⁿ)` to the value of `Φ F` at the
one cube, in the simplicial set of maps out of a point. -/
theorem IsComparedOnBoxes.exists_edge_top
    {S : ((ihom (nerve (OpenFam (ULift.{u} (Fin n → ℝ))))).obj V).Subcomplex}
    {T : ((ihom (LittleCubesOperad.lift.{u} n)).obj V).Subcomplex}
    {Φ : (S : SSet.{u}) ⟶ (T : SSet.{u})} (h : IsComparedOnBoxes n S T Φ)
    (F : (S : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge
      (((pre (SSet.const (X := Δ[0])
        (ComposableArrows.mk₀ (OpenFam.single.obj (⊤ : Opens (ULift.{u} (Fin n → ℝ)))) :
          (nerve (OpenFam (ULift.{u} (Fin n → ℝ)))) _⦋0⦌))).app V).app _ F.1)
      (((pre (SSet.const (X := Δ[0]) (ULift.up (LittleCubesOperad.vertex n 1) :
          (LittleCubesOperad.lift.{u} n) _⦋0⦌))).app V).app _ (Φ.app _ F).1),
      IsInvertibleEdge e := by
  exact exists_edge_component h.2 F

/-- A comparison gives at each `F` and each box, wherever it lies, an invertible edge from the
value of `F` at the open box to the value of `Φ F` at the one cube. -/
theorem IsComparedOnBoxes.exists_edge_box
    {S : ((ihom (nerve (OpenFam (ULift.{u} (Fin n → ℝ))))).obj V).Subcomplex}
    {T : ((ihom (LittleCubesOperad.lift.{u} n)).obj V).Subcomplex}
    {Φ : (S : SSet.{u}) ⟶ (T : SSet.{u})} (h : IsComparedOnBoxes n S T Φ)
    (F : (S : SSet.{u}) _⦋0⦌) (c : RnBox n) :
    ∃ e : Edge
      (((homVertexEquiv (nerve (OpenFam (ULift.{u} (Fin n → ℝ)))) V).symm F.1).app _
        (ComposableArrows.mk₀ (OpenFam.single.obj c.openSet)))
      (((homVertexEquiv (LittleCubesOperad.lift.{u} n) V).symm (Φ.app _ F).1).app _
        (ULift.up (LittleCubesOperad.vertex n 1))),
      IsInvertibleEdge e := by
  obtain ⟨e, he⟩ := exists_edge_component h.1 F
  obtain ⟨g, hg⟩ := (⟨_, he.map (evAt ((unitHomEquiv _).symm
    (ULift.up (ComposableArrows.mk₀ (BoxTuple.of (k := 1) fun _ => c)) :
      (boxTuples.{u} n) _⦋0⦌)) V)⟩ : ∃ g : Edge _ _, IsInvertibleEdge g)
  refine ⟨Edge.mk g.edge (g.src_eq.trans ?_) (g.tgt_eq.trans ?_),
    isInvertibleEdge_of_edge_eq (f := g) (Eq.refl _) hg⟩
  · change (evAt _ V).app _ (((pre (boxTupleToOpens.{u} n)).app V).app _ F.1) = _
    rw [evAt_app_zero, ihomVertexEquiv_pre]
    rfl
  · change (evAt _ V).app _ (((pre (boxTupleToCubes.{u} n)).app V).app _ (Φ.app _ F).1) = _
    rw [evAt_app_zero, ihomVertexEquiv_pre]
    exact congrArg
      (((homVertexEquiv (LittleCubesOperad.lift.{u} n) V).symm (Φ.app _ F).1).app (op ⦋0⦌))
      (congrArg ULift.up (congrArg ((LittleCubesOperad.ofNerve n).app _)
        (ComposableArrows.ext₀ rfl)))

/-- Forgetting every member is not compared with the structure map of opens. -/
theorem not_isComparedOnBoxes_forget :
    ¬ IsComparedOnBoxes n
      (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ _ (OpenFam.proj _))))
      (Subcomplex.range
        (SSet.const (X := Δ[0]) (homVertexEquiv (LittleCubesOperad.lift.{u} n) NFin.{u}
          (SSet.const (NFin.pt 0)))))
      (pointMap (OpenFam.proj _) (SSet.const (NFin.pt 0))) := by
  intro h
  obtain ⟨e, he⟩ := h.exists_edge_top ⟨_, ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩
  obtain ⟨g, -, ⟨c⟩, -⟩ := he.map (evAt unitToPoint.{u} NFin.{u})
  have key : ∀ (f : FinPtd.of.{u} 1 ⟶ FinPtd.of 0) (g : FinPtd.of.{u} 0 ⟶ FinPtd.of 1),
      f ≫ g ≠ 𝟙 _ := fun f g hfg => by
    have h0 := congrFun hfg (0 : Fin 1)
    rcases hf : f (0 : Fin 1) with _ | b
    · change (f (0 : Fin 1)).bind g = some 0 at h0
      rw [hf] at h0
      simp at h0
    · exact b.elim0
  exact key _ _ ((nerve.homEquiv_comp c).trans (nerve.homEquiv_id _))

/-- Agreeing at the whole space is not enough: the map constant at one member is not compared
with the structure map of opens, as they differ on the family of no boxes. -/
theorem not_isComparedOnBoxes_one :
    ¬ IsComparedOnBoxes n
      (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ _ (OpenFam.proj _))))
      (Subcomplex.range
        (SSet.const (X := Δ[0]) (homVertexEquiv (LittleCubesOperad.lift.{u} n) NFin.{u}
          (SSet.const (NFin.pt 1)))))
      (pointMap (OpenFam.proj _) (SSet.const (NFin.pt 1))) := by
  rintro ⟨h, -⟩
  obtain ⟨e, he⟩ := exists_edge_component h ⟨_, ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩
  obtain ⟨-, l, -, ⟨c⟩⟩ := he.map (evAt ((unitHomEquiv _).symm
      (ULift.up (ComposableArrows.mk₀ (BoxTuple.of (k := 0) fun a => a.elim0)) :
        (boxTuples.{u} n) _⦋0⦌)) NFin.{u})
  have hc := (nerve.homEquiv_comp c).trans (nerve.homEquiv_id _)
  have key : ∀ (f : FinPtd.of.{u} 1 ⟶ FinPtd.of 0) (g : FinPtd.of.{u} 0 ⟶ FinPtd.of 1),
      f ≫ g ≠ 𝟙 _ := fun f g hfg => by
    have h0 := congrFun hfg (0 : Fin 1)
    rcases hf : f (0 : Fin 1) with _ | b
    · change (f (0 : Fin 1)).bind g = some 0 at h0
      rw [hf] at h0
      simp at h0
    · exact b.elim0
  exact key _ _ hc

/-! ### A locally constant algebra -/

/-- The families all of whose members are the non-empty set, as a section over pointed finite
sets. -/
def fullSection : FinPtd.{0} ⥤ SumFam (SetSemiring Unit) where
  obj m := ⟨m.card, fun _ => (Set.univ : Set Unit).up⟩
  map f := ⟨f, fun _ => Set.subset_univ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The `E_n`-algebra in sets under union with value the non-empty set. -/
noncomputable def fullCubes (n : ℕ) :
    LittleCubesOperad.lift.{0} n ⟶ (sumCategory (SetSemiring Unit)).total :=
  LittleCubesOperad.liftProj n ≫ nerveMap fullSection

/-- Whether an open of `ℝⁿ` is non-empty, as a map of nerves. -/
noncomputable def nonemptyOpens (n : ℕ) :
    nerve (OpenFam (ULift.{0} (Fin n → ℝ))) ⟶ (sumCategory (SetSemiring Unit)).total :=
  sumAlgebra (isSuperadditive_strataMet fun _ : ULift.{0} (Fin n → ℝ) => ())

/-- A non-empty open meets the one stratum. -/
theorem strataMet_eq_univ {n : ℕ} {U : Opens (ULift.{0} (Fin n → ℝ))}
    (h : (U : Set (ULift.{0} (Fin n → ℝ))).Nonempty) :
    strataMet (fun _ : ULift.{0} (Fin n → ℝ) => ()) U = (Set.univ : Set Unit).up :=
  congrArg Set.up (Set.eq_univ_of_forall fun _ => ⟨h.some, h.some_mem, rfl⟩)

/-- The map of indices of a morphism between equal families. -/
theorem sumFam_conj_apply {X X' Y Y' : SumFam (SetSemiring Unit)} (h : X = X') (h' : Y' = Y)
    (g : X' ⟶ Y') (a : Fin X.card) :
    (eqToHom h ≫ g ≫ eqToHom h').1 a =
      (g.1 (Fin.cast (congrArg SumFam.card h) a)).map (Fin.cast (congrArg SumFam.card h')) := by
  subst h h'
  simp

/-- Every box is non-empty: the functors agree on families of boxes. -/
theorem toOpenFam_sumFunctor (n : ℕ) :
    BoxTuple.toOpenFam.{0} n ⋙
        (isSuperadditive_strataMet fun _ : ULift.{0} (Fin n → ℝ) => ()).sumFunctor =
      BoxTuple.toOpenFam.{0} n ⋙ OpenFam.index _ ⋙ fullSection := by
  refine CategoryTheory.Functor.ext (fun U => ?_) fun U V f => ?_
  · exact congrArg (SumFam.mk U.card) (funext fun a =>
      strataMet_eq_univ ⟨ULift.up (U.box a).center, (U.box a).center_mem⟩)
  · refine Subtype.ext (funext fun a => ?_)
    refine ((sumFam_conj_apply _ _ _ a).trans ?_).symm
    change Option.map _ (f.1 a) = f.1 a
    rcases f.1 a with _ | b <;> rfl

/-- On boxes the structure maps of the non-empty algebra are those of the `E_n`-algebra. -/
theorem boxTupleToOpens_nonemptyOpens (n : ℕ) :
    boxTupleToOpens.{0} n ≫ nonemptyOpens n = boxTupleToCubes.{0} n ≫ fullCubes n := by
  ext d x
  refine (congrArg (fun F => (x.down ⋙ F : ComposableArrows (SumFam (SetSemiring Unit)) _))
    (toOpenFam_sumFunctor n)).trans ?_
  exact congrArg (fun φ => (nerveMap fullSection).app d (φ.app d x))
    (boxTupleToOpens_proj (n := n))

/-- The whole space has the value of the one cube. -/
theorem nonemptyOpens_top (n : ℕ) :
    (nonemptyOpens n).app (op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj ⊤)) =
      (fullCubes n).app (op ⦋0⦌) (ULift.up (LittleCubesOperad.vertex n 1)) := by
  refine ComposableArrows.ext₀ (congrArg (SumFam.mk 1) (funext fun a => ?_))
  exact strataMet_eq_univ ⟨ULift.up fun _ => 0, trivial⟩

/-- **Example.** The locally constant algebra of non-emptiness is compared on boxes with the
`E_n`-algebra of the non-empty set. -/
theorem isComparedOnBoxes_nonempty (n : ℕ) :
    IsComparedOnBoxes n
      (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ _ (nonemptyOpens n))))
      (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ _ (fullCubes n))))
      (pointMap (nonemptyOpens n) (fullCubes n)) :=
  isComparedOnBoxes_pointMap _ _ (boxTupleToOpens_nonemptyOpens n) (nonemptyOpens_top n)

/-- In the case of Lurie's theorem a comparison takes a locally constant algebra `F` to an
`E_n`-algebra whose value at the one cube is equivalent to `F(ℝⁿ)`. -/
theorem IsComparedOnBoxes.littleCubes_value (C : SymmetricMonoidalInfinityCategory.{u})
    {Φ : (locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C : SSet.{u}) ⟶
      (littleCubesAlgebras n C : SSet.{u})}
    (h : IsComparedOnBoxes n (locallyConstantFactorizationAlgebras _ n C)
      (littleCubesAlgebras n C) Φ)
    (F : (locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C : SSet.{u}) _⦋0⦌) :
    IsLocallyConstantFactorizationAlgebra n C ((homVertexEquiv _ C.total).symm F.1) ∧
      IsOperadMap (LittleCubesOperad.liftProj n) C.proj
        ((homVertexEquiv _ C.total).symm (Φ.app _ F).1) ∧
      ∃ e : Edge
        (((pre (SSet.const (X := Δ[0])
          (ComposableArrows.mk₀ (OpenFam.single.obj (⊤ : Opens (ULift.{u} (Fin n → ℝ)))) :
            (nerve (OpenFam (ULift.{u} (Fin n → ℝ)))) _⦋0⦌))).app C.total).app _ F.1)
        (((pre (SSet.const (X := Δ[0]) (ULift.up (LittleCubesOperad.vertex n 1) :
            (LittleCubesOperad.lift.{u} n) _⦋0⦌))).app C.total).app _ (Φ.app _ F).1),
        IsInvertibleEdge e :=
  ⟨(vertex_mem_fullSubcomplex_iff _).1 F.2.2,
    (vertex_mem_fullSubcomplex_iff _).1 (Φ.app _ F).2.2, h.exists_edge_top F⟩

/-! ### Naturality -/

/-- An edge of pointed finite sets forgets every member. -/
def IsZeroEdge (x : NFin.{u} _⦋1⦌) : Prop :=
  ∀ i, (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) i = none

/-- An edge of pointed finite sets forgets no member. -/
def IsTotalEdge (x : NFin.{u} _⦋1⦌) : Prop :=
  ∀ i, (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) i ≠ none

/-- The long edge of a triangle of pointed finite sets is the composite of the short ones. -/
theorem map_two (y : NFin.{u} _⦋2⦌) (i) :
    y.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) i =
      (y.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) i).bind
        (y.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) :=
  congrFun (y.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
    (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) i

/-- A composite forgets every member if its first map does. -/
theorem isZeroEdge_left {y : NFin.{u} _⦋2⦌} (h : IsZeroEdge (NFin.δ 2 y)) :
    IsZeroEdge (NFin.δ 1 y) := fun i => by
  show y.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) i = none
  exact (map_two y i).trans (congrArg (fun o : Option _ => o.bind _) (h i))

/-- If a composite forgets every member and its second map none, the first forgets every
member. -/
theorem isZeroEdge_cancel {y : NFin.{u} _⦋2⦌} (h : IsZeroEdge (NFin.δ 1 y))
    (h' : IsTotalEdge (NFin.δ 0 y)) : IsZeroEdge (NFin.δ 2 y) := fun i => by
  show y.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) i = none
  have h1 : (y.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) i).bind
      (y.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) = none := (map_two y i).symm.trans (h i)
  cases hf : y.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) i with
  | none => rfl
  | some j => exact absurd ((congrArg (fun o : Option _ => o.bind _) hf).symm.trans h1) (h' j)

/-- An identity forgets no member. -/
theorem isTotalEdge_σ (v : NFin.{u} _⦋0⦌) : IsTotalEdge (NFin.σ 0 v) := fun i h => by
  change (v.map (𝟙 (0 : Fin 1))) i = none at h
  exact Option.some_ne_none i ((congrFun (v.map_id 0) i).symm.trans h)

/-- An end of the interval, as a degenerate edge. -/
theorem edge_const {S : SSet.{u}} (z : S _⦋1⦌) (i : Fin 2) :
    (Edge.id ((Δ[1] : SSet.{u}).δ i (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))).edge =
      (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : S ⟶ Δ[1]).app _ z := by
  ext j
  fin_cases i <;> fin_cases j <;> rfl

/-- If one side of a square forgets every member and the opposite side none, a component forgets
every member. -/
theorem isZeroEdge_component {S : SSet.{u}} (K : S ⊗ Δ[1] ⟶ NFin.{u}) (z : S _⦋1⦌)
    (h0 : IsZeroEdge ((ι₀ ≫ K).app _ z)) (h1 : IsTotalEdge ((ι₁ ≫ K).app _ z)) :
    IsZeroEdge (yonedaEquiv (lift (const (S.δ 1 z)) (𝟙 Δ[1]) ≫ K)) := by
  have faces : ∀ (x : S _⦋2⦌) (t : (Δ[1] : SSet.{u}) _⦋2⦌) (i : Fin 3) (a : S _⦋1⦌)
      (b : (Δ[1] : SSet.{u}) _⦋1⦌), S.δ i x = a → (Δ[1] : SSet.{u}).δ i t = b →
      NFin.δ i (K.app _ (x, t)) = K.app _ (a, b) := fun x t i a b ha hb => by
    subst ha hb
    exact (congrArg (fun φ => φ (x, t)) (K.naturality (SimplexCategory.δ i).op)).symm
  let e := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  let c := Edge.mk' z
  have d : IsZeroEdge (K.app _ (z, e.edge)) := by
    have h := isZeroEdge_left (y := K.app _ ((Edge.CompStruct.compId c).simplex,
      (Edge.CompStruct.idComp e).simplex))
      (by
        rw [faces _ _ _ _ _ (Edge.CompStruct.compId c).d₂ (Edge.CompStruct.idComp e).d₂]
        exact (congrArg (fun b => IsZeroEdge (K.app _ (z, b))) (edge_const z 1)).mpr h0)
    rwa [faces _ _ _ _ _ (Edge.CompStruct.compId c).d₁ (Edge.CompStruct.idComp e).d₁] at h
  have h := isZeroEdge_cancel (y := K.app _ ((Edge.CompStruct.idComp c).simplex,
      (Edge.CompStruct.compId e).simplex))
    (by rwa [faces _ _ _ _ _ (Edge.CompStruct.idComp c).d₁ (Edge.CompStruct.compId e).d₁])
    (by
      rw [faces _ _ _ _ _ (Edge.CompStruct.idComp c).d₀ (Edge.CompStruct.compId e).d₀]
      exact (congrArg (fun b => IsTotalEdge (K.app _ (z, b))) (edge_const z 0)).mpr h1)
  rw [faces _ _ _ _ _ (Edge.CompStruct.idComp c).d₂ (Edge.CompStruct.compId e).d₂] at h
  refine (congrArg (fun a => IsZeroEdge (K.app _ (a, e.edge))) ?_).mp h
  rw [Edge.id_edge]
  exact congrArg (fun g => S.map g (S.δ 1 z)) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

/-- An invertible edge out of a family with members does not forget them all. -/
theorem not_isZeroEdge_of_isInvertibleEdge {x y : NFin.{u} _⦋0⦌} (f : Edge x y)
    (hf : IsInvertibleEdge f) (hx : 0 < (x.obj 0).card) : ¬ IsZeroEdge f.edge := by
  obtain ⟨g, -, ⟨c⟩, -⟩ := hf
  intro h
  have h1 := isZeroEdge_left (y := c.simplex) (by rwa [c.d₂])
  rw [c.d₁, Edge.id_edge] at h1
  exact isTotalEdge_σ x ⟨0, hx⟩ (h1 _)

/-- The transformation of the structure map of opens that forgets every member. -/
def zeroTransformation (X : Type u) [TopologicalSpace X] :
    OpenFam.index X ⟶ OpenFam.index X where
  app _ := fun _ => none
  naturality U V f := by
    funext a
    show (f.1 a).bind (fun _ => none) = none
    cases f.1 a <;> rfl

/-- A constant map forgets no member. -/
theorem isTotalEdge_const {S : SSet.{u}} (v : NFin.{u} _⦋0⦌) (z : S _⦋1⦌) :
    IsTotalEdge ((SSet.const v : S ⟶ NFin).app _ z) := by
  have : (SSet.const v : S ⟶ NFin).app _ z = NFin.σ 0 v :=
    congrArg (fun g => NFin.map g v) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  rw [this]
  exact isTotalEdge_σ v

/-- A homotopy to a constant map ends in edges that forget no member. -/
theorem isTotalEdge_of_eq_const_comp {S T W : SSet.{u}} (H : S ⊗ Δ[1] ⟶ W) (g : W ⟶ NFin.{u})
    {t : T _⦋0⦌} {f : T ⟶ W} (h : ι₁ ≫ H = SSet.const t ≫ f) (z : S _⦋1⦌) :
    IsTotalEdge ((ι₁ ≫ H ≫ g).app _ z) := by
  rw [← Category.assoc, h, SSet.const_comp, SSet.const_comp]
  exact isTotalEdge_const _ z

/-- The start of a homotopy forgets every member where the map that it starts at does. -/
theorem isZeroEdge_of_eq_comp {S T W : SSet.{u}} (H : S ⊗ Δ[1] ⟶ W) (g : W ⟶ NFin.{u})
    {k : S ⟶ T} {f : T ⟶ W} (h : ι₀ ≫ H = k ≫ f) (z : S _⦋1⦌)
    (hz : IsZeroEdge (g.app _ (f.app _ (k.app _ z)))) :
    IsZeroEdge ((ι₀ ≫ H ≫ g).app _ z) := by
  rw [← Category.assoc, h]
  exact hz

/-- Evaluation at a vertex, on the simplex of a map out of a cylinder. -/
theorem evAt_app_mapSimplex {A W : SSet.{u}} (a : 𝟙_ SSet.{u} ⟶ A) {k : ℕ}
    (m : A ⊗ Δ[k] ⟶ W) :
    (evAt a W).app _ (mapSimplex m) =
      m.app (op ⦋k⦌) (a.app _ PUnit.unit, yonedaEquiv (𝟙 (Δ[k] : SSet.{u}))) := by
  have h : curry m ≫ evAt a W = (λ_ _).inv ≫ a ▷ _ ≫ m := by
    rw [evAt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  exact congrArg (fun g => g.app (op ⦋k⦌) (yonedaEquiv (𝟙 (Δ[k] : SSet.{u})))) h

/-- A morphism of maps of opens to pointed finite sets that forgets the members of `ℝⁿ` is not
compared with the constant map at the structure map of `E_n`, which is not natural at `ℝⁿ`. -/
theorem not_isComparedOnBoxes_of_forget {A B : OpenFam (ULift.{u} (Fin n → ℝ)) ⥤ FinPtd.{u}}
    (θ : A ⟶ B) (hA : 0 < (A.obj (OpenFam.single.obj ⊤)).card)
    (hθ : ∀ i, θ.app (OpenFam.single.obj ⊤) i = none) :
    ¬ IsComparedOnBoxes n (Subcomplex.ofSimplex (mapSimplex (nerveHomotopy θ)))
      (Subcomplex.range
        (SSet.const (X := Δ[0]) (homVertexEquiv _ _ (LittleCubesOperad.liftProj.{u} n))))
      (SSet.const ⟨homVertexEquiv _ _ (LittleCubesOperad.liftProj.{u} n),
        ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩) := by
  rintro ⟨-, H, h0, h1, hH⟩
  let S : SSet.{u} := (Subcomplex.ofSimplex (mapSimplex (nerveHomotopy θ)) : SSet.{u})
  let z : S _⦋1⦌ := ⟨_, Subcomplex.mem_ofSimplex_obj _⟩
  let ev := evAt unitToPoint.{u} NFin.{u}
  have hz : ∀ (P : SSet.{u}) (j : P ⟶ nerve (OpenFam (ULift.{u} (Fin n → ℝ)))),
      ((pre j).app NFin.{u}).app _ z.1 = mapSimplex (j ▷ Δ[1] ≫ nerveHomotopy θ) :=
    fun P j => pre_app_mapSimplex j _
  refine not_isZeroEdge_of_isInvertibleEdge
    ((Edge.mk' (yonedaEquiv (lift (const (S.δ 1 z)) (𝟙 Δ[1]) ≫ H))).map ev)
    ((hH (S.δ 1 z)).map ev) ?_ (isZeroEdge_component (H ≫ ev) z ?_ ?_)
  · have hd := (δ_one_component H (S.δ 1 z)).trans
      (congrArg (fun g : S ⟶ _ => g.app (op ⦋0⦌) (S.δ 1 z)) h0)
    show 0 < ((ev.app _ _).obj 0).card
    rw [hd, NatTrans.comp_app, ConcreteCategory.comp_apply]
    show 0 < (((evAt unitToPoint.{u} NFin.{u}).app _ (((pre _).app NFin.{u}).app _
      (((ihom _).obj NFin.{u}).δ 1 (mapSimplex (nerveHomotopy θ))))).obj 0).card
    erw [δ_one_mapSimplex, ι₀_nerveHomotopy, evAt_app_zero, ihomVertexEquiv_pre,
      ihomVertexEquiv_mapVertex]
    exact hA
  · refine @isZeroEdge_of_eq_comp.{u} S _ _ H ev _ _ h0 z ?_
    show IsZeroEdge ((evAt unitToPoint.{u} NFin.{u}).app _ (((pre _).app NFin.{u}).app _ z.1))
    erw [hz, evAt_app_mapSimplex]
    exact fun i => congrArg (fun o : Option _ => o.bind _) (hθ i)
  · have hc := @isTotalEdge_of_eq_const_comp.{u} S _ _ H ev _ _ h1
    exact hc z

/-- Equivalences at each vertex alone are not enough: on the morphism of the structure map that
forgets every member, the constant map is not natural. -/
theorem not_isComparedOnBoxes_zero :
    ¬ IsComparedOnBoxes n
      (Subcomplex.ofSimplex (mapSimplex
        (nerveHomotopy (zeroTransformation (ULift.{u} (Fin n → ℝ))))))
      (Subcomplex.range
        (SSet.const (X := Δ[0]) (homVertexEquiv _ _ (LittleCubesOperad.liftProj.{u} n))))
      (SSet.const ⟨homVertexEquiv _ _ (LittleCubesOperad.liftProj.{u} n),
        ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩) :=
  not_isComparedOnBoxes_of_forget _ Nat.one_pos fun _ => rfl

/-! ### Members that are the whole space -/

/-- No box of the line is the whole line: read as members that are the whole line, the boxes have
no members. -/
theorem boxTupleToOpens_membersTop :
    boxTupleToOpens.{u} 1 ≫ nerveMap (membersTop _) = SSet.const (NFin.pt 0) := by
  classical
  have h0 : ∀ U : BoxTuple 1, (membersTop (ULift.{u} (Fin 1 → ℝ))).obj (BoxTuple.opens U) =
      FinPtd.of 0 := by
    intro U
    have : IsEmpty {a : Fin (BoxTuple.opens.{u} U).card //
        (BoxTuple.opens.{u} U).mem a = ⊤} := by
      refine ⟨fun ⟨a, ha⟩ => ?_⟩
      have h : ULift.up (U.box a).hi ∈ (BoxTuple.opens.{u} U).mem a := ha ▸ trivial
      exact lt_irrefl _ (RnBox.mem_set.1 h 0).2
    exact congrArg FinPtd.of (@Fintype.card_eq_zero _ _ this)
  ext d x
  refine CategoryTheory.Functor.ext (fun i => h0 (x.down.obj i)) fun i j h => ?_
  funext k
  exact ((Fin.cast (congrArg FinPtd.card (h0 (x.down.obj i))) k : Fin 0)).elim0

/-- Agreeing on boxes is not enough: the members that are the whole line are none on boxes, as
for the map that forgets every member, but one on the whole line. -/
theorem not_isComparedOnBoxes_membersTop :
    ¬ IsComparedOnBoxes 1
      (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ _
        (nerveMap (membersTop _) :
          nerve (OpenFam (ULift.{u} (Fin 1 → ℝ))) ⟶ NFin.{u}))))
      (Subcomplex.range
        (SSet.const (X := Δ[0]) (homVertexEquiv (LittleCubesOperad.lift.{u} 1) NFin.{u}
          (SSet.const (NFin.pt 0)))))
      (pointMap (nerveMap (membersTop _) :
          nerve (OpenFam (ULift.{u} (Fin 1 → ℝ))) ⟶ NFin.{u}) (SSet.const (NFin.pt 0))) := by
  classical
  intro h
  obtain ⟨e, he⟩ := h.exists_edge_top ⟨_, ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩
  obtain ⟨g, -, ⟨c⟩, -⟩ := he.map (evAt unitToPoint.{u} NFin.{u})
  have key : ∀ (m : ℕ) (_ : 0 < m) (f : FinPtd.of.{u} m ⟶ FinPtd.of 0)
      (g : FinPtd.of.{u} 0 ⟶ FinPtd.of m), f ≫ g ≠ 𝟙 _ := fun m hm f g hfg => by
    have h0 := congrFun hfg (⟨0, hm⟩ : Fin m)
    rcases hf : f (⟨0, hm⟩ : Fin m) with _ | b
    · change (f (⟨0, hm⟩ : Fin m)).bind g = some _ at h0
      rw [hf] at h0
      simp at h0
    · exact b.elim0
  exact key _ (Fintype.card_pos_iff.2 ⟨⟨(0 : Fin 1), rfl⟩⟩) _ _
    ((nerve.homEquiv_comp c).trans (nerve.homEquiv_id _))

/-- Nor is it enough that the equivalences on boxes are natural: the morphism that forgets the whole
space, each member going on only to one of its own kind, is an identity on boxes, but the
equivalences at `ℝⁿ` are not natural in it. -/
theorem not_isComparedOnBoxes_forgetTop :
    ¬ IsComparedOnBoxes n
      (Subcomplex.ofSimplex (mapSimplex (nerveHomotopy (forgetTop (ULift.{u} (Fin n → ℝ))))))
      (Subcomplex.range
        (SSet.const (X := Δ[0]) (homVertexEquiv _ _ (LittleCubesOperad.liftProj.{u} n))))
      (SSet.const ⟨homVertexEquiv _ _ (LittleCubesOperad.liftProj.{u} n),
        ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩) :=
  not_isComparedOnBoxes_of_forget _ Nat.one_pos fun _ => if_pos rfl

/-! ### Families of boxes -/

/-- The unit box: the cube, parametrised by itself. -/
def unitBox (n : ℕ) : RnBox n :=
  ⟨0, 1, fun _ => one_pos⟩

/-- The unit box, read as an open subset of `ℝⁿ`, is the cube. -/
theorem openSet_unitBox (n : ℕ) :
    ((BoxTuple.opens.{u} (BoxTuple.of (k := 1) fun _ => unitBox n)).mem (0 : Fin 1) :
        Set (ULift.{u} (Fin n → ℝ))) = ULift.down ⁻¹' openCube n := by
  ext x
  exact RnBox.mem_set.trans (by simp [RnBox.lo, RnBox.hi, unitBox, mem_openCube_iff])

/-- A family of boxes has as many members in `E_n` as it has as a family of opens. -/
theorem boxes_proj_vertex (n : ℕ) (U : BoxTuple n) :
    (LittleCubesOperad.liftProj.{u} n).app (op ⦋0⦌)
        ((boxTupleToCubes.{u} n).app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ U))) =
      (OpenFam.proj _).app (op ⦋0⦌)
        ((boxTupleToOpens.{u} n).app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ U))) :=
  ComposableArrows.ext₀ rfl

/-- The two open halves of the interval. -/
noncomputable def halves : BoxTuple 1 :=
  BoxTuple.of (k := 2) fun a => ⟨fun _ => if a = 0 then -(1 / 2) else 1 / 2, fun _ => 1 / 2,
    fun _ => by norm_num⟩

/-- The map of the two halves of the interval to it. -/
noncomputable def halvesHom : halves ⟶ (BoxTuple.of (k := 1) fun _ => unitBox 1) :=
  ⟨fun _ => some (0 : Fin 1), fun a b _ i => by
      revert b
      fin_cases a <;> intro b <;> simp [halves, unitBox, RnBox.lo, RnBox.hi] <;> norm_num,
    fun a a' b _ _ hne => by
      rw [Set.disjoint_left]
      intro x hx hx'
      have h1 := RnBox.mem_set.1 hx 0
      have h2 := RnBox.mem_set.1 hx' 0
      revert hne h1 h2
      fin_cases a <;> fin_cases a' <;>
        simp [halves, RnBox.lo, RnBox.hi] <;> intros <;> linarith⟩

/-- The two halves of the interval map to it, the left one as the left little interval. -/
theorem exists_hom_halves :
    ∃ f : halves ⟶ (BoxTuple.of (k := 1) fun _ => unitBox 1),
      (∀ a, f.1 a = some (0 : Fin 1)) ∧
      ∃ e : RectEmb 1, ((BoxTuple.toCubeFam 1).map f).1 (0 : Fin 2) = Sum.inr ⟨(0 : Fin 1), e⟩ ∧
        e.shift 0 = -(1 / 2) ∧ e.scale 0 = 1 / 2 := by
  have h : halvesHom.1 (0 : Fin 2) = some (0 : Fin 1) := rfl
  refine ⟨halvesHom, fun _ => rfl, _, BoxTuple.slot_of_eq_some halvesHom h, ?_, ?_⟩
  · simp [RnBox.shift_emb, halves, unitBox]
  · simp [RnBox.scale_emb, halves, unitBox]

/-- Two copies of the interval. -/
def copies : BoxTuple 1 :=
  BoxTuple.of (k := 2) fun _ => unitBox 1

/-- Two copies of the interval do not map to it. -/
theorem not_exists_hom_copies :
    ¬ ∃ f : copies ⟶ (BoxTuple.of (k := 1) fun _ => unitBox 1), ∀ a, f.1 a = some (0 : Fin 1) := by
  rintro ⟨f, hf⟩
  exact Set.disjoint_left.1
    (f.2.2 (0 : Fin 2) (1 : Fin 2) (0 : Fin 1) (hf _) (hf _) (show (0 : Fin 2) ≠ 1 by decide))
    (unitBox 1).center_mem (unitBox 1).center_mem

/-- The criterion for morphisms: for a map of indices there is a morphism of families of boxes
exactly when the parametrised images lie in those they go to and are disjoint over one box, as
for disks. -/
theorem BoxTuple.exists_hom_iff {n : ℕ} {U V : BoxTuple n}
    (α : Fin U.card → Option (Fin V.card)) :
    (∃ f : U ⟶ V, f.1 = α) ↔
      (∀ a b, α a = some b → (U.box a).param '' openCube n ⊆ (V.box b).param '' openCube n) ∧
        ∀ a a' b, α a = some b → α a' = some b → a ≠ a' →
          Disjoint ((U.box a).param '' openCube n) ((U.box a').param '' openCube n) := by
  simp only [RnBox.image_param, RnBox.set_subset_iff]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun h => ⟨⟨α, h⟩, rfl⟩⟩

/-- Members of a family may repeat, as the colours in a list do: the cube twice is a family,
though it has no morphism to the one cube over which both lie (`not_exists_hom_copies`). -/
theorem BoxTuple.exists_repeated (n : ℕ) :
    ∃ U : BoxTuple n, U.card = 2 ∧ ∀ a, U.box a = unitBox n :=
  ⟨BoxTuple.of (k := 2) fun _ => unitBox n, rfl, fun _ => rfl⟩

/-- The colours are disks of `ℝⁿ`: the open of a box is non-empty and homeomorphic to `ℝⁿ`. -/
theorem BoxTuple.isDisk_mem {n : ℕ} (U : BoxTuple n) (a : Fin U.card) :
    ((BoxTuple.opens.{u} U).mem a : Set (ULift.{u} (Fin n → ℝ))).Nonempty ∧
      Nonempty ((BoxTuple.opens.{u} U).mem a ≃ₜ (Fin n → ℝ)) :=
  ⟨⟨ULift.up (U.box a).center, (U.box a).center_mem⟩, (U.box a).nonempty_openSet_homeomorph⟩

/-- Sequences of boxes are the sequences of these opens, with all morphisms of families of opens
between them: the suboperad on boxes is full. -/
theorem BoxTuple.toOpenFam_injective_bijective (n : ℕ) :
    Function.Injective (BoxTuple.toOpenFam.{u} n).obj ∧
      ∀ U V : BoxTuple n, Function.Bijective
        ((BoxTuple.toOpenFam.{u} n).map : (U ⟶ V) → _) := by
  refine ⟨fun ⟨k, c⟩ ⟨l, d⟩ h => ?_, fun U V => ⟨fun f g h => ?_, fun g => ?_⟩⟩
  · obtain rfl : k = l := congrArg OpenFam.card h
    obtain rfl : c = d := funext fun a => by
      have h' : (c a).openSet.{u} = (d a).openSet := by
        have := h; simp only [BoxTuple.toOpenFam, BoxTuple.opens] at this
        injection this with _ e
        exact congrFun e a
      exact RnBox.set_injective (Set.ext fun x =>
        (Set.ext_iff.1 (congrArg SetLike.coe h') (ULift.up x)))
    rfl
  · exact BoxTuple.hom_ext (congrArg (fun k => k.1) h :)
  · exact ⟨⟨g.1, (BoxTuple.isHom_opens_iff g.1).1 g.2⟩, rfl⟩

/-- A box may be forgotten: the one box maps to no boxes. -/
theorem BoxTuple.exists_hom_none (n : ℕ) :
    ∃ f : (BoxTuple.of (k := 1) fun _ => unitBox n) ⟶ (BoxTuple.of (k := 0) fun a => a.elim0),
      f.1 (0 : Fin 1) = none :=
  ⟨⟨fun _ => none, fun _ _ h => absurd h (by simp), fun _ _ _ h => absurd h (by simp)⟩, rfl⟩

/-- The vertices of `boxTuples` are the finite sequences of boxes, each once, whether or not the
boxes repeat or overlap. -/
theorem boxTuples_vertices_bijective (n : ℕ) :
    Function.Bijective fun U : BoxTuple n =>
      (ULift.up (ComposableArrows.mk₀ U) : (boxTuples.{u} n) _⦋0⦌) :=
  ⟨fun _ _ h => congrArg (fun x => x.down.obj 0) h,
    fun x => ⟨x.down.obj 0, congrArg ULift.up (ComposableArrows.ext₀ rfl)⟩⟩

/-- An edge of `boxTuples` from one sequence to another is a map of indices that sends each box
into a box containing it and disjoint boxes only to one index; every such map gives one. -/
theorem boxTuples_edge_iff {n : ℕ} (U V : BoxTuple n) (α : Fin U.card → Option (Fin V.card)) :
    (∃ (x : (boxTuples.{u} n) _⦋1⦌) (f : U ⟶ V),
        x = ULift.up (ComposableArrows.mk₁ f) ∧ f.1 = α) ↔
      (∀ a b, α a = some b → (U.box a).param '' openCube n ⊆ (V.box b).param '' openCube n) ∧
        ∀ a a' b, α a = some b → α a' = some b → a ≠ a' →
          Disjoint ((U.box a).param '' openCube n) ((U.box a').param '' openCube n) :=
  ⟨fun ⟨_, f, _, hf⟩ => (BoxTuple.exists_hom_iff α).1 ⟨f, hf⟩,
    fun h => let ⟨f, hf⟩ := (BoxTuple.exists_hom_iff α).2 h
      ⟨_, f, rfl, hf⟩⟩

/-- `boxTuples` has no other edges. -/
theorem boxTuples_exists_eq_edge {n : ℕ} (x : (boxTuples.{u} n) _⦋1⦌) :
    ∃ (U V : BoxTuple n) (f : U ⟶ V), x = ULift.up (ComposableArrows.mk₁ f) :=
  ⟨_, _, x.down.map' 0 1, congrArg ULift.up
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩

/-- In `boxTuples` the two halves of the interval have an edge to it over the one index, and two
copies of the interval have none. -/
theorem boxTuples_halves_copies :
    (∃ (x : (boxTuples.{u} 1) _⦋1⦌) (f : halves ⟶ BoxTuple.of (k := 1) fun _ => unitBox 1),
        x = ULift.up (ComposableArrows.mk₁ f) ∧ ∀ a, f.1 a = some (0 : Fin 1)) ∧
      ¬ ∃ (x : (boxTuples.{u} 1) _⦋1⦌) (f : copies ⟶ BoxTuple.of (k := 1) fun _ => unitBox 1),
        x = ULift.up (ComposableArrows.mk₁ f) ∧ ∀ a, f.1 a = some (0 : Fin 1) :=
  ⟨⟨_, halvesHom, rfl, fun _ => rfl⟩, fun ⟨_, f, _, hf⟩ => not_exists_hom_copies ⟨f, hf⟩⟩

/-- Edges of `boxTuples` compose by composing the maps of indices. -/
theorem boxTuples_comp {n : ℕ} {U V W : BoxTuple n} (f : U ⟶ V) (g : V ⟶ W) :
    ∃ y : (boxTuples.{u} n) _⦋2⦌,
      (boxTuples.{u} n).δ 2 y = ULift.up (ComposableArrows.mk₁ f) ∧
        (boxTuples.{u} n).δ 0 y = ULift.up (ComposableArrows.mk₁ g) ∧
          (boxTuples.{u} n).δ 1 y = ULift.up (ComposableArrows.mk₁ (f ≫ g)) :=
  ⟨ULift.up (ComposableArrows.mk₂ f g),
    congrArg ULift.up (nerve.δ₂_mk₂_eq f g), congrArg ULift.up (nerve.δ₀_mk₂_eq f g),
    congrArg ULift.up (nerve.δ₁_mk₂_eq f g)⟩

/-! ### The boxes and the whole space -/

/-- For a locally constant algebra a box and the whole space have the same value, by the edge of
the inclusion: the two ways in which `Φ F` is compared with `F` agree. -/
theorem isInvertibleEdge_box_to_top {C : SymmetricMonoidalInfinityCategory.{u}}
    {A : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total}
    (hA : IsLocallyConstantFactorizationAlgebra n C A) (a : RnBox n) :
    IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁ (OpenFam.single.map
      (homOfLE (le_top : a.openSet ≤ ⊤)))))) :=
  hA.2 _ _ le_top a.nonempty_openSet_homeomorph
    ⟨(Homeomorph.Set.univ _).trans Homeomorph.ulift⟩

/-- So for locally constant algebras the value of `Φ F` at the one cube is compared with `F` at
every box and at `ℝⁿ` by invertible edges, as is forced by local constancy. -/
theorem IsComparedOnBoxes.value_box_whole {C : SymmetricMonoidalInfinityCategory.{u}}
    {Φ : (locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C : SSet.{u}) ⟶
      (littleCubesAlgebras n C : SSet.{u})}
    (h : IsComparedOnBoxes n (locallyConstantFactorizationAlgebras _ n C)
      (littleCubesAlgebras n C) Φ)
    (F : (locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C : SSet.{u}) _⦋0⦌)
    (a : RnBox n) :
    (∃ e : Edge
        (((homVertexEquiv (nerve (OpenFam (ULift.{u} (Fin n → ℝ)))) C.total).symm F.1).app _
          (ComposableArrows.mk₀ (OpenFam.single.obj a.openSet)))
        (((homVertexEquiv (LittleCubesOperad.lift.{u} n) C.total).symm (Φ.app _ F).1).app _
          (ULift.up (LittleCubesOperad.vertex n 1))),
        IsInvertibleEdge e) ∧
      IsInvertibleEdge (Edge.mk' (((homVertexEquiv (nerve (OpenFam (ULift.{u} (Fin n → ℝ))))
          C.total).symm F.1).app _ (ComposableArrows.mk₁ (OpenFam.single.map
        (homOfLE (le_top : a.openSet ≤ ⊤)))))) :=
  ⟨h.exists_edge_box F a, isInvertibleEdge_box_to_top ((vertex_mem_fullSubcomplex_iff _).1 F.2.2) a⟩

/-- Restriction along a point is evaluation there, read as maps out of a point. -/
theorem pre_const_app {L : SSet.{u}} (W : SSet.{u}) (x : L _⦋0⦌) :
    (pre (SSet.const (X := Δ[0]) x)).app W = SSet.evalAt W x ≫ curry (snd Δ[0] W) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_pre]
  ext d ⟨a, φ⟩
  rfl

/-- For locally constant algebras the boxes determine the rest: a natural equivalence on the
families of boxes gives one of the value at `ℝⁿ` with that at the one cube, through the inclusion
of a box in `ℝⁿ`.  So the two clauses of a comparison use one identification of disks with the
cube. -/
theorem isComparedOnBoxes_of_boxes {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : ((ihom (LittleCubesOperad.lift.{u} n)).obj C.total).Subcomplex}
    {Φ : (locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C : SSet.{u}) ⟶
      (T : SSet.{u})}
    (h : AreNaturallyEquivalent
      ((locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C).ι ≫
        (pre (boxTupleToOpens.{u} n)).app C.total)
      (Φ ≫ T.ι ≫ (pre (boxTupleToCubes.{u} n)).app C.total)) :
    IsComparedOnBoxes n (locallyConstantFactorizationAlgebras _ n C) T Φ := by
  let p : C.total ⟶ nerve FinPtd.{u} := C.proj
  have : InnerFibration p := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total := quasicategory_of_innerFibration p
  refine ⟨h, ?_⟩
  let S := locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C
  let a : RnBox n := unitBox n
  let u₀ : (boxTuples.{u} n) _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (BoxTuple.of (k := 1) fun _ => a))
  have hb := h.comp_right ((pre (SSet.const (X := Δ[0]) u₀)).app C.total)
  have ho : SSet.const (X := Δ[0]) u₀ ≫ boxTupleToOpens.{u} n =
      SSet.const (ComposableArrows.mk₀ (OpenFam.single.obj a.openSet)) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have hc : SSet.const (X := Δ[0]) u₀ ≫ boxTupleToCubes.{u} n =
      SSet.const (ULift.up (LittleCubesOperad.vertex n 1)) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (congrArg ULift.up
      (congrArg ((LittleCubesOperad.ofNerve n).app _) (ComposableArrows.ext₀ rfl)))
  simp only [Category.assoc, ← NatTrans.comp_app, ← pre_map, ho, hc] at hb
  refine AreNaturallyEquivalent.trans (AreNaturallyEquivalent.symm ?_) hb
  have key : ∀ x y : (nerve (OpenFam (ULift.{u} (Fin n → ℝ)))) _⦋0⦌,
      AreNaturallyEquivalent (S.ι ≫ SSet.evalAt C.total x) (S.ι ≫ SSet.evalAt C.total y) →
      AreNaturallyEquivalent (S.ι ≫ (pre (SSet.const (X := Δ[0]) x)).app C.total)
        (S.ι ≫ (pre (SSet.const (X := Δ[0]) y)).app C.total) := by
    intro x y hxy
    have h' := hxy.comp_right (curry (snd Δ[0] C.total))
    rw [Category.assoc, Category.assoc] at h'
    exact (pre_const_app C.total x).symm ▸ (pre_const_app C.total y).symm ▸ h'
  refine key _ _ ?_
  let e : SSet.Edge (X := nerve (OpenFam (ULift.{u} (Fin n → ℝ))))
      (ComposableArrows.mk₀ (OpenFam.single.obj a.openSet))
      (ComposableArrows.mk₀ (OpenFam.single.obj ⊤)) :=
    nerve.edgeMk (OpenFam.single.map (homOfLE le_top))
  refine ⟨S.ι ▷ Δ[1] ≫ evalAtEdge C.total e, ?_, ?_, fun F => ?_⟩
  · exact (ι₀_comp_assoc _ _).trans (congrArg (S.ι ≫ ·) (ι₀_evalAtEdge C.total e))
  · exact (ι₁_comp_assoc _ _).trans (congrArg (S.ι ≫ ·) (ι₁_evalAtEdge C.total e))
  · refine isInvertibleEdge_of_edge_eq ?_
      (isInvertibleEdge_box_to_top ((vertex_mem_fullSubcomplex_iff _).1 F.2.2) a)
    have e₁ : lift (SSet.const F) (𝟙 Δ[1]) ≫ S.ι ▷ Δ[1] =
        lift (SSet.const F.1) (𝟙 Δ[1]) :=
      (lift_whiskerRight _ _ _).trans (congrArg (lift · (𝟙 Δ[1])) (SSet.const_comp _ _))
    refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv
      ((reassoc_of% e₁) (evalAtEdge C.total e))).trans (component_evalAtEdge C.total e F.1)).symm
    rfl

end FactorizationHomology
