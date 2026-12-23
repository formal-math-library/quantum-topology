import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ConservativeEquivalence
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.Postnikov.Lifting
import Canon.Lemmas.DerivedGeometry.Postnikov.MappingSquare
import Canon.Lemmas.DerivedGeometry.ReducedPoints.TowerComparison
import Canon.Lemmas.InfinityCat.CoherentFunctorDiagram
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Induction along Postnikov towers

Let `k` be a `ℚ`-algebra and `f` a map of left fibrations over animated algebras, both local along
the Postnikov tower of a connective dg algebra and along the squares of its square-zero extensions.
If `f` is a weak homotopy equivalence on the fibres over discrete algebras and over the bases of
the squares, it is one over the algebra.  As every animated algebra is equivalent to a semifree
algebra when the comparison is an equivalence, `f` is then one on every fibre.

## Main definitions and results

* `DerivedGeometry.resolvedPoint`, `resolvedDiagram`, `coneInclusion`: diagrams of dg algebras
  and cones over them, as diagrams of animated algebras.
* `DerivedGeometry.isWeakEquivalence_fibre_of_cone`: the comparison along one cone.
* `DerivedGeometry.isWeakEquivalence_fibre_resolvedPoint_iff`: invariance under maps bijective on
  homology.
* `DerivedGeometry.isWeakEquivalence_fibre_of_postnikov`: the induction.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Homology

variable {R S T : CommDGAlgCat.{u} k} {f : R ⟶ S} {g : S ⟶ T}

/-- Maps bijective on homology compose. -/
theorem IsHomologyBijective.trans (hf : IsHomologyBijective f) (hg : IsHomologyBijective g) :
    IsHomologyBijective (f ≫ g) := by
  refine ⟨fun y hy => ?_, fun a ha h => hf.2 a ha (hg.2 _ ?_ h)⟩
  · obtain ⟨a, b, ha, e⟩ := hg.1 y hy
    obtain ⟨a', b', ha', e'⟩ := hf.1 a ha
    refine ⟨a', g.hom.toAlgHom b' + b, ha', ?_⟩
    show g.hom.toAlgHom (f.hom.toAlgHom a') + _ = _
    rw [map_add, ← g.hom.map_d, ← add_assoc, ← map_add, e', e]
  · rw [← f.hom.map_d, ha, map_zero]

/-- A map followed by one bijective on homology is bijective on homology if the composite is. -/
theorem IsHomologyBijective.of_trans (hg : IsHomologyBijective g)
    (h : IsHomologyBijective (f ≫ g)) : IsHomologyBijective f := by
  refine ⟨fun y hy => ?_, fun a ha ⟨b, hb⟩ => h.2 a ha ⟨g.hom.toAlgHom b, ?_⟩⟩
  · obtain ⟨a, b, ha, e⟩ := h.1 (g.hom.toAlgHom y) (by rw [← g.hom.map_d, hy, map_zero])
    have hd : S.obj.d (f.hom.toAlgHom a - y) = 0 := by
      rw [map_sub, ← f.hom.map_d, ha, map_zero, hy, sub_zero]
    obtain ⟨c, hc⟩ := hg.2 _ hd ⟨-b, by
      rw [map_neg, map_sub, ← e]
      show _ = g.hom.toAlgHom (f.hom.toAlgHom a) - (g.hom.toAlgHom (f.hom.toAlgHom a) + _)
      abel⟩
    exact ⟨a, -c, ha, by rw [map_neg, hc]; abel⟩
  · rw [← g.hom.map_d, hb]
    rfl

end Homology

section Diagrams

variable [Algebra ℚ k]

/-- The semifree resolution of an algebra, as an object of the simplicial category. -/
abbrev resolvedAlgebra (A : CommDGAlgCat.{u} k) : (semifreeAlgebras k).Obj :=
  ⟨semifreeResolution A, isSemifree_semifreeResolution A⟩

/-- The animated algebra of an algebra: that of its semifree resolution. -/
def resolvedPoint (A : CommDGAlgCat.{u} k) : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
  (toAnimated k).app _ (algebraVertex (resolvedAlgebra A))

variable {J : Type} [SmallCategory J]

/-- A diagram of algebras, resolved in the simplicial category of semifree algebras. -/
def resolvedFunctor (D : J ⥤ CommDGAlgCat.{u} k) : J ⥤ (semifreeAlgebras k).Obj where
  obj j := resolvedAlgebra (D.obj j)
  map f := homOfMap (X := resolvedAlgebra _) (Y := resolvedAlgebra _) (resolutionMap (D.map f))
  map_id j := (congrArg (homOfMap (X := resolvedAlgebra _) (Y := resolvedAlgebra _))
    (((congrArg resolutionMap (D.map_id j))).trans (resolutionMap_id _))).trans homOfMap_id
  map_comp f g := (congrArg (homOfMap (X := resolvedAlgebra _) (Y := resolvedAlgebra _))
    (((congrArg resolutionMap (D.map_comp f g))).trans (resolutionMap_comp _ _))).trans
      (homOfMap_comp (X := resolvedAlgebra _) (Y := resolvedAlgebra _) (Z := resolvedAlgebra _)
        _ _)

/-- A diagram of algebras, as a diagram of animated algebras. -/
def resolvedDiagram (D : J ⥤ CommDGAlgCat.{u} k) :
    nerve (AsSmall.{u + 1} J) ⟶ animatedAlgebras k :=
  CoherentNerve.liftedDiagram.{u, u + 1} (resolvedFunctor D) ≫ toAnimated k

/-- The values of the diagram are the animated algebras of its algebras. -/
theorem resolvedDiagram_app (D : J ⥤ CommDGAlgCat.{u} k) (j : J) :
    (resolvedDiagram D).app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj j)) =
      resolvedPoint (D.obj j) :=
  congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
    (ComposableArrows.ext₀ rfl)

end Diagrams

section Cones

variable [Algebra ℚ k] {J : Type} [SmallCategory J] {D : J ⥤ CommDGAlgCat.{u} k}

/-- A cone as a diagram on the shape with an initial object added. -/
def coneFunctor (c : Cone D) : WithInitial J ⥤ CommDGAlgCat.{u} k :=
  WithInitial.lift D (Z := c.pt) (fun j => c.π.app j) fun _ _ f => c.w f

/-- The shape of a diagram in that of a cone over it. -/
def shapeIncl (J : Type) [SmallCategory J] :
    AsSmall.{u + 1} J ⥤ AsSmall.{u + 1} (WithInitial J) :=
  AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up

/-- The inclusion of a diagram of algebras in a cone over it, over the animated algebras. -/
def coneInclusion (c : Cone D) :
    Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (coneFunctor c)) ⟶
      Over.mk (resolvedDiagram (coneFunctor c)) :=
  Over.homMk (nerveMap (shapeIncl.{u} J)) rfl

/-- Along a cone for which two left fibrations are local, a map of them that is a weak
equivalence on the fibres over the diagram is one over the point of the cone. -/
theorem isWeakEquivalence_fibre_of_cone {X Y : Over (animatedAlgebras k : SSet.{u + 1})}
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (f : X ⟶ Y) (c : Cone D)
    (hlX : SSet.IsLocalAlong (coneInclusion c) X) (hlY : SSet.IsLocalAlong (coneInclusion c) Y)
    (h : ∀ j, HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint (D.obj j)))) :
    HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint c.pt)) := by
  have key := hlX.isWeakEquivalence_fibre hX hY hlY f (fun t => ?_)
    (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star))
    (leftAnodyne_const_asSmall WithInitial.starInitial)
  · change HigherCat.IsWeakEquivalence (overFibreMap f ((resolvedDiagram (coneFunctor c)).app _
      (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)))) at key
    rwa [resolvedDiagram_app] at key
  · obtain ⟨j, rfl⟩ : ∃ j, t = ComposableArrows.mk₀ j :=
      ⟨_, ComposableArrows.ext₀ rfl⟩
    change HigherCat.IsWeakEquivalence (overFibreMap f ((resolvedDiagram (coneFunctor c)).app _
      ((nerveMap (shapeIncl.{u} J)).app _ (ComposableArrows.mk₀ j))))
    rw [nerveMap_app_mk₀]
    erw [resolvedDiagram_app]
    exact h _

end Cones

section Invariance

variable [Algebra ℚ k] {X Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Along a map of semifree algebras bijective on homology the fibres are compared at the same
time. -/
theorem isWeakEquivalence_fibre_algebraVertex_iff (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y) {R S : (semifreeAlgebras k).Obj} {g : R.1 ⟶ S.1}
    (hg : IsHomologyBijective g) :
    HigherCat.IsWeakEquivalence (overFibreMap f ((toAnimated k).app _ (algebraVertex R))) ↔
      HigherCat.IsWeakEquivalence (overFibreMap f ((toAnimated k).app _ (algebraVertex S))) := by
  have := animatedAlgebras.quasicategory k
  exact SSet.isWeakEquivalence_fibre_iff_of_isInvertibleEdge hX hY f.left (Over.w f)
    ((edgeOfHom R S (homOfMap g)).map (toAnimated k))
    (InfinityCat.IsInvertibleEdge.map hg.isInvertibleEdge (toAnimated k))

/-- The resolution of a surjection of connective algebras with acyclic kernel compares the
fibres at the same time. -/
theorem isWeakEquivalence_fibre_resolvedPoint_iff (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y) {A B : CommDGAlgCat.{u} k}
    (hA : ∀ i : ℤ, i < 0 → A.obj.deg i = ⊥) (hB : ∀ i : ℤ, i < 0 → B.obj.deg i = ⊥)
    (g : A ⟶ B)
    (hsurj : Function.Surjective g.hom.toAlgHom)
    (hker : ∀ a, g.hom.toAlgHom a = 0 → A.obj.d a = 0 →
      ∃ c, g.hom.toAlgHom c = 0 ∧ A.obj.d c = a) :
    HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint A)) ↔
      HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint B)) := by
  have hres : ∀ {C : CommDGAlgCat.{u} k}, (∀ i : ℤ, i < 0 → C.obj.deg i = ⊥) →
      IsHomologyBijective (resolutionProj C) := fun {C} hC =>
    isHomologyBijective_of_surjective _
      (surjective_resolutionProj C fun i hi a ha => (Submodule.mem_bot k).1 (hC i hi ▸ ha))
      (resolutionProj_exists_primitive C)
  refine isWeakEquivalence_fibre_algebraVertex_iff hX hY f (R := resolvedAlgebra A)
    (S := resolvedAlgebra B) (g := resolutionMap g) ?_
  refine (hres hB).of_trans ?_
  rw [resolutionMap_proj]
  exact (hres hA).trans (isHomologyBijective_of_surjective g hsurj hker)

end Invariance

section Induction

variable [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥)

/-- The Postnikov tower of a connective algebra, as a cone over it. -/
def postnikovCone : Cone (Functor.ofOpSequence (postnikovStep hA)) where
  pt := A
  π := NatTrans.ofOpSequence (postnikovMap hA)
    fun n => by
      simp only [Functor.const_obj_map, Functor.ofOpSequence_map_homOfLE_succ]
      exact (Category.id_comp _).trans (postnikovMap_step hA n).symm

/-- The square of a square-zero extension, as a cone over its lower corner. -/
def SquareZeroIdeals.squareCone (S : SquareZeroIdeals A) :
    PullbackCone S.toBase S.bottom :=
  PullbackCone.mk S.incl (DGQuotient.commQuotientMap S.isDGIdeal_ann) S.incl_toBase

omit [Algebra ℚ k] in
/-- The algebra above a square-zero extension is connective. -/
theorem SquareZeroIdeals.cover_connective (S : SquareZeroIdeals A)
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (i : ℤ) (hi : i < 0) : S.cover.obj.deg i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun c hc => S.cover_ext
    (eq_zero_of_connective hA hi hc.1) (eq_zero_of_connective hA (by omega) hc.2)

variable {X Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Induction along the Postnikov tower.** A map of left fibrations local along the tower of
`A` and along the squares of its stages that is a weak equivalence on the fibres over the stage
`0`, over the discrete corners and over the bases of the squares is one over `A`. -/
theorem isWeakEquivalence_fibre_of_tower (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (htX : SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) X)
    (htY : SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) Y)
    (hsX : ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) X)
    (hsY : ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) Y)
    (h₀ : HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint (postnikov hA 0))))
    (hq : ∀ n, HigherCat.IsWeakEquivalence (overFibreMap f
      (resolvedPoint (DGQuotient.commQuotient (postnikovSquareZero hA n).isDGIdeal_ann))))
    (hb : ∀ n, HigherCat.IsWeakEquivalence (overFibreMap f
      (resolvedPoint (postnikovSquareZero hA n).base))) :
    HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint A)) := by
  have stage : ∀ n, HigherCat.IsWeakEquivalence
      (overFibreMap f (resolvedPoint (postnikov hA n))) := by
    intro n
    induction n with
    | zero => exact h₀
    | succ n ih =>
      have hc := (postnikovSquareZero hA n).cover_connective (postnikov_connective hA (n + 1))
      have hquot : ∀ i < 0, (DGQuotient.commQuotient
          (postnikovSquareZero hA n).isDGIdeal_ker).obj.deg i = ⊥ := fun i hi =>
        (Submodule.eq_bot_iff _).2 fun q hqi => by
          obtain ⟨x, hx, rfl⟩ := DGQuotient.exists_commQuotientMap_eq hqi
          rw [eq_zero_of_connective (postnikov_connective hA (n + 1)) hi hx, map_zero]
      refine isWeakEquivalence_fibre_of_cone hX hY f (postnikovSquareZero hA n).squareCone
        (hsX n) (hsY n) ?_
      rintro (_ | _ | _)
      · exact hb n
      · refine (isWeakEquivalence_fibre_resolvedPoint_iff hX hY f hc hquot _
          (postnikovSquareZero hA n).toQuot_surjective
          fun a ha hda => (postnikovSquareZero hA n).exists_toQuot_primitive' ha hda).2 ?_
        exact (isWeakEquivalence_fibre_resolvedPoint_iff hX hY f hquot
          (postnikov_connective hA n) _ (postnikovForget_surjective hA n)
          fun a ha hda => exists_postnikovForget_primitive' hA ha hda).2 ih
      · exact hq n
  exact isWeakEquivalence_fibre_of_cone hX hY f (postnikovCone hA) htX htY fun j => stage j.unop

/-- **Comparison by Postnikov induction.** When animated algebras are equivalent to dg algebras, a
map of left fibrations over animated algebras, both local along all Postnikov towers and their
squares, that is a weak equivalence on the fibres over discrete algebras and over the bases of
the squares is one on every fibre. -/
theorem isWeakEquivalence_fibre_of_postnikov (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (hlX : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) X ∧
        ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) X)
    (hlY : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) Y ∧
        ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) Y)
    (hdisc : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint B)))
    (hb : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      ∀ n, HigherCat.IsWeakEquivalence
        (overFibreMap f (resolvedPoint (postnikovSquareZero hA n).base)))
    (x : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (overFibreMap f x) := by
  have := animatedAlgebras.quasicategory k
  -- the point is equivalent to that of a semifree algebra
  obtain ⟨-, -, g, -, H, h₀, h₁, hH⟩ := hT
  let v : (DGAlgebra k) _⦋0⦌ := g.app _ x
  obtain ⟨R, hR⟩ : ∃ R, algebraVertex R = v := ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
  let l : Δ[1] ⟶ (animatedAlgebras k : SSet.{u + 1}) :=
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ H
  let d := SSet.Edge.mk' (SSet.yonedaEquiv l)
  have hl : ∀ i, l.app _ i = H.app (op ⦋0⦌) (x, i) := fun i => by
    refine congrArg (fun p => H.app (op ⦋0⦌) p) (Prod.ext ?_ rfl)
    exact (show (SSet.const x : Δ[1] ⟶ _).app _ i = x by
      simp [SSet.const]; rfl)
  have hsrc : d.edge = SSet.yonedaEquiv l := rfl
  obtain ⟨hd₀, hd₁⟩ := SSet.yonedaEquiv_symm_edge_app d
  rw [hsrc, Equiv.symm_apply_apply, hl] at hd₀ hd₁
  have hx₀ := hd₀.symm.trans (ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) x)
  have hx₁ := hd₁.symm.trans (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) x)
  have hd := SSet.isWeakEquivalence_fibre_iff_of_isInvertibleEdge hX hY f.left (Over.w f) d (hH x)
  rw [hx₀, hx₁] at hd
  refine hd.1 ?_
  show HigherCat.IsWeakEquivalence (overFibreMap f ((toAnimated k).app _ v))
  rw [← hR]
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have hR₀ : ∀ i < 0, R.1.obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun a ha => G.eq_zero_of_neg hi ha
  refine (isWeakEquivalence_fibre_algebraVertex_iff hX hY f (R := resolvedAlgebra R.1) (S := R)
    (g := resolutionProj R.1) (isHomologyBijective_of_surjective _
      (surjective_resolutionProj R.1 fun i hi a ha => G.eq_zero_of_neg hi ha)
      (resolutionProj_exists_primitive _))).1 ?_
  obtain ⟨htX, hsX⟩ := hlX R.1 hR₀ R.2
  obtain ⟨htY, hsY⟩ := hlY R.1 hR₀ R.2
  refine isWeakEquivalence_fibre_of_tower hR₀ hX hY f htX htY hsX hsY
    (hdisc _ fun i hi => ?_) (fun n => hdisc _ fun i hi => ?_) (hb R.1 hR₀ R.2)
  · refine (Submodule.eq_bot_iff _).2 fun q hq => ?_
    rcases lt_or_gt_of_ne hi with h | h
    · exact (Submodule.eq_bot_iff _).1 (postnikov_connective hR₀ 0 i h) q hq
    · exact eq_zero_of_lt_deg hR₀ (by simpa using h) hq
  · refine (Submodule.eq_bot_iff _).2 fun q hq => ?_
    obtain ⟨x, hx, rfl⟩ := DGQuotient.exists_commQuotientMap_eq hq
    exact DGQuotient.commQuotientMap_eq_zero_iff.2 (mem_ann_of_ne_zero hR₀ hi hx)

end Induction

end DerivedGeometry

end
