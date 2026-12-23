import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightFibrationFibres
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexCocone
import Canon.Lemmas.InfinityCat.DiscreteRightFibration
import Canon.Lemmas.InfinityCat.OverObjectsFibre
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Reduced algebras of finite type over a reduced algebra, among animated algebras

The reduced algebras of finite type over `A` are the arrows of animated algebras from reduced
algebras of finite type to the discrete algebra of `A`, since ordinary algebras are fully faithful
among animated algebras: the comparison is a fibrewise weak equivalence of right fibrations.

## Main results

* `ReducedPoints.indexToOverObjects`, and `ReducedPoints.exists_inverse_indexToOverObjects`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open DerivedGeometry InfinityCat

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k]

variable (k) in
/-- The reduced algebras of finite type. -/
abbrev fgReduced : ObjectProperty (CommAlgCat.{u} k) :=
  fun B => Algebra.FiniteType k B ∧ IsReduced B

variable (k) in
/-- The reduced algebras of finite type among animated algebras. -/
abbrev fgReducedMap : (nerve (fgReduced k).FullSubcategory : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  nerveMap (fgReduced k).ι ≫ animatedAlgebras.ofAlgebraFunctor k

variable (A : CommAlgCat.{u} k)

/-- The algebra of an index. -/
def indexBaseFunctor : Index A ⥤ (fgReduced k).FullSubcategory :=
  (fgReduced k).lift ((isIndex A).ι ⋙ Over.forget A) fun B => B.property

/-- The algebra of an index, on nerves. -/
abbrev indexBase : (nerve (Index A) : SSet.{u + 1}) ⟶ nerve (fgReduced k).FullSubcategory :=
  nerveMap (indexBaseFunctor A)

/-- The cocone starts at the algebras of the indices. -/
theorem ι₀_indexCocone : ι₀ ≫ indexCocone A = indexBase A ≫ fgReducedMap k := by
  rw [indexCocone, InfinityCat.ι₀_nerveCocone_assoc]
  rfl

/-- A chain of indices is determined by its algebras and its last object. -/
theorem isDiscreteRightFibration_indexBase : IsDiscreteRightFibration (indexBase A) := by
  intro n t x hx
  let X : Index A := x.obj 0
  have hX : (indexBaseFunctor A).obj X = t.obj (Fin.last n) :=
    congrArg (fun F : ComposableArrows (fgReduced k).FullSubcategory 0 => F.obj 0) hx
  let hom : ∀ i, (t.obj i).obj ⟶ A := fun i =>
    (t.map (homOfLE (Fin.le_last i))).hom ≫ eqToHom (congrArg (·.obj) hX.symm) ≫ X.obj.hom
  let y : ComposableArrows (Index A) n :=
    { obj := fun i => ⟨Over.mk (hom i), (t.obj i).property⟩
      map := fun {i i'} f => ObjectProperty.homMk (Over.homMk (t.map f).hom (by
        change (t.map f).hom ≫ hom i' = hom i
        simp only [hom, ← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, ← t.map_comp]
        rfl))
      map_id := fun i => ObjectProperty.hom_ext _
        (Over.OverMorphism.ext (congrArg (fun g => g.hom) (t.map_id i)))
      map_comp := fun f g => ObjectProperty.hom_ext _
        (Over.OverMorphism.ext (congrArg (fun g => g.hom) (t.map_comp f g))) }
  have hy : y ⋙ indexBaseFunctor A = t :=
    SSet.eq_of_comp_ι (Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)
  refine ⟨y, ⟨hy, ?_⟩, fun z ⟨hz, hzx⟩ => ?_⟩
  · refine ComposableArrows.ext₀ (ObjectProperty.FullSubcategory.ext ?_)
    have key : ∀ (B : (fgReduced k).FullSubcategory) (e : (indexBaseFunctor A).obj X = B),
        Over.mk (eqToHom (congrArg (·.obj) e.symm) ≫ X.obj.hom) = X.obj := by
      rintro _ rfl
      exact (congrArg Over.mk (Category.id_comp _)).trans rfl
    change Over.mk (hom (Fin.last n)) = X.obj
    refine (congrArg Over.mk ?_).trans (key _ hX)
    exact (congrArg (fun g => g.hom ≫ eqToHom (congrArg (·.obj) hX.symm) ≫ X.obj.hom)
      (t.map_id (Fin.last n))).trans (Category.id_comp _)
  · subst hz
    refine SSet.eq_of_comp_ι ?_
    have hlast : z.obj (Fin.last n) = X :=
      congrArg (fun F : ComposableArrows (Index A) 0 => F.obj 0) hzx
    have hobj : ∀ i, (z.obj i).obj = Over.mk (hom i) := fun i => by
      have key : ∀ (W : Index A) (e : z.obj (Fin.last n) = W)
          (e' : ((indexBaseFunctor A).obj (z.obj (Fin.last n))).obj =
            ((indexBaseFunctor A).obj W).obj),
          (z.map (homOfLE (Fin.le_last i))).hom.left ≫ eqToHom e' ≫ W.obj.hom =
            (z.obj i).obj.hom := by
        rintro _ rfl e'
        exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Over.w _)
      exact (congrArg Over.mk (key X hlast _)).symm
    exact Functor.hext hobj fun i i' f => by
      have h₁ := hobj i
      have h₂ := hobj i'
      have key : ∀ (a b : Over A) (g : a ⟶ b) (a' b' : Over A) (_ : a = a') (_ : b = b')
          (g' : a' ⟶ b'), g.left ≍ g'.left → g ≍ g' := by
        rintro a b g _ _ rfl rfl g' hg
        exact heq_of_eq (Over.OverMorphism.ext (eq_of_heq hg))
      exact key _ _ _ _ _ h₁ h₂ _ HEq.rfl

/-- The indices as objects over `A`. -/
def indexToOverObjects : (nerve (Index A) : SSet.{u + 1}) ⟶
    overObjects (fgReducedMap k) (discreteAlgebra A) :=
  overObjects.mk (indexBase A) (indexCocone A) (ι₀_indexCocone A) (ι₁_indexCocone A)

/-- The comparison lies over the algebras. -/
theorem indexToOverObjects_base :
    indexToOverObjects A ≫ overObjects.base _ _ = indexBase A :=
  overObjects.mk_base _ _ _ _

variable (b : (nerve (fgReduced k).FullSubcategory : SSet.{u + 1}) _⦋0⦌)

/-- The indices over an algebra, as maps of algebras to `A`. -/
def fibreToMaps : Limits.pullback (indexBase A) (SSet.const (X := Δ[0]) b) ⟶
    (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).mapSpace ((nerveMap (fgReduced k).ι).app _ b)
      (nerveEquiv.symm A) :=
  mapSpace.ofArrows ((β_ Δ[1] _).hom ≫ pullback.fst _ _ ▷ Δ[1] ≫
      InfinityCat.nerveCocone (indexForgetCocone A))
    (by
      have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (β_ (Δ[1] : SSet.{u + 1})
          (Limits.pullback (indexBase A) (SSet.const (X := Δ[0]) b))).hom = ι₀ := by
        ext <;> rfl
      have e' : nerveMap ((isIndex A).ι ⋙ Over.forget A) =
          indexBase A ≫ nerveMap (fgReduced k).ι := rfl
      rw [reassoc_of% e, ι₀_comp_assoc, InfinityCat.ι₀_nerveCocone, e', pullback.condition_assoc,
        SSet.const_comp, SSet.comp_const])
    (by
      have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (β_ (Δ[1] : SSet.{u + 1})
          (Limits.pullback (indexBase A) (SSet.const (X := Δ[0]) b))).hom = ι₁ := by
        ext <;> rfl
      rw [reassoc_of% e, ι₁_comp_assoc, InfinityCat.ι₁_nerveCocone]
      exact SSet.comp_const _ _)

/-- The arrow of a vertex of the fibre is the structure map of its index. -/
theorem edge_fibreToMaps {x : (Δ[0] : SSet.{u + 1}) ⟶
    Limits.pullback (indexBase A) (SSet.const (X := Δ[0]) b)}
    {X : (nerve (Index A) : SSet.{u + 1}) _⦋0⦌} (hX : x ≫ pullback.fst _ _ = SSet.const X) :
    (mapSpace.edge (x ≫ fibreToMaps A b)).edge = ComposableArrows.mk₁ (X.obj 0).obj.hom := by
  have e : lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
      mapSpace.arrows (x ≫ fibreToMaps A b) =
      lift (SSet.const X) (𝟙 _) ≫ InfinityCat.nerveCocone (indexForgetCocone A) := by
    refine (congrArg (_ ≫ ·) (mapSpace.arrows_comp _ _)).trans ?_
    refine (congrArg (fun g => _ ≫ _ ◁ x ≫ g) (mapSpace.arrows_ofArrows _ _ _)).trans ?_
    rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc, hX]
    simp only [← Category.assoc]
    congr 1
  refine (congrArg SSet.yonedaEquiv e).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (X.obj 0).obj.hom ≫ 𝟙 A = _
  rw [Category.comp_id]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The indices over an algebra are the maps from it to `A`, on vertices. -/
theorem fibreToMaps_bijective :
    Function.Bijective fun x : (Δ[0] : SSet.{u + 1}) ⟶
      Limits.pullback (indexBase A) (SSet.const (X := Δ[0]) b) => x ≫ fibreToMaps A b := by
  have hconst : ∀ x : (Δ[0] : SSet.{u + 1}) ⟶
      Limits.pullback (indexBase A) (SSet.const (X := Δ[0]) b),
      ∃ X, x ≫ pullback.fst _ _ = SSet.const X ∧ (indexBase A).app _ X = b := fun x => by
    refine ⟨SSet.yonedaEquiv (x ≫ pullback.fst _ _),
      ((SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)).symm, ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.condition, SSet.comp_const,
      SSet.comp_const]
    exact SSet.yonedaEquiv_const b
  refine ⟨fun x x' h => ?_, fun v => ?_⟩
  · obtain ⟨X, hX, hb⟩ := hconst x
    obtain ⟨X', hX', hb'⟩ := hconst x'
    have he := (edge_fibreToMaps A b hX).symm.trans
      ((congrArg (fun g => (mapSpace.edge g).edge) h).trans (edge_fibreToMaps A b hX'))
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hX, hX']
    refine congrArg SSet.const (ComposableArrows.ext₀ (ObjectProperty.FullSubcategory.ext ?_))
    have key : ∀ (Z Z' : Over A),
        ComposableArrows.mk₁ Z.hom = ComposableArrows.mk₁ Z'.hom → Z = Z' := by
      rintro ⟨B, ⟨⟨⟩⟩, f⟩ ⟨B', ⟨⟨⟩⟩, f'⟩ hff
      obtain rfl : B = B' := congrArg (fun F : ComposableArrows _ 1 => F.obj 0) hff
      refine congrArg Over.mk ?_
      exact (Functor.congr_hom hff (homOfLE (Fin.zero_le 1))).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    exact key _ _ he
  · let e := mapSpace.edge v
    have h₀ : e.edge.obj 0 = (b.obj 0).obj :=
      congrArg (fun F : ComposableArrows (CommAlgCat.{u} k) 0 => F.obj 0) e.src_eq
    have h₁ : e.edge.obj 1 = A :=
      congrArg (fun F : ComposableArrows (CommAlgCat.{u} k) 0 => F.obj 0) e.tgt_eq
    let h : (b.obj 0).obj ⟶ A := eqToHom h₀.symm ≫ e.edge.map' 0 1 ≫ eqToHom h₁
    let X : (nerve (Index A) : SSet.{u + 1}) _⦋0⦌ :=
      nerveEquiv.symm ⟨Over.mk h, (b.obj 0).property⟩
    let x : (Δ[0] : SSet.{u + 1}) ⟶ Limits.pullback (indexBase A) (SSet.const (X := Δ[0]) b) :=
      pullback.lift (SSet.const X) (𝟙 _) (by
        rw [SSet.const_comp, Category.id_comp]
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl))
    refine ⟨x, mapSpace.edge_bijective.1 (Edge.ext ?_)⟩
    rw [edge_fibreToMaps A b (pullback.lift_fst _ _ _)]
    refine (ComposableArrows.ext₁ h₀ h₁ ?_).symm
    change _ = eqToHom _ ≫ h ≫ eqToHom _
    simp only [h, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)).symm

/-- The indices over an algebra are the maps from it to `A`. -/
theorem isIso_fibreToMaps : IsIso (fibreToMaps A b) := by
  have : ∀ n, IsIso ((fibreToMaps A b).app n) := by
    intro n
    induction n using Opposite.rec with | _ n =>
    induction n using SimplexCategory.rec with | _ n =>
    rw [isIso_iff_bijective]
    refine ⟨fun y y' h => ?_, fun y => ?_⟩
    · obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.surjective y
      obtain ⟨g', rfl⟩ := SSet.yonedaEquiv.surjective y'
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp] at h
      have h' := SSet.yonedaEquiv.injective h
      refine congrArg SSet.yonedaEquiv ?_
      have hw : ∀ w : (Δ[n] : SSet.{u + 1}) _⦋0⦌,
          (SSet.const w : Δ[0] ⟶ Δ[n]) ≫ g = SSet.const w ≫ g' := fun w =>
        (fibreToMaps_bijective A b).1 (by
          change (SSet.const w ≫ g) ≫ fibreToMaps A b = (SSet.const w ≫ g') ≫ fibreToMaps A b
          rw [Category.assoc, Category.assoc, h'])
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      refine (isDiscreteRightFibration_indexBase A).hom_ext ?_ fun w => ?_
      · rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
          SSet.comp_const]
      · have := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ pullback.fst (indexBase A) _)) (hw w)
        simpa [SSet.const_comp, SSet.yonedaEquiv_const] using this
    · obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.surjective y
      let w : (Δ[n] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      obtain ⟨x, hx⟩ := (fibreToMaps_bijective A b).2 (SSet.const w ≫ g)
      refine ⟨SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from _ ≫ x), ?_⟩
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
      exact congrArg SSet.yonedaEquiv
        ((congrArg (_ ≫ ·) hx).trans (InfinityCat.nerveMapSpace_eq_from_comp g w).symm)
  exact NatIso.isIso_of_isIso_app _

/-- The comparison on the fibre over an algebra. -/
abbrev fibreComparison :=
  pullback.map (indexBase A) (SSet.const (X := Δ[0]) b) (overObjects.base (fgReducedMap k) _)
    (SSet.const b) (indexToOverObjects A) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (indexToOverObjects_base A).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- On fibres the comparison is the embedding of maps of algebras into maps of animated
algebras. -/
theorem fibreComparison_fibreToMapSpace :
    fibreComparison A b ≫ overObjects.fibreToMapSpace (fgReducedMap k) (discreteAlgebra A) b =
      fibreToMaps A b ≫ mapSpaceMap (animatedAlgebras.ofAlgebraFunctor k)
        ((nerveMap (fgReduced k).ι).app _ b) (nerveEquiv.symm A) := by
  refine mapSpace.hom_ext ?_
  refine (mapSpace.arrows_comp _ _).trans (Eq.trans ?_ (arrows_comp_mapSpaceMap _ _).symm)
  refine Eq.trans ?_
    (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (mapSpace.arrows_ofArrows _ _ _)).symm
  refine (congrArg (_ ≫ ·) (mapSpace.arrows_ofArrows _ _ _)).trans ?_
  rw [BraidedCategory.braiding_naturality_right_assoc,
    ← overObjects.homotopy_comp, pullback.lift_fst, overObjects.homotopy_comp,
    indexToOverObjects, overObjects.homotopy_mk, indexCocone]
  simp only [Category.assoc]

/-- The comparison is a fibrewise weak equivalence, since ordinary algebras are fully faithful
among animated algebras. -/
theorem isWeakEquivalence_fibreComparison :
    HigherCat.IsWeakEquivalence (fibreComparison A b) := by
  have := overObjects.isIso_fibreToMapSpace (fgReducedMap k) (discreteAlgebra A) b
  have := isIso_fibreToMaps A b
  have := animatedAlgebras.quasicategory k
  have h := (InfinityCat.IsHomotopyEquivalence.isWeakEquivalence
    (isFullyFaithful_iff.1 (DerivedGeometry.isFullyFaithful_ofAlgebraFunctor k)
      ((nerveMap (fgReduced k).ι).app _ b) (nerveEquiv.symm A)))
  rw [← HigherCat.Bridge.isWeakEquivalence_iff] at h ⊢
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
    (overObjects.fibreToMapSpace (fgReducedMap k) (discreteAlgebra A) b))).1 ?_
  rw [fibreComparison_fibreToMapSpace]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp h

/-- The indices are the objects over `A` among animated algebras, up to homotopies over the
reduced algebras of finite type. -/
theorem exists_inverse_indexToOverObjects :
    ∃ g : overObjects (fgReducedMap k) (discreteAlgebra A) ⟶ nerve (Index A),
      g ≫ indexBase A = overObjects.base _ _ ∧
      (∃ Φ : (nerve (Index A) : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (Index A),
        ι₀ ≫ Φ = indexToOverObjects A ≫ g ∧ ι₁ ≫ Φ = 𝟙 _ ∧
          Φ ≫ indexBase A = fst _ _ ≫ indexBase A) ∧
      ∃ Ψ : overObjects (fgReducedMap k) (discreteAlgebra A) ⊗ Δ[1] ⟶
          overObjects (fgReducedMap k) (discreteAlgebra A),
        ι₀ ≫ Ψ = g ≫ indexToOverObjects A ∧ ι₁ ≫ Ψ = 𝟙 _ ∧
          Ψ ≫ overObjects.base _ _ = fst _ _ ≫ overObjects.base _ _ :=
  have := animatedAlgebras.quasicategory k
  SSet.IsRightFibration_o.exists_inverse_over
    ((Export.isRightFibration_iff_o _).1
      (isDiscreteRightFibration_indexBase A).isRightFibration)
    ((Export.isRightFibration_iff_o _).1
      (overObjects.liftsHomotopiesFromOne_base _ _).isRightFibration)
    (indexToOverObjects A) (indexToOverObjects_base A) fun b =>
      isWeakEquivalence_fibreComparison A b

end ReducedPoints
