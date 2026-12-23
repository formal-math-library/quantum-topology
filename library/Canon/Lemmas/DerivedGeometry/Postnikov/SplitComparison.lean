import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSquareZero
import Canon.Lemmas.InfinityCat.LocalCospanSquare

/-!
# Comparison on split square-zero extensions

Let `f : X ⟶ Y` be a map of left fibrations over animated algebras, both local along Postnikov
towers and along the squares of the split extensions `T ⊕ N[m]`, with weakly contractible fibres
over discrete algebras.  If the fibres over `T ⊕ N[m]` are connected for `m ≥ 2` and `f` is
bijective on components over `T ⊕ N[1]`, then `f` is a weak homotopy equivalence on every fibre:
the square of `T ⊕ N[m]` makes the fibre over it the loops of the fibre over `T ⊕ N[m + 1]`.

## Main results

* `SSet.exists_isWeakEquivalence_fibre`: the fibres at the ends of an invertible edge.
* `DerivedGeometry.isWeakEquivalence_fibre_squareZeroShift`: the induction over one module.
* `DerivedGeometry.isWeakEquivalence_fibre_postnikovBase`: the bases of Postnikov towers.
* `DerivedGeometry.isWeakEquivalence_fibre_of_splitExtensions`: the criterion.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat MonoidalCategory
open CartesianMonoidalCategory
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SSet

open InfinityCat.mapOver in
/-- The fibres of a left fibration over the ends of an invertible edge are weakly equivalent. -/
theorem exists_isWeakEquivalence_fibre {B : SSet.{u}} [Quasicategory B] {W : Over B}
    (hW : leftFibrations W.hom) {x y : B _⦋0⦌} (e : Edge x y)
    (he : InfinityCat.IsInvertibleEdge e) :
    ∃ φ : pullback W.hom (SSet.const (X := Δ[0]) x) ⟶ pullback W.hom (SSet.const (X := Δ[0]) y),
      HigherCat.IsWeakEquivalence φ := by
  let K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ B := snd _ _ ≫ yonedaEquiv.symm e.edge
  have h₀ : ι₀ ≫ K = SSet.const x := by
    rw [← Category.assoc, ι₀_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app e).1]
  have h₁ : ι₁ ≫ K = SSet.const y := by
    rw [← Category.assoc, ι₁_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app e).2]
  have hK : IsInvertibleTransformation K := fun z =>
    InfinityCat.isInvertibleEdge_of_edge_eq (f := e) (by simp [K, ← Category.assoc]) he
  have := hW.kanComplex_mapOver K
  have := hW.kanComplex_mapOver (SSet.const x : Δ[0] ⟶ B)
  have := hW.kanComplex_mapOver (SSet.const y : Δ[0] ⟶ B)
  have hx : HigherCat.IsWeakEquivalence (precomp ι₀ h₀ W.hom) :=
    (isEquivalence_iff_isWeakEquivalence _).1 (isEquivalence_precomp_cylinder_zero hW K h₀)
  have hy : HigherCat.IsWeakEquivalence (precomp ι₁ h₁ W.hom) :=
    (isEquivalence_iff_isWeakEquivalence _).1 (isEquivalence_precomp_cylinder_one hW K hK h₁)
  obtain ⟨g, hg, hg'⟩ := hx.exists_homotopyInverse
  exact ⟨(pointIso W.hom x).inv ≫ g ≫ precomp ι₁ h₁ W.hom ≫ (pointIso W.hom y).hom,
    (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((HigherCat.isWeakEquivalence_of_homotopyInverse g _ hg' hg).comp
        (hy.comp (HigherCat.isWeakEquivalence_of_isIso _)))⟩

end SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The fibre over the animated algebra of an algebra. -/
abbrev algebraFibre (X : Over (animatedAlgebras k : SSet.{u + 1})) (A : CommDGAlgCat.{u} k) :
    SSet.{u + 1} :=
  pullback X.hom (SSet.const (X := Δ[0]) (resolvedPoint A))

/-- A fibre is weakly contractible exactly when the map to the base is a weak equivalence on it. -/
theorem isWeakEquivalence_toUnit_algebraFibre_iff (A : CommDGAlgCat.{u} k) :
    HigherCat.IsWeakEquivalence (toUnit (algebraFibre X A)) ↔
      HigherCat.IsWeakEquivalence
        (overFibreMap (Over.homMk X.hom : X ⟶ Over.mk (𝟙 _)) (resolvedPoint A)) := by
  have hu : HigherCat.IsWeakEquivalence (toUnit (algebraFibre
      (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) A)) := by
    rw [show toUnit (algebraFibre (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) A) =
      pullback.snd _ _ ≫ toUnit _ from toUnit_unique _ _]
    have : IsIso (toUnit (Δ[0] : SSet.{u + 1})) :=
      Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
    have : IsIso (pullback.snd (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom
        (SSet.const (X := Δ[0]) (resolvedPoint A))) :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 _) _))
    exact HigherCat.isWeakEquivalence_of_isIso _
  refine ⟨fun h => HigherCat.IsWeakEquivalence.of_comp_right hu ?_, fun h =>
    (HigherCat.isWeakEquivalence_toUnit_iff h).2 hu⟩
  rwa [show overFibreMap _ _ ≫ toUnit _ = toUnit (algebraFibre X A) from toUnit_unique _ _]

/-- A bijective map of connective algebras gives a homology bijective map of resolutions. -/
theorem isHomologyBijective_resolutionMap_of_bijective {A B : CommDGAlgCat.{u} k}
    (hA : ∀ i : ℤ, i < 0 → A.obj.deg i = ⊥) (hB : ∀ i : ℤ, i < 0 → B.obj.deg i = ⊥) (g : A ⟶ B)
    (hg : Function.Bijective g.hom.toAlgHom) : IsHomologyBijective (resolutionMap g) := by
  have hres : ∀ {C : CommDGAlgCat.{u} k}, (∀ i : ℤ, i < 0 → C.obj.deg i = ⊥) →
      IsHomologyBijective (resolutionProj C) := fun {C} hC =>
    isHomologyBijective_of_surjective _
      (surjective_resolutionProj C fun i hi a ha => (Submodule.mem_bot k).1 (hC i hi ▸ ha))
      (resolutionProj_exists_primitive C)
  refine (hres hB).of_trans ?_
  rw [resolutionMap_proj]
  refine (hres hA).trans (isHomologyBijective_of_surjective g hg.2 fun a ha _ => ⟨0, ?_⟩)
  rw [hg.1 (ha.trans (map_zero _).symm)]
  exact ⟨map_zero _, map_zero _⟩

/-- The fibres over connective algebras with a bijective map between them are weakly
equivalent. -/
theorem exists_isWeakEquivalence_algebraFibre (hX : leftFibrations X.hom)
    {A B : CommDGAlgCat.{u} k} (hA : ∀ i : ℤ, i < 0 → A.obj.deg i = ⊥)
    (hB : ∀ i : ℤ, i < 0 → B.obj.deg i = ⊥) (g : A ⟶ B)
    (hg : Function.Bijective g.hom.toAlgHom) :
    ∃ φ : algebraFibre X A ⟶ algebraFibre X B, HigherCat.IsWeakEquivalence φ := by
  have := animatedAlgebras.quasicategory k
  have h := isHomologyBijective_resolutionMap_of_bijective hA hB g hg
  exact SSet.exists_isWeakEquivalence_fibre hX
    ((edgeOfHom (resolvedAlgebra A) (resolvedAlgebra B)
      (homOfMap (X := resolvedAlgebra A) (Y := resolvedAlgebra B) (resolutionMap g))).map
      (toAnimated k))
    (InfinityCat.IsInvertibleEdge.map h.isInvertibleEdge (toAnimated k))

section Square

variable {A : CommDGAlgCat.{u} k} (S : SquareZeroIdeals A)

/-- The corners of the diagram of a square. -/
theorem squareCone_diagram_app (j : WalkingCospan) :
    (nerveMap (shapeIncl.{u} WalkingCospan) ≫ resolvedDiagram (coneFunctor S.squareCone)).app
        (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj j)) =
      resolvedPoint ((cospan S.toBase S.bottom).obj j) := by
  change (resolvedDiagram (coneFunctor S.squareCone)).app _
    ((nerveMap (shapeIncl.{u} WalkingCospan)).app _ _) = _
  rw [nerveMap_app_mk₀]
  erw [resolvedDiagram_app]
  rfl

variable (hX : leftFibrations X.hom) (hj : SSet.IsLocalAlong (coneInclusion S.squareCone) X)
  (hl : HigherCat.IsWeakEquivalence (toUnit (algebraFibre X S.cover)))
  (hr : HigherCat.IsWeakEquivalence
    (toUnit (algebraFibre X (DGQuotient.commQuotient S.isDGIdeal_ann))))

include hX hj hl hr in
/-- Under a contractible apex the fibre over the base has contractible loops at a point. -/
theorem exists_isWeakEquivalence_toUnit_loops_base
    (h : HigherCat.IsWeakEquivalence (toUnit (algebraFibre X A))) :
    ∃ y : Δ[0] ⟶ algebraFibre X S.base,
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y y)) := by
  have key := SSet.IsLocalAlong.exists_isWeakEquivalence_toUnit_loops_foot hX hj
    (t' := ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star))
    (leftAnodyne_const_asSmall WithInitial.starInitial)
    (by rw [squareCone_diagram_app]; exact hl) (by rw [squareCone_diagram_app]; exact hr)
    (by
      change HigherCat.IsWeakEquivalence (toUnit (pullback X.hom (SSet.const (X := Δ[0])
        ((resolvedDiagram (coneFunctor S.squareCone)).app _ _))))
      rw [resolvedDiagram_app]
      exact h)
  rw [squareCone_diagram_app] at key
  exact key

include hX hj hl hr in
/-- Contractible loops at one point over the apex are there at all points. -/
theorem isWeakEquivalence_toUnit_loops_corner {y : Δ[0] ⟶ algebraFibre X A}
    (h : HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y y)))
    (y' : Δ[0] ⟶ algebraFibre X A) :
    HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y' y')) := by
  have key : ∀ b, (resolvedDiagram (coneFunctor S.squareCone)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)) = b →
      ∀ y y' : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b),
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y y)) →
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y' y')) := by
    rintro b rfl y y' hy
    exact SSet.IsLocalAlong.isWeakEquivalence_toUnit_loops_apex hX hj
      (leftAnodyne_const_asSmall WithInitial.starInitial)
      (by rw [squareCone_diagram_app]; exact hl) (by rw [squareCone_diagram_app]; exact hr) hy y'
  exact key _ (resolvedDiagram_app _ _) y y' h

include hX hj hl hr in
/-- A map which is a weak equivalence over the apex of a square is one over the base when the
fibres there are connected. -/
theorem isWeakEquivalence_fibre_base (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (hjY : SSet.IsLocalAlong (coneInclusion S.squareCone) Y)
    (hlY : HigherCat.IsWeakEquivalence (toUnit (algebraFibre Y S.cover)))
    (hrY : HigherCat.IsWeakEquivalence
      (toUnit (algebraFibre Y (DGQuotient.commQuotient S.isDGIdeal_ann))))
    [Subsingleton (SSet.π₀ (algebraFibre X S.base))]
    [Subsingleton (SSet.π₀ (algebraFibre Y S.base))]
    (h : HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint A))) :
    HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint S.base)) := by
  have hc := squareCone_diagram_app S WalkingCospan.one
  have hsX : Subsingleton (SSet.π₀ (pullback X.hom (SSet.const (X := Δ[0])
      ((nerveMap (shapeIncl.{u} WalkingCospan) ≫ resolvedDiagram (coneFunctor S.squareCone)).app
        (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))))) := by
    rw [hc]; assumption
  have hsY : Subsingleton (SSet.π₀ (pullback Y.hom (SSet.const (X := Δ[0])
      ((nerveMap (shapeIncl.{u} WalkingCospan) ≫ resolvedDiagram (coneFunctor S.squareCone)).app
        (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))))) := by
    rw [hc]; assumption
  have key := SSet.IsLocalAlong.isWeakEquivalence_fibre_foot hX hY hj hjY
    (t' := ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star))
    (leftAnodyne_const_asSmall WithInitial.starInitial) f
    (by rw [squareCone_diagram_app]; exact hl) (by rw [squareCone_diagram_app]; exact hr)
    (by rw [squareCone_diagram_app]; exact hlY) (by rw [squareCone_diagram_app]; exact hrY)
    (by
      change HigherCat.IsWeakEquivalence
        (overFibreMap f ((resolvedDiagram (coneFunctor S.squareCone)).app _ _))
      rw [resolvedDiagram_app]
      exact h)
  rw [hc] at key
  exact key

end Square

section Split

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

omit [Algebra ℚ k] in
/-- The base of the square of a split extension is connective. -/
theorem splitSquareZero_base_connective {j : ℤ} (hj : 0 ≤ j) (i : ℤ) (hi : i < 0) :
    (splitSquareZero k T N j).base.obj.deg i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun q hq => ?_
  obtain ⟨c, hc, rfl⟩ := DGQuotient.exists_commQuotientMap_eq
    (h := (splitSquareZero k T N j).isDGIdeal_coverAnn) hq
  rw [eq_zero_of_connective ((splitSquareZero k T N j).cover_connective
    (squareZeroShift_connective k T N hj)) hi hc]
  exact map_zero _

/-- Over the feet of the square of a split extension the fibres are those over discrete
algebras. -/
theorem isWeakEquivalence_toUnit_splitSquareZero_cover (hX : leftFibrations X.hom)
    (hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre X B))) {j : ℤ} (hj : 0 ≤ j) :
    HigherCat.IsWeakEquivalence (toUnit (algebraFibre X (splitSquareZero k T N j).cover)) := by
  let S := splitSquareZero k T N j
  have hid : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    fun _ _ _ _ => inferInstanceAs (HasLiftingProperty _ (𝟙 _))
  have hq := splitSquareZero_quotient_discrete k T N j
  refine (isWeakEquivalence_toUnit_algebraFibre_iff S.cover).2 ?_
  exact (isWeakEquivalence_fibre_resolvedPoint_iff hX hid _
    (S.cover_connective (squareZeroShift_connective k T N hj))
    (fun i hi => hq i hi.ne) _ S.toQuot_surjective
    fun a ha hda => S.exists_toQuot_primitive' ha hda).2
      ((isWeakEquivalence_toUnit_algebraFibre_iff _).1 (hd _ hq))

/-- **The induction over one module.** -/
theorem isWeakEquivalence_fibre_squareZeroShift (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (hsX : ∀ m : ℕ, SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) X)
    (hsY : ∀ m : ℕ, SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) Y)
    (hdX : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre X B)))
    (hdY : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre Y B)))
    (hcX : ∀ m : ℕ, 2 ≤ m →
      Subsingleton (SSet.π₀ (algebraFibre X (squareZeroShift k T N m))))
    (hcY : ∀ m : ℕ, 2 ≤ m →
      Subsingleton (SSet.π₀ (algebraFibre Y (squareZeroShift k T N m))))
    (hone : Function.Bijective
      (SSet.mapπ₀ (overFibreMap f (resolvedPoint (squareZeroShift k T N (1 : ℕ))))))
    (n : ℕ) :
    HigherCat.IsWeakEquivalence
      (overFibreMap f (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))) := by
  have hr : ∀ j : ℤ, ∀ i : ℤ, i ≠ 0 →
      (DGQuotient.commQuotient (splitSquareZero k T N j).isDGIdeal_ann).obj.deg i = ⊥ :=
    splitSquareZero_quotient_discrete k T N
  have hbase : ∀ m : ℕ, ∀ i : ℤ, i < 0 → (splitSquareZero k T N m).base.obj.deg i = ⊥ := fun m =>
    splitSquareZero_base_connective T N (Int.natCast_nonneg m)
  have hsh : ∀ m : ℕ, ∀ i : ℤ, i < 0 → (squareZeroShift k T N m).obj.deg i = ⊥ := fun m =>
    squareZeroShift_connective k T N (Int.natCast_nonneg m)
  induction n with
  | zero =>
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX
      (resolvedPoint (squareZeroShift k T N (1 : ℕ)))
    have := InfinityCat.kanComplex_fibre_of_leftFibration hY
      (resolvedPoint (squareZeroShift k T N (1 : ℕ)))
    have hloops : ∀ {Z : Over (animatedAlgebras k : SSet.{u + 1})}, leftFibrations Z.hom →
        (∀ m : ℕ, SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) Z) →
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          HigherCat.IsWeakEquivalence (toUnit (algebraFibre Z B))) →
        ∀ y : Δ[0] ⟶ algebraFibre Z (squareZeroShift k T N (1 : ℕ)),
          HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y y)) := by
      intro Z hZ hsZ hdZ
      obtain ⟨y, hy⟩ := exists_isWeakEquivalence_toUnit_loops_base
        (splitSquareZero k T N (0 : ℕ)) hZ (hsZ 0)
        (isWeakEquivalence_toUnit_splitSquareZero_cover T N hZ hdZ le_rfl) (hdZ _ (hr _))
        (hdZ _ (squareZeroShift_zero_discrete k T N))
      obtain ⟨φ, hφ⟩ := exists_isWeakEquivalence_algebraFibre hZ (hbase 0) (hsh 1)
        (splitBaseMap k T N (0 : ℕ)) (splitBaseMap_bijective k T N _)
      have := InfinityCat.kanComplex_fibre_of_leftFibration hZ
        (resolvedPoint (squareZeroShift k T N (1 : ℕ)))
      have := InfinityCat.kanComplex_fibre_of_leftFibration hZ
        (resolvedPoint (splitSquareZero k T N (0 : ℕ)).base)
      have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
      exact isWeakEquivalence_toUnit_loops_corner (splitSquareZero k T N (1 : ℕ)) hZ (hsZ 1)
        (isWeakEquivalence_toUnit_splitSquareZero_cover T N hZ hdZ (Int.natCast_nonneg 1))
        (hdZ _ (hr _)) ((HigherCat.isWeakEquivalence_toUnit_iff
          (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
            (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0]) hφ
            (Category.id_comp (y ≫ φ)).symm (Category.id_comp (y ≫ φ)).symm)).1 hy)
    refine HigherCat.isWeakEquivalence_of_bijective_mapπ₀_of_loops _ hone fun x => ?_
    refine HigherCat.IsWeakEquivalence.of_comp_right (hloops hY hsY hdY _) ?_
    rw [show HigherCat.pathsMap _ x x ≫ toUnit _ = toUnit (HigherCat.hoPullback x x) from
      toUnit_unique _ _]
    exact hloops hX hsX hdX x
  | succ n ih =>
    let S := splitSquareZero k T N (n + 1 : ℕ)
    have hsub : ∀ {Z : Over (animatedAlgebras k : SSet.{u + 1})}, leftFibrations Z.hom →
        Subsingleton (SSet.π₀ (algebraFibre Z (squareZeroShift k T N (n + 1 + 1 : ℕ)))) →
        Subsingleton (SSet.π₀ (algebraFibre Z S.base)) := fun {Z} hZ h => by
      obtain ⟨φ, hφ⟩ := exists_isWeakEquivalence_algebraFibre hZ (hbase (n + 1)) (hsh (n + 1 + 1))
        (splitBaseMap k T N (n + 1 : ℕ)) (splitBaseMap_bijective k T N _)
      exact hφ.bijective_mapπ₀.1.subsingleton
    have := hsub hX (hcX _ (by omega))
    have := hsub hY (hcY _ (by omega))
    refine (isWeakEquivalence_fibre_resolvedPoint_iff hX hY f (hbase (n + 1)) (hsh (n + 1 + 1))
      (splitBaseMap k T N (n + 1 : ℕ)) (splitBaseMap_bijective k T N _).2 fun a ha _ => ⟨0, ?_⟩).1
      (isWeakEquivalence_fibre_base S hX (hsX _)
        (isWeakEquivalence_toUnit_splitSquareZero_cover T N hX hdX (Int.natCast_nonneg _))
        (hdX _ (hr _)) hY f (hsY _)
        (isWeakEquivalence_toUnit_splitSquareZero_cover T N hY hdY (Int.natCast_nonneg _))
        (hdY _ (hr _)) ih)
    rw [(splitBaseMap_bijective k T N _).1 (ha.trans (map_zero _).symm)]
    exact ⟨map_zero _, map_zero _⟩

end Split

/-- The bases of a Postnikov tower are split extensions, so a map which is a weak equivalence
over all of these in positive degrees is one over the bases. -/
theorem isWeakEquivalence_fibre_postnikovBase (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ),
      HigherCat.IsWeakEquivalence
        (overFibreMap f (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))))
    {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) :
    HigherCat.IsWeakEquivalence
      (overFibreMap f (resolvedPoint (postnikovSquareZero hA n).base)) := by
  obtain ⟨T, _, _, N, _, _, _, _, _, _, g, hg⟩ := exists_squareZeroShift_bijective_base hA n
  refine (isWeakEquivalence_fibre_resolvedPoint_iff hX hY f
    (squareZeroShift_connective k T N (by omega)) (fun i hi => ?_) g hg.2
    fun a ha _ => ⟨0, ?_⟩).1 (h T N (n + 1))
  · refine (Submodule.eq_bot_iff _).2 fun q hq => ?_
    obtain ⟨c, hc, rfl⟩ := DGQuotient.exists_commQuotientMap_eq
      (h := (postnikovSquareZero hA n).isDGIdeal_coverAnn) hq
    rw [eq_zero_of_connective ((postnikovSquareZero hA n).cover_connective
      (postnikov_connective hA (n + 1))) hi hc]
    exact map_zero _
  · rw [hg.1 (ha.trans (map_zero _).symm)]
    exact ⟨map_zero _, map_zero _⟩

/-- **Comparison on split extensions.** When animated algebras are equivalent to dg algebras, a map
of left fibrations local along Postnikov towers and the squares of split extensions, with
contractible fibres over discrete algebras, connected ones over `T ⊕ N[m]` for `m ≥ 2` and the same
components over `T ⊕ N[1]`, is a weak equivalence on every fibre. -/
theorem isWeakEquivalence_fibre_of_splitExtensions
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (hlX : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) X ∧
        ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) X)
    (hlY : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) Y ∧
        ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) Y)
    (hsX : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ),
      SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) X)
    (hsY : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ),
      SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) Y)
    (hdX : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre X B)))
    (hdY : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre Y B)))
    (hcX : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ), 2 ≤ m →
      Subsingleton (SSet.π₀ (algebraFibre X (squareZeroShift k T N m))))
    (hcY : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ), 2 ≤ m →
      Subsingleton (SSet.π₀ (algebraFibre Y (squareZeroShift k T N m))))
    (hone : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N],
      Function.Bijective
        (SSet.mapπ₀ (overFibreMap f (resolvedPoint (squareZeroShift k T N (1 : ℕ))))))
    (x : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (overFibreMap f x) := by
  refine isWeakEquivalence_fibre_of_postnikov hT hX hY f hlX hlY (fun B hB => ?_)
    (fun A hA _ n => ?_) x
  · refine HigherCat.IsWeakEquivalence.of_comp_right (hdY B hB) ?_
    rw [show overFibreMap f (resolvedPoint B) ≫ toUnit _ = toUnit (algebraFibre X B) from
      toUnit_unique _ _]
    exact hdX B hB
  · exact isWeakEquivalence_fibre_postnikovBase hX hY f (fun T _ _ N _ _ _ _ _ _ n =>
      isWeakEquivalence_fibre_squareZeroShift T N hX hY f (hsX T N) (hsY T N) hdX hdY
        (hcX T N) (hcY T N) (hone T N) n) hA n

end DerivedGeometry

end
