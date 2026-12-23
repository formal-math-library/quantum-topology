import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitConnected
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitCorners
import Canon.Lemmas.InfinityCat.LocalCospanHomogeneity

/-!
# Comparison over discrete points

Let `f : X ⟶ Y` be a map of Postnikov local left fibrations over animated algebras that is a weak
equivalence on the fibres over discrete algebras, which have weakly contractible loops at all
points.  If it is bijective on components over the extensions `T ⊕ N[m]`, `m ≥ 1`, it is an
equivalence over animated algebras.  Unlike in the comparison on split extensions, the fibres over
discrete algebras may have many points: over the square of `T ⊕ N[m]` the loops at a point are
those at a point that leads to the same components over the feet, one of which is trivial.

## Main results

* `DerivedGeometry.exists_isWeakEquivalence_pathsMap_base`: loops at trivial points.
* `DerivedGeometry.isWeakEquivalence_pathsMap_corner`: homogeneity.
* `DerivedGeometry.isEquivalenceOver_of_discretePoints`: the criterion.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat MonoidalCategory
open CartesianMonoidalCategory
open SSet (overFibreMap leftFibrations hoObj edgeClass)

noncomputable section

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X Y : Over (animatedAlgebras k : SSet.{u + 1})}

section Square

variable {A : CommDGAlgCat.{u} k} (S : SquareZeroIdeals A)

/-- The edge from the apex to an object of the cospan. -/
def squareApexEdge (j : WalkingCospan) : SSet.Edge (X := nerve squareShape.{u})
    (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star))
    ((nerveMap (shapeIncl.{u} WalkingCospan)).app _ (SSet.cospanVertex j)) :=
  (nerve.edgeMk (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of j)) :
    (AsSmall.up.obj WithInitial.star : squareShape.{u}) ⟶ AsSmall.up.obj (WithInitial.of j))).ofEq
    rfl (nerveMap_app_mk₀ (shapeIncl.{u} WalkingCospan) (AsSmall.up.obj j)).symm

/-- The vertex of the apex. -/
abbrev squareApexVertex : (nerve squareShape.{u}) _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)

/-- Every object of the cospan is under one of the feet, under the apex. -/
theorem exists_squareFoot (l : (nerve (AsSmall.{u + 1, 0, 0} WalkingCospan)) _⦋0⦌) :
    ∃ c ∈ ({WalkingCospan.left, WalkingCospan.right} : Set WalkingCospan),
      Nonempty (SSet.Edge ((nerveMap (shapeIncl.{u} WalkingCospan)).app _ (SSet.cospanVertex c))
        ((nerveMap (shapeIncl.{u} WalkingCospan)).app _ l)) := by
  obtain ⟨j, rfl⟩ : ∃ j, l = SSet.cospanVertex j :=
    ⟨AsSmall.down.obj ((l : ComposableArrows _ 0).obj 0), ComposableArrows.ext₀ rfl⟩
  match j with
  | some WalkingPair.left => exact ⟨WalkingCospan.left, by simp, ⟨SSet.Edge.id _⟩⟩
  | some WalkingPair.right => exact ⟨WalkingCospan.right, by simp, ⟨SSet.Edge.id _⟩⟩
  | none =>
    exact ⟨WalkingCospan.left, by simp, ⟨(nerve.edgeMk
      (AsSmall.up.map WalkingCospan.Hom.inl :
        (AsSmall.up.obj WalkingCospan.left : AsSmall.{u + 1, 0, 0} WalkingCospan) ⟶
          AsSmall.up.obj WalkingCospan.one)).map (nerveMap (shapeIncl.{u} WalkingCospan))⟩⟩

/-- **Loops at trivial points.** A map which is a weak equivalence over the apex and the feet of
a square is one on the loops at the points over the base that come from the apex. -/
theorem exists_isWeakEquivalence_pathsMap_base (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (hlX : SSet.IsLocalAlong (coneInclusion S.squareCone) X)
    (hlY : SSet.IsLocalAlong (coneInclusion S.squareCone) Y)
    (hc : HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint S.cover)))
    (hq : HigherCat.IsWeakEquivalence
      (overFibreMap f (resolvedPoint (commQuotient S.isDGIdeal_ann))))
    (hA : HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint A)))
    (x : (algebraFibre X A) _⦋0⦌) :
    ∃ b : (algebraFibre X S.base) _⦋0⦌, Transports (resolvedClass (S.incl ≫ S.toBase)) x b ∧
      HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f (resolvedPoint S.base))
        (SSet.const b) (SSet.const b)) := by
  have := animatedAlgebras.quasicategory k
  let d := resolvedDiagram (coneFunctor S.squareCone)
  let D := nerveMap (shapeIncl.{u} WalkingCospan)
  have : Mono D := mono_coneInclusion S.squareCone
  have hfeet : ∀ c ∈ ({WalkingCospan.left, WalkingCospan.right} : Set WalkingCospan),
      HigherCat.IsWeakEquivalence
        (overFibreMap f (d.app _ (D.app _ (SSet.cospanVertex c)))) := by
    rintro c (rfl | rfl)
    · exact (squareCone_diagram_app S WalkingCospan.left).symm ▸ hc
    · exact (squareCone_diagram_app S WalkingCospan.right).symm ▸ hq
  have hv : d.app _ squareApexVertex = resolvedPoint A := resolvedDiagram_app _ _
  have ho : d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.one)) = resolvedPoint S.base :=
    squareCone_diagram_app S WalkingCospan.one
  have key : ∀ a b (_ : d.app _ squareApexVertex = a)
      (_ : d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.one)) = b) (c : hoObj a ⟶ hoObj b),
      (∃ (p : hoObj (d.app _ squareApexVertex) = hoObj a)
        (q : hoObj b = hoObj (d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.one)))),
          edgeClass ((squareApexEdge WalkingCospan.one).map d) = eqToHom p ≫ c ≫ eqToHom q) →
      HigherCat.IsWeakEquivalence (overFibreMap f a) →
      ∀ x : (pullback X.hom (SSet.const (X := Δ[0]) a)) _⦋0⦌,
        ∃ y : (pullback X.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌, Transports c x y ∧
          HigherCat.IsWeakEquivalence
            (HigherCat.pathsMap (overFibreMap f b) (SSet.const y) (SSet.const y)) := by
    rintro _ _ rfl rfl c ⟨p, q, hpq⟩ hA' x
    obtain rfl : c = edgeClass ((squareApexEdge WalkingCospan.one).map d) := by
      rw [hpq, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨σ, rfl⟩ := SSet.exists_section_of_leftAnodyne (d := d) hX (v := squareApexVertex)
      (leftAnodyne_const_asSmall WithInitial.starInitial) x
    refine ⟨_, SSet.transports_sectionPoint σ (squareApexEdge _), ?_⟩
    rw [HigherCat.const_yonedaEquiv]
    refine SSet.isWeakEquivalence_pathsMap_cospanEnd hX hY f
      (restricts_squareComponents S hX hlX σ) hlY
      (leftAnodyne_const_asSmall WithInitial.starInitial) fun v hv => ?_
    rcases hv with rfl | rfl | rfl
    · exact SSet.isWeakEquivalence_restrictFull_fibreComponents_image hX hY f _
        (hfeet _ (by simp))
    · exact SSet.isWeakEquivalence_restrictFull_fibreComponents_image hX hY f _
        (hfeet _ (by simp))
    · refine SSet.isWeakEquivalence_restrictFull_fibreComponents hX hY f hA' fun l => ?_
      obtain ⟨c, hc, hl⟩ := exists_squareFoot l
      exact ⟨SSet.cospanVertex c, hl, ⟨squareApexEdge c⟩, (hfeet c hc).bijective_mapπ₀.1⟩
  obtain ⟨p, q, hpq⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.one))
    (squareApexEdge WalkingCospan.one) rfl
  exact key _ _ hv ho (resolvedClass (S.incl ≫ S.toBase)) ⟨p, q, hpq⟩ hA x

/-- **Homogeneity over a square.** If the loops over the feet are weakly contractible and the leg
to the cover factors through the leg to the quotient, a map is a weak equivalence on the loops at
every point over the apex as soon as over each point of the quotient there is one at which it is
one. -/
theorem isWeakEquivalence_pathsMap_corner (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (f : X ⟶ Y) (hlX : SSet.IsLocalAlong (coneInclusion S.squareCone) X)
    (hlY : SSet.IsLocalAlong (coneInclusion S.squareCone) Y)
    (hcX : ∀ z : Δ[0] ⟶ algebraFibre X S.cover,
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)))
    (hcY : ∀ z : Δ[0] ⟶ algebraFibre Y S.cover,
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)))
    (hqX : ∀ z : Δ[0] ⟶ algebraFibre X (commQuotient S.isDGIdeal_ann),
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)))
    (hqY : ∀ z : Δ[0] ⟶ algebraFibre Y (commQuotient S.isDGIdeal_ann),
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)))
    (θ : hoObj (resolvedPoint (commQuotient S.isDGIdeal_ann)) ⟶ hoObj (resolvedPoint S.cover))
    (hθ : resolvedClass (commQuotientMap S.isDGIdeal_ann) ≫ θ = resolvedClass S.incl)
    (h : ∀ y : (algebraFibre X (commQuotient S.isDGIdeal_ann)) _⦋0⦌,
      ∃ t : (algebraFibre X A) _⦋0⦌,
        Transports (resolvedClass (commQuotientMap S.isDGIdeal_ann)) t y ∧
          HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f (resolvedPoint A))
            (SSet.const t) (SSet.const t)))
    (x : (algebraFibre X A) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f (resolvedPoint A))
      (SSet.const x) (SSet.const x)) := by
  have := animatedAlgebras.quasicategory k
  let d := resolvedDiagram (coneFunctor S.squareCone)
  let D := nerveMap (shapeIncl.{u} WalkingCospan)
  have : Mono D := mono_coneInclusion S.squareCone
  have feet : ∀ {Z : Over (animatedAlgebras k : SSet.{u + 1})},
      (∀ z : Δ[0] ⟶ algebraFibre Z S.cover,
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z))) →
      (∀ z : Δ[0] ⟶ algebraFibre Z (commQuotient S.isDGIdeal_ann),
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z))) →
      ∀ c ∈ ({WalkingCospan.left, WalkingCospan.right} : Set WalkingCospan),
        ∀ z : Δ[0] ⟶ pullback Z.hom (SSet.const (X := Δ[0])
          (d.app _ (D.app _ (SSet.cospanVertex c)))),
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := by
    intro Z h₁ h₂ c hc
    have key : ∀ b, resolvedPoint ((cospan S.toBase S.bottom).obj c) = b →
        ∀ z : Δ[0] ⟶ pullback Z.hom (SSet.const (X := Δ[0]) b),
          HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := by
      rintro _ rfl
      rcases hc with rfl | rfl
      exacts [h₁, h₂]
    exact key _ (squareCone_diagram_app S c).symm
  have key : ∀ a r l (_ : d.app _ squareApexVertex = a)
      (_ : d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.right)) = r)
      (_ : d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.left)) = l)
      (cr : hoObj a ⟶ hoObj r) (cl : hoObj a ⟶ hoObj l) (θ : hoObj r ⟶ hoObj l),
      (∃ (p : hoObj (d.app _ squareApexVertex) = hoObj a)
        (q : hoObj r = hoObj (d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.right)))),
          edgeClass ((squareApexEdge WalkingCospan.right).map d) = eqToHom p ≫ cr ≫ eqToHom q) →
      (∃ (p : hoObj (d.app _ squareApexVertex) = hoObj a)
        (q : hoObj l = hoObj (d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.left)))),
          edgeClass ((squareApexEdge WalkingCospan.left).map d) = eqToHom p ≫ cl ≫ eqToHom q) →
      cr ≫ θ = cl →
      (∀ y : (pullback X.hom (SSet.const (X := Δ[0]) r)) _⦋0⦌,
        ∃ t : (pullback X.hom (SSet.const (X := Δ[0]) a)) _⦋0⦌, Transports cr t y ∧
          HigherCat.IsWeakEquivalence
            (HigherCat.pathsMap (overFibreMap f a) (SSet.const t) (SSet.const t))) →
      ∀ x : (pullback X.hom (SSet.const (X := Δ[0]) a)) _⦋0⦌, HigherCat.IsWeakEquivalence
        (HigherCat.pathsMap (overFibreMap f a) (SSet.const x) (SSet.const x)) := by
    rintro _ _ _ rfl rfl rfl cr cl θ ⟨_, _, hr⟩ ⟨_, _, hl⟩ hleg h x
    obtain rfl : cr = edgeClass ((squareApexEdge WalkingCospan.right).map d) := by
      rw [hr, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain rfl : cl = edgeClass ((squareApexEdge WalkingCospan.left).map d) := by
      rw [hl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨σ, rfl⟩ := SSet.exists_section_of_leftAnodyne (d := d) hX (v := squareApexVertex)
      (leftAnodyne_const_asSmall WithInitial.starInitial) x
    have hR := SSet.transports_sectionPoint σ (squareApexEdge WalkingCospan.right)
    have hL := SSet.transports_sectionPoint σ (squareApexEdge WalkingCospan.left)
    obtain ⟨t, ht, hloop⟩ := h (SSet.yonedaEquiv (SSet.sectionPoint d σ
      (D.app _ (SSet.cospanVertex WalkingCospan.right))))
    have mem : ∀ z, Transports (edgeClass ((squareApexEdge WalkingCospan.right).map d)) z
        (SSet.yonedaEquiv (SSet.sectionPoint d σ
          (D.app _ (SSet.cospanVertex WalkingCospan.right)))) →
        z ∈ SSet.fibreComponents d D (SSet.alongDiagramSection d σ) squareApexVertex :=
      fun z hz => by
      refine SSet.mem_fibreComponents_of_transports hX fun v => ?_
      obtain ⟨c, hc, hv⟩ := exists_squareFoot v
      refine ⟨SSet.cospanVertex c, hv, squareApexEdge c, ?_⟩
      rcases hc with rfl | rfl
      · exact hleg ▸ hz.trans hX (hR.div' hX hL hleg)
      · exact hz
    exact SSet.isWeakEquivalence_pathsMap_fibreComponents hX hY f hlX hlY
      (leftAnodyne_const_asSmall WithInitial.starInitial) (feet hcX hqX) (feet hcY hqY)
      (mem t ht) (mem _ hR) hloop
  obtain ⟨p, q, hr⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right))
    (squareApexEdge WalkingCospan.right) rfl
  obtain ⟨p', q', hl⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.left))
    (squareApexEdge WalkingCospan.left) rfl
  exact key _ _ _ (resolvedDiagram_app _ _) (squareCone_diagram_app S WalkingCospan.right)
    (squareCone_diagram_app S WalkingCospan.left)
    (resolvedClass (commQuotientMap S.isDGIdeal_ann)) (resolvedClass S.incl) θ
    ⟨p, q, hr⟩ ⟨p', q', hl⟩ hθ h x

end Square

section Split

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

omit [Algebra ℚ k] in
/-- The map between the quotients of consecutive squares through the base is bijective. -/
theorem bijective_splitQuotientStep (j : ℤ) :
    Function.Bijective (splitSection k T N j ≫ (splitSquareZero k T N j).incl ≫
      (splitSquareZero k T N j).toBase ≫ splitBaseMap k T N j ≫
        commQuotientMap (splitSquareZero k T N (j + 1)).isDGIdeal_ann).hom.toAlgHom := by
  let S := splitSquareZero k T N j
  let S' := splitSquareZero k T N (j + 1)
  let F := splitSection k T N j ≫ S.incl ≫ S.toBase ≫ splitBaseMap k T N j ≫
    commQuotientMap S'.isDGIdeal_ann
  have hF : ∀ x : (squareZeroShift k T N j).obj.carrier,
      F.hom.toAlgHom ((commQuotientMap S.isDGIdeal_ann).hom.toAlgHom x) =
        (commQuotientMap S'.isDGIdeal_ann).hom.toAlgHom
          (TrivSqZeroExt.inl (TrivSqZeroExt.fst (x : TrivSqZeroExt T N)) : TrivSqZeroExt T N) :=
    fun x => by
    refine congrArg (commQuotientMap S'.isDGIdeal_ann).hom.toAlgHom ?_
    show TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ =
      (TrivSqZeroExt.inl (TrivSqZeroExt.fst (x : TrivSqZeroExt T N)) : TrivSqZeroExt T N)
    refine TrivSqZeroExt.ext ?_ ?_
    · exact (add_zero _).trans rfl
    · exact (zero_add _).trans rfl
  refine ⟨(injective_iff_map_eq_zero F.hom.toAlgHom).2 fun q hq => ?_, fun q => ?_⟩
  · obtain ⟨x, rfl⟩ := commQuotientMap_surjective q
    refine commQuotientMap_eq_zero_iff.2 (mem_shiftIdeal.2 ?_)
    exact (TrivSqZeroExt.fst_inl N _).symm.trans
      (mem_shiftIdeal.1 (commQuotientMap_eq_zero_iff.1 ((hF x).symm.trans hq)))
  · obtain ⟨y, rfl⟩ := commQuotientMap_surjective q
    refine ⟨(commQuotientMap S.isDGIdeal_ann).hom.toAlgHom (y : TrivSqZeroExt T N),
      (hF _).trans ?_⟩
    refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans
      (commQuotientMap_eq_zero_iff.2 (mem_shiftIdeal.2 ?_)))
    exact (TrivSqZeroExt.fst_sub _ _).trans (sub_eq_zero.2 (TrivSqZeroExt.fst_inl N _))

/-- **The induction over one module.** -/
theorem isWeakEquivalence_fibre_squareZeroShift_of_discretePoints (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (hsX : ∀ m : ℕ, SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) X)
    (hsY : ∀ m : ℕ, SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) Y)
    (hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint B)))
    (hl : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      ∀ z : Δ[0] ⟶ algebraFibre X B,
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)))
    (hπ : ∀ n : ℕ, Function.Bijective
      (SSet.mapπ₀ (overFibreMap f (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))))))
    (n : ℕ) :
    HigherCat.IsWeakEquivalence
      (overFibreMap f (resolvedPoint (squareZeroShift k T N (n : ℕ)))) := by
  have := animatedAlgebras.quasicategory k
  have hsh : ∀ m : ℕ, ∀ i : ℤ, i < 0 → (squareZeroShift k T N m).obj.deg i = ⊥ := fun m =>
    squareZeroShift_connective k T N (Int.natCast_nonneg m)
  have hcov : ∀ m : ℕ, ∀ i : ℤ, i < 0 → (splitSquareZero k T N m).cover.obj.deg i = ⊥ := fun m =>
    (splitSquareZero k T N m).cover_connective (hsh m)
  have hQd : ∀ j : ℤ, ∀ i : ℤ, i ≠ 0 →
      (commQuotient (splitSquareZero k T N j).isDGIdeal_ann).obj.deg i = ⊥ :=
    splitSquareZero_quotient_discrete k T N
  have hθ : ∀ m : ℕ, ∃ θ, resolvedClass (splitSquareZero k T N m).toQuot ≫ θ = 𝟙 _ ∧
      θ ≫ resolvedClass (splitSquareZero k T N m).toQuot = 𝟙 _ := fun m =>
    exists_inv_resolvedClass (hcov m) (fun i hi => hQd m i hi.ne) _
      (splitSquareZero k T N m).toQuot_surjective
      fun a ha hda => (splitSquareZero k T N m).exists_toQuot_primitive' ha hda
  have hdc : ∀ m : ℕ, HigherCat.IsWeakEquivalence
      (overFibreMap f (resolvedPoint (splitSquareZero k T N m).cover)) :=
    fun m => (isWeakEquivalence_fibre_resolvedPoint_iff hX hY f (hcov m)
      (fun i hi => hQd m i hi.ne) _ (splitSquareZero k T N m).toQuot_surjective
      fun a ha hda => (splitSquareZero k T N m).exists_toQuot_primitive' ha hda).2 (hd _ (hQd m))
  have hlq : ∀ m : ℕ, ∀ z : Δ[0] ⟶ algebraFibre X (splitSquareZero k T N m).cover,
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := fun m z => by
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
      (resolvedClass (splitSquareZero k T N m).toQuot)
    obtain ⟨θ, hθ₁, hθ₂⟩ := hθ m
    obtain ⟨φ, hφ⟩ := SSet.exists_isWeakEquivalence_fibre hX e
      ((isInvertibleEdge_iff_isIso_class e).2 (by rw [he]; exact ⟨θ, hθ₁, hθ₂⟩))
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX
      (resolvedPoint (splitSquareZero k T N m).cover)
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX
      (resolvedPoint (commQuotient (splitSquareZero k T N m).isDGIdeal_ker))
    exact HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence hφ (hl _ (hQd m)) z
  have hY' : ∀ (B : CommDGAlgCat.{u} k),
      HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint B)) →
      (∀ z : Δ[0] ⟶ algebraFibre X B,
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z))) →
      ∀ z : Δ[0] ⟶ algebraFibre Y B,
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := fun B hB hXB => by
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX (resolvedPoint B)
    have := InfinityCat.kanComplex_fibre_of_leftFibration hY (resolvedPoint B)
    exact HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' hB hXB
  induction n with
  | zero => exact hd _ (squareZeroShift_zero_discrete k T N)
  | succ n ih =>
    let S := splitSquareZero k T N (n : ℕ)
    let S' := splitSquareZero k T N (n + 1 : ℕ)
    let q' := commQuotientMap S'.isDGIdeal_ann
    let h : commQuotient S.isDGIdeal_ann ⟶ squareZeroShift k T N (n + 1 : ℕ) :=
      splitSection k T N (n : ℕ) ≫ S.incl ≫ S.toBase ≫ splitBaseMap k T N (n : ℕ)
    have hbij : Function.Bijective (h ≫ q').hom.toAlgHom := by
      simp only [h, Category.assoc]
      exact bijective_splitQuotientStep T N (n : ℕ)
    obtain ⟨b, hb₁, hb₂⟩ := exists_inv_resolvedClass
      (fun i hi => hQd n i hi.ne) (fun i hi => hQd (n + 1 : ℕ) i hi.ne) (h ≫ q') hbij.2
      fun a ha _ => ⟨0, by
        rw [hbij.1 (ha.trans (map_zero _).symm)]; exact ⟨map_zero _, map_zero _⟩⟩
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX
      (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))
    have := InfinityCat.kanComplex_fibre_of_leftFibration hY
      (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))
    refine HigherCat.isWeakEquivalence_of_bijective_mapπ₀_of_loops _ (hπ n) fun x => ?_
    obtain ⟨x, rfl⟩ : ∃ z, SSet.const z = x := ⟨_, HigherCat.const_yonedaEquiv x⟩
    obtain ⟨θ, hθ₁, -⟩ := hθ (n + 1)
    refine isWeakEquivalence_pathsMap_corner S' hX hY f (hsX _) (hsY _) (hlq _)
      (hY' _ (hdc _) (hlq _)) (hl _ (hQd _)) (hY' _ (hd _ (hQd _)) (hl _ (hQd _))) θ ?_
      (fun y' => ?_) x
    · refine (congrArg (· ≫ θ) ((congrArg resolvedClass S'.incl_toQuot.symm).trans
        (resolvedClass_comp _ _))).trans ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (resolvedClass S'.incl ≫ ·) hθ₁).trans (Category.comp_id _)
    -- a trivial point over the given point of the quotient
    obtain ⟨y, hy⟩ := Transports.exists_left hX hb₂ y'
    obtain ⟨a, ha⟩ := Transports.exists_right hX (resolvedClass (splitSection k T N (n : ℕ))) y
    obtain ⟨z, hz, hloop⟩ := exists_isWeakEquivalence_pathsMap_base S hX hY f (hsX _) (hsY _)
      (hdc _) (hd _ (hQd _)) ih a
    obtain ⟨t, ht⟩ := Transports.exists_right hX (resolvedClass (splitBaseMap k T N (n : ℕ))) z
    obtain ⟨w, hw⟩ := Transports.exists_right hX (resolvedClass q') t
    refine ⟨t, hw.congr hX rfl ?_, ?_⟩
    · refine Transports.π₀_mk_eq hX ?_ hy
      have e := ((ha.trans hX hz).trans hX ht).trans hX hw
      simp only [← resolvedClass_comp] at e
      simpa only [h, q', Category.assoc] using e
    · obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (resolvedClass (splitBaseMap k T N (n : ℕ)))
      obtain ⟨i, hi₁, hi₂⟩ := exists_inv_resolvedClass
        (splitSquareZero_base_connective T N (Int.natCast_nonneg n)) (hsh (n + 1))
        (splitBaseMap k T N (n : ℕ)) (splitBaseMap_bijective k T N _).2 fun a ha _ => ⟨0, by
          rw [(splitBaseMap_bijective k T N _).1 (ha.trans (map_zero _).symm)]
          exact ⟨map_zero _, map_zero _⟩⟩
      refine (isWeakEquivalence_pathsMap_iff_of_transports hX hY f e
        ((isInvertibleEdge_iff_isIso_class e).2 (by rw [he]; exact ⟨i, hi₁, hi₂⟩)) ?_).1 hloop
      rw [show edgeClass e = resolvedClass (splitBaseMap k T N (n : ℕ)) from he]
      exact ht

end Split

/-- **Equivalences from discrete points.** When animated algebras are equivalent to dg algebras, a
map of Postnikov local left fibrations over them that is a weak equivalence on the fibres over
discrete algebras, whose loops are weakly contractible, and bijective on components over
`T ⊕ N[m]` for `m ≥ 1` is an equivalence over animated algebras. -/
theorem isEquivalenceOver_of_discretePoints (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (hlX : IsPostnikovLocal X) (hlY : IsPostnikovLocal Y)
    (hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint B)))
    (hl : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      ∀ z : Δ[0] ⟶ algebraFibre X B,
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)))
    (hπ : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ),
      Function.Bijective
        (SSet.mapπ₀ (overFibreMap f (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))))) :
    IsEquivalenceOver X.hom Y.hom f.left :=
  have := animatedAlgebras.quasicategory k
  isEquivalenceOver_of_isWeakEquivalence_fibres hX hY f fun x =>
    isWeakEquivalence_fibre_of_postnikov hT hX hY f hlX.tower hlY.tower hd
      (fun _ hA _ n => isWeakEquivalence_fibre_postnikovBase hX hY f
        (fun T _ _ N _ _ _ _ _ _ m =>
          isWeakEquivalence_fibre_squareZeroShift_of_discretePoints T N hX hY f (hlX.split T N)
            (hlY.split T N) hd hl (hπ T N) (m + 1)) hA n) x

end DerivedGeometry

end
