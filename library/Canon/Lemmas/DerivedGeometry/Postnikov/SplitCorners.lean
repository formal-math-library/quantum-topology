import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.DerivedGeometry.Postnikov.SquareLoops
import Canon.Lemmas.InfinityCat.FibreTransportsEquivalence
import Canon.Lemmas.InfinityCat.LocalCospanTransports

/-!
# The corners of the square of a split extension, over ordinary algebras

Over the corners of the square of `T ⊕ N` the animated algebras are those of ordinary algebras and
the legs are the projection. So a map of left fibrations with target local along the square, and
source local at the components, satisfies the conditions over the corners at the points coming
from a trivial fibration as soon as it is a weak equivalence on the loops at these points over
ordinary algebras and, over the projection of `T ⊕ N`, on the points of `T ⊕ N` that lead to their
components.

## Main results

* `DerivedGeometry.forall_loops_iff_of_edge`: loops at the points along an invertible edge.
* `DerivedGeometry.squareCorners_splitSquareZero`
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat MonoidalCategory CommDGAlgCat
open CartesianMonoidalCategory
open SSet (overFibreMap leftFibrations hoObj edgeClass)

noncomputable section

namespace SSet

variable {B : SSet.{u}} {P : Over B}

/-- A trivial fibration has points in its fibres. -/
theorem nonempty_fibre_of_rlp (hP : (MorphismProperty.monomorphisms SSet.{u}).rlp P.hom)
    (v : B _⦋0⦌) : Nonempty ((pullback P.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌) := by
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono hP (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to P.left) (SSet.const v)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨SSet.yonedaEquiv (pullback.lift l (𝟙 _) (by rw [hl, Category.id_comp]))⟩

/-- In a trivial fibration any two points are transported to each other. -/
theorem transports_of_rlp [Quasicategory B]
    (hP : (MorphismProperty.monomorphisms SSet.{u}).rlp P.hom) {v w : B _⦋0⦌}
    (c : hoObj v ⟶ hoObj w) (t : (pullback P.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌)
    (t' : (pullback P.hom (SSet.const (X := Δ[0]) w)) _⦋0⦌) : Transports c t t' := by
  have hPl : leftFibrations P.hom := by
    rintro _ _ _ ⟨⟩
    exact hP _ (MorphismProperty.monomorphisms.infer_property _)
  have := subsingleton_π₀_fibre_of_rlp hP w
  obtain ⟨y, hy⟩ := Transports.exists_right hPl c t
  exact hy.congr hPl rfl (Subsingleton.elim _ _)

/-- The value of a composite section. -/
theorem sectionPoint_comp {C : Type u} [SmallCategory C] {X : Over B} {d : nerve C ⟶ B}
    (σ : Over.mk d ⟶ P) (q : P ⟶ X) (v : (nerve C) _⦋0⦌) :
    sectionPoint d (σ ≫ q) v = sectionPoint d σ v ≫ overFibreMap q (d.app _ v) := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, InfinityCat.pathFibreProduct.overFibreMap_comp_fst,
    pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
  rfl

end SSet

namespace DerivedGeometry

/-- The legs of a square of classes, conjugated to those of models. -/
theorem exists_legs {C : Type*} [Category C] {vA vT rA rL rT dA dL dT : C} {ψA : vA ⟶ rA}
    {ψT : vT ⟶ rT} (hA : ∃ i, ψA ≫ i = 𝟙 _ ∧ i ≫ ψA = 𝟙 _)
    (hT : ∃ i, ψT ≫ i = 𝟙 _ ∧ i ≫ ψT = 𝟙 _) {c : vA ⟶ vT} {q : rA ⟶ rT}
    (hsq : ψA ≫ q = c ≫ ψT) {i : rA ⟶ rL} {t : rL ⟶ rT} (hq : q = i ≫ t)
    (ht : ∃ h, t ≫ h = 𝟙 _ ∧ h ≫ t = 𝟙 _) {pl pr : dA = rA} {ql : rL = dL} {qr : rT = dT}
    {al : dA ⟶ dL} {ar : dA ⟶ dT} (hl : al = eqToHom pl ≫ i ≫ eqToHom ql)
    (hr : ar = eqToHom pr ≫ q ≫ eqToHom qr) :
    ∃ (Θ : dT ⟶ dL) (E : vA ⟶ dA) (Ψ : vT ⟶ dT) (Ψ' : dT ⟶ vT),
      ar ≫ Θ = al ∧ (∃ E', E ≫ E' = 𝟙 _ ∧ E' ≫ E = 𝟙 _) ∧ E ≫ ar = c ≫ Ψ ∧
        (E ≫ ar) ≫ Ψ' = c := by
  subst pl ql qr hq hl hr
  obtain ⟨iA, hA₁, hA₂⟩ := hA
  obtain ⟨iT, hT₁, -⟩ := hT
  obtain ⟨h, ht₁, -⟩ := ht
  refine ⟨h, ψA, ψT, iT, ?_, ⟨iA, hA₁, hA₂⟩, ?_, ?_⟩
  · simp [ht₁]
  · simpa using hsq
  · simp [reassoc_of% hsq, hT₁]

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X Y P : Over (animatedAlgebras k : SSet.{u + 1})}

omit [Algebra ℚ k] in
/-- **Loops at the points of a trivial fibration along an invertible edge.** -/
theorem forall_loops_iff_of_edge (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (hP : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp P.hom) (f : X ⟶ Y) (π : P ⟶ X)
    {v w : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w)
    (he : InfinityCat.IsInvertibleEdge e) :
    (∀ t : Δ[0] ⟶ pullback P.hom (SSet.const (X := Δ[0]) v), HigherCat.IsWeakEquivalence
        (HigherCat.pathsMap (overFibreMap f v) (t ≫ overFibreMap π v) (t ≫ overFibreMap π v))) ↔
      ∀ t : Δ[0] ⟶ pullback P.hom (SSet.const (X := Δ[0]) w), HigherCat.IsWeakEquivalence
        (HigherCat.pathsMap (overFibreMap f w) (t ≫ overFibreMap π w) (t ≫ overFibreMap π w)) := by
  have := animatedAlgebras.quasicategory k
  have cast : ∀ (u₀ : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
      (s : (pullback P.hom (SSet.const (X := Δ[0]) u₀)) _⦋0⦌),
      HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f u₀)
          (SSet.const s ≫ overFibreMap π u₀) (SSet.const s ≫ overFibreMap π u₀)) ↔
        HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f u₀)
          (SSet.const ((overFibreMap π u₀).app _ s))
          (SSet.const ((overFibreMap π u₀).app _ s))) := fun u₀ s ↦ by
    have e := SSet.const_comp (X := Δ[0]) s (overFibreMap π u₀)
    generalize SSet.const s ≫ overFibreMap π u₀ = a at e ⊢
    subst e
    rfl
  have key : ∀ (t : (pullback P.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌)
      (t' : (pullback P.hom (SSet.const (X := Δ[0]) w)) _⦋0⦌),
      HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f v)
          (SSet.const t ≫ overFibreMap π v) (SSet.const t ≫ overFibreMap π v)) ↔
        HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f w)
          (SSet.const t' ≫ overFibreMap π w) (SSet.const t' ≫ overFibreMap π w)) := fun t t' ↦
    ((cast v t).trans (isWeakEquivalence_pathsMap_iff_of_transports hX hY f e he
      ((SSet.transports_of_rlp hP (edgeClass e) t t').map π))).trans (cast w t').symm
  constructor
  · intro h t
    obtain ⟨t₀⟩ := SSet.nonempty_fibre_of_rlp hP v
    obtain ⟨t, rfl⟩ : ∃ z, SSet.const z = t := ⟨_, HigherCat.const_yonedaEquiv t⟩
    exact (key t₀ t).1 (h _)
  · intro h t
    obtain ⟨t₁⟩ := SSet.nonempty_fibre_of_rlp hP w
    obtain ⟨t, rfl⟩ : ∃ z, SSet.const z = t := ⟨_, HigherCat.const_yonedaEquiv t⟩
    exact (key t t₁).2 (h _)

/-- The class of an edge of a resolved diagram. -/
theorem exists_edgeClass_resolvedDiagram {J : Type} [SmallCategory J]
    (D : J ⥤ CommDGAlgCat.{u} k) {a b : J} (φ : a ⟶ b)
    {x y : (nerve (AsSmall.{u + 1} J)) _⦋0⦌} (e : SSet.Edge x y)
    (he : e.edge = ComposableArrows.mk₁ (AsSmall.up.map φ)) :
    ∃ (p : hoObj ((resolvedDiagram D).app _ x) = hoObj (resolvedPoint (D.obj a)))
      (q : hoObj (resolvedPoint (D.obj b)) = hoObj ((resolvedDiagram D).app _ y)),
      edgeClass (e.map (resolvedDiagram D)) =
        eqToHom p ≫ resolvedClass (D.map φ) ≫ eqToHom q := by
  obtain ⟨p, q, h⟩ := exists_homMk_eq_of_edge_eq (e.map (resolvedDiagram D))
    ((edgeOfHom (resolvedAlgebra (D.obj a)) (resolvedAlgebra (D.obj b))
      ((resolvedFunctor D).map φ)).map (toAnimated k))
    ((congrArg ((resolvedDiagram D).app (op ⦋1⦌)) he).trans
      (congrArg (fun v => (toAnimated k).app _
          ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) v))
        (ComposableArrows.ext₁ rfl rfl
          ((Category.comp_id _).symm.trans (Category.id_comp _).symm))))
  exact ⟨p, q, h⟩

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

/-- The projection of `T ⊕ N`, as a map of algebras. -/
abbrev splitProjection : CommAlgCat.of k (TrivSqZeroExt T N) ⟶ CommAlgCat.of k T :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom k T N)

omit [Algebra ℚ k] in
/-- The discrete models of `T ⊕ N` and of its quotient `T`. -/
theorem exists_splitModels :
    ∃ (g' : (degreeZeroAlgebras k).obj (CommAlgCat.of k (TrivSqZeroExt T N)) ⟶
        squareZeroShift k T N ((0 : ℕ) : ℤ))
      (g : (degreeZeroAlgebras k).obj (CommAlgCat.of k T) ⟶
        DGQuotient.commQuotient (splitSquareZero k T N ((0 : ℕ) : ℤ)).isDGIdeal_ann),
      Function.Bijective g'.hom.toAlgHom ∧ Function.Bijective g.hom.toAlgHom ∧
        (degreeZeroAlgebras k).map (splitProjection T N) ≫ g =
          g' ≫ DGQuotient.commQuotientMap (splitSquareZero k T N _).isDGIdeal_ann := by
  let A := squareZeroShift k T N ((0 : ℕ) : ℤ)
  let S := splitSquareZero k T N ((0 : ℕ) : ℤ)
  let g' : (degreeZeroAlgebras k).obj (CommAlgCat.of k (TrivSqZeroExt T N)) ⟶ A :=
    ObjectProperty.homMk
      { toAlgHom := AlgHom.id k (TrivSqZeroExt T N)
        map_mem := fun {i x} hx => by
          by_cases hi : i = 0
          · subst hi
            exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
          · rw [eq_zero_of_mem_degreeZeroDeg hi hx]
            exact zero_mem _
        map_d := fun _ => rfl }
  let incl : CommAlgCat.of k T ⟶ CommAlgCat.of k (TrivSqZeroExt T N) :=
    CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k T N)
  let g := (degreeZeroAlgebras k).map incl ≫ g' ≫ DGQuotient.commQuotientMap S.isDGIdeal_ann
  have hq : ∀ x : TrivSqZeroExt T N,
      (DGQuotient.commQuotientMap S.isDGIdeal_ann).hom.toAlgHom (x : A.obj.carrier) =
        g.hom.toAlgHom x.fst := fun x => by
    refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans
      (DGQuotient.commQuotientMap_eq_zero_iff.2 (mem_shiftIdeal.2 ?_)))
    exact (TrivSqZeroExt.fst_sub _ _).trans (sub_eq_zero.2 (TrivSqZeroExt.fst_inl N _).symm)
  refine ⟨g', g, Function.bijective_id,
    ⟨(injective_iff_map_eq_zero g.hom.toAlgHom).2 fun t ht => ?_, fun q => ?_⟩,
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => (hq x).symm))⟩
  · have h : TrivSqZeroExt.fst (TrivSqZeroExt.inl t : TrivSqZeroExt T N) = 0 :=
      mem_shiftIdeal.1 (DGQuotient.commQuotientMap_eq_zero_iff.1 ht)
    exact (TrivSqZeroExt.fst_inl N t).symm.trans h
  · obtain ⟨x, rfl⟩ := DGQuotient.commQuotientMap_surjective q
    exact ⟨TrivSqZeroExt.fst (R := T) (M := N) x, (hq x).symm⟩

/-- **The corners of the square of `T ⊕ N`.** -/
theorem squareCorners_splitSquareZero (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (hP : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp P.hom) {f : X ⟶ Y} {π : P ⟶ X}
    (hsX : ∀ σ : Over.mk (resolvedDiagram (coneFunctor
        (splitSquareZero k T N ((0 : ℕ) : ℤ)).squareCone)) ⟶ P,
      InfinityCat.LeftLocalization.Restricts
        (SSet.cospanToIndex (C := squareShape.{u}) (nerveMap (shapeIncl.{u} WalkingCospan)))
        (SSet.componentFibration (nerveMap (shapeIncl.{u} WalkingCospan))
          (SSet.alongDiagramSection (resolvedDiagram (coneFunctor
            (splitSquareZero k T N ((0 : ℕ) : ℤ)).squareCone)) (σ ≫ π))))
    (hsY : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N ((0 : ℕ) : ℤ)).squareCone) Y)
    (hloop : ∀ (R : CommAlgCat.{u} k)
      (t : Δ[0] ⟶ pullback P.hom (SSet.const (X := Δ[0]) (discretePoint R))),
      HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f (discretePoint R))
        (t ≫ overFibreMap π _) (t ≫ overFibreMap π _)))
    (hsec : ∀ t : (pullback P.hom
        (SSet.const (X := Δ[0]) (discretePoint (CommAlgCat.of k T)))) _⦋0⦌,
      HigherCat.IsWeakEquivalence (HigherCat.restrictFull
        (overFibreMap f (discretePoint (CommAlgCat.of k (TrivSqZeroExt T N))))
        (S := {x | Transports (discreteClass (splitProjection T N)) x
          ((overFibreMap π _).app _ t)})
        (T := {y | Transports (discreteClass (splitProjection T N)) y
          ((overFibreMap f _).app _ ((overFibreMap π _).app _ t))})
        fun _ hx => hx.map f)) :
    SquareCorners (splitSquareZero k T N ((0 : ℕ) : ℤ)) f π := by
  have := animatedAlgebras.quasicategory k
  let S := splitSquareZero k T N ((0 : ℕ) : ℤ)
  let φ := splitProjection (k := k) T N
  obtain ⟨g', g, hg', hg, hsq⟩ := exists_splitModels (k := k) T N
  obtain ⟨ψ, hψ, hψe⟩ := exists_discreteModels k
  have hA : ∀ i : ℤ, i < 0 → (squareZeroShift k T N ((0 : ℕ) : ℤ)).obj.deg i = ⊥ :=
    squareZeroShift_connective k T N (Int.natCast_nonneg 0)
  have hQ : ∀ i : ℤ, i < 0 → (DGQuotient.commQuotient S.isDGIdeal_ann).obj.deg i = ⊥ :=
    fun i hi => splitSquareZero_quotient_discrete k T N _ i hi.ne
  obtain ⟨eT, heT, hcT⟩ := hψe _ g hQ hg
  obtain ⟨eA, heA, hcA⟩ := hψe _ g' hA hg'
  have hsqψ : ψ _ g' ≫ resolvedClass (DGQuotient.commQuotientMap S.isDGIdeal_ann) =
      discreteClass φ ≫ ψ _ g := hψ φ g' g _ hsq
  -- the loops over the quotient and the cover
  have hquot := (forall_loops_iff_of_edge hX hY hP f π eT heT).1 (hloop _)
  obtain ⟨e₁, he₁⟩ := TwoCells.exists_homMk_eq (resolvedClass S.toQuot)
  obtain ⟨th, hth₁, hth₂⟩ := exists_inv_resolvedClass (S.cover_connective hA) hQ S.toQuot
    S.toQuot_surjective fun a ha hda => S.exists_toQuot_primitive' ha hda
  have he₁' : InfinityCat.IsInvertibleEdge e₁ :=
    (isInvertibleEdge_iff_isIso_class e₁).2 (by rw [he₁]; exact ⟨th, hth₁, hth₂⟩)
  have hcov := (forall_loops_iff_of_edge hX hY hP f π e₁ he₁').2 hquot
  refine ⟨hsX, hsY, hcov, hquot, fun _ _ σ => ?_⟩
  -- the diagram and its edges out of the apex
  let d := resolvedDiagram (coneFunctor S.squareCone)
  let D := nerveMap (shapeIncl.{u} WalkingCospan)
  let v : (nerve squareShape.{u}) _⦋0⦌ := ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)
  let a : ∀ j : WalkingCospan, SSet.Edge v (D.app _ (SSet.cospanVertex j)) := fun j =>
    (nerve.edgeMk (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of j)) :
      (AsSmall.up.obj WithInitial.star : squareShape.{u}) ⟶ AsSmall.up.obj (WithInitial.of j))).ofEq
      rfl (nerveMap_app_mk₀ (shapeIncl.{u} WalkingCospan) (AsSmall.up.obj j)).symm
  obtain ⟨pl, ql, hl⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.left)) (a WalkingCospan.left) rfl
  obtain ⟨pr, qr, hr⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right)) (a WalkingCospan.right) rfl
  change edgeClass ((a WalkingCospan.left).map d) =
    eqToHom pl ≫ resolvedClass S.incl ≫ eqToHom ql at hl
  change edgeClass ((a WalkingCospan.right).map d) =
    eqToHom pr ≫ resolvedClass (DGQuotient.commQuotientMap S.isDGIdeal_ann) ≫ eqToHom qr at hr
  -- the classes of the two legs, seen from ordinary algebras
  have hinvA : ∃ i, ψ _ g' ≫ i = 𝟙 _ ∧ i ≫ ψ _ g' = 𝟙 _ := by
    rw [← hcA]; exact ((isInvertibleEdge_iff_isIso_class eA).1 heA).out
  have hinvT : ∃ i, ψ _ g ≫ i = 𝟙 _ ∧ i ≫ ψ _ g = 𝟙 _ := by
    rw [← hcT]; exact ((isInvertibleEdge_iff_isIso_class eT).1 heT).out
  have hqt : resolvedClass (DGQuotient.commQuotientMap S.isDGIdeal_ann) =
      resolvedClass S.incl ≫ resolvedClass S.toQuot :=
    (congrArg resolvedClass S.incl_toQuot.symm).trans (resolvedClass_comp _ _)
  obtain ⟨Θ, E, Ψ, Ψ', hleg, hE, hsq', hsq''⟩ :=
    exists_legs hinvA hinvT hsqψ hqt ⟨th, hth₁, hth₂⟩ hl hr
  -- the points over the apex
  have comps : ∀ {W : Over (animatedAlgebras k : SSet.{u + 1})}, leftFibrations W.hom →
      ∀ (q : P ⟶ W) (x : (pullback W.hom (SSet.const (X := Δ[0]) (d.app _ v))) _⦋0⦌),
      x ∈ SSet.fibreComponents d D (SSet.alongDiagramSection d (σ ≫ q)) v ↔
        Transports (edgeClass ((a WalkingCospan.right).map d)) x
          (SSet.yonedaEquiv (SSet.sectionPoint d (σ ≫ q)
            (D.app _ (SSet.cospanVertex WalkingCospan.right)))) := fun {W} hW q x => by
    refine ⟨fun h => SSet.transports_of_mem_fibreComponents hW h _ _, fun h => ?_⟩
    have hlt : Transports (edgeClass ((a WalkingCospan.left).map d)) x
        (SSet.yonedaEquiv (SSet.sectionPoint d (σ ≫ q)
          (D.app _ (SSet.cospanVertex WalkingCospan.left)))) := by
      rw [← hleg]
      refine h.trans hW ?_
      rw [SSet.sectionPoint_comp, SSet.sectionPoint_comp, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp]
      exact (SSet.transports_of_rlp hP _ _ _).map q
    refine SSet.mem_fibreComponents_of_transports hW fun c => ?_
    obtain ⟨j, rfl⟩ : ∃ j, c = SSet.cospanVertex j :=
      ⟨AsSmall.down.obj ((c : ComposableArrows _ 0).obj 0), ComposableArrows.ext₀ rfl⟩
    match j with
    | some WalkingPair.left =>
      exact ⟨_, ⟨SSet.Edge.id _⟩, _, hlt⟩
    | some WalkingPair.right =>
      exact ⟨_, ⟨SSet.Edge.id _⟩, _, h⟩
    | none =>
      exact ⟨SSet.cospanVertex WalkingCospan.left, ⟨(nerve.edgeMk
        (AsSmall.up.map WalkingCospan.Hom.inl :
          (AsSmall.up.obj WalkingCospan.left : AsSmall.{u + 1, 0, 0} WalkingCospan) ⟶
            AsSmall.up.obj WalkingCospan.one)).map D⟩, _, hlt⟩
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq E
  have he'i : InfinityCat.IsInvertibleEdge e' :=
    (isInvertibleEdge_iff_isIso_class e').2 ⟨hE⟩
  obtain ⟨t⟩ := SSet.nonempty_fibre_of_rlp hP (discretePoint (CommAlgCat.of k T))
  -- correspondence of the points
  have corr : ∀ {W : Over (animatedAlgebras k : SSet.{u + 1})}, leftFibrations W.hom →
      ∀ (q : P ⟶ W) x y, Transports (edgeClass e') x y →
      (Transports (discreteClass φ) x ((overFibreMap q _).app _ t) ↔
        y ∈ SSet.fibreComponents d D (SSet.alongDiagramSection d (σ ≫ q)) v) :=
    fun {W} hW q x y hxy => by
      rw [comps hW q y, SSet.sectionPoint_comp, SSet.yonedaEquiv_comp]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hxy.div' hW (h.trans hW ((SSet.transports_of_rlp hP Ψ t _).map q)) hsq'
      · exact hsq'' ▸ (hxy.trans hW h).trans hW ((SSet.transports_of_rlp hP Ψ' _ t).map q)
  refine (isWeakEquivalence_restrictFull_iff_of_edge hX hY f e' he'i
    (fun x y h => corr hX π x y h) (fun x y h => ?_)
      (fun _ hx => InfinityCat.Transports.map f hx) _).1 (hsec t)
  rw [SSet.alongDiagramSection_comp, Category.assoc]
  have key := corr hY (π ≫ f) x y h
  rw [InfinityCat.pathFibreProduct.overFibreMap_comp_eq] at key
  exact key

end DerivedGeometry

end
