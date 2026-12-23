import Canon.AlgebraicGeometry.Prestack.DeformationTheory
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.PullbackComponents

/-!
# Square-zero extensions are onto on `π₀`

In a square-zero extension the ideal `I` is connective, so its shift `I[1]` has one component.  So
every map `B ⟶ B ⊕ I[1]` over `B` is bijective on `π₀`, and its pullback `B' ⟶ B` along the zero
section is onto.

## Main results

* `ComplementaryLemmas.DeformationTheory.isIso_elementComponents_augmentation`: the augmentation.
* `ComplementaryLemmas.DeformationTheory.SquareZeroExtension.surjective_piZeroMap`: the extension.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

variable {k : Type u} [CommRing k]

open PolynomialModuleCat in
/-- A pair whose module is zero on components has the same components as its algebra. -/
theorem isIso_squareZeroProjectionMap {P : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u}
    (hP : IsProductive P) (h : Subsingleton (P.obj (op ⟨⟨0⟩, 1⟩))) :
    IsIso (squareZeroProjectionMap P) := by
  obtain ⟨A, M, ⟨l⟩⟩ := exists_iso_points hP
  have hM : Subsingleton M := ⟨fun m m' => by
    have hs := (l.app (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))).toEquiv.symm.subsingleton
    let a : (⟨0⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] A := MvPolynomial.aeval fun i => i.elim0
    exact congrFun (congrArg Prod.snd (hs.elim (a, fun _ => m) (a, fun _ => m'))) 0⟩
  have hp : IsIso (squareZeroProjectionMap (points (k := k) A M)) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun R => (isIso_iff_bijective _).2 ⟨?_, fun x => ?_⟩
    · rintro ⟨φ, v⟩ ⟨φ', v'⟩ h
      have h' : φ.comp (AlgHom.id k R.unop.Ring) = φ'.comp (AlgHom.id k R.unop.Ring) :=
        congrArg Prod.fst h
      exact Prod.ext h' (Subsingleton.elim _ _)
    · exact ⟨(x.1, fun _ => 0), Prod.ext (AlgHom.comp_id _) (funext fun i => i.elim0)⟩
  have : IsIso (squareZeroProjectionMap P ≫ Functor.whiskerLeft (zeroModule k).op l.hom) := by
    rw [squareZeroProjectionMap_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Functor.whiskerLeft (zeroModule k).op l.hom)

/-- The augmentation `B ⊕ M ⟶ B` is bijective on components if `M` has one component. -/
theorem isIso_elementComponents_augmentation {M : (animatedModules k) _⦋0⦌}
    (hM : Subsingleton ((animatedModules.components M).obj (op ⟨⟨0⟩, 1⟩)))
    {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    (he : e.edge = SSet.yonedaEquiv (homOfVertex ((augmentation k).app _ M))) :
    IsIso (nerve.homEquiv (e.map (elementComponents k))) := by
  have := isIso_squareZeroProjectionMap (isProductive_pairComponents M) hM
  let p := squareZeroProjectionMap (animatedModules.components M)
  refine isIso_of_mk₁_eq (p := p.app (op ⟨1⟩))
    (Eq.trans ?_ (FunctorNerve.edge_eq_mk₁ (e.map (elementComponents k))))
  have h : (animatedAlgebras.ι k).app _ e.edge =
      (homOfVertex ((squareZeroTriangle k).app _ M)).app _
        (SSet.stdSimplex.edge.{u + 1} 2 1 2 (by decide)) := by
    rw [he, ← SSet.yonedaEquiv_comp, homOfVertex_augmentation, SSet.yonedaEquiv_comp]
    refine congrArg ((homOfVertex ((squareZeroTriangle k).app _ M)).app _) ?_
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  have h' := componentsPresheaves_squareZeroTriangle_edge M
  rw [← h] at h'
  rw [← componentsPresheaves_evaluation]
  refine Eq.trans ?_ (congrArg ((nerveMap ((evaluation (PolynomialAlgebraCat k)ᵒᵖ (Type u)).obj
    (op ⟨1⟩))).app (op ⦋1⦌)) h').symm
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- **A square-zero extension `B' ⟶ B` is onto on `π₀`.** -/
theorem SquareZeroExtension.surjective_piZeroMap {B : (animatedAlgebras k) _⦋0⦌}
    (E : SquareZeroExtension B) : Function.Surjective (animatedAlgebras.piZeroMap
      (E.square.app _ (unitSquareEdge 0 0 0 1 le_rfl (by decide)).edge)) := by
  refine surjective_piZeroMap_left E.isPullbackSquare ?_
  have h₂ : ((unitSquareEdge 1 0 1 1 le_rfl (by decide)).map E.square).edge =
      (animatedAlgebras k).δ 2 E.derivation := by
    refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv E.square_derivation).trans
      (SSet.yonedaEquiv.apply_symm_apply _))
    refine congrArg (E.square.app _) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  obtain ⟨x, y, z, a, b, c, s, hs⟩ := SSet.Edge.CompStruct.exists_of_simplex E.derivation
  have hb : b.edge = SSet.yonedaEquiv (homOfVertex ((augmentation k).app _ E.shiftedIdeal.1)) := by
    rw [← E.derivation_augmentation, Equiv.apply_symm_apply, ← hs, s.d₀]
  have := isIso_elementComponents_augmentation E.subsingleton_components b hb
  have hc : IsIso (nerve.homEquiv (c.map (elementComponents k))) := by
    refine (isInvertibleEdge_iff_isIso_homEquiv _).1 (((isInvertibleEdge_iff_edge c).2 ?_).map _)
    rw [← s.d₁, hs, E.derivation_comp]
    exact ⟨(SSet.Edge.InvStruct.invStructId B).ofEq rfl⟩
  rw [h₂, ← hs, s.d₂, surjective_piZeroMap_iff]
  have e := nerve.homEquiv_comp (s.map (elementComponents k))
  have : IsIso (nerve.homEquiv (a.map (elementComponents k)) ≫
    nerve.homEquiv (b.map (elementComponents k))) := e ▸ hc
  have ha := IsIso.of_isIso_comp_right (nerve.homEquiv (a.map (elementComponents k)))
    (nerve.homEquiv (b.map (elementComponents k)))
  exact ((isIso_iff_bijective _).1 ha).2

end ComplementaryLemmas.DeformationTheory

end

