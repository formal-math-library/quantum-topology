import Canon.Bridge.Proofs.DerivedGeometry.PolynomialDensity
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Representing
import Canon.Bridge.Proofs.InfinityCat.Sifted.ClosedUnderSiftedColimits
import Canon.Bridge.Proofs.InfinityCat.Sifted.CorepresentedProducts
import Canon.Bridge.Proofs.InfinityCat.Sifted.ProductPresheaf
import Canon.Bridge.Proofs.InfinityCat.Sifted.SpacesFiniteProducts
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.InfinityCat.ConstantFamilyCoproducts
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.DiscreteColimitFamilies
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts

/-!
# Sums of polynomial algebras are coproducts of animated algebras

The identity of `k[a]` is a universal element for the value at `a` of animated algebras, so maps
out of `k[a]` are points of the value at `a`.  As animated algebras take a sum of two polynomial
algebras to a product, the image of the sum is a coproduct of the images of the summands.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10 (2).

## Main results

* `DerivedGeometry.exists_universal_evalAt`: the universal elements.
* `DerivedGeometry.isColimitCocone_comp_toAnimated_sum`: sums are coproducts.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory SSet InfinityCat Limits
open InfinityCat.FunctorNerve (smallNerve mapOfFunctor)
open InfinityCat.DiscreteDiagram (sset)
open InfinityCat.MapEdge (component)

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The value of animated algebras at a polynomial algebra, as a functor to spaces. -/
abbrev animatedValueAt (a : PolynomialAlgebraCat k) :
    animatedAlgebras k ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  animatedAlgebras.ι k ≫ evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)

/-- A polynomial algebra, as an object of animated algebras. -/
abbrev polynomialVertex (a : PolynomialAlgebraCat k) : (animatedAlgebras k) _⦋0⦌ :=
  (polynomialYoneda k ≫ toAnimated k).app _ (nerveEquiv.symm (AsSmall.up.obj a))

variable {k}

/-- A map of polynomial algebras, as a constant point of one at the other. -/
def elementHom {a b : PolynomialAlgebraCat k} (i : b ⟶ a) :
    (SSet.kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩ : InfinityCat.Kan.{u}) ⟶
      (cyclePoints ((polynomialInclusion k).obj a).1).obj (op b) :=
  pointHom (T := b ⟶ a) i ≫ constantPoints a b

/-- The functor of a polynomial algebra, as a vertex of all functors. -/
theorem ι_polynomialVertex (a : PolynomialAlgebraCat k) :
    (animatedAlgebras.ι k).app _ (polynomialVertex k a) =
      diagramVertex (mapOfFunctor (cyclePoints ((polynomialInclusion k).obj a).1) ≫
        CoherentNerve.ofNerve InfinityCat.Kan.{u}) :=
  (SSet.diagramVertex_homOfVertex_eq ((polynomialYoneda k ≫ toPresheaves k).app _
    (nerveEquiv.symm (AsSmall.up.obj a)))).symm.trans
      (congrArg diagramVertex (homOfVertex_polynomialYoneda a))

variable [Algebra ℚ k]

/-- The identity of a polynomial algebra is a universal element for the value at it. -/
theorem exists_universal_evalAt (a : PolynomialAlgebraCat k) :
    ∃ η : Edge SSet.kanComplexNerve.point.{u}
        ((animatedValueAt k a).app _ (polynomialVertex k a)),
      η.edge = (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (elementHom (𝟙 a))) ∧
        IsUniversalArrow (animatedValueAt k a) η := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := animatedAlgebras.quasicategory k
  have : ∀ n, Small.{u} ((opIndex (PolynomialAlgebraCat k)).obj n) :=
    CoherentNerve.Subdiagram.small_opIndex _
  have : ∀ n, Small.{u} ((Δ[0] : SSet.{u + 1}).obj n) := fun n =>
    small_map SSet.stdSimplex.objEquiv
  let G := mapOfFunctor (cyclePoints ((polynomialInclusion k).obj a).1) ≫
    CoherentNerve.ofNerve InfinityCat.Kan.{u}
  let η₀ : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
      (G.app _ (nerveEquiv.symm (AsSmall.up.obj (op a)))) :=
    Edge.mk ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (elementHom (𝟙 a))))
      (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl)
  have hu : IsUniversalArrow G η₀ :=
    isUniversalArrow_of_corepresentable _ (yoneda.obj a) (polynomialPointsIn a)
      (fun b => isHomotopyEquivalence_constantPoints a b.unop) (op a) (𝟙 a)
      (fun b => ⟨fun f g h => Quiver.Hom.unop_inj (by simpa using h),
        fun g => ⟨g.op, by simp⟩⟩) η₀ rfl
  obtain ⟨ψ, hψ, hψu⟩ := InfinityCat.exists_universalArrow_evalAt_of_isUniversalArrow
    (opVertex a) G η₀ hu
    (fun F => hasColimitsAlong_of_hasColimitsOfShape _ hasSmallSimplices_of_small
      (fun _ hK => hasColimitsOfShape_kanComplexNerve hK) F)
    (fun d χ hχ => isColimitCylinder_of_isWeakEquivalence_points _ _ χ rfl
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hχ))
  obtain ⟨ψ', hψ', hψu'⟩ : ∃ e : Edge SSet.kanComplexNerve.point.{u}
      ((evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _
        ((animatedAlgebras.ι k).app _ (polynomialVertex k a))),
      e.edge = ψ.edge ∧
        IsUniversalArrow (evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)) e := by
    rw [ι_polynomialVertex a]
    exact ⟨ψ, rfl, hψu⟩
  refine ⟨Edge.mk ψ'.edge ψ'.src_eq ψ'.tgt_eq, hψ'.trans hψ, ?_⟩
  exact IsUniversalArrow.comp_of_compStruct (e₁ := ψ')
    (e₂ := Edge.id ((animatedAlgebras.ι k).app _ (polynomialVertex k a))) hψu'
    (isUniversalArrow_id_of_isHomotopyEquivalence _
      (fun y => isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι _) _ y))
    (Edge.CompStruct.mk (ψ'.edge |> SSet.infinityCategoryOfSpaces.{u}.σ 1)
      (Edge.CompStruct.compId ψ').d₂
      ((Edge.CompStruct.compId ψ').d₀.trans
        (SSet.σ_naturality_apply (evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)) 0
          ((animatedAlgebras.ι k).app _ (polynomialVertex k a))).symm)
      (Edge.CompStruct.compId ψ').d₁)

omit [Algebra ℚ k] in
/-- The universal elements agree along a map of polynomial algebras. -/
theorem edgeCls_universal_comp {a c : PolynomialAlgebraCat k} (i : c ⟶ a)
    {ηa : Edge SSet.kanComplexNerve.point.{u} ((animatedValueAt k a).app _ (polynomialVertex k a))}
    {ηc : Edge SSet.kanComplexNerve.point.{u} ((animatedValueAt k c).app _ (polynomialVertex k c))}
    (ha : ηa.edge = (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (elementHom (𝟙 a))))
    (hc : ηc.edge = (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (elementHom (𝟙 c))))
    (α₀ : ι₀ ≫ animatedAlgebras.ι k ▷ Δ[1] ≫
      evalAtEdge SSet.infinityCategoryOfSpaces.{u} (opEdgeAt i) = animatedValueAt k a)
    (α₁ : ι₁ ≫ animatedAlgebras.ι k ▷ Δ[1] ≫
      evalAtEdge SSet.infinityCategoryOfSpaces.{u} (opEdgeAt i) = animatedValueAt k c)
    (M : SSet.{u + 1}) :
    haveI := SSet.quasicategory_infinityCategoryOfSpaces.{u}
    edgeCls ηc M ≫ constCls M (((nerve.edgeMk ((AsSmall.up).map i)).map
        (polynomialYoneda k ≫ toAnimated k)).map (animatedValueAt k c)) =
      edgeCls ηa M ≫ constCls M (component _ α₀ α₁ (polynomialVertex k a)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let l := ((nerve.edgeMk ((AsSmall.up).map i)).map
    (polynomialYoneda k ≫ toAnimated k)).map (animatedValueAt k c)
  let r := component _ α₀ α₁ (polynomialVertex k a)
  have hl : l.edge = (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁
        ((polynomialInclusion k ⋙ CoherentNerve.underlying (enrichedPointsAt c)).map i)) :=
    (congrArg (fun φ : smallNerve.{u} (PolynomialAlgebraCat k) ⟶ _ =>
        φ.app (op ⦋1⦌) (nerve.edgeMk ((AsSmall.up).map i)).edge) (polynomialYoneda_evalAt c)).trans
      (congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have hr : r.edge = (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((cyclePoints ((polynomialInclusion k).obj a).1).map i.op)) := by
    refine (MapEdge.component_precomp_edge _ (ι₀_evalAtEdge _ _) (ι₁_evalAtEdge _ _) _ α₀ α₁ _).trans
      ((component_evalAtEdge _ _ _).trans ?_)
    refine (congrArg (fun φ : opIndex (PolynomialAlgebraCat k) ⟶ _ => φ.app (op ⦋1⦌) (opEdge i))
      (homOfVertex_polynomialYoneda a)).trans ?_
    exact congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  let d : Edge SSet.kanComplexNerve.point.{u}
      ((animatedValueAt k c).app _ (polynomialVertex k a)) :=
    Edge.mk ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (elementHom i)))
      (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl)
  have hd₁ : homotopyHom ηc ≫ homotopyHom l = homotopyHom d :=
    homMk_comp_ofNerve (elementHom (𝟙 c))
      ((polynomialInclusion k ⋙ CoherentNerve.underlying (enrichedPointsAt c)).map i) hc hl
      (congrArg (fun q => (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ q))
        (((Category.assoc _ _ _).trans
          (congrArg (pointHom (𝟙 c) ≫ ·) ((polynomialPointsOut c).naturality i).symm)).trans
          (congrArg (fun t => pointHom t ≫ constantPoints a c) (Category.id_comp i))).symm)
  have hd₂ : homotopyHom ηa ≫ homotopyHom r = homotopyHom d :=
    homMk_comp_ofNerve (elementHom (𝟙 a)) _ ha hr
      (congrArg (fun q => (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ q))
        (((Category.assoc _ _ _).trans
          (congrArg (pointHom (𝟙 a) ≫ ·) ((polynomialPointsIn a).naturality i.op).symm)).trans
          (congrArg (fun t => pointHom t ≫ constantPoints a c) (Category.comp_id i))).symm)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff ηc l d).2 hd₁
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff ηa r d).2 hd₂
  exact (constCls_comp s).trans (constCls_comp t).symm

omit [Algebra ℚ k] in
/-- An animated algebra turns families of points of a sum into pairs of families of points of the
summands. -/
theorem bijective_families_sum (a b : PolynomialAlgebraCat k)
    (F : (animatedAlgebras k) _⦋0⦌) (M : SSet.{u + 1}) :
    haveI := SSet.quasicategory_infinityCategoryOfSpaces.{u}
    Function.Bijective fun (w : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sHom M SSet.infinityCategoryOfSpaces.{u}))
        (MapEdge.mapVertex (SSet.const SSet.kanComplexNerve.point.{u})) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const
        ((SSet.homOfVertex ((animatedAlgebras.ι k).app _ F)).app _ (opVertex (a.sum b))))))
      (s : ULift.{u + 1} Bool) =>
        w ≫ constCls M ((pairEdge (a.inl b) (a.inr b) s).map
          (SSet.homOfVertex ((animatedAlgebras.ι k).app _ F))) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let p := SSet.homOfVertex ((animatedAlgebras.ι k).app _ F)
  have hF : IsProductPreservingAlgebra k p :=
    (vertex_mem_fullSubcomplex_iff (P := {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)})
      F.1).1 F.2
  have hfan := (takesToProduct_iff_isHomotopyProduct p _ _).1 (hF.2 a b)
  let e := fun s => (pairEdge (a.inl b) (a.inr b) s).map p
  have hlim : Nonempty (IsLimit (Fan.mk _ fun s => homotopyHom (e s))) := by
    have hu : ∀ t : Fan fun s => homotopyObj (p.app _ (pairTarget a b s)),
        ∃! m, ∀ s, m ≫ homotopyHom (e s) = t.proj s := fun t => by
      obtain ⟨w, hw⟩ := Truncated.HomotopyCategory.mk_surjective t.pt
      obtain ⟨pt, g⟩ := t
      subst hw
      obtain ⟨m, hm, hm'⟩ := (Function.bijective_iff_existsUnique _).1 (hfan w) fun s => g.app ⟨s⟩
      exact ⟨m, fun s => congrFun hm s, fun m' h => hm' m' (funext h)⟩
    choose lift hlift huniq using hu
    exact ⟨Fan.IsLimit.mk _ lift hlift fun t m hm => huniq t m hm⟩
  have : Quasicategory SSet.infinityCategoryOfSpaces.{u}.op := JoyalHorn.quasicategory_op
  have hB : HasColimitsOfShape (sset (ULift.{u + 1} Bool))
      SSet.infinityCategoryOfSpaces.{u}.op := by
    have : Quasicategory SSet.kanComplexNerve.{u}.op :=
      (inferInstance : Quasicategory SSet.infinityCategoryOfSpaces.{u}.op)
    obtain ⟨_, _⟩ := finite_sset (ULift.{u + 1} Bool)
    exact hasFiniteCoproducts_kanComplexNerve_op.hasColimitsOfShape _
  let x : ULift.{u + 1} Bool → SSet.infinityCategoryOfSpaces.{u}.op _⦋0⦌ := fun s =>
    opObjEquiv.symm (p.app _ (pairTarget a b s))
  let z := opObjEquiv.symm (p.app _ (opVertex (a.sum b)))
  obtain ⟨h, h₀, h₁, hh⟩ := DiscreteDiagram.exists_homotopy
    (p := DiscreteDiagram.hom x) (q := SSet.const z)
    fun s => Edge.mk (oppositeEdge (e s)).edge
      ((oppositeEdge (e s)).src_eq.trans (DiscreteDiagram.hom_app_zero x s).symm)
      ((oppositeEdge (e s)).tgt_eq.trans (SSet.const_app_vertex z _).symm)
  have hx : ∀ s : (sset (ULift.{u + 1} Bool)) _⦋0⦌, (ι₀ ≫ h).app _ s = x s := fun s => by
    rw [h₀]
    exact DiscreteDiagram.hom_app_zero x s
  have he : ∀ s : (sset (ULift.{u + 1} Bool)) _⦋0⦌,
      (component h rfl rfl s).edge = (oppositeEdge (e s)).edge := fun s =>
    congrArg Edge.edge (hh s)
  have hcol := (isColimitCocone_iff_nonempty_isLimit_fan hB h₁ e hx he).2 hlim
  refine (Function.bijective_iff_existsUnique _).2 fun v => ?_
  choose ψ hψ using fun s => exists_mapSpaceCls_eq (v s)
  obtain ⟨v₀, hv₀, hu⟩ := exists_unique_family_of_op e hcol hx he M ψ
  refine ⟨MapSpace.cls v₀, funext fun s => (hv₀ s).trans (hψ s), fun w hw => ?_⟩
  obtain ⟨w', rfl⟩ := exists_mapSpaceCls_eq w
  exact hu w' fun s => (congrFun hw s).trans (hψ s).symm

/-- The image of the sum of two polynomial algebras is the coproduct of their images. -/
theorem isColimitCocone_comp_toAnimated_sum [Quasicategory (animatedAlgebras k)]
    (a b : PolynomialAlgebraCat k)
    {h : sset (ULift.{u + 1} Bool) ⊗ Δ[1] ⟶ smallNerve.{u} (PolynomialAlgebraCat k)}
    (h₁ : ι₁ ≫ h = SSet.const (nerveEquiv.symm (AsSmall.up.obj (a.sum b))))
    (hf : (component h rfl rfl (⟨false⟩ : ULift.{u + 1} Bool)).edge =
      (nerve.edgeMk ((AsSmall.up).map (a.inl b))).edge)
    (ht : (component h rfl rfl (⟨true⟩ : ULift.{u + 1} Bool)).edge =
      (nerve.edgeMk ((AsSmall.up).map (a.inr b))).edge) :
    IsColimitCocone (h ≫ polynomialYoneda k ≫ toAnimated k) (polynomialVertex k (a.sum b)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let f := polynomialYoneda k ≫ toAnimated k
  let c : ULift.{u + 1} Bool → PolynomialAlgebraCat k := fun s => cond s.down b a
  let i : ∀ s, c s ⟶ a.sum b := fun s => match s with
    | ⟨false⟩ => a.inl b
    | ⟨true⟩ => a.inr b
  have hedge : ∀ s : (sset (ULift.{u + 1} Bool)) _⦋0⦌,
      (component h rfl rfl s).edge = (nerve.edgeMk ((AsSmall.up).map (i s))).edge := by
    rintro ⟨_ | _⟩
    exacts [hf, ht]
  let l : ∀ s, Edge (polynomialVertex k (c s)) (polynomialVertex k (a.sum b)) := fun s =>
    (nerve.edgeMk ((AsSmall.up).map (i s))).map f
  have hsrc : ∀ s : (sset (ULift.{u + 1} Bool)) _⦋0⦌,
      (ι₀ ≫ h ≫ f).app _ s = polynomialVertex k (c s) := fun s => by
    refine congrArg (f.app _) ?_
    exact ((component h rfl rfl s).src_eq.symm.trans (congrArg _ (hedge s))).trans
      (nerve.edgeMk ((AsSmall.up).map (i s))).src_eq
  refine DiscreteDiagram.isColimitCocone_of_existsUnique_family
    (x := fun s => polynomialVertex k (c s)) ?_ l hsrc (fun s => ?_) fun M z v => ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₁).trans (const_comp _ _))
  · exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg (f.app _) (hedge s)))
  -- the universal elements and the value at the sum
  choose η hη hu using fun x => exists_universal_evalAt (k := k) x
  let α : ULift.{u + 1} Bool → (animatedAlgebras k ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}) :=
    fun s => animatedAlgebras.ι k ▷ Δ[1] ≫
      evalAtEdge SSet.infinityCategoryOfSpaces.{u} (opEdgeAt (i s))
  have α₀ : ∀ s, ι₀ ≫ α s = animatedValueAt k (a.sum b) := fun s => by
    rw [SSet.ι₀_comp_assoc, ι₀_evalAtEdge]
  have α₁ : ∀ s, ι₁ ≫ α s = animatedValueAt k (c s) := fun s => by
    rw [SSet.ι₁_comp_assoc, ι₁_evalAtEdge]
  have hbij : Function.Bijective fun (w : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sHom M SSet.infinityCategoryOfSpaces.{u}))
        (MapEdge.mapVertex (SSet.const SSet.kanComplexNerve.point.{u})) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const
        ((animatedValueAt k (a.sum b)).app _ z)))) (s : ULift.{u + 1} Bool) =>
        w ≫ constCls M (component (α s) (α₀ s) (α₁ s) z) := by
    let p := SSet.homOfVertex ((animatedAlgebras.ι k).app _ z)
    have key : ∀ {y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
        {t t' : ULift.{u + 1} Bool → SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
        (e : ∀ s, Edge y (t s)) {y' : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
        (e' : ∀ s, Edge y' (t' s)), y' = y → t' = t → (∀ s, (e' s).edge = (e s).edge) →
        (Function.Bijective fun (w : Truncated.HomotopyCategory.mk
            (V := (truncation 2).obj (sHom M SSet.infinityCategoryOfSpaces.{u}))
            (MapEdge.mapVertex (SSet.const SSet.kanComplexNerve.point.{u})) ⟶
          Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const y)))
            (s : ULift.{u + 1} Bool) => w ≫ constCls M (e s)) →
        Function.Bijective fun (w : Truncated.HomotopyCategory.mk
            (V := (truncation 2).obj (sHom M SSet.infinityCategoryOfSpaces.{u}))
            (MapEdge.mapVertex (SSet.const SSet.kanComplexNerve.point.{u})) ⟶
          Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const y')))
            (s : ULift.{u + 1} Bool) => w ≫ constCls M (e' s) := by
      intro y t t' e y' e' hy ht' hee he
      subst hy ht'
      obtain rfl : e' = e := funext fun s => Edge.ext (hee s)
      exact he
    refine key _ _ (evalAt_app_eq_homOfVertex _ _) (funext fun s => ?_) (fun s => ?_)
      (bijective_families_sum a b z M)
    · refine (evalAt_app_eq_homOfVertex _ _).trans (congrArg (p.app _) ?_)
      obtain ⟨_ | _⟩ := s <;> rfl
    · refine (MapEdge.component_precomp_edge _ (ι₀_evalAtEdge _ _) (ι₁_evalAtEdge _ _) _
        (α₀ s) (α₁ s) z).trans ((component_evalAtEdge _ _ _).trans (congrArg (p.app _) ?_))
      obtain ⟨_ | _⟩ := s <;> rfl
  have hbij' := (bijective_constCls_comp_iff α α₀ α₁ (hu (a.sum b)) (fun s => hu (c s)) (l := l)
    (fun s N => edgeCls_universal_comp (i s) (hη _) (hη _) (α₀ s) (α₁ s) N) M z).2 hbij
  obtain ⟨w₀, hw₀, hw₁⟩ := (Function.bijective_iff_existsUnique _).1 hbij'
    fun s => MapSpace.cls (v s)
  obtain ⟨v₀, rfl⟩ := exists_mapSpaceCls_eq w₀
  exact ⟨v₀, fun s => congrFun hw₀ s, fun w hw => hw₁ _ (funext hw)⟩

end DerivedGeometry

end
