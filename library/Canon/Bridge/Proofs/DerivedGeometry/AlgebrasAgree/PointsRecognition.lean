import Canon.Bridge.Proofs.InfinityCat.Presheaves.DiscreteUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Bridge.Proofs.InfinityCat.Presheaves.NerveSmallness
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.InfinityCat.DiscreteValuesComponents
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Recognition of the spaces of points of ordinary algebras

A functor of a polynomial algebra and an algebra to spaces that has at each polynomial algebra a
universal element, compatibly with the maps of polynomial algebras, is the functor of algebra
maps.

See more: Lurie, *Spectral algebraic geometry*, Remark 25.1.1.3.

## Main results

* `DerivedGeometry.areNaturallyEquivalent_algebraPointsMap`
* `DerivedGeometry.exists_isUniversalArrow_pointsVariable`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory
open CartesianMonoidalCategory (lift)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The edge of a map of polynomial algebras and a map of algebras. -/
def pointsEdge {R S : PolynomialAlgebraCat k} {A B : CommAlgCat.{u} k} (h : S ⟶ R) (g : A ⟶ B) :
    Edge (X := opIndex (PolynomialAlgebraCat k) ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))
      (opVertex R, nerveEquiv.symm A) (opVertex S, nerveEquiv.symm B) :=
  Edge.mk (opEdge h, ComposableArrows.mk₁ g)
    (Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))
    (Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))

/-- Every edge of the product is that of a pair of maps. -/
theorem exists_pointsEdge_eq {R S : PolynomialAlgebraCat k} {A B : CommAlgCat.{u} k}
    (e : Edge (X := opIndex (PolynomialAlgebraCat k) ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))
      (opVertex R, nerveEquiv.symm A) (opVertex S, nerveEquiv.symm B)) :
    ∃ (h : S ⟶ R) (g : A ⟶ B), pointsEdge h g = e := by
  let e₁ : Edge (X := opIndex (PolynomialAlgebraCat k))
      (nerveEquiv.symm ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).obj (op R)))
      (nerveEquiv.symm ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).obj (op S))) :=
    Edge.mk e.edge.1 (congrArg Prod.fst e.src_eq) (congrArg Prod.fst e.tgt_eq)
  let e₂ : Edge (X := (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))
      (nerveEquiv.symm A) (nerveEquiv.symm B) :=
    Edge.mk e.edge.2 (congrArg Prod.snd e.src_eq) (congrArg Prod.snd e.tgt_eq)
  obtain ⟨a, ha⟩ := nerve.edgeMk_surjective e₁
  obtain ⟨g, hg⟩ := nerve.edgeMk_surjective e₂
  refine ⟨(AsSmall.down.map a).unop, g, Edge.ext (Prod.ext ?_ (congrArg Edge.edge hg))⟩
  exact congrArg Edge.edge ha

variable {P : opIndex (PolynomialAlgebraCat k) ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
  SSet.infinityCategoryOfSpaces.{u}}

/-- The maps of components of pairs of maps compose. -/
theorem componentsOfEdge_pointsEdge_comp {R S T : PolynomialAlgebraCat k}
    {A B C : CommAlgCat.{u} k} (h : S ⟶ R) (h' : T ⟶ S) (g : A ⟶ B) (g' : B ⟶ C) :
    componentsOfEdge ((pointsEdge h g).map P) ≫ componentsOfEdge ((pointsEdge h' g').map P) =
      componentsOfEdge ((pointsEdge (h' ≫ h) (g ≫ g')).map P) := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff
    ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).map h.op)
    ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).map h'.op)
    ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).map (h' ≫ h).op)).2 rfl
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff g g' (g ≫ g')).2 rfl
  let st : Edge.CompStruct (pointsEdge h g) (pointsEdge h' g')
      (pointsEdge (h' ≫ h) (g ≫ g')) :=
    Edge.CompStruct.mk (s.simplex, t.simplex) (Prod.ext s.d₂ t.d₂) (Prod.ext s.d₀ t.d₀)
      (Prod.ext s.d₁ t.d₁)
  exact nerve.homEquiv_comp ((st.map P).map componentsMap)

/-- The components of the algebra maps are the algebra maps. -/
theorem componentsOfEdge_algebraPointsMap {R S : PolynomialAlgebraCat k}
    {A B : CommAlgCat.{u} k} (h : S ⟶ R) (g : A ⟶ B) :
    componentsOfEdge ((pointsEdge h g).map (algebraPointsMap k)) =
      (discreteKanComplex ⋙ componentsFunctor).map
        (↾fun φ : R.Ring →ₐ[k] A => (g.hom.comp φ).comp h :
          (R.Ring →ₐ[k] A : Type u) ⟶ (S.Ring →ₐ[k] B : Type u)) := by
  let T : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ × CommAlgCat.{u} k ⥤ Type u :=
    { obj := fun p => (AsSmall.down.obj p.1).unop.Ring →ₐ[k] p.2
      map := fun f => ↾fun φ => f.2.hom.comp (φ.comp (AsSmall.down.map f.1).unop) }
  let F : (R.Ring →ₐ[k] A : Type u) ⟶ (S.Ring →ₐ[k] B : Type u) :=
    ↾fun φ : R.Ring →ₐ[k] A => (g.hom.comp φ).comp h
  have he : ((pointsEdge h g).map (algebraPointsMap k)).edge =
      ((nerve.edgeMk F).map discreteMap).edge := by
    refine (show _ = discreteMap.app (op ⦋1⦌) (Functor.prod' (opEdge h :
      ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) 1) (ComposableArrows.mk₁ g) ⋙ T :
        ComposableArrows (Type u) 1) from rfl).trans ?_
    exact congrArg (discreteMap.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine (congrArg componentsOfEdge
    (Edge.ext he : (pointsEdge h g).map (algebraPointsMap k) =
      (nerve.edgeMk F).map discreteMap)).trans ?_
  refine eq_of_heq (HEq.trans (FunctorNerve.heq_homEquiv _
    ((nerve.edgeMk F).map (nerveMap (discreteKanComplex ⋙ componentsFunctor)))
    ?_) (heq_of_eq (nerve.homEquiv_edgeMk_map_nerveMap _ _)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app discreteMap_comp_componentsMap _) _

variable
  {η : ∀ R : PolynomialAlgebraCat k, Edge (X := SSet.infinityCategoryOfSpaces.{u})
    SSet.kanComplexNerve.point.{u}
      (P.app _ (opVertex R, nerveEquiv.symm (CommAlgCat.of k R.Ring)))}
  (hu : ∀ R : PolynomialAlgebraCat k, IsUniversalArrow
    (lift (SSet.const (opVertex R)) (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) ≫ P)
    (d := nerveEquiv.symm (CommAlgCat.of k R.Ring)) (η R))

omit η in
/-- At a fixed polynomial algebra the pairs are the maps of algebras. -/
theorem map_lift_const_edgeMk {R : PolynomialAlgebraCat k} {A : CommAlgCat.{u} k}
    (f : CommAlgCat.of k R.Ring ⟶ A) :
    ((nerve.edgeMk f).map
      (lift (SSet.const (opVertex R)) (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) ≫ P)).edge =
        ((pointsEdge (𝟙 R) f).map P).edge :=
  congrArg (P.app (op ⦋1⦌)) (Prod.ext (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm) rfl)

include hu in
/-- A functor with a universal element at a polynomial algebra has discrete values there. -/
theorem exists_isInvertibleEdge_discrete (R : PolynomialAlgebraCat k) (A : CommAlgCat.{u} k) :
    ∃ (T : Type u) (e : Edge (P.app _ (opVertex R, nerveEquiv.symm A)) (discreteSpaceVertex T)),
      IsInvertibleEdge e := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory SSet.kanComplexNerve.{u} := SSet.quasicategory_kanComplexNerve
  let T : CommAlgCat.{u} k ⥤ Type u := coyoneda.obj (op (CommAlgCat.of k R.Ring))
  let R₀ : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (CommAlgCat.of k R.Ring)
  let t : PUnit.{u + 1} ⟶ T.obj (CommAlgCat.of k R.Ring) := ↾fun _ => 𝟙 (CommAlgCat.of k R.Ring)
  let e : Edge (nerveEquiv.symm PUnit.{u + 1}) ((nerveMap T).app _ R₀) := nerveArrow T t
  have he : IsUniversalArrow (nerveMap T) (d := R₀) e := by
    refine isUniversalArrow_of_bijective.{u, u} e fun B => ?_
    obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective B
    let E₁ : (CommAlgCat.of k R.Ring ⟶ B) ≃ Edge R₀ (nerveEquiv.symm B) :=
      Equiv.ofBijective nerve.edgeMk
        ⟨fun g g' h => (nerve.homEquiv_edgeMk g).symm.trans
          ((congrArg nerve.homEquiv h).trans (nerve.homEquiv_edgeMk g')),
        nerve.edgeMk_surjective⟩
    refine (Function.Bijective.of_comp_iff _ E₁.bijective).1 ?_
    have hfun : (fun f : Edge R₀ (nerveEquiv.symm B) =>
        nerve.homEquiv e ≫ nerve.homEquiv (f.map (nerveMap T))) ∘ E₁ =
        fun g => (↾fun _ => g : PUnit.{u + 1} ⟶ T.obj B) := funext fun g => by
      have h1 : nerve.homEquiv e = t :=
        (congrArg nerve.homEquiv (show e = nerve.edgeMk t from Edge.ext rfl)).trans
          (nerve.homEquiv_edgeMk t)
      refine (congrArg₂ (fun a b => a ≫ b) h1
        (nerve.homEquiv_edgeMk_map_nerveMap g T)).trans ?_
      exact ConcreteCategory.hom_ext _ _ fun _ => Category.id_comp g
    rw [hfun]
    exact ⟨fun g g' h => ConcreteCategory.congr_hom h PUnit.unit,
      fun φ => ⟨φ PUnit.unit, ConcreteCategory.hom_ext _ _ fun _ => rfl⟩⟩
  obtain ⟨η', hη'⟩ := exists_isUniversalArrow_comp_discreteMap he
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_isUniversalArrow_point (hasSmallSimplices_nerve (CommAlgCat.{u} k))
      (hu R) hη') (nerveEquiv.symm A)
  obtain ⟨a, ha⟩ := exists_isInvertibleEdge_of_iso i
  exact ⟨T.obj A, a.ofEq rfl (congrArg (discreteMap.app _) (ComposableArrows.ext₀ rfl)),
    isInvertibleEdge_of_edge_eq (f := a) rfl ha⟩

/-- The point has one component. -/
theorem exists_component_point :
    ∃ q : nerveEquiv (C := Type u) (componentsMap.app (op ⦋0⦌)
      (SSet.kanComplexNerve.point.{u} : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌)),
      ∀ s, s = q := by
  obtain ⟨ε, -, hε⟩ := exists_isInvertibleEdge_point.{u}
  have : IsIso (componentsOfEdge ε) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (hε.map componentsMap)
  let pt : nerveEquiv (C := Type u) (componentsMap.app (op ⦋0⦌)
      (SSet.kanComplexNerve.point.{u} : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌)) ⟶ PUnit.{u + 1} :=
    componentsOfEdge ε ≫ (componentsConstantIso.app PUnit.{u + 1}).hom
  have hpt : IsIso pt :=
    IsIso.comp_isIso' (f := componentsOfEdge ε) this
      (inferInstanceAs (IsIso (componentsConstantIso.app PUnit.{u + 1}).hom))
  exact ⟨inv pt PUnit.unit, fun s =>
    ((isIso_iff_bijective pt).1 hpt).1 (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩

variable {q : nerveEquiv (C := Type u) (componentsMap.app (op ⦋0⦌)
  (SSet.kanComplexNerve.point.{u} : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌))}

include hu in
/-- The universal element identifies the components with the algebra maps. -/
theorem bijective_pointsComponent (hq : ∀ s, s = q) (R : PolynomialAlgebraCat k)
    (A : CommAlgCat.{u} k) :
    Function.Bijective fun f : R.Ring →ₐ[k] A =>
      (componentsOfEdge (η R) ≫ componentsOfEdge
        ((pointsEdge (𝟙 R) (CommAlgCat.ofHom f : CommAlgCat.of k R.Ring ⟶ A)).map P)) q := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨ε, -, hε⟩ := exists_isInvertibleEdge_point.{u}
  have hd := exists_isInvertibleEdge_discrete hu
  have hc : ∀ f : R.Ring →ₐ[k] A, ∃ c, HomotopyCategory.homMk (η R).toTruncated ≫
      HomotopyCategory.homMk ((pointsEdge (𝟙 R)
        (CommAlgCat.ofHom f : CommAlgCat.of k R.Ring ⟶ A)).map P).toTruncated =
      HomotopyCategory.homMk (Edge.toTruncated c) := fun f => by
    obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := SSet.infinityCategoryOfSpaces.{u})
      (HomotopyCategory.homMk (η R).toTruncated ≫ HomotopyCategory.homMk ((pointsEdge (𝟙 R)
        (CommAlgCat.ofHom f : CommAlgCat.of k R.Ring ⟶ A)).map P).toTruncated)
    exact ⟨c, hc.symm⟩
  obtain ⟨T, t, ht⟩ := hd R A
  have hb := bijective_componentsOfEdge hε ht
  have hmap : ∀ f : CommAlgCat.of k R.Ring ⟶ A, (nerve.edgeMk f).map (lift
      (SSet.const (opVertex R)) (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) ≫ P) =
      (pointsEdge (𝟙 R) f).map P := fun f => Edge.ext (map_lift_const_edgeMk f)
  refine ⟨fun f f' h => ?_, fun x => ?_⟩
  · obtain ⟨c, hc₁⟩ := hc f
    obtain ⟨c', hc₁'⟩ := hc f'
    have hcc : HomotopyCategory.homMk c.toTruncated = HomotopyCategory.homMk c'.toTruncated := by
      refine hb.1 _ _ ((componentsOfEdge_comp hc₁).symm.trans (Eq.trans ?_
        (componentsOfEdge_comp hc₁')))
      exact ConcreteCategory.hom_ext _ _ fun s => (hq s).symm ▸ h
    have h' := (hu R).homotopic (y := nerveEquiv.symm A)
      (g₁ := nerve.edgeMk (CommAlgCat.ofHom f : CommAlgCat.of k R.Ring ⟶ A))
      (g₂ := nerve.edgeMk (CommAlgCat.ofHom f' : CommAlgCat.of k R.Ring ⟶ A)) (f := c)
      (by rw [hmap]; exact (TwoCells.nonempty_compStruct_iff _ _ _).2 hc₁)
      (by rw [hmap]; exact (TwoCells.nonempty_compStruct_iff _ _ _).2 (hc₁'.trans hcc.symm))
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff
      (nerve.edgeMk (CommAlgCat.ofHom f : CommAlgCat.of k R.Ring ⟶ A)) (Edge.id _)
      (nerve.edgeMk (CommAlgCat.ofHom f' : CommAlgCat.of k R.Ring ⟶ A))).2
        (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans h')
    have := nerve.homEquiv_comp s
    rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk, nerve.homEquiv_id] at this
    exact congrArg CommAlgCat.Hom.hom ((Category.comp_id _).symm.trans this)
  · obtain ⟨c, hcx⟩ := hb.2 (↾fun _ => x)
    obtain ⟨g, s⟩ := (hu R).exists_compStruct (y := nerveEquiv.symm A) c
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
    rw [hmap] at s
    have h₁ := componentsOfEdge_comp (a := η R) (b := (pointsEdge (𝟙 R) g).map P) (c := c)
      ((TwoCells.nonempty_compStruct_iff (η R) ((pointsEdge (𝟙 R) g).map P) c).1 s)
    refine ⟨g.hom, ?_⟩
    show (componentsOfEdge (η R) ≫ componentsOfEdge ((pointsEdge (𝟙 R) g).map P)) q = x
    exact (ConcreteCategory.congr_hom (h₁.trans hcx) q).trans rfl

/-- Elements compatible with maps of polynomial algebras are natural in pairs of maps. -/
theorem componentsOfEdge_elements_natural
    (hnat : ∀ {R S : PolynomialAlgebraCat k} (h : R ⟶ S),
      HomotopyCategory.homMk (η R).toTruncated ≫ HomotopyCategory.homMk
        ((pointsEdge (𝟙 R) (CommAlgCat.ofHom h : CommAlgCat.of k R.Ring ⟶ _)).map P).toTruncated =
      HomotopyCategory.homMk (η S).toTruncated ≫ HomotopyCategory.homMk
        ((pointsEdge h (𝟙 (CommAlgCat.of k S.Ring))).map P).toTruncated)
    {R S : PolynomialAlgebraCat k} {A B : CommAlgCat.{u} k} (h : S ⟶ R) (g : A ⟶ B)
    (f : CommAlgCat.of k R.Ring ⟶ A) (h₁ : CommAlgCat.of k S.Ring ⟶ CommAlgCat.of k R.Ring)
    (hh : CommAlgCat.ofHom h = h₁) :
    componentsOfEdge (η R) ≫ componentsOfEdge ((pointsEdge (𝟙 R) f).map P) ≫
        componentsOfEdge ((pointsEdge h g).map P) =
      componentsOfEdge (η S) ≫
        componentsOfEdge ((pointsEdge (𝟙 S) (h₁ ≫ f ≫ g)).map P) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  subst hh
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := SSet.infinityCategoryOfSpaces.{u})
    (HomotopyCategory.homMk (η S).toTruncated ≫ HomotopyCategory.homMk
      ((pointsEdge (𝟙 S) (CommAlgCat.ofHom h : CommAlgCat.of k S.Ring ⟶ _)).map P).toTruncated)
  have e₁ := (componentsOfEdge_comp hc.symm).trans
    (componentsOfEdge_comp ((hnat h).symm.trans hc.symm)).symm
  have k₁ := componentsOfEdge_pointsEdge_comp (P := P) h (𝟙 S)
    (𝟙 (CommAlgCat.of k R.Ring)) (f ≫ g)
  rw [Category.id_comp h, Category.id_comp (f ≫ g)] at k₁
  rw [componentsOfEdge_pointsEdge_comp, Category.comp_id h, ← k₁, ← Category.assoc, ← e₁,
    Category.assoc, componentsOfEdge_pointsEdge_comp, Category.id_comp (𝟙 S)]

include hu in
/-- **Recognition of the spaces of points.** -/
theorem areNaturallyEquivalent_algebraPointsMap
    (hnat : ∀ {R S : PolynomialAlgebraCat k} (h : R ⟶ S),
      HomotopyCategory.homMk (η R).toTruncated ≫ HomotopyCategory.homMk
        ((pointsEdge (𝟙 R) (CommAlgCat.ofHom h : CommAlgCat.of k R.Ring ⟶ _)).map P).toTruncated =
      HomotopyCategory.homMk (η S).toTruncated ≫ HomotopyCategory.homMk
        ((pointsEdge h (𝟙 (CommAlgCat.of k S.Ring))).map P).toTruncated) :
    AreNaturallyEquivalent (algebraPointsMap k) P := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨q, hq⟩ := exists_component_point.{u}
  have hd := exists_isInvertibleEdge_discrete hu
  let Φ : ∀ (R : PolynomialAlgebraCat k) (A : CommAlgCat.{u} k), (R.Ring →ₐ[k] A) →
      nerveEquiv (C := Type u)
        (componentsMap.app (op ⦋0⦌) (P.app _ (opVertex R, nerveEquiv.symm A))) :=
    fun R A f => (componentsOfEdge (η R) ≫ componentsOfEdge
      ((pointsEdge (𝟙 R) (CommAlgCat.ofHom f : CommAlgCat.of k R.Ring ⟶ A)).map P)) q
  have hΦ : ∀ R A, Function.Bijective (Φ R A) := bijective_pointsComponent hu hq
  let θ' : ∀ (R : PolynomialAlgebraCat k) (A : CommAlgCat.{u} k),
      nerveEquiv (C := Type u) (componentsMap.app (op ⦋0⦌)
        ((algebraPointsMap k).app _ (opVertex R, nerveEquiv.symm A))) ⟶
      nerveEquiv (C := Type u)
        (componentsMap.app (op ⦋0⦌) (P.app _ (opVertex R, nerveEquiv.symm A))) :=
    fun R A => (componentsConstantIso.app (R.Ring →ₐ[k] A)).hom ≫ ↾(Φ R A)
  have hx : ∀ x : (opIndex (PolynomialAlgebraCat k) ⊗
      (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) _⦋0⦌,
      (opVertex (AsSmall.down.obj (nerveEquiv x.1)).unop, nerveEquiv.symm (nerveEquiv x.2)) = x :=
    fun x => Prod.ext (ComposableArrows.ext₀ rfl) (nerveEquiv.symm_apply_apply x.2)
  refine areNaturallyEquivalent_of_componentsIso _ _ (fun x => ?_) (fun x => ?_)
    (fun x => eqToHom (congrArg (fun z => nerveEquiv (C := Type u)
        (componentsMap.app (op ⦋0⦌) ((algebraPointsMap k).app _ z))) (hx x).symm) ≫
      θ' _ _ ≫ eqToHom (congrArg (fun z => nerveEquiv (C := Type u)
        (componentsMap.app (op ⦋0⦌) (P.app _ z))) (hx x))) (fun x => ?_) ?_
  · rw [← hx x]
    exact ⟨(AsSmall.down.obj (nerveEquiv x.1)).unop.Ring →ₐ[k] (nerveEquiv (C := CommAlgCat.{u} k) x.2),
      Edge.id (X := SSet.infinityCategoryOfSpaces.{u}) (discreteSpaceVertex
        ((AsSmall.down.obj (nerveEquiv x.1)).unop.Ring →ₐ[k] (nerveEquiv (C := CommAlgCat.{u} k) x.2))),
      isInvertibleEdge_id (X := SSet.infinityCategoryOfSpaces.{u}) _⟩
  · rw [← hx x]
    exact hd _ _
  · have : IsIso (↾(Φ (AsSmall.down.obj (nerveEquiv x.1)).unop (nerveEquiv x.2))) :=
      (isIso_iff_bijective _).2 (hΦ _ _)
    have : IsIso (θ' (AsSmall.down.obj (nerveEquiv x.1)).unop (nerveEquiv x.2)) :=
      IsIso.comp_isIso' (Iso.isIso_hom _) this
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance)
  · rintro ⟨r, a⟩ ⟨s, b⟩ e
    obtain ⟨R, rfl⟩ : ∃ R, opVertex R = r :=
      ⟨(AsSmall.down.obj (nerveEquiv r)).unop, ComposableArrows.ext₀ rfl⟩
    obtain ⟨S, rfl⟩ : ∃ S, opVertex S = s :=
      ⟨(AsSmall.down.obj (nerveEquiv s)).unop, ComposableArrows.ext₀ rfl⟩
    obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨h, g, rfl⟩ := exists_pointsEdge_eq e
    suffices componentsOfEdge ((pointsEdge h g).map (algebraPointsMap k)) ≫ θ' S B =
        θ' R A ≫ componentsOfEdge ((pointsEdge h g).map P) by
      exact ((congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans this).trans
        (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).symm
    let f₀ : (R.Ring →ₐ[k] A : Type u) ⟶ (S.Ring →ₐ[k] B : Type u) :=
      ↾fun φ : R.Ring →ₐ[k] A => (g.hom.comp φ).comp h
    have hn : (↾(Φ R A)) ≫ componentsOfEdge ((pointsEdge h g).map P) = f₀ ≫ ↾(Φ S B) :=
      ConcreteCategory.hom_ext _ _ fun φ =>
        ConcreteCategory.congr_hom (componentsOfEdge_elements_natural hnat h g
          (CommAlgCat.ofHom φ) (CommAlgCat.ofHom h) rfl) q
    rw [componentsOfEdge_algebraPointsMap]
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ↾(Φ S B)) (componentsConstantIso.hom.naturality f₀)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hn.symm)))).trans
      (Category.assoc _ _ _).symm

include hu in
/-- At the algebra of a polynomial algebra there is a universal element in the polynomial
variable. -/
theorem exists_isUniversalArrow_pointsSlice
    (hnat : ∀ {R S : PolynomialAlgebraCat k} (h : R ⟶ S),
      HomotopyCategory.homMk (η R).toTruncated ≫ HomotopyCategory.homMk
        ((pointsEdge (𝟙 R) (CommAlgCat.ofHom h : CommAlgCat.of k R.Ring ⟶ _)).map P).toTruncated =
      HomotopyCategory.homMk (η S).toTruncated ≫ HomotopyCategory.homMk
        ((pointsEdge h (𝟙 (CommAlgCat.of k S.Ring))).map P).toTruncated)
    (R : PolynomialAlgebraCat k) {a : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (ha : a = nerveEquiv.symm (CommAlgCat.of k R.Ring)) :
    ∃ e : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
        ((lift (𝟙 (opIndex (PolynomialAlgebraCat k))) (SSet.const a) ≫ P).app _ (opVertex R)),
      IsUniversalArrow (lift (𝟙 (opIndex (PolynomialAlgebraCat k))) (SSet.const a) ≫ P) (d := opVertex R) e := by
  subst ha
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let L : opIndex (PolynomialAlgebraCat k) ⟶
      opIndex (PolynomialAlgebraCat k) ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (CommAlgCat.of k R.Ring)))
  let p : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u} := L ≫ P
  -- a universal element of the algebra maps, transported
  let r : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌ := opVertex R
  let A₀ := (PolynomialAlgebraCat k)ᵒᵖ
  let d : A₀ := op R
  let Gf : A₀ ⥤ InfinityCat.Kan.{u} := pointsFunctor (k := k) R.Ring
  let t : (PolynomialAlgebraCat.points (k := k) R.Ring).obj d := AlgHom.id k R.Ring
  let e₀ : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
      ((FunctorNerve.mapOfFunctor Gf ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u}).app _
        (nerveEquiv.symm ((AsSmall.up (C := A₀)).obj d))) :=
    Edge.mk ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (pointHom t)))
      (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl)
  have he₀ : IsUniversalArrow (spacesOfFunctor (pointsFunctor (k := k) R.Ring)) (d := r) e₀ :=
    isUniversalArrow_of_corepresentable Gf (PolynomialAlgebraCat.points (k := k) R.Ring) (𝟙 _)
      (fun _ => isHomotopyEquivalence_of_isIso (𝟙 _)) d t
      (fun y => ⟨fun g g' h => Quiver.Hom.unop_inj ((AlgHom.id_comp _).symm.trans
          (h.trans (AlgHom.id_comp _))),
        fun φ => ⟨Quiver.Hom.op (show y.unop ⟶ R from φ), AlgHom.id_comp φ⟩⟩)
      e₀ (congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌))
        (congrArg ComposableArrows.mk₁ (Category.comp_id (pointHom t)).symm))
  have hL : L ≫ algebraPointsMap k = spacesOfFunctor (pointsFunctor (k := k) R.Ring) :=
    algebraPointsMap_const k (CommAlgCat.of k R.Ring)
  obtain ⟨H, h₀, h₁, hH⟩ := (areNaturallyEquivalent_algebraPointsMap hu hnat).comp_left L
  rw [hL] at h₀
  let c : Edge ((spacesOfFunctor (pointsFunctor (k := k) R.Ring)).app _ r) (p.app _ r) :=
    componentEdge H h₀ h₁ r
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (E := SSet.infinityCategoryOfSpaces.{u})
    (HomotopyCategory.homMk (Edge.toTruncated (X := SSet.infinityCategoryOfSpaces.{u})
      (e₀ : Edge SSet.kanComplexNerve.point.{u}
        ((spacesOfFunctor (pointsFunctor (k := k) R.Ring)).app _ r))) ≫
      HomotopyCategory.homMk c.toTruncated)
  have hu' : IsUniversalArrow p (d := r) e' :=
    IsUniversalArrow.of_isInvertibleTransformation h₀ h₁ hH he₀ (η := c)
      (component_eq_app_σ H r).symm he'.symm
  exact ⟨e', hu'⟩

include hu in
/-- The elements are universal in the polynomial variable as well. -/
theorem exists_isUniversalArrow_pointsVariable
    (hnat : ∀ {R S : PolynomialAlgebraCat k} (h : R ⟶ S),
      HomotopyCategory.homMk (η R).toTruncated ≫ HomotopyCategory.homMk
        ((pointsEdge (𝟙 R) (CommAlgCat.ofHom h : CommAlgCat.of k R.Ring ⟶ _)).map P).toTruncated =
      HomotopyCategory.homMk (η S).toTruncated ≫ HomotopyCategory.homMk
        ((pointsEdge h (𝟙 (CommAlgCat.of k S.Ring))).map P).toTruncated)
    (R : PolynomialAlgebraCat k) {a : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (ha : a = nerveEquiv.symm (CommAlgCat.of k R.Ring)) :
    ∃ η' : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
        ((lift (𝟙 (opIndex (PolynomialAlgebraCat k))) (SSet.const a) ≫ P).app _ (opVertex R)),
      η'.edge = (η R).edge ∧ IsUniversalArrow (lift (𝟙 (opIndex (PolynomialAlgebraCat k))) (SSet.const a) ≫ P) (d := opVertex R) η' := by
  subst ha
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let L : opIndex (PolynomialAlgebraCat k) ⟶
      opIndex (PolynomialAlgebraCat k) ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (CommAlgCat.of k R.Ring)))
  let p : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u} := L ≫ P
  let r : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌ := opVertex R
  obtain ⟨e', hu'⟩ : ∃ e' : Edge SSet.kanComplexNerve.point.{u} (p.app _ r),
      IsUniversalArrow p (d := r) e' := exists_isUniversalArrow_pointsSlice hu hnat R rfl
  -- edges of the index
  let γ : (R ⟶ R) → Edge r r := fun g =>
    nerve.edgeMk ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).map g.op)
  let E : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
      (p.app _ r) := η R
  have hγ : ∀ g, (γ g).map p = (pointsEdge g (𝟙 (CommAlgCat.of k R.Ring))).map P := fun g =>
    Edge.ext (congrArg (P.app (op ⦋1⦌)) (Prod.ext rfl (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)))
  have hγc : ∀ g g', HomotopyCategory.homMk ((γ g).map p).toTruncated ≫
      HomotopyCategory.homMk ((γ g').map p).toTruncated =
      HomotopyCategory.homMk ((γ (g' ≫ g)).map p).toTruncated := fun g g' => by
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff
      ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).map g.op)
      ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).map g'.op)
      ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).map (g' ≫ g).op)).2 rfl
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s.map p⟩
  obtain ⟨q, hq⟩ := exists_component_point.{u}
  -- the composites of the element with the edges of the index are all the elements
  have hΨ : ∀ g : R ⟶ R, ∀ c' : Edge SSet.kanComplexNerve.point.{u} (p.app _ r),
      HomotopyCategory.homMk E.toTruncated ≫ HomotopyCategory.homMk ((γ g).map p).toTruncated =
        HomotopyCategory.homMk c'.toTruncated →
      componentsOfEdge c' q = (componentsOfEdge (η R) ≫ componentsOfEdge ((pointsEdge (𝟙 R)
        (CommAlgCat.ofHom g : CommAlgCat.of k R.Ring ⟶ _)).map P)) q := fun g c' hc => by
    rw [hγ] at hc
    exact (ConcreteCategory.congr_hom (componentsOfEdge_comp (a := η R)
      (b := (pointsEdge (𝟙 R) (CommAlgCat.ofHom g : CommAlgCat.of k R.Ring ⟶ _)).map P)
      ((hnat g).trans hc)) q).symm
  obtain ⟨ε, -, hε⟩ := exists_isInvertibleEdge_point.{u}
  obtain ⟨T, tT, htT⟩ := exists_isInvertibleEdge_discrete hu R (CommAlgCat.of k R.Ring)
  have hb := bijective_componentsOfEdge (x := SSet.kanComplexNerve.point.{u})
    (y := p.app _ r) hε (t := tT) htT
  have hbij := bijective_pointsComponent hu hq R (CommAlgCat.of k R.Ring)
  obtain ⟨g, hg⟩ := hbij.2 (componentsOfEdge e' q)
  have hge : HomotopyCategory.homMk E.toTruncated ≫
      HomotopyCategory.homMk ((γ g).map p).toTruncated = HomotopyCategory.homMk e'.toTruncated := by
    obtain ⟨c', hc'⟩ := TwoCells.exists_homMk_eq (E := SSet.infinityCategoryOfSpaces.{u})
      (HomotopyCategory.homMk E.toTruncated ≫ HomotopyCategory.homMk ((γ g).map p).toTruncated)
    refine hc'.symm.trans (hb.1 _ _ (ConcreteCategory.hom_ext _ _ fun s => ?_))
    rw [hq s]
    exact (hΨ g c' hc'.symm).trans hg
  obtain ⟨γ', hγ'⟩ := hu'.exists_compStruct (y := r) E
  obtain ⟨a', ha'⟩ := nerve.edgeMk_surjective γ'
  obtain ⟨g', rfl⟩ : ∃ g', γ g' = γ' := ⟨(AsSmall.down.map a').unop, ha'⟩
  have hγ'' := (TwoCells.nonempty_compStruct_iff _ _ _).1 hγ'
  have hid : HomotopyCategory.homMk ((γ (𝟙 R)).map p).toTruncated = 𝟙 _ := by
    rw [show γ (𝟙 R) = Edge.id r from nerve.edgeMk_id _, Edge.map_id]
    exact HomotopyCategory.homMk_id _
  have hg₁ : g' ≫ g = 𝟙 R := by
    refine hbij.1 ((hΨ (g' ≫ g) E ?_).symm.trans (hΨ (𝟙 R) E ?_))
    · exact (congrArg (_ ≫ ·) (hγc g g').symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hge).trans hγ''))
    · rw [hid]
      exact Category.comp_id _
  have hg₂ : g ≫ g' = 𝟙 R := by
    have hh : HomotopyCategory.homMk (γ (g ≫ g')).toTruncated =
        HomotopyCategory.homMk (γ (𝟙 R)).toTruncated := by
      refine hu'.homotopic (y := r) (f := e') ((TwoCells.nonempty_compStruct_iff _ _ _).2 ?_)
        ((TwoCells.nonempty_compStruct_iff _ _ _).2 ?_)
      · exact (congrArg (_ ≫ ·) (hγc g' g).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hγ'').trans hge))
      · rw [hid]
        exact Category.comp_id _
    have h := Edge.ext (app_edge_eq_of_homMk_eq (𝟙 (opIndex (PolynomialAlgebraCat k))) hh)
    have h' := congrArg nerve.homEquiv h
    exact congrArg (fun f => (AsSmall.down.map f).unop)
      ((nerve.homEquiv_edgeMk _).symm.trans (h'.trans (nerve.homEquiv_edgeMk _)))
  refine ⟨E, rfl, IsUniversalArrow.of_compStruct hγ'.some ?_ hu'⟩
  refine (isInvertibleEdge_iff_isIso_homEquiv _).2 ?_
  show IsIso (nerve.homEquiv (nerve.edgeMk
    ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).map g'.op)))
  rw [nerve.homEquiv_edgeMk]
  have : IsIso g'.op := ⟨Quiver.Hom.op (show R ⟶ R from g), Quiver.Hom.unop_inj hg₂,
    Quiver.Hom.unop_inj hg₁⟩
  exact Functor.map_isIso _ g'.op

end DerivedGeometry

end
