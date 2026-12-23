import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFamilyEdges
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.IntegralTransform.TotalisationAdjoint

/-!
# Sections discrete at the roots are systems of modules

For a diagram of semifree algebras with flat roots the coCartesian sections of the modules along
it whose values at the roots have homology in degree zero alone are equivalent to the systems of
modules over the diagram of homology rings in degree zero, by homology in degree zero.

## Main results

* `DerivedGeometry.FlatRoots.exists_isEquivalence_baseChangeSystem`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.RelativeLocalization (nerveFiberLift)
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- Isomorphic vertices of the nerve of a category are isomorphic objects. -/
theorem nonempty_iso_of_vertexIso_nerve {C : Type (u + 1)} [SmallCategory C]
    {x y : (nerve C) _⦋0⦌} (h : (nerve C).VertexIso x y) :
    Nonempty (nerveEquiv x ≅ nerveEquiv y) := by
  obtain ⟨m⟩ := h
  let F : ((truncation 2).obj (nerve C)).HomotopyCategory ⥤ C :=
    HomotopyCategory.lift (fun v => nerveEquiv v) (fun e => nerve.homEquiv (Edge.ofTruncated e))
      (fun v => nerve.homEquiv_id v)
      (fun t => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated t))
  exact ⟨F.mapIso m⟩

/-- Isomorphic objects are isomorphic vertices of the nerve. -/
theorem vertexIso_nerve_of_iso {C : Type (u + 1)} [SmallCategory C] {x y : C} (i : x ≅ y) :
    (nerve C).VertexIso (nerveEquiv.symm x) (nerveEquiv.symm y) := by
  obtain ⟨I⟩ := isInvertibleEdge_nerve_mk₁ i.hom
  let I' : Edge.InvStruct (nerve.edgeMk i.hom) := I.ofEq rfl
  exact nonempty_hoIso_of_edge (nerve.edgeMk i.hom)
    ⟨I'.inv, I'.inv, ⟨I'.homInvId⟩, ⟨I'.invHomId⟩⟩

/-- A map of sections given by postcomposition acts on values by the map. -/
theorem coCartesianSectionsEval_fullSubcomplex_map {K X Y B T : SSet.{u}} {p : X ⟶ B}
    {q : Y ⟶ B} {g : K ⊗ T ⟶ B} {F : X ⟶ Y}
    {S : Set ((coCartesianSections p g : SSet.{u}) _⦋0⦌)}
    {S' : Set ((coCartesianSections q g : SSet.{u}) _⦋0⦌)}
    {G : (fullSubcomplex (coCartesianSections p g : SSet.{u}) S : SSet.{u}) ⟶
      (fullSubcomplex (coCartesianSections q g : SSet.{u}) S' : SSet.{u})}
    (hG : G ≫ (fullSubcomplex _ S').ι ≫ (coCartesianSections q g).ι =
      (fullSubcomplex _ S).ι ≫ (coCartesianSections p g).ι ≫ (ihom K).map F ▷ T)
    (s : (fullSubcomplex (coCartesianSections p g : SSet.{u}) S : SSet.{u}) _⦋0⦌) (v : K _⦋0⦌) :
    (coCartesianSectionsEval q g v).app _ (G.app _ s).1 =
      F.app _ ((coCartesianSectionsEval p g v).app _ s.1) := by
  have hs := ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) s
  change (G.app _ s).1.1 = ((ihom K).map F ▷ T).app _ s.1.1 at hs
  rw [coCartesianSectionsEval_app, coCartesianSectionsEval_app, hs]
  simp only [const_app_zero]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (ihom.ev_naturality K F) (op ⦋0⦌))
    ((v, (fst ((ihom K).obj X) T).app _ s.1.1) :)

/-- The map of a section is that of its value in the mapping object. -/
theorem sectionMap_eq_homVertexEquiv {P X S : SSet.{u}} {q : X ⟶ S} {g : P ⊗ Δ[0] ⟶ S}
    (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    sectionMap x = (homVertexEquiv P X).symm x.1.1 := by
  have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry (SSet.yonedaEquiv.symm x ≫
    (coCartesianSections q g).ι ≫ fst _ (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
  refine (Eq.trans ?_ h.symm).trans (congrArg (homVertexEquiv P X).symm ?_)
  · rfl
  · rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    change ((SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm 0)).1.1 = x.1.1
    rw [show stdSimplex.obj₀Equiv.symm 0 =
      (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) _⦋0⦌) from
        stdSimplex.objEquiv.injective (Subsingleton.elim _ _)]
    exact congrArg (fun z : (coCartesianSections q g : SSet.{u}) _⦋0⦌ => z.1.1)
      (SSet.yonedaEquiv.apply_symm_apply x)

/-- The category of coCartesian sections, read back by the inverse comparison. -/
theorem nerveCoCartesianSections_app_inv {K X C : Type (u + 1)} [SmallCategory K] [SmallCategory X]
    [SmallCategory C] (p : X ⥤ C) (D : K ⥤ C)
    (x : (coCartesianSections (nerveMap p) (fst (nerve K) (Δ[0] : SSet.{u + 1}) ≫ nerveMap D) :
      SSet.{u + 1}) _⦋0⦌) :
    (nerveCoCartesianSections p D).app (op ⦋0⦌)
      (nerveEquiv.symm (nerveEquiv ((inv (nerveCoCartesianSections p D)).app (op ⦋0⦌) x))) = x := by
  generalize hy : (inv (nerveCoCartesianSections p D)).app (op ⦋0⦌) x = y
  refine (congrArg ((nerveCoCartesianSections p D).app (op ⦋0⦌))
    (nerveEquiv.symm_apply_apply y)).trans ?_
  rw [← hy, ← NatTrans.comp_app_apply, IsIso.inv_hom_id]
  rfl

end InfinityCat

namespace DerivedGeometry

open MappingFamily (family toBase toFamily)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type (u + 1)} [SmallCategory I]
  {g : nerve I ⟶ DGAlgebra k} {r : I ⥤ CommAlgCat.{u} k} {Roots : Set I}
  {Θ : (family (singleModulesProj k) g : SSet.{u + 1}) ⟶ nerve (IndexedModule r)}

omit [Algebra ℚ k] in
/-- The index of a module over an index. -/
theorem index_eq_of_mem_fibre {a : I}
    (x : (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1}) _⦋0⦌) :
    DiagramRings.index g x.1 = a :=
  congrArg nerveEquiv ((vertex_mem_fibre_iff _ _ _).1 x.2)

namespace FlatRoots

variable (hR : FlatRoots g Roots) (D : DiagramRings g r)
  (hΘ : Θ ≫ nerveMap (IndexedModule.proj r) = toBase (singleModulesProj k) g)
  (hobj : ∀ x, Θ.app _ x = nerveEquiv.symm (D.homologyObj x))
  (hedge : ∀ {x y : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌} (e : Edge x y),
    Θ.app _ e.edge = ComposableArrows.mk₁ (D.homologyHom e))

include hR hobj in
/-- The homology of a root module is a base change from a root. -/
theorem app_mem_rootIndexedModules (x : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌)
    (hx : x ∈ rootModules g Roots) : Θ.app _ x ∈ rootIndexedModules r Roots := by
  obtain ⟨y, hy, -, e, he⟩ := hx
  rw [hobj]
  exact ⟨D.homologyObj y, D.homologyHom e, hy, hR.isBaseChange_homologyHom_of_root D e hy he⟩

include hR hΘ hobj hedge in
/-- A discrete module whose homology is a base change from a root is a root module. -/
theorem mem_rootModules_of_app_mem {a : I}
    (x : (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1}) _⦋0⦌)
    (hd : IsDiscreteModule x.1) (hx : Θ.app _ x.1 ∈ rootIndexedModules r Roots) :
    x.1 ∈ rootModules g Roots := by
  have hq := isCoCartesianFibration_familyToBase g
  have := hq.1
  have : Quasicategory (family (singleModulesProj k) g : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (toBase (singleModulesProj k) g)
  rw [hobj] at hx
  obtain ⟨N, f₀, hN, hf₀⟩ := hx
  let f : N ⟶ D.homologyObj x.1 := f₀
  -- a discrete module at the root with the homology `N`
  have hT₀ := D.isEquivalence_fibreMap hΘ hedge N.base
  have := isEquivalence_hoFunctor_map hT₀
  let z := (nerveFiberLift (IndexedModule.proj r) N.base).app (op ⦋0⦌)
    ((nerveEquiv (C := (IndexedModule.proj r).Fiber N.base)).symm ⟨N, rfl⟩)
  let H₀ : Set ((fibre (toBase (singleModulesProj k) g) (indexVertex N.base) :
      SSet.{u + 1}) _⦋0⦌) := {w | IsDiscreteModule w.1}
  obtain ⟨⟨⟨y⟩⟩, ⟨m⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (hoFunctor.map ((InfinityCat.fullSubcomplex _ H₀).ι ≫
      fibreMap Θ hΘ (indexVertex N.base))).toFunctor) (HomotopyCategory.mk z)
  have hyd : IsDiscreteModule y.1.1 := (vertex_mem_fullSubcomplex_iff (P := H₀) _).1 y.2
  have hy : DiagramRings.index g y.1.1 ∈ Roots := (index_eq_of_mem_fibre y.1).symm ▸ hN
  obtain ⟨i₀⟩ : Nonempty (nerveEquiv (Θ.app _ y.1.1) ≅ N) :=
    nonempty_iso_of_vertexIso_nerve (nonempty_hoIso_map
      (fibre (nerveMap (IndexedModule.proj r)) (indexVertex N.base)).ι ⟨m⟩)
  let i : D.homologyObj y.1.1 ≅ N := eqToIso (congrArg nerveEquiv (hobj y.1.1)).symm ≪≫ i₀
  let f₂ := i.hom ≫ f
  have hf₂ : IndexedModule.IsBaseChange f₂ := (IndexedModule.isBaseChange_of_iso i).comp hf₀
  -- its push forward
  obtain ⟨e₀, he₁, he₀, hec⟩ := hq.2 y.1.1 (ComposableArrows.mk₁ f₂.base)
    (ComposableArrows.ext₀ rfl)
  let x' := (family (singleModulesProj k) g : SSet.{u + 1}).δ 0 e₀
  let e : Edge y.1.1 x' := Edge.mk e₀ he₁ rfl
  have hx'm : x' ∈ rootModules g Roots := ⟨y.1.1, hy, hyd, e, hec⟩
  have hx'a : x' ∈ (fibre (toBase (singleModulesProj k) g) (indexVertex a)).obj (op ⦋0⦌) := by
    refine (vertex_mem_fibre_iff _ _ _).2 ((δ_naturality_apply _ _ _).trans ?_)
    rw [he₀]
    exact ComposableArrows.ext₀ (index_eq_of_mem_fibre x)
  let x'' : (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x', hx'a⟩
  have hbase : DiagramRings.index g x' = DiagramRings.index g x.1 :=
    (index_eq_of_mem_fibre x'').trans (index_eq_of_mem_fibre x).symm
  have hb : (D.homologyHom e).base ≫ eqToHom hbase = f₂.base := by
    have h : Arrow.mk (D.homologyHom e).base = Arrow.mk f₂.base :=
      ComposableArrows.arrowEquiv.symm.injective
        (((nerve.mk₁_homEquiv_apply (C := I) (e.map (toBase (singleModulesProj k) g))).trans
          (ComposableArrows.mk₁_hom _)).trans he₀)
    obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
    rw [h']
    simp
  obtain ⟨j, hj, -⟩ := IndexedModule.exists_iso_of_isBaseChange
    (hR.isBaseChange_homologyHom_of_root D e hy hec) hf₂ hbase hb
  -- it is isomorphic to the given module
  have hj' : j.inv.base = eqToHom hbase.symm := by
    have h := congrArg (fun q : D.homologyObj x' ⟶ D.homologyObj x' => q.base) j.hom_inv_id
    change j.hom.base ≫ j.inv.base = 𝟙 _ at h
    rw [hj, eqToHom_comp_iff] at h
    rw [h, Category.comp_id]
  let p' : (IndexedModule.proj r).Fiber a := ⟨D.homologyObj x', index_eq_of_mem_fibre x''⟩
  let p : (IndexedModule.proj r).Fiber a := ⟨D.homologyObj x.1, index_eq_of_mem_fibre x⟩
  have key : ∀ {b c : I} (h : b = c) (hb : b = a) (hc : c = a) (v : b ⟶ c), v = eqToHom h →
      eqToHom hb.symm ≫ v ≫ eqToHom hc = 𝟙 a := by
    rintro b c rfl rfl hc v rfl
    simp
  have hl : (IndexedModule.proj r).IsHomLift (𝟙 a) j.hom :=
    IsHomLift.of_fac _ _ _ (index_eq_of_mem_fibre x'') (index_eq_of_mem_fibre x)
      (key hbase (index_eq_of_mem_fibre x'') (index_eq_of_mem_fibre x) j.hom.base hj).symm
  have hl' : (IndexedModule.proj r).IsHomLift (𝟙 a) j.inv :=
    IsHomLift.of_fac _ _ _ (index_eq_of_mem_fibre x) (index_eq_of_mem_fibre x'')
      (key hbase.symm (index_eq_of_mem_fibre x) (index_eq_of_mem_fibre x'') j.inv.base
        hj').symm
  let jF : p' ≅ p :=
    ⟨⟨j.hom, hl⟩, ⟨j.inv, hl'⟩, Subtype.ext j.hom_inv_id, Subtype.ext j.inv_hom_id⟩
  have hT := D.isEquivalence_fibreMap hΘ hedge a
  let T := (InfinityCat.fullSubcomplex
      (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1})
      {w | IsDiscreteModule w.1}).ι ≫ fibreMap Θ hΘ (indexVertex a)
  let X₁ : (InfinityCat.fullSubcomplex
      (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1})
      {w | IsDiscreteModule w.1} : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x'', (vertex_mem_fullSubcomplex_iff _).2 (hR.isDiscreteModule_of_mem hx'm)⟩
  let X₂ : (InfinityCat.fullSubcomplex
      (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1})
      {w | IsDiscreteModule w.1} : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hd⟩
  have hB : (fibre (nerveMap (IndexedModule.proj r)) (indexVertex a) : SSet.{u + 1}).VertexIso
      (T.app _ X₁) (T.app _ X₂) := by
    rw [show T.app _ X₁ = (nerveFiberLift (IndexedModule.proj r) a).app (op ⦋0⦌)
          (nerveEquiv.symm p') from Subtype.ext ((hobj x').trans (ComposableArrows.ext₀ rfl)),
      show T.app _ X₂ = (nerveFiberLift (IndexedModule.proj r) a).app (op ⦋0⦌)
          (nerveEquiv.symm p) from Subtype.ext ((hobj x.1).trans (ComposableArrows.ext₀ rfl))]
    exact nonempty_hoIso_map _ (vertexIso_nerve_of_iso jF)
  have := isEquivalence_hoFunctor_map hT
  obtain ⟨jB⟩ := hB
  let jH := (hoFunctor.map T).toFunctor.preimageIso (X := (hoFunctor.obj.equiv _).symm X₁)
    (Y := (hoFunctor.obj.equiv _).symm X₂) jB
  obtain ⟨jX⟩ := nonempty_hoIso_map (fibre (toBase (singleModulesProj k) g) (indexVertex a)).ι
    (nonempty_hoIso_map (InfinityCat.fullSubcomplex _ _).ι ⟨jH⟩)
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq
    (E := (family (singleModulesProj k) g : SSet.{u + 1})) (x := x') (y := x.1) jX.hom
  have hinv : (family (singleModulesProj k) g : SSet.{u + 1}).IsInvertibleEdge ε.edge := by
    rw [isInvertibleEdge_iff_isIso_homMk, hε]
    exact ⟨jX.inv, jX.hom_inv_id, jX.inv_hom_id⟩
  exact mem_rootModules ε hx'm (isCoCartesianEdge_of_invStruct _ hinv)

include hR D hobj hedge in
/-- On each fibre homology is an equivalence between the root modules and their homology. -/
theorem isEquivalenceBetween_fibreMap (a : I) :
    IsEquivalenceBetween (fibreMap Θ hΘ (indexVertex a))
      {x | x.1 ∈ rootModules g Roots} {y | y.1 ∈ rootIndexedModules r Roots} := by
  have hT := D.isEquivalence_fibreMap hΘ hedge a
  let H : Set ((fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1}) _⦋0⦌) :=
    {w | IsDiscreteModule w.1}
  obtain ⟨F', hF', hF'e⟩ := exists_isEquivalence_restrict_of_iff hT
    (P := {x | x.1.1 ∈ rootModules g Roots}) (Q := {y | y.1 ∈ rootIndexedModules r Roots})
    (fun x => ⟨fun hx => hR.app_mem_rootIndexedModules D hobj _ hx, fun hx =>
      hR.mem_rootModules_of_app_mem D hΘ hobj hedge x.1
        ((vertex_mem_fullSubcomplex_iff _).1 x.2) hx⟩)
    (fun b b' hb hbQ => by
      obtain ⟨N, f, hN, hf⟩ := hbQ
      obtain ⟨i⟩ := nonempty_iso_of_vertexIso_nerve (nonempty_hoIso_map
        (fibre (nerveMap (IndexedModule.proj r)) (indexVertex a)).ι hb)
      exact ⟨N, f ≫ i.hom, hN, hf.comp (IndexedModule.isBaseChange_of_iso i)⟩)
  let P₀ : Set ((fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1}) _⦋0⦌) :=
    {x | x.1 ∈ rootModules g Roots}
  let P₁ : Set ((InfinityCat.fullSubcomplex _ H : SSet.{u + 1}) _⦋0⦌) :=
    {x | x.1.1 ∈ rootModules g Roots}
  let J₀ : (InfinityCat.fullSubcomplex _ P₀ : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex _ H : SSet.{u + 1}) :=
    Subcomplex.lift (InfinityCat.fullSubcomplex _ P₀).ι (range_le_fullSubcomplex _ fun x =>
      hR.isDiscreteModule_of_mem ((vertex_mem_fullSubcomplex_iff (P := P₀) _).1 x.2))
  let J : (InfinityCat.fullSubcomplex _ P₀ : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex _ P₁ : SSet.{u + 1}) :=
    Subcomplex.lift J₀ (range_le_fullSubcomplex _ fun x =>
      (vertex_mem_fullSubcomplex_iff (P := P₀) _).1 x.2)
  have : IsIso J :=
    ⟨Subcomplex.lift ((InfinityCat.fullSubcomplex _ P₁).ι ≫ (InfinityCat.fullSubcomplex _ H).ι)
      (range_le_fullSubcomplex _ fun x => (vertex_mem_fullSubcomplex_iff (P := P₁) _).1 x.2),
      rfl, rfl⟩
  obtain ⟨h₁, h₂, -⟩ := id hF'e
  have : Quasicategory (InfinityCat.fullSubcomplex _ P₀ : SSet.{u + 1}) :=
    quasicategory_of_iso (asIso J).symm
  refine ⟨J ≫ F', ?_, (isEquivalence_of_isIso_map J).comp hF'e⟩
  rw [Category.assoc, hF']
  rfl

omit [Algebra ℚ k] in
/-- Every coCartesian section of the indexed modules consists of base changes from roots. -/
theorem sectionsWithValues_rootIndexedModules (hR : FlatRoots g Roots)
    (s : (coCartesianSections (nerveMap (IndexedModule.proj r))
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1}) _⦋0⦌) :
    s ∈ sectionsWithValues (nerveMap (IndexedModule.proj r))
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) (rootIndexedModules r Roots) := by
  intro v
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨S, rfl⟩ := (bijective_nerveCoCartesianSections_app
    (IndexedModule.proj r) (𝟭 I) 0).2 s
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective S
  rw [nerveCoCartesianSections_eval]
  obtain ⟨a₀, ha₀, ⟨θ⟩⟩ := hR.exists_arrow a
  refine ⟨S.obj.toFunctor.obj a₀, S.obj.toFunctor.map θ, ?_,
    (IndexedModule.isCoCartesianEdge_iff _).1 (S.property θ)⟩
  exact Set.mem_of_eq_of_mem (Functor.congr_obj S.obj.comp_eq a₀) ha₀

include hR D in
/-- **Sections discrete at the roots are the systems of modules, by homology in degree zero.** -/
theorem exists_isEquivalence_baseChangeSystem :
    ∃ e : (InfinityCat.fullSubcomplex
        (coCartesianSections (toBase (singleModulesProj k) g)
          (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1})
        {s | ∀ a ∈ Roots, IsDiscreteModule ((coCartesianSectionsEval
          (toBase (singleModulesProj k) g) _ (indexVertex a)).app _ s)} : SSet.{u + 1}) ⟶
        nerve (BaseChangeSystem r),
      InfinityCat.IsEquivalence e ∧
      ∀ s, ∃ i : ∀ a, ((IndexedModule.ofSystem r).obj
            (nerveEquiv (e.app (op ⦋0⦌) s))).obj.toFunctor.obj a ≅
          D.homologyObj ((sectionMap s.1).app _ (indexVertex a)),
        ∀ {a b : I} (θ : a ⟶ b),
          ((IndexedModule.ofSystem r).obj (nerveEquiv (e.app (op ⦋0⦌) s))).obj.toFunctor.map θ ≫
              (i b).hom =
            (i a).hom ≫ D.homologyHom ((nerve.edgeMk θ).map (sectionMap s.1)) := by
  obtain ⟨Θ, hΘ, hobj, hedge⟩ := D.exists_homologyMap
  let g₁ := fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)
  let P := rootModules g Roots
  have hq₁ := isCoCartesianFibration_familyToBase g
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point.{u + 1}
  have hfib : ∀ {p : (family (singleModulesProj k) g : SSet.{u + 1}) ⟶ nerve I}
      (h : Θ ≫ nerveMap (IndexedModule.proj r) = p), p = toBase (singleModulesProj k) g → ∀ s,
        IsEquivalenceBetween (fibreMap Θ h s)
          {x | x.1 ∈ P} {y | y.1 ∈ rootIndexedModules r Roots} := by
    rintro p h rfl s
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective s
    exact hR.isEquivalenceBetween_fibreMap D h hobj hedge a
  have hmem : ∀ e, IsCoCartesianEdge (toBase (singleModulesProj k) g) e →
      (family (singleModulesProj k) g : SSet.{u + 1}).δ 1 e ∈ P →
      (family (singleModulesProj k) g : SSet.{u + 1}).δ 0 e ∈ P := fun e he hP =>
    mem_rootModules (Edge.mk' e) hP he
  obtain ⟨G, hG, hGe⟩ := exists_isEquivalence_sectionsWithValues (g := g₁)
    (IndexedModule.isCoCartesianFibration_proj r) (hΘ.symm ▸ hq₁)
    (P := P) (Q := rootIndexedModules r Roots)
    (fun e he hP => by
      rw [hΘ] at he
      rw [show Θ.app _ e = _ from hedge (Edge.mk' e)]
      exact (IndexedModule.isCoCartesianEdge_iff _).2
        (hR.isBaseChange_homologyHom D (Edge.mk' e) hP he))
    (fun e he hP => hmem e (hΘ ▸ he) hP) (isPushforwardClosed_rootIndexedModules r Roots)
    (hfib rfl hΘ)
  -- values in root modules are values discrete at the roots
  have hset : ∀ {p : (family (singleModulesProj k) g : SSet.{u + 1}) ⟶ nerve I},
      p = toBase (singleModulesProj k) g →
      sectionsWithValues p g₁ P = {s | ∀ a ∈ Roots, IsDiscreteModule
        ((coCartesianSectionsEval p g₁ (indexVertex a)).app _ s)} := by
    rintro p rfl
    refine Set.ext fun s => ⟨fun h a _ => hR.isDiscreteModule_of_mem (h _), fun h v => ?_⟩
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨a₀, ha₀, ⟨θ⟩⟩ := hR.exists_arrow a
    let e : Edge (X := (family (singleModulesProj k) g : SSet.{u + 1}))
        ((sectionMap s).app _ (indexVertex a₀)) ((sectionMap s).app _ (indexVertex a)) :=
      (nerve.edgeMk θ).map (sectionMap s)
    have he : IsCoCartesianEdge (toBase (singleModulesProj k) g) e.edge :=
      isCoCartesianEdge_sectionMap s _
    refine Set.mem_of_eq_of_mem (sectionMap_app_zero s (indexVertex a)).symm ?_
    refine ⟨_, ?_, (sectionMap_app_zero s (indexVertex a₀)).symm ▸ h a₀ ha₀, e, he⟩
    have hb := ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionMap_comp (M := nerveMap (𝟭 I)) rfl s) (op ⦋0⦌)) (indexVertex a₀)
    exact Set.mem_of_eq_of_mem (congrArg nerveEquiv hb) ha₀
  -- the sections of the indexed modules
  let Ssec := SectionCat.isCoCartesian (IndexedModule.proj r) (𝟭 I)
  have hall : InfinityCat.fullSubcomplex (coCartesianSections (nerveMap (IndexedModule.proj r)) g₁ :
      SSet.{u + 1}) (sectionsWithValues _ g₁ (rootIndexedModules r Roots)) = ⊤ := by
    ext d x
    exact iff_of_true (fun φ => sectionsWithValues_rootIndexedModules hR _) trivial
  have := IndexedModule.isEquivalence_ofSystem (r := r)
  let E := (IndexedModule.ofSystem r).asEquivalence.symm
  let toSys : (InfinityCat.fullSubcomplex
      (coCartesianSections (nerveMap (IndexedModule.proj r)) g₁ : SSet.{u + 1})
      (sectionsWithValues _ g₁ (rootIndexedModules r Roots)) : SSet.{u + 1}) ⟶
        nerve (BaseChangeSystem r) :=
    (InfinityCat.fullSubcomplex _ _).ι ≫ inv (nerveCoCartesianSections _ _) ≫ nerveMap E.functor
  have : IsIso (InfinityCat.fullSubcomplex
      (coCartesianSections (nerveMap (IndexedModule.proj r)) g₁ : SSet.{u + 1})
      (sectionsWithValues _ g₁ (rootIndexedModules r Roots))).ι := by
    rw [hall]
    infer_instance
  have hq₂ : Quasicategory (coCartesianSections (nerveMap (IndexedModule.proj r)) g₁ :
      SSet.{u + 1}) :=
    quasicategory_of_iso (asIso (nerveCoCartesianSections (IndexedModule.proj r) (𝟭 I)))
  obtain ⟨hG₁, hG₂, -⟩ := id hGe
  have htoSys : InfinityCat.IsEquivalence toSys :=
    (isEquivalence_of_isIso_map _).comp
      ((isEquivalence_of_isIso_map _).comp (CoherentNerve.isEquivalence_nerveMap E))
  suffices ∀ {p : (family (singleModulesProj k) g : SSet.{u + 1}) ⟶ nerve I},
      Θ ≫ nerveMap (IndexedModule.proj r) = p → p = toBase (singleModulesProj k) g →
      ∃ e : (InfinityCat.fullSubcomplex (coCartesianSections p g₁ : SSet.{u + 1})
          (sectionsWithValues p g₁ P) : SSet.{u + 1}) ⟶ nerve (BaseChangeSystem r),
        InfinityCat.IsEquivalence e ∧
        ∀ s, ∃ i : ∀ a, ((IndexedModule.ofSystem r).obj
              (nerveEquiv (e.app (op ⦋0⦌) s))).obj.toFunctor.obj a ≅
            D.homologyObj ((sectionMap s.1).app _ (indexVertex a)),
          ∀ {a b : I} (θ : a ⟶ b),
            ((IndexedModule.ofSystem r).obj (nerveEquiv (e.app (op ⦋0⦌) s))).obj.toFunctor.map θ ≫
                (i b).hom =
              (i a).hom ≫ D.homologyHom ((nerve.edgeMk θ).map (sectionMap s.1)) by
    have := this hΘ rfl
    rwa [hset rfl] at this
  rintro p rfl -
  refine ⟨G ≫ toSys, hGe.comp htoSys, fun s => ?_⟩
  let s' := G.app _ s
  let S := nerveEquiv ((inv (nerveCoCartesianSections (IndexedModule.proj r) (𝟭 I))).app _ s'.1)
  have h₁ : (nerveCoCartesianSections (IndexedModule.proj r) (𝟭 I)).app (op ⦋0⦌)
      (nerveEquiv.symm S) = s'.1 :=
    nerveCoCartesianSections_app_inv (IndexedModule.proj r) (𝟭 I) s'.1
  have hs : s'.1.1.1 = ((ihom (nerve I)).map Θ).app _ s.1.1.1 :=
    congrArg Prod.fst (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) s :)
  -- the section followed by homology is the functor of the system
  have hw : sectionMap s.1 ≫ Θ = nerveMap S.obj.toFunctor := by
    rw [sectionMap_eq_homVertexEquiv, ← homVertexEquiv_symm_map_app, ← hs, ← h₁]
    exact homVertexEquiv_nerveSectionsFamily (IndexedModule.proj r) (𝟭 I) S
  have hvert : ∀ a, S.obj.toFunctor.obj a =
      D.homologyObj ((sectionMap s.1).app _ (indexVertex a)) := fun a =>
    nerveEquiv.symm.injective (Eq.trans (b := (nerveMap S.obj.toFunctor).app _ (indexVertex a))
      (ComposableArrows.ext₀ rfl)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hw (op ⦋0⦌))
        (indexVertex a)).symm.trans (hobj _)))
  let i : (IndexedModule.ofSystem r).obj (E.functor.obj S) ≅ S := E.unitIso.symm.app S
  refine ⟨fun a => ⟨i.hom.hom.app.app a, i.inv.hom.app.app a,
      congrArg (fun q => q.hom.app.app a) i.hom_inv_id,
      congrArg (fun q => q.hom.app.app a) i.inv_hom_id⟩ ≪≫ eqToIso (hvert a), fun {a b} θ => ?_⟩
  have hedge' : Arrow.mk (D.homologyHom ((nerve.edgeMk θ).map (sectionMap s.1))) =
      Arrow.mk (S.obj.toFunctor.map θ) :=
    ComposableArrows.arrowEquiv.symm.injective (((hedge _).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hw (op ⦋1⦌))
        (ComposableArrows.mk₁ θ))).trans (nerveMap_app_mk₁ _ θ))
  have key : ∀ {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : IndexedModule r} {f : X₀ ⟶ X₁} {φ : Y₀ ⟶ Y₁} {ψ : Z₀ ⟶ Z₁}
      {i₀ : X₀ ⟶ Y₀} {i₁ : X₁ ⟶ Y₁} (h₀ : Y₀ = Z₀) (h₁ : Y₁ = Z₁), f ≫ i₁ = i₀ ≫ φ →
      Arrow.mk ψ = Arrow.mk φ → f ≫ i₁ ≫ eqToHom h₁ = (i₀ ≫ eqToHom h₀) ≫ ψ := by
    rintro _ _ _ _ _ _ f φ ψ i₀ i₁ rfl rfl hsq h
    obtain rfl := Arrow.mk_injective _ _ h
    simpa using hsq
  exact key (hvert a) (hvert b) (i.hom.hom.app.naturality θ) hedge'

end FlatRoots

end DerivedGeometry
