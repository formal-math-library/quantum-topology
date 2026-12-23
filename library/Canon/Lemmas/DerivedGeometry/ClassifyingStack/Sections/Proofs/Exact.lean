import Canon.Bridge.Proofs.DerivedGeometry.ModuleExactSquares
import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsStable
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Evaluation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Values
import Canon.Lemmas.InfinityCat.NerveStrictSquare
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject

/-!
# Short exact sequences of complexes of representations as sections

When the modules over each semifree algebra are presentable, the sections over the trivial torsors
form a stable infinity-category, complexes with zero carrier give zero objects, and a commutative
square of complexes given by a degreewise short exact sequence gives a pullback and pushout square
of sections: all three are tested at the trivial torsors.

## Main results

* `DerivedGeometry.TrivialTorsors.isStableCategory_sections`;
* `DerivedGeometry.ComoduleTuple.isZeroVertex_toSectionsUnderlying`;
* `DerivedGeometry.ComoduleTuple.isPushoutSquare_toSectionsUnderlying`,
  `isPullbackSquare_toSectionsUnderlying`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry.Koszul DerivedGeometry.ComoduleComplex

attribute [local instance 2000] Preorder.smallCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

section Transport

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {v : (DGAlgebra k) _⦋0⦌}

omit [CharZero k] in
/-- A square of modules over an algebra equal to `R` is the transport of the square of the
coherent nerve with the same image in the family. -/
theorem isPushoutSquare_of_moduleNerve (hv : v = algebraVertex R)
    (w : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying (modProj v) : SSet.{u + 1}))
    (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ SimplicialNerve (semifreeModules R).Obj)
    (hwz : w ≫ (underlying (modProj v)).ι ≫ (Mod v).ι = z ≫ moduleNerveMap R)
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) := by
  subst hv
  have := quasicategory_semifreeModulesNerve R
  have := quasicategory_moduleCategory R
  obtain rfl : w = z ≫ (moduleNerveIso R).hom := by
    rw [← cancel_mono (underlying (modProj (algebraVertex R))).ι,
      ← cancel_mono (Mod (algebraVertex R)).ι, Category.assoc, hwz, Category.assoc, Category.assoc]
    exact (congrArg (z ≫ ·) (toModuleCategory_incl R)).symm
  exact (isPushoutSquare_comp_iso_iff z (moduleNerveIso R).hom).2 hz

omit [CharZero k] in
/-- A vertex of the modules over an algebra equal to `R` is zero when the vertex of the coherent
nerve with the same image in the family is zero. -/
theorem isZeroVertex_of_moduleNerve (hv : v = algebraVertex R)
    (w : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌)
    (z : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌)
    (hwz : w.1.1 = (moduleNerveMap R).app _ z)
    (hz : IsZeroVertex (SimplicialNerve (semifreeModules R).Obj) z) :
    IsZeroVertex (underlying (modProj v) : SSet.{u + 1}) w := by
  subst hv
  obtain rfl : w = (moduleNerveIso R).hom.app _ z := Subtype.ext (Subtype.ext hwz)
  exact isZeroVertex_app_iso (moduleNerveIso R) hz

end Transport

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

namespace TrivialTorsors

/-- The algebra of a trivial torsor. -/
theorem resolutionsMap_app_vertex (a : TrivialTorsors k H) :
    (resolutionsMap k H).app (op ⦋0⦌) (nerveEquiv.symm a) =
      algebraVertex ((resolutions k H).obj a) :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

variable (k H) in
/-- **The sections over the trivial torsors form a stable infinity-category.** -/
theorem isStableCategory_sections
    (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h) :
    IsStableCategory (underlying (sectionsProj k H) : SSet.{u + 1}) :=
  isStableCategory_moduleSectionsUnderlying (resolutionsMap k H) hpres

end TrivialTorsors

namespace ComoduleTuple

open TrivialTorsors

variable (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
  ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)

/-- The extension of scalars of a complex with zero carrier is zero. -/
theorem valueProj_eq_zero (a : TrivialTorsors k H) {M : ComoduleComplex k H}
    (hM : ∀ x : M.toComod.carrier, x = 0) (x : (valueModule a M).toDGModule.carrier) :
    (valueProj a M).toLinearMap x = 0 :=
  Finsupp.ext fun i : Σ n, M.IndexIn n => absurd (hM _) (M.adaptedBasis.ne_zero i)

/-- The semifree module of a complex with zero carrier is acyclic. -/
theorem valueModule_cycles_le (a : TrivialTorsors k H) {M : ComoduleComplex k H}
    (hM : ∀ x : M.toComod.carrier, x = 0) (n : ℤ) :
    (valueModule a M).toDGModule.cycles n ≤ (valueModule a M).toDGModule.boundaries n := by
  intro x hx
  refine ((quasiIsomorphisms_valueProj a M) n).2 x hx ?_
  rw [valueProj_eq_zero a hM x]
  exact zero_mem _

include hpres in
/-- **A complex with zero carrier gives a zero object of the sections.** -/
theorem isZeroVertex_toSectionsUnderlying {M : ComoduleComplex k H}
    (hM : ∀ x : M.toComod.carrier, x = 0) :
    IsZeroVertex (underlying (sectionsProj k H) : SSet.{u + 1})
      ((toSectionsUnderlying k H).app _ (nerveEquiv.symm (point M))) := by
  refine isZeroVertex_of_moduleSectionsEval (resolutionsMap k H) hpres _ fun b => ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective b
  let X : (semifreeModules (valueAlgebra a)).Obj := valueModule a M
  have hX : IsZeroVertex (SimplicialNerve (semifreeModules (valueAlgebra a)).Obj)
      (CoherentNerve.objectVertex X) :=
    cast (congrArg (IsZeroVertex (SimplicialNerve (semifreeModules (valueAlgebra a)).Obj))
      (eq_vertexOf_semifreeModules (valueAlgebra a) (CoherentNerve.objectVertex X)).symm)
      (isZeroVertex_of_acyclic (valueModule_cycles_le a hM))
  refine isZeroVertex_of_moduleNerve (R := valueAlgebra a) (resolutionsMap_app_vertex a) _
    (CoherentNerve.objectVertex X) ?_ hX
  let y : (nerve (ComoduleTuple k H)) _⦋0⦌ :=
    (nerveEquiv.symm (point M)) ⋙ Functor.Fiber.fiberInclusion
  refine Eq.trans (b := (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌)
    (Functor.prod' (nerveEquiv.symm a) y ⋙ resolvedBaseChange k H ⋙ tupleConstantForms k)) ?_ ?_
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (toSectionsUnderlying_eval k H (nerveEquiv.symm a)) (op ⦋0⦌)) (nerveEquiv.symm (point M))
    simp only [NatTrans.comp_app] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · rfl
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl (valueAlgebra a))) (op ⦋0⦌))
        (nerveEquiv.symm X)).symm
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)

/-- The square of sections given by a commutative square of complexes. -/
abbrev sectionsSquare {X Y W Z : Point k H} {i : X ⟶ Y} {w : X ⟶ W} {p : Y ⟶ Z} {q : W ⟶ Z}
    (hsq : i ≫ p = w ≫ q) :
    ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶
      (underlying (sectionsProj k H) : SSet.{u + 1}) :=
  CoherentNerve.squareNerveMap (CoherentNerve.squareOf hsq) ≫ toSectionsUnderlying k H

section Square

variable {M N W P : ComoduleComplex k H} {i : point M ⟶ point N} {w : point M ⟶ point W}
  {p : point N ⟶ point P} {q : point W ⟶ point P} (hsq : i ≫ p = w ≫ q)
  (hW : ∀ x : W.toComod.carrier, x = 0) {f : M.toDGModule ⟶ N.toDGModule}
  {g : N.toDGModule ⟶ P.toDGModule}
  (hi : ∀ x, (i.1.1.maps (0 : Fin 1)).toFun x = f.toLinearMap (x (0 : Fin 1)).val)
  (hp : ∀ x, (p.1.1.maps (0 : Fin 1)).toFun x = g.toLinearMap (x (0 : Fin 1)).val)
  (hf : Function.Injective f.toLinearMap) (hfg : f ≫ g = 0)
  (hg : ∀ n, ∀ z ∈ P.toDGModule.deg n, ∃ y ∈ N.toDGModule.deg n, g.toLinearMap y = z)
  (hex : ∀ n, ∀ y ∈ N.toDGModule.deg n, g.toLinearMap y = 0 →
    ∃ x ∈ M.toDGModule.deg n, f.toLinearMap x = y)

include hpres hW hi hp hf hfg hg hex

/-- **A short exact sequence of complexes gives a pushout square of sections.** -/
theorem isPushoutSquare_toSectionsUnderlying :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (sectionsSquare hsq))
      ((unitSquareTriangle 1 0).map (sectionsSquare hsq)) := by
  refine (isPushoutSquare_moduleSections_iff (resolutionsMap k H) hpres (sectionsSquare hsq)).2
    fun b => ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨fw, hfw⟩ := exists_pointMap w
  obtain ⟨fq, hfq⟩ := exists_pointMap q
  obtain ⟨g₁, e₁, hg₁⟩ := exists_valueMap a i hi
  obtain ⟨g₂, e₂, hg₂⟩ := exists_valueMap a w hfw
  obtain ⟨g₃, e₃, hg₃⟩ := exists_valueMap a p hp
  obtain ⟨g₄, e₄, hg₄⟩ := exists_valueMap a q hfq
  let F : Point k H ⥤ TrivialTorsors k H × ComoduleTuple k H :=
    Functor.prod' ((Functor.const _).obj a) Functor.Fiber.fiberInclusion
  have hF : ∀ {X Y : Point k H} (φ : X ⟶ Y),
      (resolvedBaseChange k H).map (F.map φ) =
        (resolvedBaseChange k H).map (Prod.mkHom (𝟙 a) φ.1) := fun _ => rfl
  have hsq₀ : g₁ ≫ g₃ = g₂ ≫ g₄ := by
    refine SemifreeTuples.oneHom_injective ?_
    rw [← SemifreeTuples.oneHom_comp, ← SemifreeTuples.oneHom_comp, ← e₁, ← e₂, ← e₃, ← e₄,
      ← hF, ← hF, ← hF, ← hF]
    exact ((F ⋙ resolvedBaseChange k H).map_comp i p).symm.trans
      ((congrArg _ hsq).trans ((F ⋙ resolvedBaseChange k H).map_comp w q))
  let X₀ : (semifreeModules (valueAlgebra a)).Obj := valueModule a M
  let Y₀ : (semifreeModules (valueAlgebra a)).Obj := valueModule a N
  let W₀ : (semifreeModules (valueAlgebra a)).Obj := valueModule a W
  let V₀ : (semifreeModules (valueAlgebra a)).Obj := valueModule a P
  have hsq' : moduleHom (M := X₀) (N := Y₀) g₁ ≫ moduleHom (M := Y₀) (N := V₀) g₃ =
      moduleHom (M := X₀) (N := W₀) g₂ ≫ moduleHom (M := W₀) (N := V₀) g₄ :=
    (moduleHom_comp _ _).symm.trans ((congrArg moduleHom hsq₀).trans (moduleHom_comp _ _))
  refine isPushoutSquare_of_moduleNerve (R := valueAlgebra a) (resolutionsMap_app_vertex a) _
    (CoherentNerve.strictSquare (CoherentNerve.squareOf hsq')) ?_ ?_
  · let U : Fin 2 × Fin 2 ⥤ (moduleTuples k).Obj :=
      CoherentNerve.squareOf hsq ⋙ F ⋙ resolvedBaseChange k H ⋙ tupleConstantForms k
    let V : Fin 2 × Fin 2 ⥤ (moduleTuples k).Obj :=
      CoherentNerve.squareOf hsq' ⋙ CoherentNerve.underlying (semifreeModulesIncl (valueAlgebra a))
    have hobj : ∀ c, U.obj c = V.obj c := by
      rintro ⟨l, m⟩
      fin_cases l <;> fin_cases m <;> rfl
    have hUV : U = V := by
      refine CoherentNerve.functor_ext_square hobj (fun h => ?_) (fun h => ?_) (fun h => ?_)
        fun h => ?_
      all_goals simp only [U, V, Functor.comp_map]
      · erw [CoherentNerve.squareOf_first hsq h, CoherentNerve.squareOf_first hsq' h,
          underlying_semifreeModulesIncl_moduleHom, hF, e₁]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · erw [CoherentNerve.squareOf_second hsq h, CoherentNerve.squareOf_second hsq' h,
          underlying_semifreeModulesIncl_moduleHom, hF, e₂]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · erw [CoherentNerve.squareOf_third hsq h, CoherentNerve.squareOf_third hsq' h,
          underlying_semifreeModulesIncl_moduleHom, hF, e₃]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · erw [CoherentNerve.squareOf_fourth hsq h, CoherentNerve.squareOf_fourth hsq' h,
          underlying_semifreeModulesIncl_moduleHom, hF, e₄]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [Category.assoc, sectionsSquare, Category.assoc]
    refine (congrArg (CoherentNerve.squareNerveMap (CoherentNerve.squareOf hsq) ≫ ·)
      (toSectionsUnderlying_eval k H (nerveEquiv.symm a))).trans ?_
    ext d x
    refine Eq.trans (b := (CoherentNerve.ofNerve (moduleTuples k).Obj).app d
      ((CoherentNerve.squareVertices x).monotone.functor ⋙ U)) rfl ?_
    rw [hUV]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl (valueAlgebra a))) d)
        ((CoherentNerve.squareVertices x).monotone.functor ⋙ CoherentNerve.squareOf hsq')).symm
  · obtain ⟨hf', hfg', hg', hex'⟩ := extendHom_exact a.base hf hfg hg hex
    let ρ := (resolutionProj (CommDGAlgCat.ofAlgebra k a.base)).hom
    refine isPushoutSquare_of_shortExact (R := valueAlgebra a) hsq₀ hsq'
      (valueModule_cycles_le a hW)
      (A' := (M.extension a.base).restrictScalars ρ) (B' := (N.extension a.base).restrictScalars ρ)
      (C' := (P.extension a.base).restrictScalars ρ)
      (a := valueProj a M) (b := valueProj a N) (c := valueProj a P)
      (quasiIsomorphisms_valueProj a M) (quasiIsomorphisms_valueProj a N)
      (quasiIsomorphisms_valueProj a P)
      (f' := DGModule.restrictHom ρ (extendHom a.base f))
      (g' := DGModule.restrictHom ρ (extendHom a.base g)) hf' ?_ hg' hex' ?_ ?_ ?_
    · exact DGModule.hom_ext fun x => congrArg
        (fun t : M.extension a.base ⟶ P.extension a.base => t.toLinearMap x) hfg'
    · exact DGModule.hom_ext hg₁
    · exact DGModule.hom_ext hg₃
    · refine DGModule.hom_ext fun x => (hg₄ x).trans ?_
      rw [valueProj_eq_zero a hW x]
      exact map_zero _

/-- **A short exact sequence of complexes gives a pullback square of sections.** -/
theorem isPullbackSquare_toSectionsUnderlying :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (sectionsSquare hsq))
      ((unitSquareTriangle 1 0).map (sectionsSquare hsq)) :=
  have hz : IsZeroVertex (underlying (sectionsProj k H) : SSet.{u + 1})
      ((sectionsSquare hsq).app _ (unitSquareVertex 0 1)) :=
    (congrArg (fun y => (toSectionsUnderlying k H).app _ y)
      (CoherentNerve.squareNerveMap_vertex (CoherentNerve.squareOf hsq) 0 1)).symm ▸
        isZeroVertex_toSectionsUnderlying hpres hW
  (isPullbackSquare_iff_isPushoutSquare (isStableCategory_sections k H hpres) _ hz).2
    (isPushoutSquare_toSectionsUnderlying hpres hsq hW hi hp hf hfg hg hex)

end Square

end ComoduleTuple

end DerivedGeometry
