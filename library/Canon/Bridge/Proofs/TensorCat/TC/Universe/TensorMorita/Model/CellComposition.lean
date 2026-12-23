import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CollageComposition
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.ShortStrings

/-!
# Composition of bimodule functors in the strings of the Morita 3-category

A pair of composable bimodule functors gives the string of length `2` of their morphisms of edges
with that of the composite, three give a string of length `3`, and horizontally composed
transformations a morphism of such strings, all with the faces asked of cells, on the nose.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

open LevelCondition

variable {k : Type w} [Field k]

namespace FiniteBimoduleCat

variable {S T : FiniteTensorCat.{w, w, w + 1} k}
  (M N R R' : FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier)

/-- The triangle of composition of two bimodule functors. -/
def moritaComp (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) :
    (moritaStrings k).cat 1 1 2 :=
  triangleString (C := moritaCondition k) (L₀ := M.moritaLevel) (L₁ := N.moritaLevel)
    (L₂ := R.moritaLevel) (LevelHom.ofCollageHomComp (M.collageMapComp N R F G))

variable {M N R R'}

/-- The comparison of composites has identity cells at both ends. -/
theorem heq_cellApp_moritaComp (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier)
    {W : BimoduleFunctor k S.carrier T.carrier M.carrier R.carrier} (e : W = F.comp G)
    (i : Fin (1 + 1)) (U : Fin 1 → Bool) (X : (M.moritaLevel.1.collage U).Cell i i le_rfl) :
    HEq (LevelHom.Icon.cellApp (LevelHom.ofCollageHomComp (M.collageMapComp N R F G ≪≫
          eqToIso (congrArg (M.collageMap R).obj e.symm))).hom U (le_refl i) X)
      (𝟙 (((((LevelHom.ofCollageHom ((M.collageMap N).obj F)).comp
        (LevelHom.ofCollageHom ((N.collageMap R).obj G))).hom U).app i i le_rfl).obj X)) := by
  subst e
  rw [eqToIso_refl, Iso.trans_refl]
  refine LevelHom.heq_cellApp_ofCollageHomComp (M.collageMapComp N R F G) (le_refl i) (fun Y ↦ ?_)
    U X
  fin_cases i
  · exact heq_of_eq (congrArg (fun η ↦ η.app Y) (collageMapComp_source F G))
  · exact heq_of_eq (congrArg (fun η ↦ η.app Y) (collageMapComp_target F G))

/-- The comparison of composites has identity cells at both ends. -/
theorem heq_cellApp_moritaComp_self
    (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) (i : Fin (1 + 1))
    (U : Fin 1 → Bool) (X : (M.moritaLevel.1.collage U).Cell i i le_rfl) :
    HEq (LevelHom.Icon.cellApp (LevelHom.ofCollageHomComp (M.collageMapComp N R F G)).hom U
        (le_refl i) X)
      (𝟙 (((((LevelHom.ofCollageHom ((M.collageMap N).obj F)).comp
        (LevelHom.ofCollageHom ((N.collageMap R).obj G))).hom U).app i i le_rfl).obj X)) := by
  have := heq_cellApp_moritaComp F G rfl i U X
  rw [eqToIso_refl, Iso.trans_refl] at this
  exact this

theorem triangleString_eqToIso {F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier}
    {G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier}
    (W : BimoduleFunctor k S.carrier T.carrier M.carrier R.carrier) (e : W = F.comp G) :
    triangleString (C := moritaCondition k) (L₀ := M.moritaLevel) (L₁ := N.moritaLevel)
        (L₂ := R.moritaLevel) (LevelHom.ofCollageHomComp (M.collageMapComp N R F G ≪≫
          eqToIso (congrArg (M.collageMap R).obj e.symm))) = M.moritaComp N R F G := by
  subst e
  rw [eqToIso_refl, Iso.trans_refl]
  rfl

variable (M N R R')

/-- At the source the triangle of composition is degenerate. -/
theorem moritaComp_source (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 2).obj (M.moritaComp N R F G) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj S.moritaObj :=
  (restrA_obj (C := moritaCondition k) (a := 1) (a' := 0) (b := 2) _ _).trans
    ((restrictStrings_triangleString_eq_constString (C := moritaCondition k) (L₀ := M.moritaLevel)
      (L₁ := N.moritaLevel) (L₂ := R.moritaLevel) (ColourMap.id 1)
      (SimplexCategory.δ 1).toOrderHom (moritaLevel_pullback_source (M := M))
      (moritaLevel_pullback_source (M := N)) (moritaLevel_pullback_source (M := R))
      (heq_pullback_source F) (heq_pullback_source G) (heq_pullback_source (F.comp G))
      (LevelHom.ofCollageHomComp (M.collageMapComp N R F G)) fun U i j h X ↦ by
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        exact heq_cellApp_moritaComp_self F G _ _ X).trans
      (restrB_constString (C := moritaCondition k) (a := 0) (b := 0) (b' := 2) _ _).symm)

/-- At the target the triangle of composition is degenerate. -/
theorem moritaComp_target (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 2).obj (M.moritaComp N R F G) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj T.moritaObj :=
  (restrA_obj (C := moritaCondition k) (a := 1) (a' := 0) (b := 2) _ _).trans
    ((restrictStrings_triangleString_eq_constString (C := moritaCondition k) (L₀ := M.moritaLevel)
      (L₁ := N.moritaLevel) (L₂ := R.moritaLevel) (ColourMap.id 1)
      (SimplexCategory.δ 0).toOrderHom (moritaLevel_pullback_target (M := M))
      (moritaLevel_pullback_target (M := N)) (moritaLevel_pullback_target (M := R))
      (heq_pullback_target F) (heq_pullback_target G) (heq_pullback_target (F.comp G))
      (LevelHom.ofCollageHomComp (M.collageMapComp N R F G)) fun U i j h X ↦ by
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        exact heq_cellApp_moritaComp_self F G _ _ X).trans
      (restrB_constString (C := moritaCondition k) (a := 0) (b := 0) (b' := 2) _ _).symm)

/-- The faces of the triangle of composition. -/
theorem moritaComp_faces (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) :
    ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 2)).obj (M.moritaComp N R F G) =
        (M.moritaFunctor N).obj F ∧
      ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj (M.moritaComp N R F G) =
        (N.moritaFunctor R).obj G ∧
      ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj (M.moritaComp N R F G) =
        (M.moritaFunctor R).obj (F.comp G) ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 2).obj (M.moritaComp N R F G) =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj S.moritaObj ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 2).obj (M.moritaComp N R F G) =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj T.moritaObj :=
  ⟨triangleString_face_two (C := moritaCondition k) (L₀ := M.moritaLevel) (L₁ := N.moritaLevel)
      (L₂ := R.moritaLevel) (LevelHom.ofCollageHomComp (M.collageMapComp N R F G)),
    triangleString_face_zero (C := moritaCondition k) (L₀ := M.moritaLevel) (L₁ := N.moritaLevel)
      (L₂ := R.moritaLevel) (LevelHom.ofCollageHomComp (M.collageMapComp N R F G)),
    triangleString_face_one (C := moritaCondition k) (L₀ := M.moritaLevel) (L₁ := N.moritaLevel)
      (L₂ := R.moritaLevel) (LevelHom.ofCollageHomComp (M.collageMapComp N R F G)),
    moritaComp_source M N R F G, moritaComp_target M N R F G⟩

/-- The comparisons of composites of three bimodule functors bound a tetrahedron. -/
theorem isTetrahedron_collageMapComp
    (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier)
    (H : BimoduleFunctor k S.carrier T.carrier R.carrier R'.carrier) :
    LevelString.IsTetrahedron
      (W := fun β ↦ ((![M.moritaLevel, N.moritaLevel, R.moritaLevel, R'.moritaLevel] :
        Fin 4 → (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1))) β).1)
      (LevelHom.ofCollageHomComp (M.collageMapComp N R F G))
      (LevelHom.ofCollageHomComp (M.collageMapComp R R' (F.comp G) H))
      (LevelHom.ofCollageHomComp (M.collageMapComp N R' F (G.comp H) ≪≫
        eqToIso (congrArg (M.collageMap R').obj (BimoduleFunctor.comp_assoc F G H).symm)))
      (LevelHom.ofCollageHomComp (N.collageMapComp R R' G H)) :=
  fun U _ _ h X ↦ LevelHom.isTetrahedron_ofCollageHomComp _ _ _ _ (collageMapComp_assoc F G H) U h X

/-- The tetrahedron of associativity of three bimodule functors. -/
def moritaAssoc (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier)
    (H : BimoduleFunctor k S.carrier T.carrier R.carrier R'.carrier) :
    (moritaStrings k).cat 1 1 3 :=
  tetrahedronString (C := moritaCondition k) (L₀ := M.moritaLevel) (L₁ := N.moritaLevel)
    (L₂ := R.moritaLevel) (L₃ := R'.moritaLevel) (isTetrahedron_collageMapComp M N R R' F G H)

/-- At the source the tetrahedron of associativity is degenerate. -/
theorem moritaAssoc_source (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier)
    (H : BimoduleFunctor k S.carrier T.carrier R.carrier R'.carrier) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 3).obj (M.moritaAssoc N R R' F G H) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj S.moritaObj := by
  refine (restrA_obj (C := moritaCondition k) (a := 1) (a' := 0) (b := 3) _ _).trans
    (Eq.trans ?_ (restrB_constString (C := moritaCondition k) (a := 0) (b := 0) (b' := 3) _ _).symm)
  refine restrictStrings_tetrahedronString_eq_constString (C := moritaCondition k)
    (L₀ := M.moritaLevel) (L₁ := N.moritaLevel) (L₂ := R.moritaLevel) (L₃ := R'.moritaLevel)
    (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom (moritaLevel_pullback_source (M := M))
    (moritaLevel_pullback_source (M := N)) (moritaLevel_pullback_source (M := R))
    (moritaLevel_pullback_source (M := R')) (heq_pullback_source F) (heq_pullback_source G)
    (heq_pullback_source (F.comp G)) (heq_pullback_source H) (heq_pullback_source (G.comp H))
    (heq_pullback_source ((F.comp G).comp H)) _ ?_ ?_ ?_ ?_ <;> intro U i j h X <;>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i <;>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  · exact heq_cellApp_moritaComp_self F G _ _ X
  · exact heq_cellApp_moritaComp_self (F.comp G) H _ _ X
  · exact heq_cellApp_moritaComp F (G.comp H) (BimoduleFunctor.comp_assoc F G H) _ _ X
  · exact heq_cellApp_moritaComp_self G H _ _ X

/-- At the target the tetrahedron of associativity is degenerate. -/
theorem moritaAssoc_target (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier)
    (H : BimoduleFunctor k S.carrier T.carrier R.carrier R'.carrier) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 3).obj (M.moritaAssoc N R R' F G H) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj T.moritaObj := by
  refine (restrA_obj (C := moritaCondition k) (a := 1) (a' := 0) (b := 3) _ _).trans
    (Eq.trans ?_ (restrB_constString (C := moritaCondition k) (a := 0) (b := 0) (b' := 3) _ _).symm)
  refine restrictStrings_tetrahedronString_eq_constString (C := moritaCondition k)
    (L₀ := M.moritaLevel) (L₁ := N.moritaLevel) (L₂ := R.moritaLevel) (L₃ := R'.moritaLevel)
    (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom (moritaLevel_pullback_target (M := M))
    (moritaLevel_pullback_target (M := N)) (moritaLevel_pullback_target (M := R))
    (moritaLevel_pullback_target (M := R')) (heq_pullback_target F) (heq_pullback_target G)
    (heq_pullback_target (F.comp G)) (heq_pullback_target H) (heq_pullback_target (G.comp H))
    (heq_pullback_target ((F.comp G).comp H)) _ ?_ ?_ ?_ ?_ <;> intro U i j h X <;>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i <;>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  · exact heq_cellApp_moritaComp_self F G _ _ X
  · exact heq_cellApp_moritaComp_self (F.comp G) H _ _ X
  · exact heq_cellApp_moritaComp F (G.comp H) (BimoduleFunctor.comp_assoc F G H) _ _ X
  · exact heq_cellApp_moritaComp_self G H _ _ X

/-- Composition of bimodule functors is associative by a string of length `3`. -/
theorem moritaAssoc_faces (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier)
    (H : BimoduleFunctor k S.carrier T.carrier R.carrier R'.carrier) :
    ∃ τ : (moritaStrings k).cat 1 1 3,
      ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 3)).obj τ = M.moritaComp N R F G ∧
      ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj τ = N.moritaComp R R' G H ∧
      ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 2)).obj τ =
        M.moritaComp N R' F (G.comp H) ∧
      ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj τ =
        M.moritaComp R R' (F.comp G) H ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 3).obj τ =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj S.moritaObj ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 3).obj τ =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj T.moritaObj := by
  obtain ⟨h₃, h₀, h₂, h₁⟩ := tetrahedronString_faces (C := moritaCondition k)
    (L₀ := M.moritaLevel) (L₁ := N.moritaLevel) (L₂ := R.moritaLevel) (L₃ := R'.moritaLevel)
    (isTetrahedron_collageMapComp M N R R' F G H)
  exact ⟨M.moritaAssoc N R R' F G H, h₃, h₀,
    h₂.trans (triangleString_eqToIso _ (BimoduleFunctor.comp_assoc F G H)), h₁,
    moritaAssoc_source M N R R' F G H, moritaAssoc_target M N R R' F G H⟩

/-- Transformations compose horizontally along a bimodule category. -/
theorem exists_moritaWhisker
    {F F' : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier}
    {G G' : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier} (η : F ⟶ F') (θ : G ⟶ G')
    (ζ : F.comp G ⟶ F'.comp G')
    (hζ : ∀ m : M.carrier, ζ.toNatTrans.app m =
      G.toFunctor.map (η.toNatTrans.app m) ≫ θ.toNatTrans.app (F'.toFunctor.obj m)) :
    ∃ u : M.moritaComp N R F G ⟶ M.moritaComp N R F' G',
      HEq (((moritaStrings k).restrB 1 1 (SimplexCategory.δ 2)).map u)
          ((M.moritaFunctor N).map η) ∧
        HEq (((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).map u)
          ((N.moritaFunctor R).map θ) ∧
        HEq (((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).map u)
          ((M.moritaFunctor R).map ζ) :=
  have w := LevelHom.ofCollageHomComp_naturality (M.collageMapComp N R F G)
    (M.collageMapComp N R F' G') (collageMapComp_naturality η θ ζ hζ)
  ⟨triangleStringMap (C := moritaCondition k) _ _ _ w,
    triangleStringMap_face_two (C := moritaCondition k) _ _ _ w,
    triangleStringMap_face_zero (C := moritaCondition k) _ _ _ w,
    triangleStringMap_face_one (C := moritaCondition k) _ _ _ w⟩

end FiniteBimoduleCat

end Canon

end
