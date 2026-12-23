import Canon.CategoryTheory.Triangulated.Recollement
import Mathlib.CategoryTheory.Triangulated.Orthogonal

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

namespace Triangulated

namespace RecollementExample

variable (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The zero triangulated category: objects of `C` all of whose incoming morphisms vanish. -/
abbrev Z := (⊤ : ObjectProperty C).rightOrthogonal.FullSubcategory

/-- The inclusion `Z ⥤ C`. -/
abbrev ιZ : Z C ⥤ C := (⊤ : ObjectProperty C).rightOrthogonal.ι

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
lemma isZero_ιZ (A : Z C) : IsZero ((ιZ C).obj A) :=
  (IsZero.iff_id_eq_zero _).2 (A.2 (𝟙 _) trivial)

lemma isZeroZ (A : Z C) : IsZero A := by
  rw [IsZero.iff_id_eq_zero]
  apply (⊤ : ObjectProperty C).rightOrthogonal.fullyFaithfulι.map_injective
  rw [Functor.map_id, Functor.map_zero]
  exact A.2 (𝟙 _) trivial

lemma isIsoZ {A B : Z C} (f : A ⟶ B) : IsIso f :=
  ⟨⟨0, (isZeroZ C A).eq_of_src _ _, (isZeroZ C B).eq_of_src _ _⟩⟩

lemma isIso_natTransZ {E : Type*} [Category* E] {F G : E ⥤ Z C} (α : F ⟶ G) : IsIso α := by
  have : ∀ X, IsIso (α.app X) := fun X => isIsoZ C _
  exact NatIso.isIso_of_isIso_app α

lemma mem_distTriangZ (T : Triangle (Z C)) : T ∈ distTriang (Z C) :=
  isomorphic_distinguished _ (contractible_distinguished T.obj₁) _
    (Triangle.isoMk _ _ (Iso.refl _) ((isZeroZ C _).iso (isZeroZ C _))
      ((isZeroZ C _).iso (isZeroZ C _)) ((isZeroZ C _).eq_of_tgt _ _)
      ((isZeroZ C _).eq_of_tgt _ _) ((isZeroZ C _).eq_of_tgt _ _))

/-- The zero functor `C ⥤ Z`. -/
noncomputable def toZ : C ⥤ Z C := (Functor.const C).obj 0

noncomputable instance : (toZ C).CommShift ℤ where
  commShiftIso _ := NatIso.ofComponents (fun _ => (isZeroZ C _).iso (isZeroZ C _))
    (fun _ => (isZeroZ C _).eq_of_tgt _ _)
  commShiftIso_zero := Iso.ext (NatTrans.ext (funext fun _ => (isZeroZ C _).eq_of_tgt _ _))
  commShiftIso_add _ _ := Iso.ext (NatTrans.ext (funext fun _ => (isZeroZ C _).eq_of_tgt _ _))

instance : (toZ C).IsTriangulated where
  map_distinguished _ _ := mem_distTriangZ C _

/-- `0 ⊣ ι`. -/
noncomputable def adjToZ : toZ C ⊣ ιZ C := Adjunction.mkOfHomEquiv
  { homEquiv := fun _ A =>
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => (isZeroZ C _).eq_of_tgt _ _
        right_inv := fun _ => (isZero_ιZ C A).eq_of_tgt _ _ }
    homEquiv_naturality_left_symm := fun _ _ => (isZeroZ C _).eq_of_tgt _ _
    homEquiv_naturality_right := fun _ _ => (isZero_ιZ C _).eq_of_tgt _ _ }

/-- `ι ⊣ 0`. -/
noncomputable def adjFromZ : ιZ C ⊣ toZ C := Adjunction.mkOfHomEquiv
  { homEquiv := fun A _ =>
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => (isZero_ιZ C A).eq_of_src _ _
        right_inv := fun _ => (isZeroZ C A).eq_of_src _ _ }
    homEquiv_naturality_left_symm := fun _ _ => (isZero_ιZ C _).eq_of_src _ _
    homEquiv_naturality_right := fun _ _ => (isZeroZ C _).eq_of_src _ _ }

/-- The degenerate recollement `U = X`, `F = ∅`: `D_U = C`, `D_F = 0`. -/
noncomputable def trivialOpen : Recollement (Z C) C C where
  iUpperStar := toZ C
  iLowerStar := ιZ C
  iUpperShriek := toZ C
  jLowerShriek := 𝟭 C
  jUpperStar := 𝟭 C
  jLowerStar := 𝟭 C
  adjI := adjToZ C
  adjIShriek := adjFromZ C
  adjJShriek := Adjunction.id
  adjJ := Adjunction.id
  isZero_jUpperStar_iLowerStar A := isZero_ιZ C A
  exists_triangleJ K := ⟨0, isomorphic_distinguished _ (contractible_distinguished K) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ((isZero_ιZ C _).iso (isZero_zero C))
      ((Category.comp_id _).trans (Category.id_comp _).symm) ((isZero_zero C).eq_of_tgt _ _)
      ((isZero_ιZ C _).eq_of_src _ _))⟩
  exists_triangleI K := ⟨0, isomorphic_distinguished _ (contractible_distinguished₁ K) _
    (Triangle.isoMk _ _ (isZero_ιZ C _).isoZero (Iso.refl _) (Iso.refl _)
      ((isZero_ιZ C _).eq_of_src _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      (zero_comp.trans comp_zero.symm))⟩
  isIso_adjI_counit := isIso_natTransZ C _
  isIso_adjIShriek_unit := isIso_natTransZ C _
  isIso_adjJShriek_unit := show IsIso (𝟙 _) from inferInstance
  isIso_adjJ_counit := show IsIso (𝟙 _) from inferInstance

section

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Preadditive C₁] [Preadditive C₂]
  {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁}

lemma hom_eq_zero_of_isZero_left (adj : F ⊣ G) [G.PreservesZeroMorphisms] {A : C₁} {B : C₂}
    (hA : IsZero (F.obj A)) (f : A ⟶ G.obj B) : f = 0 :=
  calc f = adj.homEquiv A B ((adj.homEquiv A B).symm f) :=
        ((adj.homEquiv A B).apply_symm_apply f).symm
    _ = adj.homEquiv A B 0 := by rw [hA.eq_of_src ((adj.homEquiv A B).symm f) 0]
    _ = 0 := by rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

lemma hom_eq_zero_of_isZero_right (adj : F ⊣ G) [F.PreservesZeroMorphisms] {A : C₁} {B : C₂}
    (hB : IsZero (G.obj B)) (f : F.obj A ⟶ B) : f = 0 :=
  calc f = (adj.homEquiv A B).symm (adj.homEquiv A B f) :=
        ((adj.homEquiv A B).symm_apply_apply f).symm
    _ = (adj.homEquiv A B).symm 0 := by rw [hB.eq_of_tgt (adj.homEquiv A B f) 0]
    _ = 0 := by rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]

lemma isZero_right_of_hom_eq_zero (adj : F ⊣ G) [G.PreservesZeroMorphisms] {B : C₂}
    (h : ∀ f : F.obj (G.obj B) ⟶ B, f = 0) : IsZero (G.obj B) := by
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (G.obj B)
        = adj.homEquiv (G.obj B) B ((adj.homEquiv (G.obj B) B).symm (𝟙 (G.obj B))) :=
        ((adj.homEquiv _ _).apply_symm_apply _).symm
    _ = adj.homEquiv (G.obj B) B 0 := by rw [h ((adj.homEquiv (G.obj B) B).symm (𝟙 (G.obj B)))]
    _ = 0 := by rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

lemma isZero_left_of_hom_eq_zero (adj : F ⊣ G) [F.PreservesZeroMorphisms] {A : C₁}
    (h : ∀ f : A ⟶ G.obj (F.obj A), f = 0) : IsZero (F.obj A) := by
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (F.obj A)
        = (adj.homEquiv A (F.obj A)).symm (adj.homEquiv A (F.obj A) (𝟙 (F.obj A))) :=
        ((adj.homEquiv _ _).symm_apply_apply _).symm
    _ = (adj.homEquiv A (F.obj A)).symm 0 := by rw [h (adj.homEquiv A (F.obj A) (𝟙 (F.obj A)))]
    _ = 0 := by rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]

end

end RecollementExample

open RecollementExample

/-- Degenerate case (`F = ∅`): every pretriangulated `C` is a recollement of `C` and `0`. -/
theorem Recollement.nonempty_trivialOpen (C : Type*) [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] :
    Nonempty (Recollement (Z C) C C) :=
  ⟨trivialOpen C⟩

/-- Degenerate case (`F = ∅`): `j_!j^*K → K` and `K → j_*j^*K` are isomorphisms. -/
theorem Recollement.trivialOpen_isIso_triangle (C : Type*) [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (K : C) :
    IsIso ((trivialOpen C).triangleJ K).mor₁ ∧ IsIso ((trivialOpen C).triangleI K).mor₂ :=
  ⟨show IsIso (𝟙 K) from inferInstance, show IsIso (𝟙 K) from inferInstance⟩

/-- Degenerate case (`F = ∅`): the boundary functor `j_*/j_!` of the trivial recollement exists
(it is the zero functor to the zero category). -/
theorem Recollement.nonempty_boundaryFunctor_trivialOpen (C : Type*) [Category* C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] :
    Nonempty (trivialOpen C).BoundaryFunctor := by
  refine ⟨{ functor := toZ C, β := 0, δ := 0, distinguished := fun X => ?_ }⟩
  have hc : (trivialOpen C).canonicalMap.app X = 𝟙 X := by
    simp [Recollement.canonicalMap, trivialOpen]
  refine isomorphic_distinguished _ (contractible_distinguished X) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ((isZero_ιZ C _).iso (isZero_zero C))
      (by rw [hc]; exact (Category.comp_id _).trans (Category.id_comp _).symm)
      ((isZero_zero C).eq_of_tgt _ _) ((isZero_ιZ C _).eq_of_src _ _))

/-- Degenerate case (`F = ∅`): every t-structure `t` on `C` is glued from `t` and any
t-structure on the zero category. -/
theorem Recollement.nonempty_gluedTStructure_trivialOpen (C : Type*) [Category* C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (t : TStructure C) (t' : TStructure (Z C)) :
    Nonempty ((trivialOpen C).GluedTStructure t t') :=
  ⟨{ t := t
     le_iff := fun n K => ⟨fun h => ⟨h, by
        have : t'.IsLE ((trivialOpen C).iUpperStar.obj K) n :=
          t'.isLE_of_isZero (isZeroZ C _) n
        exact t'.le_of_isLE _ n⟩, fun h => h.1⟩
     ge_iff := fun n K => ⟨fun h => ⟨h, by
        have : t'.IsGE ((trivialOpen C).iUpperShriek.obj K) n :=
          t'.isGE_of_isZero (isZeroZ C _) n
        exact t'.ge_of_isGE _ n⟩, fun h => h.1⟩ }⟩

variable {DF D DU : Type*} [Category* DF] [Category* D] [Category* DU] [Preadditive DF]
  [Preadditive D] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D] [Pretriangulated DU]

namespace Recollement

variable (R : Recollement DF D DU)

/-- (1.4.3.3) `Hom(j_!B, i_*A) = 0`. -/
theorem hom_jLowerShriek_iLowerStar_eq_zero {A : DF} {B : DU}
    (f : R.jLowerShriek.obj B ⟶ R.iLowerStar.obj A) : f = 0 :=
  hom_eq_zero_of_isZero_right R.adjJShriek (R.isZero_jUpperStar_iLowerStar A) f

/-- (1.4.3.3) `i^!j_* = 0`. -/
theorem isZero_iUpperShriek_jLowerStar (Y : DU) :
    IsZero (R.iUpperShriek.obj (R.jLowerStar.obj Y)) :=
  isZero_right_of_hom_eq_zero R.adjIShriek fun f =>
    hom_eq_zero_of_isZero_left R.adjJ (R.isZero_jUpperStar_iLowerStar _) f

/-- (1.4.3.3) `i^*j_! = 0`. -/
theorem isZero_iUpperStar_jLowerShriek (X : DU) :
    IsZero (R.iUpperStar.obj (R.jLowerShriek.obj X)) :=
  isZero_left_of_hom_eq_zero R.adjI fun f => R.hom_jLowerShriek_iLowerStar_eq_zero f

/-- The attaching triangle `j_!j^*K → K → i_*i^*K →` is distinguished. -/
theorem triangleJ_distinguished (K : D) : R.triangleJ K ∈ distTriang D :=
  (R.exists_triangleJ K).choose_spec

/-- The attaching triangle `i_!i^!K → K → j_*j^*K →` is distinguished. -/
theorem triangleI_distinguished (K : D) : R.triangleI K ∈ distTriang D :=
  (R.exists_triangleI K).choose_spec

/-- Degenerate case `K = i_*A`: `j_!j^*K` vanishes, so the unit `K → i_*i^*K` is an
isomorphism. -/
theorem isIso_adjI_unit_app_iLowerStar (A : DF) :
    IsIso (R.adjI.unit.app (R.iLowerStar.obj A)) :=
  (Triangle.isZero₁_iff_isIso₂ _ (R.triangleJ_distinguished (R.iLowerStar.obj A))).1
    (R.jLowerShriek.map_isZero (R.isZero_jUpperStar_iLowerStar A))

/-- Every object `K` of `D` is an extension of its restriction `j^*K`. -/
theorem extension_nonempty (K : D) : Nonempty (R.Extension (R.jUpperStar.obj K)) :=
  ⟨⟨K, Iso.refl _⟩⟩

/-- `j_!Y → X` is adjoint to `Y ≅ j^*X`: `Y → j^*j_!Y → j^*X` is the given
identification. -/
theorem Extension.unit_comp_jUpperStar_map_fromJLowerShriek {Y : DU} (E : R.Extension Y) :
    R.adjJShriek.unit.app Y ≫ R.jUpperStar.map E.fromJLowerShriek = E.iso.inv := by
  have h := (R.adjJShriek.homEquiv Y E.obj).apply_symm_apply E.iso.inv
  rwa [Adjunction.homEquiv_unit] at h

/-- `X → j_*Y` is adjoint to `j^*X ≅ Y`: `j^*X → j^*j_*Y → Y` is the given
identification. -/
theorem Extension.jUpperStar_map_toJLowerStar_comp_counit {Y : DU} (E : R.Extension Y) :
    R.jUpperStar.map E.toJLowerStar ≫ R.adjJ.counit.app Y = E.iso.hom := by
  have h := (R.adjJ.homEquiv E.obj Y).symm_apply_apply E.iso.hom
  rwa [Adjunction.homEquiv_counit] at h

/-- (1.4.6.2) For every extension `X` of `Y`, the composite `j_!Y → X → j_*Y` of the two
comparison morphisms is the canonical morphism. -/
theorem Extension.fromJLowerShriek_comp_toJLowerStar {Y : DU} (E : R.Extension Y) :
    E.fromJLowerShriek ≫ E.toJLowerStar = R.canonicalMap.app Y := by
  have key : ∀ f g : R.jLowerShriek.obj Y ⟶ R.jLowerStar.obj Y,
      R.adjJShriek.homEquiv _ _ f ≫ R.adjJ.counit.app Y =
        R.adjJShriek.homEquiv _ _ g ≫ R.adjJ.counit.app Y → f = g := by
    intro f g h
    rw [cancel_mono] at h
    exact (R.adjJShriek.homEquiv _ _).injective h
  have hn : inv (R.jUpperStar.map (R.jLowerStar.map (R.adjJShriek.unit.app Y))) ≫
      R.adjJ.counit.app Y = R.adjJ.counit.app _ ≫ inv (R.adjJShriek.unit.app Y) := by
    rw [IsIso.inv_comp_eq]
    simp
  apply key
  simp [Recollement.canonicalMap, Recollement.Extension.fromJLowerShriek,
    Recollement.Extension.toJLowerStar, Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]
  rw [hn]
  simp

/-- `j^*` carries the canonical map `j_!X → j_*X` to an isomorphism. -/
theorem isIso_jUpperStar_map_canonicalMap (X : DU) :
    IsIso (R.jUpperStar.map (R.canonicalMap.app X)) := by
  have e : R.jUpperStar.map (R.adjJ.unit.app (R.jLowerShriek.obj X)) ≫
      R.adjJ.counit.app (R.jUpperStar.obj (R.jLowerShriek.obj X)) = 𝟙 _ :=
    R.adjJ.left_triangle_components _
  have : IsIso (R.jUpperStar.map (R.adjJ.unit.app (R.jLowerShriek.obj X)) ≫
      R.adjJ.counit.app (R.jUpperStar.obj (R.jLowerShriek.obj X))) := by
    rw [e]; infer_instance
  have := IsIso.of_isIso_comp_right (R.jUpperStar.map (R.adjJ.unit.app (R.jLowerShriek.obj X)))
    (R.adjJ.counit.app (R.jUpperStar.obj (R.jLowerShriek.obj X)))
  have e₂ : R.jUpperStar.map (R.canonicalMap.app X) =
      R.jUpperStar.map (R.adjJ.unit.app (R.jLowerShriek.obj X)) ≫
        R.jUpperStar.map (R.jLowerStar.map ((inv R.adjJShriek.unit).app X)) :=
    R.jUpperStar.map_comp _ _
  rw [e₂]
  infer_instance

/-- (1.4.6.4) `i^*j_*X ≅ (j_*/j_!)X`. -/
theorem BoundaryFunctor.nonempty_iso (B : R.BoundaryFunctor) (X : DU) :
    Nonempty (R.iUpperStar.obj (R.jLowerStar.obj X) ≅ B.functor.obj X) := by
  have hT := R.iUpperStar.map_distinguished _ (B.distinguished X)
  have : IsIso (R.iUpperStar.map (B.β.app X)) :=
    (Triangle.isZero₁_iff_isIso₂ _ hT).1 (R.isZero_iUpperStar_jLowerShriek X)
  exact ⟨asIso (R.iUpperStar.map (B.β.app X)) ≪≫
    asIso (R.adjI.counit.app (B.functor.obj X))⟩

variable {tU : TStructure DU} {tF : TStructure DF}

/-- (1.4.16) For the glued t-structure, `j_*` is left t-exact. -/
theorem GluedTStructure.ge_jLowerStar (g : R.GluedTStructure tU tF) (n : ℤ) (Y : DU)
    (hY : tU.ge n Y) : g.t.ge n (R.jLowerStar.obj Y) := by
  rw [g.ge_iff]
  have := tF.isGE_of_isZero (R.isZero_iUpperShriek_jLowerStar Y) n
  exact ⟨(tU.ge n).prop_of_iso (asIso (R.adjJ.counit.app Y)).symm hY, tF.ge_of_isGE _ n⟩

/-- (1.4.16) For the glued t-structure, `j_!` is right t-exact. -/
theorem GluedTStructure.le_jLowerShriek (g : R.GluedTStructure tU tF) (n : ℤ) (Y : DU)
    (hY : tU.le n Y) : g.t.le n (R.jLowerShriek.obj Y) := by
  rw [g.le_iff]
  have := tF.isLE_of_isZero (R.isZero_iUpperStar_jLowerShriek Y) n
  exact ⟨(tU.le n).prop_of_iso (asIso (R.adjJShriek.unit.app Y)) hY, tF.le_of_isLE _ n⟩

/-- `τ^U_{≤p}` does not change `i^!`. -/
theorem truncLEOpen_iUpperShriek (g : R.GluedTStructure tU (TStructure.degenerateLE DF))
    (p : ℤ) (K : D) :
    Nonempty (R.iUpperShriek.obj ((R.truncLEOpen g p).obj K) ≅ R.iUpperShriek.obj K) := by
  have hT := R.iUpperShriek.map_distinguished _ (g.t.triangleLEGT_distinguished p K)
  have hZ : IsZero (R.iUpperShriek.obj ((g.t.truncGT p).obj K)) :=
    ((g.ge_iff (p + 1) _).1 (g.t.ge_of_isGE _ (p + 1))).2
  have hI : IsIso (R.iUpperShriek.map ((g.t.truncLEι p).app K)) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ
  exact ⟨@asIso _ _ _ _ _ hI⟩

/-- `τ^U_{≥p}` does not change `i^*`. -/
theorem truncGEOpen_iUpperStar (g : R.GluedTStructure tU (TStructure.degenerateGE DF))
    (p : ℤ) (K : D) :
    Nonempty (R.iUpperStar.obj K ≅ R.iUpperStar.obj ((R.truncGEOpen g p).obj K)) := by
  have hT := R.iUpperStar.map_distinguished _ (g.t.triangleLTGE_distinguished p K)
  have hZ : IsZero (R.iUpperStar.obj ((g.t.truncLT p).obj K)) :=
    ((g.le_iff (p - 1) _).1 (g.t.le_of_isLE _ (p - 1))).2
  have hI : IsIso (R.iUpperStar.map ((g.t.truncGEπ p).app K)) :=
    (Triangle.isZero₁_iff_isIso₂ _ hT).1 hZ
  exact ⟨@asIso _ _ _ _ _ hI⟩

/-- `τ^F_{≤p}` does not change the restriction `j^*` to the open part. -/
theorem truncLEClosed_jUpperStar (g : R.GluedTStructure (TStructure.degenerateLE DU) tF)
    (p : ℤ) (K : D) :
    Nonempty (R.jUpperStar.obj ((R.truncLEClosed g p).obj K) ≅ R.jUpperStar.obj K) := by
  have hT := R.jUpperStar.map_distinguished _ (g.t.triangleLEGT_distinguished p K)
  have hZ : IsZero (R.jUpperStar.obj ((g.t.truncGT p).obj K)) :=
    ((g.ge_iff (p + 1) _).1 (g.t.ge_of_isGE _ (p + 1))).1
  have hI : IsIso (R.jUpperStar.map ((g.t.truncLEι p).app K)) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ
  exact ⟨@asIso _ _ _ _ _ hI⟩

/-- `τ^F_{≥p}` does not change the restriction `j^*` to the open part. -/
theorem truncGEClosed_jUpperStar (g : R.GluedTStructure (TStructure.degenerateGE DU) tF)
    (p : ℤ) (K : D) :
    Nonempty (R.jUpperStar.obj K ≅ R.jUpperStar.obj ((R.truncGEClosed g p).obj K)) := by
  have hT := R.jUpperStar.map_distinguished _ (g.t.triangleLTGE_distinguished p K)
  have hZ : IsZero (R.jUpperStar.obj ((g.t.truncLT p).obj K)) :=
    ((g.le_iff (p - 1) _).1 (g.t.le_of_isLE _ (p - 1))).1
  have hI : IsIso (R.jUpperStar.map ((g.t.truncGEπ p).app K)) :=
    (Triangle.isZero₁_iff_isIso₂ _ hT).1 hZ
  exact ⟨@asIso _ _ _ _ _ hI⟩

end Recollement

/-- In `(D, 0)` the truncation `τ≤n` is the identity. -/
theorem TStructure.degenerateLE_isIso_truncLEι (X : D) (n : ℤ) :
    IsIso (((TStructure.degenerateLE D).truncLEι n).app X) :=
  ((TStructure.degenerateLE D).isLE_iff_isIso_truncLEι_app n X).1 ⟨trivial⟩

/-- In `(D, 0)` the truncation `τ>n` vanishes. -/
theorem TStructure.degenerateLE_isZero_truncGT (X : D) (n : ℤ) :
    IsZero (((TStructure.degenerateLE D).truncGT n).obj X) :=
  ((TStructure.degenerateLE D).isLE_iff_isZero_truncGT_obj n X).1 ⟨trivial⟩

/-- In `(0, D)` the truncation `τ≥n` is the identity. -/
theorem TStructure.degenerateGE_isIso_truncGEπ (X : D) (n : ℤ) :
    IsIso (((TStructure.degenerateGE D).truncGEπ n).app X) :=
  ((TStructure.degenerateGE D).isGE_iff_isIso_truncGEπ_app n X).1 ⟨trivial⟩

/-- In `(0, D)` the truncation `τ<n` vanishes. -/
theorem TStructure.degenerateGE_isZero_truncLT (X : D) (n : ℤ) :
    IsZero (((TStructure.degenerateGE D).truncLT n).obj X) :=
  ((TStructure.degenerateGE D).isGE_iff_isZero_truncLT_obj n X).1 ⟨trivial⟩

/-- `ᵖT(X) ≅ T(X)` when `T(X)` already lies in the heart. -/
theorem pHeart_obj_iso_of_mem_heart [CategoryTheory.IsTriangulated DU] (T : D ⥤ DU)
    (t : TStructure D) (t' : TStructure DU) (X : t.heart.FullSubcategory)
    (h : t'.heart (T.obj X.obj)) :
    Nonempty (t'.heart.ι.obj ((T.pHeart t t').obj X) ≅ T.obj X.obj) := by
  obtain ⟨h₁, h₂⟩ := (t'.mem_heart_iff _).1 h
  exact ⟨(t'.truncGELE 0 0).mapIso ((shiftFunctorZero DU ℤ).app (T.obj X.obj)) ≪≫
    (t'.truncGE 0).mapIso (asIso ((t'.truncLEι 0).app (T.obj X.obj))) ≪≫
    (asIso ((t'.truncGEπ 0).app (T.obj X.obj))).symm⟩

/-- `ᵖ(id) ≅ id` on the heart. -/
theorem pHeart_id_obj_iso [CategoryTheory.IsTriangulated D] (t : TStructure D)
    (X : t.heart.FullSubcategory) :
    Nonempty (t.heart.ι.obj (((𝟭 D).pHeart t t).obj X) ≅ X.obj) :=
  pHeart_obj_iso_of_mem_heart (𝟭 D) t t X X.2

end Triangulated

end CategoryTheory
