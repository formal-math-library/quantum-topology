import Canon.Algebra.Homology.DerivedCategory.SheafCohomology
import Canon.Topology.Sheaves.ProperPushforward.Sanity
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Topology.Order.UpperLowerSetTopology

universe w u

open CategoryTheory Limits TopologicalSpace Opposite

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (G : C ⥤ D) [G.Additive] [EnoughInjectives C]

/-- `RG K` is computed by a complex of injectives `L ≃ K` in degrees `≥ n`: `RG K ≅ G(L)`. -/
theorem exists_rightDerivedFunctorPlus_obj_iso (K : DerivedCategory.Plus C) (n : ℤ)
    [K.IsGE n] :
    ∃ (L : CochainComplex C ℤ) (_ : L.IsStrictlyGE n) (_ : ∀ i, Injective (L.X i)),
      Nonempty (DerivedCategory.Q.obj L ≅ DerivedCategory.Plus.ι.obj K) ∧
      Nonempty (DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj K) ≅
        DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj L)) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K n
  let X := (HomotopyCategory.Plus.quotient C).obj
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)
  refine ⟨((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj, ?_,
    fun i ↦ (L.obj.X i).property, ⟨(DerivedCategory.quotientCompQhIso C).symm.app _ ≪≫
      DerivedCategory.Plus.ι.mapIso e⟩, ⟨DerivedCategory.Plus.ι.mapIso
      (G.rightDerivedFunctorPlus.mapIso e.symm ≪≫
        (asIso (G.rightDerivedFunctorPlusUnit.app X)).symm) ≪≫
      (DerivedCategory.quotientCompQhIso D).app _⟩⟩
  rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)] at hL

/-- `H^i(RG(F[0])) = 0` for `i < 0`. -/
theorem isZero_homology_rightDerivedFunctorPlus_singleFunctor_obj (F : C) {i : ℤ} (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj (G.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj F))) := by
  obtain ⟨L, hL, -, -, ⟨e⟩⟩ := G.exists_rightDerivedFunctorPlus_obj_iso
    ((DerivedCategory.Plus.singleFunctor C 0).obj F) 0
  have : (DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj F))).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_of_iso e.symm 0
  exact (DerivedCategory.Plus.ι.obj _).isZero_of_isGE 0 i hi

/-- For `G` left exact, `H⁰(RG(F[0])) ≅ G F`. -/
theorem nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso
    [PreservesFiniteLimits G] (F : C) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor D 0).obj (G.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj F)) ≅ G.obj F) := by
  obtain ⟨L, hL, -, ⟨e₁⟩, ⟨e₂⟩⟩ := G.exists_rightDerivedFunctorPlus_obj_iso
    ((DerivedCategory.Plus.singleFunctor C 0).obj F) 0
  let GL := (G.mapHomologicalComplex (.up ℤ)).obj L
  have h₁ : L.d (-1) 0 = 0 := (L.isZero_of_isStrictlyGE 0 (-1)).eq_of_src _ _
  have h₂ : GL.d (-1) 0 = 0 := by
    change G.map (L.d (-1) 0) = 0
    rw [h₁, G.map_zero]
  have hk : IsLimit (KernelFork.ofι (G.map (L.iCycles 0)) (by
      rw [← G.map_comp, L.iCycles_d, G.map_zero]) : KernelFork (G.map (L.d 0 1))) :=
    KernelFork.mapIsLimit _ (L.cyclesIsKernel 0 1 (by simp)) G
  exact ⟨(DerivedCategory.homologyFunctor D 0).mapIso e₂ ≪≫
    (DerivedCategory.homologyFunctorFactors D 0).app GL ≪≫
    (GL.isoHomologyπ (-1) 0 (by simp) h₂).symm ≪≫
    IsLimit.conePointUniqueUpToIso (GL.cyclesIsKernel 0 1 (by simp)) hk ≪≫
    G.mapIso (L.isoHomologyπ (-1) 0 (by simp) h₁ ≪≫
      ((DerivedCategory.homologyFunctorFactors C 0).app L).symm ≪≫
      (DerivedCategory.homologyFunctor C 0).mapIso e₁ ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app F)⟩

/-- If every object of `C` is zero, `G` kills every object of `D⁺(C)`. -/
theorem isZero_rightDerivedFunctorPlus_obj_of_isZero_map (h : ∀ X : C, IsZero (G.obj X))
    (K : DerivedCategory.Plus C) : IsZero (G.rightDerivedFunctorPlus.obj K) := by
  obtain ⟨n, hn⟩ := K.property
  have : K.IsGE n := (DerivedCategory.Plus.isGE_ι_obj_iff K n).1 ⟨hn.1⟩
  obtain ⟨L, -, -, -, ⟨e⟩⟩ := G.exists_rightDerivedFunctorPlus_obj_iso K n
  refine IsZero.of_full_of_faithful_of_isZero DerivedCategory.Plus.ι _ (IsZero.of_iso
    (Functor.map_isZero _ ((IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _
      fun i ↦ (h (L.X i)).eq_of_src _ _))) e)

end CategoryTheory.Functor

/-- If every object of `C` is zero, so is every object of `D⁺(C)`. -/
theorem DerivedCategory.Plus.isZero_of_forall_isZero {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (h : ∀ X : C, IsZero X) (Y : DerivedCategory.Plus C) : IsZero Y := by
  obtain ⟨Z, ⟨e⟩⟩ : ∃ Z, Nonempty (DerivedCategory.Plus.Qh.obj Z ≅ Y) :=
    ⟨_, ⟨DerivedCategory.Plus.Qh.objObjPreimageIso Y⟩⟩
  refine IsZero.of_iso ?_ e.symm
  refine Functor.map_isZero _
    (IsZero.of_full_of_faithful_of_isZero (HomotopyCategory.Plus.ι _) Z ?_)
  obtain ⟨K, hK⟩ := HomotopyCategory.quotient_obj_surjective Z.obj
  change IsZero Z.obj
  rw [← hK]
  exact Functor.map_isZero _ ((IsZero.iff_id_eq_zero K).2 (HomologicalComplex.hom_ext _ _
    fun n ↦ (h (K.X n)).eq_of_src _ _))

namespace SheafOfModules

variable {X : TopCat.{u}} (𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The sections of a sheaf of `𝒪`-modules over the empty open set form the zero module. -/
lemma subsingleton_val_obj_bot (P : SheafOfModules.{u} 𝒪) : Subsingleton (P.val.obj (op ⊥)) :=
  ((Types.isTerminalEquivUnique _).toFun
    ((TopCat.Sheaf.isTerminalOfEmpty ((SheafOfModules.toSheaf 𝒪).obj P :
      TopCat.Sheaf AddCommGrpCat.{u} X)).isTerminalObj
        (CategoryTheory.forget AddCommGrpCat))).instSubsingleton

/-- Two morphisms of sheaves of `𝒪`-modules agreeing on every nonempty open set are equal. -/
lemma hom_ext_of_app_nonempty {P Q : SheafOfModules.{u} 𝒪} {φ ψ : P ⟶ Q}
    (h : ∀ U : Opens X, (U : Set X).Nonempty → φ.val.app (op U) = ψ.val.app (op U)) : φ = ψ := by
  refine hom_ext (PresheafOfModules.hom_ext fun ⟨U⟩ ↦ ?_)
  by_cases hU : (U : Set X).Nonempty
  · exact h U hU
  obtain rfl : U = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.1 hU)
  have := subsingleton_val_obj_bot 𝒪 Q
  exact (ModuleCat.isZero_of_subsingleton (Q.val.obj (op ⊥))).eq_of_tgt _ _

/-- On the empty space every sheaf of `𝒪`-modules is zero. -/
theorem isZero_of_isEmpty [IsEmpty X] (P : SheafOfModules.{u} 𝒪) : IsZero P :=
  (IsZero.iff_id_eq_zero P).2 (hom_ext_of_app_nonempty 𝒪 fun _ ⟨x, _⟩ ↦ isEmptyElim x)

/-- On the empty space `D⁺(∅, 𝒪)` is trivial: every object is zero. -/
theorem isZero_derivedCategoryPlus_of_isEmpty [IsEmpty X]
    [HasDerivedCategory.{w} (SheafOfModules.{u} 𝒪)]
    (K : DerivedCategory.Plus (SheafOfModules.{u} 𝒪)) : IsZero K :=
  DerivedCategory.Plus.isZero_of_forall_isZero (isZero_of_isEmpty 𝒪) K

/-- Over a one-point space a sheaf of `𝒪`-modules is determined by its global sections:
evaluation at `X` is faithful, so `SheafOfModules 𝒪` is not collapsed. -/
theorem faithful_evaluation_top [Subsingleton X] :
    (SheafOfModules.evaluation.{u} 𝒪 (op ⊤)).Faithful where
  map_injective {P Q φ ψ} h := hom_ext_of_app_nonempty 𝒪 fun U hU ↦ by
    obtain rfl : U = ⊤ := Opens.ext hU.eq_univ
    exact h

variable [HasDerivedCategory.{w} (SheafOfModules.{u} 𝒪)]
  [HasDerivedCategory.{w} (ModuleCat.{u} (𝒪.obj.obj (op ⊤)))]
  [EnoughInjectives (SheafOfModules.{u} 𝒪)]

/-- `H⁰(RΓ(X, F[0])) ≅ Γ(X, F)` for a sheaf of `𝒪`-modules `F`. -/
theorem nonempty_homology_derivedGlobalSections_zero_iso (F : SheafOfModules.{u} 𝒪) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ 0).obj ((derivedGlobalSections.{w} 𝒪).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≅
        (SheafOfModules.evaluation 𝒪 (op ⊤)).obj F) :=
  Functor.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso
    (SheafOfModules.evaluation 𝒪 (op ⊤)) F

/-- `H^i(RΓ(X, F[0])) = 0` for `i < 0`: `RΓ` is a right derived functor. -/
theorem isZero_homology_derivedGlobalSections_of_neg (F : SheafOfModules.{u} 𝒪) {i : ℤ}
    (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedGlobalSections.{w} 𝒪).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :=
  (SheafOfModules.evaluation 𝒪 (op ⊤)).isZero_homology_rightDerivedFunctorPlus_singleFunctor_obj
    F hi

end SheafOfModules

namespace TopCat.Sheaf

variable {M N : TopCat.{u}} (f : M ⟶ N)
  [HasDerivedCategory.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)]
  [HasDerivedCategory.{w} (TopCat.Sheaf AddCommGrpCat.{u} N)]

/-- On the empty space `Rf_! K = 0` for every `K ∈ D⁺(∅)`, because `f_!` kills every sheaf. -/
theorem isZero_derivedProperPushforward_obj_of_isEmpty [IsEmpty M]
    (K : DerivedCategory.Plus (TopCat.Sheaf AddCommGrpCat.{u} M)) :
    IsZero ((derivedProperPushforward.{w} f).obj K) :=
  (properPushforward f).isZero_rightDerivedFunctorPlus_obj_of_isZero_map
    (fun F ↦ isZero_properPushforward_obj_of_isEmpty f F) K

/-- `H^i(Rf_!(F[0])) = 0` for `i < 0`: `Rf_!` is a right derived functor. -/
theorem isZero_homology_derivedProperPushforward_of_neg (F : TopCat.Sheaf AddCommGrpCat.{u} M)
    {i : ℤ} (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedProperPushforward.{w} f).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :=
  (properPushforward f).isZero_homology_rightDerivedFunctorPlus_singleFunctor_obj F hi

/-- For proper `f`, `Rf_! ≅ Rf_*` on bounded-below derived categories. -/
theorem nonempty_derivedProperPushforward_iso (hf : IsProperMap f) :
    Nonempty (derivedProperPushforward.{w} f ≅
      (pushforward AddCommGrpCat.{u} f).rightDerivedFunctorPlus) := by
  obtain ⟨e⟩ := nonempty_properPushforward_iso_pushforward f hf
  let eh : (properPushforward f).mapHomotopyCategory (.up ℤ) ≅
      (pushforward AddCommGrpCat.{u} f).mapHomotopyCategory (.up ℤ) :=
    { hom := NatTrans.mapHomotopyCategory e.hom _
      inv := NatTrans.mapHomotopyCategory e.inv _
      hom_inv_id := by
        rw [← NatTrans.mapHomotopyCategory_comp, e.hom_inv_id, NatTrans.mapHomotopyCategory_id]
      inv_hom_id := by
        rw [← NatTrans.mapHomotopyCategory_comp, e.inv_hom_id, NatTrans.mapHomotopyCategory_id] }
  let ep : (properPushforward f).mapHomotopyCategoryPlus ≅
      (pushforward AddCommGrpCat.{u} f).mapHomotopyCategoryPlus :=
    ((HomotopyCategory.plus _).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (HomotopyCategory.Plus.ι _) eh)
  exact ⟨Functor.rightDerivedNatIso (properPushforward f).rightDerivedFunctorPlus _
    (properPushforward f).rightDerivedFunctorPlusUnit
    (pushforward AddCommGrpCat.{u} f).rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso _) (Functor.isoWhiskerRight ep DerivedCategory.Plus.Qh)⟩

end TopCat.Sheaf

namespace TopCat.Sheaf

/-- For proper `f`, `H⁰(Rf_!(F[0])) ≅ f_* F`, stated at the universes `0`/`1` so that a
counterexample can be written out: the degree-`0` part of `Rf_!` is `f_!`, which is `f_*` for
proper `f`. Catches `Rf_!` placed in the wrong degree (composed with a shift) or not derived from
`f_!`.
Catalogue: rt-def-derived-direct-image-compact-supports-rf. -/
theorem nonempty_homology_derivedProperPushforward_zero_iso_of_isProperMap :
    ∀ (M N : TopCat.{0}) (f : M ⟶ N) [HasDerivedCategory.{1} (TopCat.Sheaf AddCommGrpCat.{0} M)]
      [HasDerivedCategory.{1} (TopCat.Sheaf AddCommGrpCat.{0} N)]
      (F : TopCat.Sheaf AddCommGrpCat.{0} M), IsProperMap f →
      Nonempty ((DerivedCategory.Plus.homologyFunctor _ 0).obj
        ((derivedProperPushforward.{1} f).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≅
          (pushforward AddCommGrpCat.{0} f).obj F) := by
  intro M N f _ _ F hf
  obtain ⟨e⟩ := nonempty_properPushforward_iso_pushforward f hf
  have : PreservesFiniteLimits (properPushforward f) := preservesFiniteLimits_of_natIso e.symm
  obtain ⟨e'⟩ := Functor.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso
    (properPushforward f) F
  exact ⟨e' ≪≫ e.app F⟩

end TopCat.Sheaf

namespace CategoryTheory.Functor

/-- For `G` left exact, `Hⁿ(RG(F[-n])) ≅ G F`: `RG` commutes with placing `F` in degree `n`. -/
theorem nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_iso {C D : Type*}
    [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
    [HasDerivedCategory D] (G : C ⥤ D) [G.Additive] [EnoughInjectives C]
    [PreservesFiniteLimits G] (F : C) (n : ℤ) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor D n).obj (G.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C n).obj F)) ≅ G.obj F) := by
  obtain ⟨L, hL, -, ⟨e₁⟩, ⟨e₂⟩⟩ := G.exists_rightDerivedFunctorPlus_obj_iso
    ((DerivedCategory.Plus.singleFunctor C n).obj F) n
  let GL := (G.mapHomologicalComplex (.up ℤ)).obj L
  have h₁ : L.d (n - 1) n = 0 := (L.isZero_of_isStrictlyGE n (n - 1) (by omega)).eq_of_src _ _
  have h₂ : GL.d (n - 1) n = 0 := by
    change G.map (L.d (n - 1) n) = 0
    rw [h₁, G.map_zero]
  have hk : IsLimit (KernelFork.ofι (G.map (L.iCycles n)) (by
      rw [← G.map_comp, L.iCycles_d, G.map_zero]) : KernelFork (G.map (L.d n (n + 1)))) :=
    KernelFork.mapIsLimit _ (L.cyclesIsKernel n (n + 1) (by simp)) G
  exact ⟨(DerivedCategory.homologyFunctor D n).mapIso e₂ ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app GL ≪≫
    (GL.isoHomologyπ (n - 1) n (by simp) h₂).symm ≪≫
    IsLimit.conePointUniqueUpToIso (GL.cyclesIsKernel n (n + 1) (by simp)) hk ≪≫
    G.mapIso (L.isoHomologyπ (n - 1) n (by simp) h₁ ≪≫
      ((DerivedCategory.homologyFunctorFactors C n).app L).symm ≪≫
      (DerivedCategory.homologyFunctor C n).mapIso e₁ ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C n).app F)⟩

end CategoryTheory.Functor

namespace SheafOfModules

/-- `H¹(RΓ(X, F[-1])) ≅ Γ(X, F)`: `RΓ` is hypercohomology of the complex, so the sheaf `F` placed
in degree `1` contributes `Γ(X, F)` to `H¹`. Stated at the universes `0`/`1` so that a
counterexample can be written out. Catches `RΓ(K)` read as the sections `Γ(X, H⁰K)` of the
degree-`0` cohomology sheaf (cohomology of `H⁰K` in place of hypercohomology of `K`), or `RΓ`
placed in the wrong degree. The reading `RΓ(K) = Γ(X, H⁰K)[0]` fails: its `H¹` vanishes.
Catalogue: rt-def-derived-functor-global-sections. -/
theorem nonempty_homology_one_derivedGlobalSections_singleFunctor_one_iso :
    ∀ (X : TopCat.{0}) (𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{0})
      [HasDerivedCategory.{1} (SheafOfModules.{0} 𝒪)]
      [HasDerivedCategory.{1} (ModuleCat.{0} (𝒪.obj.obj (op ⊤)))]
      [EnoughInjectives (SheafOfModules.{0} 𝒪)] (F : SheafOfModules.{0} 𝒪),
      Nonempty ((DerivedCategory.Plus.homologyFunctor _ 1).obj
        ((derivedGlobalSections.{1} 𝒪).obj ((DerivedCategory.Plus.singleFunctor _ 1).obj F)) ≅
          (SheafOfModules.evaluation 𝒪 (op ⊤)).obj F) := by
  intro X 𝒪 _ _ _ F
  exact Functor.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_iso
    (SheafOfModules.evaluation 𝒪 (op ⊤)) F 1

end SheafOfModules

namespace TopCat.Sheaf

/-- On `ℕ` with the lower-set topology every nonempty closed set is an infinite upper set, hence
not compact; so a section of a sheaf whose support is compact vanishes, and `f_!` to a point kills
every sheaf. -/
theorem isZero_properPushforward_obj_withLowerSet
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (Topology.WithLowerSet ℕ))) :
    IsZero ((properPushforward (TopCat.ofHom (ContinuousMap.const (Topology.WithLowerSet ℕ)
      PUnit.unit) : TopCat.of (Topology.WithLowerSet ℕ) ⟶ TopCat.of PUnit.{1})).obj F) := by
  set f : TopCat.of (Topology.WithLowerSet ℕ) ⟶ TopCat.of PUnit.{1} :=
    TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  change IsZero ((presheafToSheaf _ _).obj ((properPushforwardPresheafFunctor f).obj F))
  refine Functor.map_isZero _ (Functor.isZero _ fun U ↦ ?_)
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun s t ↦ ?_⟩
  suffices h : ∀ s : properSupportSections f F U.unop, s = 0 by rw [h s, h t]
  intro s
  refine Subtype.ext (TopCat.Presheaf.section_ext F _ _ _ fun x hx ↦ ?_)
  rw [ZeroMemClass.coe_zero, map_zero]
  by_contra hs
  have hup : ∀ y : Topology.WithLowerSet ℕ, x ≤ y → y ∈ F.presheaf.support s.1 := by
    intro y hxy
    have hy : y ∈ (Opens.map f).obj U.unop := hx
    refine ⟨hy, fun h0 ↦ hs ?_⟩
    obtain ⟨W, hyW, iU, iV, e⟩ := F.presheaf.germ_eq y hy hy s.1 0
      (h0.trans ((F.presheaf.germ _ y hy).hom.map_zero).symm)
    have hxW : x ∈ W := Topology.IsLowerSet.isOpen_iff_isLowerSet.1 W.isOpen hxy hyW
    rw [← F.presheaf.germ_res_apply iU x hxW, e, map_zero, map_zero]
  have hK := s.2 (U.unop : Set PUnit.{1}) (Set.toFinite _).isCompact le_rfl
  obtain ⟨n, hn⟩ := hK.elim_directed_cover
    (fun n : ℕ ↦ {a : Topology.WithLowerSet ℕ | Topology.WithLowerSet.ofLowerSet a < n})
    (fun n ↦ Topology.IsLowerSet.isOpen_iff_isLowerSet.2 fun a b hab ha ↦ lt_of_le_of_lt hab ha)
    (fun a _ ↦ Set.mem_iUnion.2 ⟨_, Nat.lt_succ_self _⟩)
    (Monotone.directed_le fun m n hmn a ha ↦ lt_of_lt_of_le ha (by exact_mod_cast hmn))
  have := hn ⟨hup (Topology.WithLowerSet.toLowerSet
    (Topology.WithLowerSet.ofLowerSet (show Topology.WithLowerSet ℕ from x) + n))
      (Nat.le_add_right _ _), hx⟩
  exact absurd this (by simp)

/-- `Rf_! K = 0` for every `K ∈ D⁺(ℕ)`, `ℕ` with the lower-set topology and `f` the map to a point:
`Γ_c(ℕ, -) = 0` there because no nonempty closed set is compact. Stated at the universes `0`/`1`
with its test space written out. Catches `Rf_!` built from a functor that keeps sections with
non-compact support: `Rf_*` (derived ordinary direct image, hypercohomology of `ℕ`), or `f_!`
with compactness dropped. A definition with `Rf_*` in place of `Rf_!` fails: it is nonzero on the skyscraper `ℤ` at `0`.
Catalogue: rt-def-derived-direct-image-compact-supports-rf. -/
theorem isZero_derivedProperPushforward_obj_withLowerSet :
    ∀ [HasDerivedCategory.{1} (TopCat.Sheaf AddCommGrpCat.{0}
        (TopCat.of (Topology.WithLowerSet ℕ)))]
      [HasDerivedCategory.{1} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1}))]
      (K : DerivedCategory.Plus (TopCat.Sheaf AddCommGrpCat.{0}
        (TopCat.of (Topology.WithLowerSet ℕ)))),
      IsZero ((derivedProperPushforward.{1} (TopCat.ofHom (ContinuousMap.const
        (Topology.WithLowerSet ℕ) PUnit.unit) : TopCat.of (Topology.WithLowerSet ℕ) ⟶
          TopCat.of PUnit.{1})).obj K) := by
  intro _ _ K
  exact (properPushforward _).isZero_rightDerivedFunctorPlus_obj_of_isZero_map
    isZero_properPushforward_obj_withLowerSet K

/-- `ℕ` with the lower-set topology is not Hausdorff: every nonempty open set is a lower set and
so contains `0`, and `0` and `1` cannot be separated. This places the test space of
`isZero_derivedProperPushforward_obj_withLowerSet` outside the source's regime for `Rf_!`
(continuous maps of locally compact Hausdorff spaces). That statement pins `Rf_!` as the right derived
functor of the library's `f_!`, which is defined for every continuous map, and no source fact
is claimed there.
Catalogue: rt-def-derived-direct-image-compact-supports-rf. -/
theorem not_t2Space_withLowerSet_nat : ¬ T2Space (Topology.WithLowerSet ℕ) := by
  intro _
  obtain ⟨U, V, -, hV, h0, h1, hUV⟩ := t2_separation
    (show Topology.WithLowerSet.toLowerSet (0 : ℕ) ≠ Topology.WithLowerSet.toLowerSet 1 by simp)
  have h0V : Topology.WithLowerSet.toLowerSet (0 : ℕ) ∈ V :=
    Topology.IsLowerSet.isOpen_iff_isLowerSet.1 hV
      (show Topology.WithLowerSet.toLowerSet (0 : ℕ) ≤ Topology.WithLowerSet.toLowerSet 1 by
        exact Nat.zero_le 1) h1
  exact Set.disjoint_left.1 hUV h0 h0V

end TopCat.Sheaf
