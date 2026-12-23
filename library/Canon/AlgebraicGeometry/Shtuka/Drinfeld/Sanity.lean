import Canon.AlgebraicGeometry.Shtuka.Drinfeld
import Canon.AlgebraicGeometry.Modules.VectorBundle
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Extensive

namespace ComplementaryLemmas.MeromorphicIso

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme.Modules

variable {Y : Scheme.{u}} {M N P : Y.Modules} {U V W : Y.Opens}

/-- The whole scheme is schematically dense in itself. -/
theorem isSchematicallyDense_top (Y : Scheme.{u}) : Y.IsSchematicallyDense ⊤ := fun V =>
  Function.LeftInverse.injective
    (g := Y.presheaf.map (homOfLE (le_inf le_top le_rfl : V ≤ ⊤ ⊓ V)).op) fun s => by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, Subsingleton.elim (_ ≫ _) (𝟙 _),
      Y.presheaf.map_id]
    rfl

/-- The value of a morphism `M|_U ⟶ N|_U` on an open of `U`, and on an equal one. -/
theorem app_of_eq (f : M.restrict U.ι ⟶ N.restrict U.ι)
    {O₁ O₂ : U.toScheme.Opens} (hO : O₁ = O₂) :
    f.app O₂ = (M.presheaf.map (eqToHom (congrArg (U.ι ''ᵁ ·) hO)).op ≫ f.app O₁ ≫
      N.presheaf.map (eqToHom (congrArg (U.ι ''ᵁ ·) hO.symm)).op :
        Γ(M, U.ι ''ᵁ O₂) ⟶ Γ(N, U.ι ''ᵁ O₂)) := by
  subst hO
  refine Eq.trans ?_ (congrArg₂ (fun (a : Γ(M, U.ι ''ᵁ O₁) ⟶ Γ(M, U.ι ''ᵁ O₁))
    (b : Γ(N, U.ι ''ᵁ O₁) ⟶ Γ(N, U.ι ''ᵁ O₁)) => a ≫ f.app O₁ ≫ b) (M.presheaf.map_id _)
      (N.presheaf.map_id _)).symm
  exact ((Category.id_comp (X := Γ(M, U.ι ''ᵁ O₁)) _).trans
    (Category.comp_id (Y := Γ(N, U.ι ''ᵁ O₁)) _)).symm

theorem image_le (O : U.toScheme.Opens) : U.ι ''ᵁ O ≤ U := by
  simpa using U.ι.image_mono (le_top : O ≤ ⊤)

/-- On the open of `Y` that an open `O` of `U` gives, `sectionMap f` is `f` on `O`. -/
theorem sectionMap_image (f : M.restrict U.ι ⟶ N.restrict U.ι) (O : U.toScheme.Opens) :
    sectionMap f (image_le O) = (f.app O : Γ(M, U.ι ''ᵁ O) ⟶ Γ(N, U.ι ''ᵁ O)) :=
  (app_of_eq f (U.ι.preimage_image_eq O)).symm

theorem eq_image (h : V ≤ U) : ∃ O : U.toScheme.Opens, V = U.ι ''ᵁ O := by
  refine ⟨U.ι ⁻¹ᵁ V, ?_⟩
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 h]

/-- The maps on sections respect composition. -/
theorem sectionMap_comp (f : M.restrict U.ι ⟶ N.restrict U.ι) (g : N.restrict U.ι ⟶ P.restrict U.ι)
    (h : V ≤ U) : sectionMap (f ≫ g) h = sectionMap f h ≫ sectionMap g h := by
  obtain ⟨O, rfl⟩ := eq_image h
  rw [sectionMap_image, sectionMap_image, sectionMap_image]
  rfl

theorem sectionMap_id (h : V ≤ U) : sectionMap (𝟙 (M.restrict U.ι)) h = 𝟙 Γ(M, V) := by
  obtain ⟨O, rfl⟩ := eq_image h
  rw [sectionMap_image]
  rfl

/-- The maps on sections commute with restriction to a smaller open. -/
theorem sectionMap_naturality (f : M.restrict U.ι ⟶ N.restrict U.ι) (h : V ≤ U) (h' : W ≤ V)
    (x : Γ(M, V)) : N.presheaf.map (homOfLE h').op (sectionMap f h x) =
      sectionMap f (h'.trans h) (M.presheaf.map (homOfLE h').op x) := by
  obtain ⟨O, rfl⟩ := eq_image h
  obtain ⟨O', rfl⟩ := eq_image (h'.trans h)
  rw [sectionMap_image, sectionMap_image]
  have hO : O' ≤ O := by
    have := U.ι.preimage_mono h'
    simpa using this
  exact (ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE hO).op) x).symm

/-- The maps on sections are linear. -/
theorem sectionMap_smul (f : M.restrict U.ι ⟶ N.restrict U.ι) (h : V ≤ U) (a : Γ(Y, V))
    (x : Γ(M, V)) : sectionMap f h (a • x) = a • sectionMap f h x := by
  obtain ⟨O, rfl⟩ := eq_image h
  rw [sectionMap_image]
  have := Hom.app_smul f ((U.ι.appIso O).hom a) x
  have e1 : (U.ι.appIso O).inv ((U.ι.appIso O).hom a) = a := Iso.hom_inv_id_apply _ _
  rw [← e1]
  exact this

/-- Restricting to `V` and then to `W ≤ V` is restricting to `W`. -/
noncomputable def restrictLEIso (h : W ≤ U) :
    restrictFunctor U.ι ⋙ restrictFunctor (Y.homOfLE h) ≅ restrictFunctor W.ι :=
  (restrictFunctorComp (Y.homOfLE h) U.ι).symm ≪≫ restrictFunctorCongr (Y.homOfLE_ι h)

theorem image_homOfLE (h : W ≤ U) (O : W.toScheme.Opens) :
    U.ι ''ᵁ (Y.homOfLE h ''ᵁ O) = W.ι ''ᵁ O := by
  rw [← Scheme.Hom.comp_image]
  simp only [Scheme.homOfLE_ι]

theorem restrictLEIso_hom_app_app (h : W ≤ U) (O : W.toScheme.Opens) :
    ((restrictLEIso h).hom.app M).app O =
      M.presheaf.map (eqToHom (image_homOfLE h O).symm).op := by
  have e : (Y.homOfLE h ≫ U.ι) ''ᵁ O = U.ι ''ᵁ (Y.homOfLE h ''ᵁ O) := Scheme.Hom.comp_image _ _ _
  have e' : W.ι ''ᵁ O = (Y.homOfLE h ≫ U.ι) ''ᵁ O := by simp only [Scheme.homOfLE_ι]
  refine Eq.trans (b := M.presheaf.map (eqToHom e).op ≫ M.presheaf.map (eqToHom e').op) rfl ?_
  rw [← M.presheaf.map_comp]
  rfl

theorem restrictLEIso_inv_app_app (h : W ≤ U) (O : W.toScheme.Opens) :
    ((restrictLEIso h).inv.app M).app O =
      M.presheaf.map (eqToHom (image_homOfLE h O)).op := by
  have e : U.ι ''ᵁ (Y.homOfLE h ''ᵁ O) = (Y.homOfLE h ≫ U.ι) ''ᵁ O :=
    (Scheme.Hom.comp_image _ _ _).symm
  have e' : (Y.homOfLE h ≫ U.ι) ''ᵁ O = W.ι ''ᵁ O := by simp only [Scheme.homOfLE_ι]
  refine Eq.trans (b := M.presheaf.map (eqToHom e').op ≫ M.presheaf.map (eqToHom e).op) rfl ?_
  rw [← M.presheaf.map_comp]
  rfl

/-- The restriction of an isomorphism `M|_U ≅ N|_U` to an open `W ≤ U`. -/
noncomputable def restrictIso (e : M.restrict U.ι ≅ N.restrict U.ι) (h : W ≤ U) :
    M.restrict W.ι ≅ N.restrict W.ι :=
  (restrictLEIso h).symm.app M ≪≫ (restrictFunctor (Y.homOfLE h)).mapIso e ≪≫
    (restrictLEIso h).app N

/-- Restriction to a smaller open does not change the maps on sections. -/
theorem sectionMap_restrictIso (e : M.restrict U.ι ≅ N.restrict U.ι) (h : W ≤ U) (h' : V ≤ W) :
    sectionMap (restrictIso e h).hom h' = sectionMap e.hom (h'.trans h) := by
  obtain ⟨O, rfl⟩ := eq_image h'
  have e1 : (restrictIso e h).hom.app O =
      (M.presheaf.map (eqToHom (image_homOfLE h O)).op ≫ e.hom.app (Y.homOfLE h ''ᵁ O) ≫
        N.presheaf.map (eqToHom (image_homOfLE h O).symm).op : Γ(M, W.ι ''ᵁ O) ⟶ Γ(N, W.ι ''ᵁ O)) :=
    congr($(restrictLEIso_inv_app_app h O) ≫ e.hom.app (Y.homOfLE h ''ᵁ O) ≫
      $(restrictLEIso_hom_app_app h O))
  have e2 {V V' : Y.Opens} (f : M.restrict U.ι ⟶ N.restrict U.ι) (hV : V = V') (h : V ≤ U)
      (h' : V' ≤ U) : sectionMap f h' = M.presheaf.map (eqToHom hV).op ≫ sectionMap f h ≫
        N.presheaf.map (eqToHom hV.symm).op := by
    subst hV
    simp
  rw [sectionMap_image, e1, e2 e.hom (image_homOfLE h O) (image_le _), sectionMap_image]
  rfl

/-- An isomorphism given on a smaller schematically dense open. -/
noncomputable def restrictTo (f : PartialIso M N) (hW : Y.IsSchematicallyDense W) (h : W ≤ f.dom) :
    PartialIso M N where
  dom := W
  isSchematicallyDense_dom := hW
  iso := restrictIso f.iso h

/-- Shrinking the open does not change the meromorphic isomorphism. -/
theorem mk_restrictTo (f : PartialIso M N) (hW : Y.IsSchematicallyDense W) (h : W ≤ f.dom) :
    (⟦restrictTo f hW h⟧ : MeromorphicIso M N) = ⟦f⟧ :=
  Quotient.sound ⟨W, hW, le_rfl, h, fun _ hV => sectionMap_restrictIso f.iso h hV⟩

/-- Multiplication by a global section, as an endomorphism of a module. -/
noncomputable def smulHom (M : Y.Modules) (r : Γ(Y, ⊤)) : M ⟶ M where
  val :=
    { app U :=
        letI r' : Y.ringCatSheaf.obj.obj U := Y.presheaf.map (homOfLE le_top).op r
        ModuleCat.ofHom
          { toFun x := r' • x
            map_add' := smul_add r'
            map_smul' c x := by
              rw [RingHom.id_apply, smul_smul, smul_smul]
              congr 1
              exact @mul_comm Γ(Y, U.unop) _ r' c }
      naturality {U V} i := by
        ext x
        refine Eq.trans ?_ (PresheafOfModules.map_smul M.val i _ x).symm
        dsimp
        congr 1
        change _ = (Y.presheaf.map (homOfLE le_top).op ≫ Y.presheaf.map i) r
        rw [← Functor.map_comp]
        rfl }

theorem smulHom_app (M : Y.Modules) (r : Γ(Y, ⊤)) (U : Y.Opens) (x : Γ(M, U)) :
    (smulHom M r).app U x = (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r : Γ(Y, U)) • x :=
  rfl

/-- Multiplication by `1` is the identity. -/
theorem smulHom_one (M : Y.Modules) : smulHom M 1 = 𝟙 M := by
  ext U x
  simp only [smulHom_app, map_one, one_smul, Hom.id_app]
  rfl

theorem smulHom_comp_smulHom (M : Y.Modules) (r s : Γ(Y, ⊤)) :
    smulHom M r ≫ smulHom M s = smulHom M (s * r) := by
  ext U x
  simp only [smulHom_app, map_mul, mul_smul, Hom.comp_app]
  rfl

/-- Multiplication by a unit `u` on `U`, as an automorphism of `M|_U`. -/
noncomputable def unitIso (M : Y.Modules) (U : Y.Opens) (u : Γ(Y, U)ˣ) :
    M.restrict U.ι ≅ M.restrict U.ι where
  hom := smulHom _ (U.topIso.inv u)
  inv := smulHom _ (U.topIso.inv (u⁻¹ : Γ(Y, U)ˣ))
  hom_inv_id := by
    rw [smulHom_comp_smulHom, ← map_mul, Units.inv_mul, map_one, smulHom_one]
  inv_hom_id := by
    rw [smulHom_comp_smulHom, ← map_mul, Units.mul_inv, map_one, smulHom_one]

theorem sectionMap_unitIso (M : Y.Modules) (u : Γ(Y, U)ˣ) (h : V ≤ U) (x : Γ(M, V)) :
    sectionMap (unitIso M U u).hom h x = Y.presheaf.map (homOfLE h).op (u : Γ(Y, U)) • x := by
  obtain ⟨O, rfl⟩ := eq_image h
  rw [sectionMap_image]
  refine Eq.trans (b := (U.ι.appIso O).inv (U.toScheme.presheaf.map (homOfLE le_top).op
    (U.topIso.inv (u : Γ(Y, U)))) • x) rfl ?_
  congr 1
  rw [Scheme.Opens.ι_appIso, Scheme.Opens.topIso_inv]
  exact congrArg (fun f : Γ(Y, U) ⟶ Γ(Y, U.ι ''ᵁ O) => f (u : Γ(Y, U)))
    (Y.presheaf.map_comp (homOfLE (image_le ⊤)).op (homOfLE (U.ι.image_mono le_top)).op).symm

/-- The structure sheaf. -/
noncomputable abbrev structureSheaf (Y : Scheme.{u}) : Y.Modules :=
  SheafOfModules.unit Y.ringCatSheaf

/-- An endomorphism of `𝒪|_U` is multiplication by its value at `1`. -/
theorem sectionMap_structureSheaf
    (f : (structureSheaf Y).restrict U.ι ⟶ (structureSheaf Y).restrict U.ι) (h : V ≤ U)
    (x : Γ(Y, V)) : (sectionMap f h x : Γ(Y, V)) =
      x * Y.presheaf.map (homOfLE h).op (sectionMap f le_rfl (1 : Γ(Y, U)) : Γ(Y, U)) := by
  have h1 := sectionMap_naturality f le_rfl h (1 : Γ(Y, U))
  have h2 := sectionMap_smul f h x (1 : Γ(Y, V))
  have e1 : (structureSheaf Y).presheaf.map (homOfLE h).op (1 : Γ(Y, U)) = (1 : Γ(Y, V)) :=
    map_one (Y.presheaf.map (homOfLE h).op).hom
  rw [e1] at h1
  refine (congrArg _ (mul_one x).symm).trans (h2.trans ?_)
  rw [← h1]
  rfl

theorem sectionMap_one (f : (structureSheaf Y).restrict U.ι ⟶ (structureSheaf Y).restrict U.ι)
    (h : V ≤ U) : (sectionMap f h (1 : Γ(Y, V)) : Γ(Y, V)) =
      Y.presheaf.map (homOfLE h).op (sectionMap f le_rfl (1 : Γ(Y, U)) : Γ(Y, U)) :=
  (sectionMap_structureSheaf f h (1 : Γ(Y, V))).trans (one_mul (M := Γ(Y, V)) _)

/-- The section `f(1)` of the structure sheaf on the domain of `f`. -/
noncomputable def value (f : PartialIso (structureSheaf Y) (structureSheaf Y)) : Γ(Y, f.dom) :=
  sectionMap f.iso.hom le_rfl (1 : Γ(Y, f.dom))

theorem isUnit_value (f : PartialIso (structureSheaf Y) (structureSheaf Y)) :
    IsUnit (value f) := by
  have h := sectionMap_comp f.iso.hom f.iso.inv (le_refl f.dom)
  rw [Iso.hom_inv_id, sectionMap_id] at h
  have h1 := congrArg (fun g : Γ(structureSheaf Y, f.dom) ⟶ Γ(structureSheaf Y, f.dom) =>
    (g (1 : Γ(Y, f.dom)) : Γ(Y, f.dom))) h
  refine IsUnit.of_mul_eq_one _ ((h1.trans (sectionMap_structureSheaf f.iso.inv le_rfl
    (value f))).symm.trans rfl)

/-- Two isomorphisms represent the same meromorphic automorphism of the structure sheaf exactly when
they agree wherever both are defined. -/
theorem mk_eq_mk_iff (f g : PartialIso (structureSheaf Y) (structureSheaf Y)) :
    (⟦f⟧ : MeromorphicIso (structureSheaf Y) (structureSheaf Y)) = ⟦g⟧ ↔
      Y.presheaf.map (homOfLE (inf_le_left : f.dom ⊓ g.dom ≤ f.dom)).op (value f) =
        Y.presheaf.map (homOfLE inf_le_right).op (value g) := by
  have res {A B C : Y.Opens} (h₁ : B ≤ A) (h₂ : C ≤ B) (s : Γ(Y, A)) :
      Y.presheaf.map (homOfLE h₂).op (Y.presheaf.map (homOfLE h₁).op s) =
        Y.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [Quotient.eq]
  constructor
  · rintro ⟨W, hW, hf, hg, e⟩
    apply hW (f.dom ⊓ g.dom)
    have h := ConcreteCategory.congr_hom (e W le_rfl) (1 : Γ(Y, W))
    have h' : Y.presheaf.map (homOfLE hf).op (value f) = Y.presheaf.map (homOfLE hg).op (value g) :=
      ((sectionMap_one f.iso.hom hf).symm.trans h).trans (sectionMap_one g.iso.hom hg)
    rw [res, res]
    have h2 := congrArg (Y.presheaf.map (homOfLE (inf_le_left : W ⊓ (f.dom ⊓ g.dom) ≤ W)).op) h'
    rw [res, res] at h2
    exact h2
  · intro h
    refine ⟨f.dom ⊓ g.dom, isSchematicallyDense_inf f.isSchematicallyDense_dom
      g.isSchematicallyDense_dom, inf_le_left, inf_le_right, fun V hV => ?_⟩
    ext x
    refine (sectionMap_structureSheaf f.iso.hom _ x).trans (Eq.trans ?_
      (sectionMap_structureSheaf g.iso.hom _ x).symm)
    have h2 := congrArg (Y.presheaf.map (homOfLE hV).op) h
    rw [res, res] at h2
    exact congrArg (fun a : Γ(Y, V) => (show Γ(Y, V) from x) * a) h2

/-- Two automorphisms of the structure sheaf that represent the same meromorphic one are equal where
both are defined: schematic density of the opens is what makes this true on every scheme. -/
theorem sectionMap_eq_of_mk_eq (f g : PartialIso (SheafOfModules.unit Y.ringCatSheaf)
    (SheafOfModules.unit Y.ringCatSheaf)) (h : (⟦f⟧ : MeromorphicIso
      (SheafOfModules.unit Y.ringCatSheaf) (SheafOfModules.unit Y.ringCatSheaf)) = ⟦g⟧)
    (hf : V ≤ f.dom) (hg : V ≤ g.dom) : sectionMap f.iso.hom hf = sectionMap g.iso.hom hg := by
  ext x
  refine (sectionMap_structureSheaf f.iso.hom hf x).trans (Eq.trans ?_
    (sectionMap_structureSheaf g.iso.hom hg x).symm)
  have h2 := congrArg (Y.presheaf.map (homOfLE (le_inf hf hg)).op) ((mk_eq_mk_iff f g).1 h)
  simp only [← CommRingCat.comp_apply, ← Functor.map_comp] at h2
  exact congrArg (fun a : Γ(Y, V) => (show Γ(Y, V) from x) * a) h2

/-- A schematically dense open is dense: over an open `V ≠ ∅` that misses it, the restriction
`Γ(V, 𝒪) → Γ(∅, 𝒪) = 0` is not injective. -/
theorem dense_of_isSchematicallyDense (h : Y.IsSchematicallyDense U) : Dense (U : Set Y) := by
  rw [dense_iff_inter_open]
  intro V hV hne
  by_contra hc
  rw [Set.not_nonempty_iff_eq_empty] at hc
  obtain ⟨y, hy⟩ := hne
  have hbot : U ⊓ ⟨V, hV⟩ = (⊥ : Y.Opens) := by
    ext x
    have := Set.ext_iff.1 hc x
    simpa [and_comm] using this
  have h01 : (1 : Γ(Y, ⟨V, hV⟩)) = 0 := by
    apply h ⟨V, hV⟩
    have : Subsingleton Γ(Y, U ⊓ ⟨V, hV⟩) := by rw [hbot]; infer_instance
    exact Subsingleton.elim _ _
  have : Nonempty (⟨V, hV⟩ : Y.Opens) := ⟨⟨y, hy⟩⟩
  exact one_ne_zero h01

/-- On a reduced scheme every dense open is schematically dense. -/
theorem isSchematicallyDense_of_dense [IsReduced Y] (hU : Dense (U : Set Y)) :
    Y.IsSchematicallyDense U := by
  intro V s t hst
  rw [← sub_eq_zero]
  apply eq_zero_of_basicOpen_eq_bot
  have h0 : Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op (s - t) = 0 := by
    rw [map_sub, hst, sub_self]
  have h := Y.basicOpen_res (s - t) (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
  rw [h0, Scheme.basicOpen_zero] at h
  by_contra hne
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne
  obtain ⟨y, hyD, hyU⟩ := hU.inter_open_nonempty _ (Y.basicOpen (s - t)).isOpen ⟨x, hx⟩
  have hy : y ∈ U ⊓ V ⊓ Y.basicOpen (s - t) := ⟨⟨hyU, Y.basicOpen_le (s - t) hyD⟩, hyD⟩
  rw [← h] at hy
  simp at hy

/-- The domain of a representative is not empty when the scheme is not. -/
theorem nonempty_dom [Nonempty Y] (f : PartialIso M N) : Nonempty f.dom :=
  (dense_of_isSchematicallyDense f.isSchematicallyDense_dom).nonempty.to_subtype

variable (M) in
/-- The automorphism of `M|_U` that a unit on a schematically dense open `U` gives. -/
noncomputable def ofUnit (hU : Y.IsSchematicallyDense U) (u : Γ(Y, U)ˣ) : PartialIso M M :=
  ⟨U, hU, unitIso M U u⟩

theorem value_ofUnit (hU : Y.IsSchematicallyDense U) (u : Γ(Y, U)ˣ) :
    value (ofUnit (structureSheaf Y) hU u) = (u : Γ(Y, U)) := by
  refine (sectionMap_unitIso (structureSheaf Y) u le_rfl (1 : Γ(Y, U))).trans ?_
  refine (mul_one (M := Γ(Y, U)) _).trans ?_
  exact congrArg (fun f : Γ(Y, U) ⟶ Γ(Y, U) => f (u : Γ(Y, U))) (Y.presheaf.map_id _)

/-- On an integral scheme the meromorphic automorphisms of the structure sheaf are the nonzero
rational functions: `f` corresponds to the germ of `f(1)` at the generic point. -/
theorem exists_equiv_units_functionField [IsIntegral Y] :
    ∃ e : MeromorphicIso (structureSheaf Y) (structureSheaf Y) ≃ Y.functionFieldˣ,
      ∀ (f : PartialIso (structureSheaf Y) (structureSheaf Y)) [Nonempty f.dom],
        (e ⟦f⟧ : Y.functionField) = Y.germToFunctionField f.dom (value f) := by
  let O := structureSheaf Y
  have mem {U : Y.Opens} (h : Y.IsSchematicallyDense U) : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).2
      (by simpa using (dense_of_isSchematicallyDense h).nonempty)
  let germ (f : PartialIso O O) : Y.functionFieldˣ :=
    ((isUnit_value f).map (Y.presheaf.germ f.dom _ (mem f.isSchematicallyDense_dom)).hom).unit
  have key (f g : PartialIso O O) : germ f = germ g ↔ (⟦f⟧ : MeromorphicIso O O) = ⟦g⟧ := by
    have hfg := mem (isSchematicallyDense_inf f.isSchematicallyDense_dom g.isSchematicallyDense_dom)
    rw [mk_eq_mk_iff, ← (germ_injective_of_isIntegral Y _ hfg).eq_iff, Y.presheaf.germ_res_apply,
      Y.presheaf.germ_res_apply, Units.ext_iff]
    rfl
  refine ⟨Equiv.ofBijective (Quotient.lift germ fun f g h => (key f g).2 (Quotient.sound h))
    ⟨?_, fun a => ?_⟩, fun f _ => rfl⟩
  · rintro ⟨f⟩ ⟨g⟩ h
    exact (key f g).1 h
  · obtain ⟨U, -, u, hU, ha, hu⟩ := exists_isUnit_germ_eq Y a a.ne_zero
    have hd : Dense (U : Set Y) := U.isOpen.dense (Set.nonempty_coe_sort.1 hU)
    refine ⟨⟦ofUnit O (isSchematicallyDense_of_dense hd) hu.unit⟧, Units.ext ?_⟩
    refine (congrArg (Y.germToFunctionField U) ?_).trans ha
    exact value_ofUnit _ _

/-- A vector bundle of rank `n` is isomorphic to `𝒪^n` on an open around every point. -/
theorem exists_restrict_iso_free {n : ℕ} (h : M.IsVectorBundleOfRank n) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ Nonempty (M.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n))) := by
  obtain ⟨q, hq, hI⟩ := h
  obtain ⟨V, f, ⟨i, ⟨g⟩⟩, hy⟩ := q.coversTop ⊤ y trivial
  let U : Y.Opens := q.X i
  refine ⟨U, g.le hy, ⟨?_⟩⟩
  let v : (U : Scheme.{u}) ⟶ U := Y.homOfLE le_rfl
  let F : SheafOfModules (Y.ringCatSheaf.over U) ⥤ SheafOfModules (U : Scheme.{u}).ringCatSheaf :=
    (overEquiv U).functor ⋙ restrictFunctor v
  let iso : SheafOfModules.overFunctor Y.ringCatSheaf U ⋙ F ≅ restrictFunctor U.ι :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (overFunctorEquiv _) _ ≪≫
      (restrictFunctorComp _ _).symm ≪≫ restrictFunctorCongr (by simp [v])
  have : PreservesColimitsOfSize.{u, u} (restrictFunctor v) := inferInstance
  have : PreservesColimitsOfShape (Discrete (q.generators i).I) F := by
    have h : PreservesColimitsOfShape (Discrete (q.generators i).I)
      ((overEquiv U).functor ⋙ restrictFunctor v) := inferInstance
    exact h
  have : IsIso (q.generators i).π := hq.isIso i
  exact (iso.app M).symm ≪≫ F.mapIso (asIso (q.generators i).π).symm ≪≫
    (SheafOfModules.mapFreeIso F (q.generators i).I (restrictUnitIso _).symm).symm ≪≫
    SheafOfModules.freeFunctor.mapIso ((hI i).some.trans Equiv.ulift.symm).toIso

/-- In a preadditive category the identity of a finite coproduct is a sum over the
coordinates. -/
theorem exists_sum_eq_id {C : Type*} [Category C] [Preadditive C] {I : Type*} [Fintype I] {X : C}
    (c : Cofan fun _ : I => X) (hc : IsColimit c) :
    ∃ π : I → (c.pt ⟶ X), ∑ i, π i ≫ c.inj i = 𝟙 c.pt := by
  classical
  refine ⟨fun i => Cofan.IsColimit.desc hc fun j => if j = i then 𝟙 X else 0,
    Cofan.IsColimit.hom_ext hc _ _ fun j => ?_⟩
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [Cofan.IsColimit.fac_assoc, if_pos rfl, Category.id_comp, Category.comp_id]
  · intro i _ hi
    rw [Cofan.IsColimit.fac_assoc, if_neg hi.symm, zero_comp]
  · exact fun h => (h (Finset.mem_univ j)).elim

/-- A section of `𝒪^n` vanishes when its coordinates do. -/
theorem eq_zero_of_free {n : ℕ} (V : Y.Opens)
    (x : Γ(SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin n)), V))
    (h : ∀ π : SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin n)) ⟶
      SheafOfModules.unit Y.ringCatSheaf, Scheme.Modules.Hom.app π V x = 0) : x = 0 := by
  let F : Y.Modules := SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin n))
  obtain ⟨π, hπ⟩ := exists_sum_eq_id (C := SheafOfModules Y.ringCatSheaf) _
    (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) (ULift.{u} (Fin n)))
  let ev : (F ⟶ F) →+ Γ(F, V) := ⟨⟨fun f => f.app V x, rfl⟩, fun _ _ => rfl⟩
  have h1 : ev (𝟙 F) = 0 := by
    refine (congrArg ev hπ.symm).trans ((map_sum ev _ _).trans
      (Finset.sum_eq_zero fun i _ => ?_))
    let ι : Γ(SheafOfModules.unit Y.ringCatSheaf, V) ⟶ Γ(F, V) :=
      Scheme.Modules.Hom.app (SheafOfModules.ιFree i) V
    exact (congrArg ι (h (π i))).trans (map_zero ι.hom)
  exact h1

/-- A section of a vector bundle is determined by its restriction to a schematically dense open. -/
theorem res_injective {n : ℕ} (hN : N.IsVectorBundleOfRank n) (hW : Y.IsSchematicallyDense W)
    (V : Y.Opens) :
    Function.Injective (N.presheaf.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine TopCat.Presheaf.IsSheaf.section_ext N.isSheaf fun y hy => ?_
  obtain ⟨U, hyU, ⟨e⟩⟩ := exists_restrict_iso_free hN y
  let O := U.ι ⁻¹ᵁ V
  have hV : U.ι ''ᵁ O ≤ V := U.ι.image_preimage_le V
  refine ⟨U.ι ''ᵁ O, hV, ⟨⟨y, hyU⟩, hy, rfl⟩, ?_⟩
  rw [map_zero]
  let x' : Γ(N.restrict U.ι, O) := N.presheaf.map (homOfLE hV).op x
  have hx' : e.hom.app O x' = 0 := by
    refine eq_zero_of_free O _ fun π => ?_
    let s : Γ(Y, U.ι ''ᵁ O) := Scheme.Modules.Hom.app π O (e.hom.app O x')
    have hs : s = 0 := by
      let O' := U.ι ⁻¹ᵁ (W ⊓ V)
      have hO : O' ≤ O := U.ι.preimage_mono inf_le_right
      have h0 : (N.restrict U.ι).presheaf.map (homOfLE hO).op x' = 0 := by
        have hO' : U.ι ''ᵁ O' ≤ W ⊓ V := U.ι.image_preimage_le _
        refine Eq.trans ?_ ((congrArg (N.presheaf.map (homOfLE hO').op) hx).trans (map_zero _))
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact congrArg (fun f : Γ(N, V) ⟶ Γ(N, U.ι ''ᵁ O') => f x)
          (N.presheaf.map_comp (homOfLE hV).op (homOfLE (U.ι.image_mono hO)).op).symm
      have h1 : Y.presheaf.map (homOfLE (U.ι.image_mono hO)).op s = 0 :=
        (ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf (e.hom ≫ π)).naturality
          (homOfLE hO).op) x').symm.trans
            ((congrArg (Scheme.Modules.Hom.app (e.hom ≫ π) O') h0).trans (map_zero _))
      have hle : W ⊓ U.ι ''ᵁ O ≤ U.ι ''ᵁ O' := by
        rintro _ ⟨hW, z, hz, rfl⟩
        exact ⟨z, ⟨hW, hz⟩, rfl⟩
      apply hW (U.ι ''ᵁ O)
      have h2 := congrArg (Y.presheaf.map (homOfLE hle).op) h1
      rw [map_zero, ← CommRingCat.comp_apply, ← Functor.map_comp] at h2
      rw [map_zero]
      exact h2
    exact hs
  have h := congrArg (fun f : N.restrict U.ι ⟶ N.restrict U.ι => f.app O x') e.hom_inv_id
  refine Eq.trans h.symm ((congrArg (e.inv.app O) hx').trans (map_zero _))

/-- A morphism of modules restricts to itself on sections. -/
theorem sectionMap_map (a : M ⟶ N) (h : V ≤ U) :
    sectionMap ((restrictFunctor U.ι).map a) h = a.app V := by
  obtain ⟨O, rfl⟩ := eq_image h
  rw [sectionMap_image]
  rfl

/-- Two isomorphisms into a vector bundle represent the same meromorphic isomorphism exactly when
they agree wherever both are defined. -/
theorem mk_eq_mk_iff_of_isVectorBundleOfRank {n : ℕ} (hN : N.IsVectorBundleOfRank n)
    (f g : PartialIso M N) : (⟦f⟧ : MeromorphicIso M N) = ⟦g⟧ ↔
      ∀ (V : Y.Opens) (hf : V ≤ f.dom) (hg : V ≤ g.dom),
        sectionMap f.iso.hom hf = sectionMap g.iso.hom hg := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨W, hW, hf, hg, e⟩ V hVf hVg
    ext x
    apply res_injective hN hW V
    rw [sectionMap_naturality, sectionMap_naturality, e _ inf_le_left]
  · intro h
    exact ⟨f.dom ⊓ g.dom, isSchematicallyDense_inf f.isSchematicallyDense_dom
      g.isSchematicallyDense_dom, inf_le_left, inf_le_right, fun V hV => h V _ _⟩

/-- A morphism `M|_U ⟶ N|_U` is determined by its maps on sections. -/
theorem hom_ext_sectionMap {f g : M.restrict U.ι ⟶ N.restrict U.ι}
    (h : ∀ (V : Y.Opens) (hV : V ≤ U), sectionMap f hV = sectionMap g hV) : f = g := by
  ext1 O
  exact (sectionMap_image f O).symm.trans ((h _ _).trans (sectionMap_image g O))

/-- Multiplication by a global section `r` restricts to multiplication by `r|_U`. -/
theorem map_smulHom (M : Y.Modules) (r : Γ(Y, ⊤)) (u : Γ(Y, U)ˣ)
    (hu : (u : Γ(Y, U)) = Y.presheaf.map (homOfLE le_top).op r) :
    (restrictFunctor U.ι).map (smulHom M r) = (unitIso M U u).hom := by
  refine hom_ext_sectionMap fun V hV => ?_
  ext x
  rw [sectionMap_map, sectionMap_unitIso, smulHom_app, hu, ← CommRingCat.comp_apply,
    ← Functor.map_comp]
  rfl

/-- The composite of two partial isomorphisms, on the meet of their domains. -/
noncomputable def comp (f : PartialIso M N) (g : PartialIso N P) : PartialIso M P where
  dom := f.dom ⊓ g.dom
  isSchematicallyDense_dom :=
    isSchematicallyDense_inf f.isSchematicallyDense_dom g.isSchematicallyDense_dom
  iso := restrictIso f.iso inf_le_left ≪≫ restrictIso g.iso inf_le_right

theorem sectionMap_comp_iso (f : PartialIso M N) (g : PartialIso N P) (h : V ≤ (comp f g).dom)
    (hf : V ≤ f.dom) (hg : V ≤ g.dom) :
    sectionMap (comp f g).iso.hom h = sectionMap f.iso.hom hf ≫ sectionMap g.iso.hom hg := by
  have h' : V ≤ f.dom ⊓ g.dom := h
  exact (sectionMap_comp _ _ h').trans (congrArg₂ _ (sectionMap_restrictIso f.iso inf_le_left h')
    (sectionMap_restrictIso g.iso inf_le_right h'))

/-- The composite of meromorphic isomorphisms `M ⇢ N ⇢ P`. -/
noncomputable def trans : MeromorphicIso M N → MeromorphicIso N P → MeromorphicIso M P :=
  Quotient.map₂ comp (by
    rintro f f' ⟨W, hW, hf, hf', e⟩ g g' ⟨W', hW', hg, hg', e'⟩
    refine ⟨W ⊓ W', isSchematicallyDense_inf hW hW', inf_le_inf hf hg, inf_le_inf hf' hg',
      fun V hV => ?_⟩
    have h := hV.trans inf_le_left
    have h' := hV.trans inf_le_right
    refine (sectionMap_comp_iso f g _ (h.trans hf) (h'.trans hg)).trans (Eq.trans ?_
      (sectionMap_comp_iso f' g' _ (h.trans hf') (h'.trans hg')).symm)
    rw [e V h, e' V h'])

/-- A meromorphic isomorphism followed by its inverse is the identity. -/
theorem trans_symm (f : PartialIso M N) :
    trans ⟦f⟧ ⟦⟨f.dom, f.isSchematicallyDense_dom, f.iso.symm⟩⟧ =
      (⟦⟨⊤, isSchematicallyDense_top Y, Iso.refl _⟩⟧ : MeromorphicIso M M) := by
  refine Quotient.sound ⟨f.dom, f.isSchematicallyDense_dom, le_inf le_rfl le_rfl, le_top,
    fun V hV => (sectionMap_comp_iso f _ _ hV hV).trans ?_⟩
  refine (sectionMap_comp f.iso.hom f.iso.inv hV).symm.trans ?_
  rw [Iso.hom_inv_id, sectionMap_id]
  exact (sectionMap_id _).symm

/-- On a nonempty scheme the structure sheaf is not meromorphically isomorphic to zero: the two
differ on every nonempty open. -/
theorem isEmpty_meromorphicIso_of_isZero [Nonempty Y] (hN : IsZero N) :
    IsEmpty (MeromorphicIso (structureSheaf Y) N) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨f, -⟩ := Quotient.exists_rep φ
  obtain ⟨y, hy⟩ := nonempty_dom f
  have h := sectionMap_comp f.iso.hom f.iso.inv (le_refl f.dom)
  rw [Iso.hom_inv_id, sectionMap_id] at h
  have hN0 (x : Γ(N, f.dom)) : x = 0 := by
    simpa using congrArg (fun f' : N ⟶ N => f'.app f.dom x) (hN.eq_of_src (𝟙 N) 0)
  have h10 : (1 : Γ(Y, f.dom)) = 0 := by
    refine (congrArg (fun k : Γ(structureSheaf Y, f.dom) ⟶ Γ(structureSheaf Y, f.dom) =>
      (k (1 : Γ(Y, f.dom)) : Γ(Y, f.dom))) h).trans ?_
    refine (congrArg (sectionMap f.iso.inv le_rfl) (hN0 _)).trans (map_zero _)
  have : Nonempty f.dom := ⟨⟨y, hy⟩⟩
  exact one_ne_zero h10

end ComplementaryLemmas.MeromorphicIso

namespace AlgebraicGeometry.ShtukaSanity

universe u

open CategoryTheory Limits CartesianMonoidalCategory Scheme.Modules ComplementaryLemmas
  ComplementaryLemmas.MeromorphicIso

variable {p : ℕ} [Fact p.Prime]

/-- `Frob_S × 1` is the Frobenius on the first factor. -/
theorem frobeniusProdId_fst (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) :
    S.frobeniusProdId p hS X ≫ prod.fst = prod.fst ≫ S.absoluteFrobenius p hS := by
  simp [Scheme.frobeniusProdId]

/-- `Frob_S × 1` is the identity on the second factor. -/
theorem frobeniusProdId_snd (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) :
    S.frobeniusProdId p hS X ≫ prod.snd = prod.snd := by
  simp [Scheme.frobeniusProdId]

/-- The whole space is fiberwise dense (also when some fibers are empty). -/
theorem isFiberwiseDense_top {Y S : Scheme.{u}} (f : Y ⟶ S) : f.IsFiberwiseDense ⊤ := by
  intro s
  simp

/-- The empty open is not fiberwise dense on a nonempty scheme. -/
theorem not_isFiberwiseDense_bot {Y S : Scheme.{u}} (f : Y ⟶ S) (y : Y) :
    ¬ f.IsFiberwiseDense ⊥ := by
  intro h
  have := (h (f y)).nonempty (h := ⟨⟨y, rfl⟩⟩)
  simp at this

/-- The identity given on a schematically dense open is defined everywhere: definedness does not
depend on the representative. -/
theorem isDefinedAt_refl {Y : Scheme.{u}} (M : Y.Modules) {U : Y.Opens}
    (hU : Y.IsSchematicallyDense U) (y : Y) :
    MeromorphicIso.IsDefinedAt (M := M) (N := M) ⟦⟨U, hU, Iso.refl _⟩⟧ y :=
  ⟨⟨⊤, isSchematicallyDense_top Y, Iso.refl _⟩, Quotient.sound ⟨U, hU, le_top, le_rfl,
    fun _ _ => (sectionMap_id _).trans (sectionMap_id _).symm⟩, trivial⟩

/-- A vector bundle of rank `n` is a vector bundle
(`Canon.AlgebraicGeometry.Modules.VectorBundle`). -/
theorem isVectorBundle_of_isVectorBundleOfRank {Y : Scheme.{u}} {n : ℕ} {M : Y.Modules}
    (h : M.IsVectorBundleOfRank n) : M.IsVectorBundle := by
  obtain ⟨q, hq, hn⟩ := h
  refine ⟨q, hq, ?_⟩
  constructor
  intro i
  constructor
  exact Finite.of_equiv _ (hn i).some.symm

variable {X : Scheme.{u}} {n : ℕ}

/-- The meromorphic isomorphism of a shtuka is defined somewhere in every nonempty fiber. -/
theorem Shtuka.exists_isDefinedAt {S : Scheme.{u}} {hS : (p : Γ(S, ⊤)) = 0}
    (𝓔 : Shtuka p X n S hS) (y : ↥(S ⨯ X)) : ∃ z : ↥(S ⨯ X),
      (prod.fst : S ⨯ X ⟶ S) z = (prod.fst : S ⨯ X ⟶ S) y ∧ 𝓔.φ.IsDefinedAt z := by
  obtain ⟨f, hf, hd⟩ := 𝓔.isFiberwiseDense
  obtain ⟨z, hz⟩ := (hd ((prod.fst : S ⨯ X ⟶ S) y)).nonempty (h := ⟨⟨y, rfl⟩⟩)
  exact ⟨z.1, z.2, f, hf, hz⟩

/-- The bundle of a shtuka of rank `n` is isomorphic to `𝒪^n` near every point. -/
theorem Shtuka.exists_restrict_iso_free {S : Scheme.{u}} {hS : (p : Γ(S, ⊤)) = 0}
    (𝓔 : Shtuka p X n S hS) (y : ↥(S ⨯ X)) : ∃ U : (S ⨯ X).Opens, y ∈ U ∧
      Nonempty (𝓔.E.restrict U.ι ≅
        SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n))) :=
  ComplementaryLemmas.MeromorphicIso.exists_restrict_iso_free 𝓔.isVectorBundleOfRank y

/-- A shtuka whose `φ` is defined everywhere has no legs. -/
theorem Shtuka.not_isLeg {k : Type u} [Field k] {hk : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0}
    (𝓔 : Shtuka p X n (Spec (CommRingCat.of k)) hk) (h : ∀ y, 𝓔.φ.IsDefinedAt y)
    (x : Spec (CommRingCat.of k) ⟶ X) : ¬ 𝓔.IsLeg x :=
  fun ⟨_, hz⟩ => hz (h _)

/-- A shtuka with no legs over `Spec k` has no legs. -/
theorem Shtuka.WithLegs.not_isLeg_zero {k : Type u} [Field k]
    {hk : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0}
    (𝓔 : Shtuka.WithLegs p X n (Spec (CommRingCat.of k)) hk 0)
    (x : Spec (CommRingCat.of k) ⟶ X) : ¬ 𝓔.toShtuka.IsLeg x :=
  fun ⟨_, hz⟩ => hz (𝓔.isDefinedAt_of_notMem _ fun i => i.elim0)

/-- Every leg of a shtuka with prescribed legs `x₁, …, x_m` lies on one of their graphs. -/
theorem Shtuka.WithLegs.isLeg_mem_legs {k : Type u} [Field k] {m : ℕ}
    {hk : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0}
    (𝓔 : Shtuka.WithLegs p X n (Spec (CommRingCat.of k)) hk m)
    (x : Spec (CommRingCat.of k) ⟶ X) (h : 𝓔.toShtuka.IsLeg x) :
    ∃ i z, prod.lift (𝟙 _) x z ∈ Set.range (prod.lift (𝟙 _) (𝓔.legs i)) := by
  obtain ⟨z, hz⟩ := h
  by_contra hc
  push Not at hc
  exact hz (𝓔.isDefinedAt_of_notMem _ fun i => hc i z)

omit [Fact p.Prime] in
/-- An affine scheme `Spec R` with `p = 0` in `R` has characteristic `p`. -/
theorem spec_natCast_eq_zero (R : Type u) [CommRing R] (h : (p : R) = 0) :
    (p : Γ(Spec (CommRingCat.of R), ⊤)) = 0 := by
  rw [← map_natCast (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom, h, map_zero]

variable (p) in
/-- The point `Spec 𝔽_p`. -/
noncomputable abbrev pt : Scheme.{0} := Spec (CommRingCat.of (ZMod p))

variable (p) in
/-- The affine line `𝔸¹_{𝔽_p} = Spec 𝔽_p[T]`. -/
noncomputable abbrev A1 : Scheme.{0} := Spec (CommRingCat.of (Polynomial (ZMod p)))

omit [Fact p.Prime] in
/-- Any two morphisms to `Spec 𝔽_p` agree. -/
theorem ext_to_pt {Y : Scheme.{0}} (a b : Y ⟶ pt p) : a = b := by
  have h : a.appTop = b.appTop := by
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (ZMod p))).inv]
    ext1
    exact Subsingleton.elim _ _
  rw [← cancel_mono (pt p).toSpecΓ, Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, h]

variable (p) in
/-- The structure map `𝔸¹ ⟶ Spec 𝔽_p`. -/
noncomputable abbrev A1toPt : A1 p ⟶ pt p := Spec.map (CommRingCat.ofHom Polynomial.C)

instance isIso_snd : IsIso (prod.snd : pt p ⨯ A1 p ⟶ A1 p) :=
  ⟨prod.lift (A1toPt p) (𝟙 _), prod.hom_ext (ext_to_pt _ _)
    (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]), prod.lift_snd _ _⟩

instance : Nonempty ↥(pt p ⨯ A1 p) := ⟨inv (prod.snd : pt p ⨯ A1 p ⟶ A1 p)
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial (ZMod p)))⟩

instance : IsIntegral (pt p ⨯ A1 p) := isIntegral_of_isOpenImmersion (prod.snd)

variable (p) in
/-- The coordinate `T` on `Spec 𝔽_p × 𝔸¹`. -/
noncomputable def coordT : Γ(pt p ⨯ A1 p, ⊤) :=
  (prod.snd : pt p ⨯ A1 p ⟶ A1 p).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ZMod p)))).inv Polynomial.X)

variable (p) in
/-- The `𝔽_p`-point `T = a` of `𝔸¹`. -/
noncomputable abbrev evalPt (a : ZMod p) : pt p ⟶ A1 p :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

/-- The unique point of `Spec 𝔽_p` is the zero ideal. -/
theorem pt_asIdeal (z : pt p) : (show PrimeSpectrum (ZMod p) from z).asIdeal = ⊥ :=
  have := (show PrimeSpectrum (ZMod p) from z).isPrime
  Ideal.eq_bot_of_prime _

/-- `(pt, T = a)` lies in `D(T)` iff `a ≠ 0`; more generally a point lies in `D(T)` iff
its image in `𝔸¹` does not contain `T`. -/
theorem mem_basicOpen_coordT (y : ↥(pt p ⨯ A1 p)) :
    y ∈ (pt p ⨯ A1 p).basicOpen (coordT p) ↔
      Polynomial.X ∉ (show PrimeSpectrum (Polynomial (ZMod p)) from
        (prod.snd : pt p ⨯ A1 p ⟶ A1 p) y).asIdeal := by
  rw [coordT, ← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage, basicOpen_eq_of_affine]
  rfl

theorem lift_mem_basicOpen_coordT (x : pt p ⟶ A1 p) (z : pt p) :
    prod.lift (𝟙 _) x z ∈ (pt p ⨯ A1 p).basicOpen (coordT p) ↔
      Polynomial.X ∉ (show PrimeSpectrum (Polynomial (ZMod p)) from x z).asIdeal := by
  rw [mem_basicOpen_coordT, ← Scheme.Hom.comp_apply, prod.lift_snd]

theorem evalPt_mem_iff (a : ZMod p) (z : pt p) :
    Polynomial.X ∉ (show PrimeSpectrum (Polynomial (ZMod p)) from evalPt p a z).asIdeal ↔
      a ≠ 0 := by
  change Polynomial.X ∉ Ideal.comap (Polynomial.evalRingHom a) z.asIdeal ↔ _
  rw [Ideal.mem_comap, pt_asIdeal]
  simp

theorem pt_natCast_eq_zero : (p : Γ(pt p, ⊤)) = 0 := by
  rw [← map_natCast (Scheme.ΓSpecIso (CommRingCat.of (ZMod p))).inv.hom, ZMod.natCast_self,
    map_zero]

instance : Subsingleton ↥(pt p) :=
  ⟨fun a b => PrimeSpectrum.ext ((pt_asIdeal a).trans (pt_asIdeal b).symm)⟩

/-- The free module `𝒪^n` is a vector bundle of rank `n`. -/
theorem isVectorBundleOfRank_free (Y : Scheme.{u}) (n : ℕ) :
    IsVectorBundleOfRank n (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin n))) :=
  ⟨(SheafOfModules.free.generatingSections (R := Y.ringCatSheaf) (ULift.{u} (Fin n))
    ).localGeneratorsData, inferInstance, fun _ => ⟨Equiv.ulift⟩⟩

variable (p) in
/-- `D(T) ⊆ Spec 𝔽_p × 𝔸¹`. -/
noncomputable abbrev domT : (pt p ⨯ A1 p).Opens := (pt p ⨯ A1 p).basicOpen (coordT p)

theorem lift_evalPt_mem (a : ZMod p) (z : pt p) :
    prod.lift (𝟙 _) (evalPt p a) z ∈ domT p ↔ a ≠ 0 := by
  rw [lift_mem_basicOpen_coordT, evalPt_mem_iff]

theorem dense_domT : Dense (domT p : Set ↥(pt p ⨯ A1 p)) :=
  (domT p).isOpen.dense ⟨_, (lift_evalPt_mem 1 (Classical.arbitrary _)).2 one_ne_zero⟩

/-- Multiplication by a global section commutes with module maps. -/
theorem smulHom_naturality {Y : Scheme.{u}} {M N : Y.Modules} (f : M ⟶ N) (r : Γ(Y, ⊤)) :
    f ≫ smulHom N r = smulHom M r ≫ f := by
  ext U x
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, smulHom_app, Hom.app_smul]

/-- `𝒪^{Fin 1} ≅ 𝒪`. -/
noncomputable def freeOneIso (Y : Scheme.{u}) :
    SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 1)) ≅
      SheafOfModules.unit Y.ringCatSheaf :=
  coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => SheafOfModules.unit Y.ringCatSheaf)
variable (p) in
/-- `r·can : (Frob_S × 1)^*𝒪^n ⟶ 𝒪^n`, for a global section `r` of `S × X`. -/
noncomputable def scalarHom (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    (r : Γ(S ⨯ X, ⊤)) : (Scheme.Modules.pullback (S.frobeniusProdId p hS X)).obj
      (SheafOfModules.free (ULift.{u} (Fin n))) ⟶ SheafOfModules.free (ULift.{u} (Fin n)) :=
  (pullbackFreeIso (S.frobeniusProdId p hS X) (ULift.{u} (Fin n))).hom ≫
    smulHom (SheafOfModules.free (R := (S ⨯ X).ringCatSheaf) (ULift.{u} (Fin n))) r

variable (p) in
/-- `r·can : (Frob_S × 1)^*𝒪^n ≅ 𝒪^n` on a schematically dense open on which `r` is
invertible. -/
noncomputable def scalarIso (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    {U : (S ⨯ X).Opens} (hU : (S ⨯ X).IsSchematicallyDense U) (r : Γ(S ⨯ X, ⊤))
    (hr : IsUnit ((S ⨯ X).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r)) :
    PartialIso ((Scheme.Modules.pullback (S.frobeniusProdId p hS X)).obj
      (SheafOfModules.free (ULift.{u} (Fin n)))) (SheafOfModules.free (ULift.{u} (Fin n))) where
  dom := U
  isSchematicallyDense_dom := hU
  iso := (restrictFunctor U.ι).mapIso (pullbackFreeIso _ _) ≪≫ unitIso _ U hr.unit

theorem scalarIso_iso_hom (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    {U : (S ⨯ X).Opens} (hU : (S ⨯ X).IsSchematicallyDense U) (r : Γ(S ⨯ X, ⊤))
    (hr : IsUnit ((S ⨯ X).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r)) :
    (scalarIso p S X hS n hU r hr).iso.hom = (restrictFunctor U.ι).map (scalarHom p S X hS n r) :=
  (congrArg _ (map_smulHom _ r hr.unit rfl).symm).trans (Functor.map_comp _ _ _).symm

theorem sectionMap_scalarIso (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    {U V : (S ⨯ X).Opens} (hU : (S ⨯ X).IsSchematicallyDense U) (r : Γ(S ⨯ X, ⊤))
    (hr : IsUnit ((S ⨯ X).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r)) (h : V ≤ U) :
    sectionMap (scalarIso p S X hS n hU r hr).iso.hom h = (scalarHom p S X hS n r).app V :=
  (congrArg (fun a => sectionMap a h) (scalarIso_iso_hom S X hS n hU r hr)).trans
    (sectionMap_map _ h)

variable (p) in
/-- The rank-`n` shtuka `(𝒪^n, r·can)` over `S` on `X`, for a global section `r` that is
invertible on a fiberwise dense open. -/
noncomputable def scalarShtuka (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    {U : (S ⨯ X).Opens} (hU : (S ⨯ X).IsSchematicallyDense U) (r : Γ(S ⨯ X, ⊤))
    (hr : IsUnit ((S ⨯ X).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r))
    (hd : (prod.fst : S ⨯ X ⟶ S).IsFiberwiseDense U) : Shtuka p X n S hS where
  E := SheafOfModules.free (ULift.{u} (Fin n))
  isVectorBundleOfRank := isVectorBundleOfRank_free _ n
  φ := ⟦scalarIso p S X hS n hU r hr⟧
  isFiberwiseDense := ⟨_, rfl, hd⟩

/-- Conjugating `m` by isomorphisms. -/
theorem conj_shape {C : Type*} [Category C] {A B D : C} (c : A ≅ B) (e : B ≅ D) (m : B ⟶ B)
    (m' : D ⟶ D) (h : e.hom ≫ m' = m ≫ e.hom) :
    e.inv ≫ c.inv ≫ (c.hom ≫ m) ≫ e.hom = m' := by
  simp [← h]

/-- The rank-one shtuka `(𝒪, r·can)` is defined exactly where `r` is invertible. -/
theorem isDefinedAt_scalarShtuka_iff (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (r : Γ(S ⨯ X, ⊤))
    (hU : (S ⨯ X).IsSchematicallyDense ((S ⨯ X).basicOpen r))
    (hr : IsUnit ((S ⨯ X).presheaf.map (homOfLE (le_top : (S ⨯ X).basicOpen r ≤ ⊤)).op r))
    (hd : (prod.fst : S ⨯ X ⟶ S).IsFiberwiseDense ((S ⨯ X).basicOpen r)) (y : ↥(S ⨯ X)) :
    (scalarShtuka p S X hS 1 hU r hr hd).φ.IsDefinedAt y ↔ y ∈ (S ⨯ X).basicOpen r := by
  refine ⟨?_, fun hy => ⟨_, rfl, hy⟩⟩
  rintro ⟨f, hf, hy⟩
  let Y := S ⨯ X
  let e := freeOneIso Y
  let c := pullbackFreeIso (S.frobeniusProdId p hS X) (ULift.{u} (Fin 1))
  let k : PartialIso (structureSheaf Y) (structureSheaf Y) :=
    ⟨f.dom, f.isSchematicallyDense_dom, (restrictFunctor f.dom.ι).mapIso (e.symm ≪≫ c.symm) ≪≫
      f.iso ≪≫ (restrictFunctor f.dom.ι).mapIso e⟩
  have hk : value k = Y.presheaf.map (homOfLE le_top).op r := by
    apply hU f.dom
    have hV : Y.basicOpen r ⊓ f.dom ≤ f.dom := inf_le_right
    have h1 : sectionMap f.iso.hom hV = (scalarHom p S X hS 1 r).app _ :=
      ((mk_eq_mk_iff_of_isVectorBundleOfRank (isVectorBundleOfRank_free _ 1) f _).1 hf
        (Y.basicOpen r ⊓ f.dom) hV inf_le_left).trans (sectionMap_scalarIso S X hS 1 hU r hr _)
    have h2 : e.inv ≫ c.inv ≫ scalarHom p S X hS 1 r ≫ e.hom = smulHom (structureSheaf Y) r := by
      exact conj_shape c e _ _ (smulHom_naturality e.hom r)
    have h3 : sectionMap k.iso.hom hV = (smulHom (structureSheaf Y) r).app _ := by
      refine (sectionMap_comp _ _ hV).trans ((congrArg₂ (· ≫ ·) (sectionMap_map (e.inv ≫ c.inv) hV)
        ((sectionMap_comp _ _ hV).trans (congrArg₂ (· ≫ ·) h1 (sectionMap_map e.hom hV)))).trans ?_)
      rw [← h2]
      rfl
    refine (sectionMap_one k.iso.hom hV).symm.trans ((ConcreteCategory.congr_hom h3 _).trans ?_)
    refine (mul_one (M := Γ(Y, Y.basicOpen r ⊓ f.dom)) _).trans ?_
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have h := Y.basicOpen_of_isUnit (isUnit_value k)
  rw [hk, Scheme.basicOpen_res] at h
  exact (h.ge hy).2

theorem isFiberwiseDense_domT : (prod.fst : pt p ⨯ A1 p ⟶ pt p).IsFiberwiseDense (domT p) := by
  intro s
  have h : (prod.fst : pt p ⨯ A1 p ⟶ pt p) ⁻¹' {s} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  exact (dense_domT (p := p)).preimage (IsOpen.isOpenMap_subtype_val (h ▸ isOpen_univ))

theorem isUnit_coordT :
    IsUnit ((pt p ⨯ A1 p).presheaf.map (homOfLE (le_top : domT p ≤ ⊤)).op (coordT p)) :=
  RingedSpace.isUnit_res_basicOpen (pt p ⨯ A1 p).toRingedSpace (coordT p)

variable (p) in
/-- The elementary rank-one shtuka `(𝒪, T·can)` over `Spec 𝔽_p` on `𝔸¹_{𝔽_p}`: `φ` is an isomorphism
exactly off `T = 0`. -/
noncomputable def elementaryShtuka : Shtuka p (A1 p) 1 (pt p) pt_natCast_eq_zero :=
  scalarShtuka p (pt p) (A1 p) pt_natCast_eq_zero 1 (isSchematicallyDense_of_dense dense_domT)
    (coordT p) isUnit_coordT isFiberwiseDense_domT

theorem elementaryShtuka_isDefinedAt_iff (y : ↥(pt p ⨯ A1 p)) :
    (elementaryShtuka p).φ.IsDefinedAt y ↔ y ∈ domT p :=
  isDefinedAt_scalarShtuka_iff _ _ _ _ _ _ _ y

/-- The only `𝔽_p`-rational leg of the elementary shtuka is `T = 0`. -/
theorem elementaryShtuka_isLeg_iff (a : ZMod p) :
    (elementaryShtuka p).IsLeg (evalPt p a) ↔ a = 0 := by
  refine (exists_congr fun z => not_congr ((elementaryShtuka_isDefinedAt_iff _).trans
    (lift_evalPt_mem a z))).trans ?_
  simp only [ne_eq, not_not, exists_const]


/-- `Opens.map f.base` preserves `⊤`, so it is final. -/
theorem final_opensMap {Y Z : Scheme.{u}} (f : Y ⟶ Z) :
    (TopologicalSpace.Opens.map f.base).Final := by
  have : PreservesLimit (Functor.empty.{0} Z.Opens) (TopologicalSpace.Opens.map f.base) :=
    preservesTerminal_of_iso _
      { hom := terminal.from _
        inv := homOfLE le_top ≫ (TopologicalSpace.Opens.map f.base).map (terminal.from ⊤)
        hom_inv_id := Subsingleton.elim _ _
        inv_hom_id := Subsingleton.elim _ _ }
  infer_instance

attribute [local instance] final_opensMap

/-- The structure sheaf as a module over itself. -/
noncomputable def structMod (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

/-- The canonical morphism `g^*𝒪 ⟶ 𝒪`. -/
noncomputable def unitMap {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    (Scheme.Modules.pullback g).obj (structMod Z) ⟶ structMod Y :=
  have : (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint :=
    (pullbackPushforwardAdjunction g).isRightAdjoint
  SheafOfModules.pullbackObjUnitToUnit _

/-- The canonical morphism `𝒪 ⟶ g_*𝒪`. -/
noncomputable def eta {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    structMod Z ⟶ (pushforward g).obj (structMod Y) :=
  SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom

theorem homEquiv_unitMap {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    (pullbackPushforwardAdjunction g).homEquiv _ _ (unitMap g) =
      eta g :=
  Equiv.apply_symm_apply _ _

theorem inv_unitMap_comp {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (pullbackComp a b).inv.app _ ≫ (Scheme.Modules.pullback a).map (unitMap b) ≫ unitMap a =
      unitMap (a ≫ b) := by
  apply ((pullbackPushforwardAdjunction (a ≫ b)).homEquiv _ _).injective
  rw [homEquiv_unitMap, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv ((pullbackPushforwardAdjunction b).comp
      (pullbackPushforwardAdjunction a)), conjugateEquiv_pullbackComp_inv, Category.assoc,
    ← (pushforwardComp a b).hom.naturality, ← Category.assoc, ← Adjunction.homEquiv_unit,
    Adjunction.comp_homEquiv]
  dsimp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, homEquiv_unitMap,
    Adjunction.homEquiv_naturality_right, homEquiv_unitMap]
  ext U x
  rfl

/-- The `i`-th basis vector `𝒪 ⟶ 𝒪^I`. -/
noncomputable def ιF {Z : Scheme.{u}} {I : Type u} (i : I) :
    structMod Z ⟶ SheafOfModules.free (R := Z.ringCatSheaf) I :=
  SheafOfModules.ιFree i

theorem ι_pullbackFreeIso {Y Z : Scheme.{u}} (g : Y ⟶ Z) {I : Type u} (i : I) :
    (Scheme.Modules.pullback g).map (ιF i) ≫ (pullbackFreeIso g I).hom = unitMap g ≫ ιF i :=
  have : (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint :=
    (pullbackPushforwardAdjunction g).isRightAdjoint
  SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ i

/-- The abstract shape of `inv_pullbackFreeIso_comp` on one basis vector. -/
theorem basis_coherence {C D E : Type*} [Category C] [Category D] [Category E]
    {A : C ⥤ D} {B : D ⥤ E} {P : C ⥤ E} (γ : P ⟶ A ⋙ B) {u F : C} {u' F' : D} {u'' F'' : E}
    (ι : u ⟶ F) (ι' : u' ⟶ F') (ι'' : u'' ⟶ F'') (pb : A.obj F ⟶ F') (pa : B.obj F' ⟶ F'')
    (pab : P.obj F ⟶ F'') (ub : A.obj u ⟶ u') (ua : B.obj u' ⟶ u'') (uab : P.obj u ⟶ u'')
    (hb : A.map ι ≫ pb = ub ≫ ι') (ha : B.map ι' ≫ pa = ua ≫ ι'')
    (hab : P.map ι ≫ pab = uab ≫ ι'') (hu : γ.app u ≫ B.map ub ≫ ua = uab) :
    P.map ι ≫ γ.app F ≫ B.map pb ≫ pa = P.map ι ≫ pab := by
  rw [reassoc_of% (γ.naturality ι), ← B.map_comp_assoc, hb,
    B.map_comp_assoc, ha, hab, ← hu]
  simp only [Category.assoc]

theorem inv_pullbackFreeIso_comp {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (I : Type u) :
    (pullbackComp a b).inv.app _ ≫ (Scheme.Modules.pullback a).map (pullbackFreeIso b I).hom ≫
      (pullbackFreeIso a I).hom = (pullbackFreeIso (a ≫ b) I).hom := by
  refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback (a ≫ b))
    _ _ (SheafOfModules.isColimitFreeCofan (R := Z.ringCatSheaf) I)) _ _ fun i => ?_
  exact basis_coherence (pullbackComp a b).inv (ιF i) (ιF i) (ιF i) _ _ _ _ _ _
    (ι_pullbackFreeIso b i) (ι_pullbackFreeIso a i) (ι_pullbackFreeIso (a ≫ b) i)
    (inv_unitMap_comp a b)

/-- `pullbackFreeIso` is compatible with `pullbackCongr`. -/
theorem pullbackCongr_pullbackFreeIso {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (I : Type u) :
    (pullbackCongr h).hom.app _ ≫ (pullbackFreeIso g I).hom = (pullbackFreeIso f I).hom := by
  subst h
  exact Category.id_comp _

/-- Conjugating `G'.map (F'.map g)` by a natural isomorphism `e : F ≅ F' ⋙ G'` gives
`F.map g`. -/
theorem natIso_conj {C C' D : Type*} [Category C] [Category C'] [Category D] {F : C ⥤ D}
    {F' : C ⥤ C'} {G' : C' ⥤ D} (e : F ≅ F' ⋙ G') {A B : C} (g : A ⟶ B) {T : D}
    (ψ : F.obj B ⟶ T) : (e.app A).hom ≫ G'.map (F'.map g) ≫ (e.app B).inv ≫ ψ = F.map g ≫ ψ :=
  by simpa using (e.hom.naturality_assoc g ((e.app B).inv ≫ ψ)).symm

/-- The abstract shape of the right-hand side of the level-structure compatibility. -/
theorem compat_shape {C D : Type*} [Category C] [Category D] {F0 F1 F2 F3 : C ⥤ D}
    (α : F0 ≅ F1) (β : F1 ≅ F2) (γ : F2 ≅ F3) (E : C) {Q P4 T : D} (y : F0.obj E ⟶ F3.obj E)
    (hy : y = ((α ≪≫ β ≪≫ γ).app E).hom) (m : F0.obj E ⟶ Q)
    (ψ : Q ⟶ T) (r : F3.obj E ⟶ P4) (s : P4 ⟶ T) (q1 : F1.obj E ⟶ T) (q2 : F2.obj E ⟶ T)
    (H1 : α.inv.app E ≫ m ≫ ψ = q1) (H2 : β.hom.app E ≫ q2 = q1)
    (H3 : γ.hom.app E ≫ r ≫ s = q2) : m ≫ ψ = y ≫ r ≫ s := by
  simp only [hy, Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, Category.assoc, H3, H2, ← H1,
    Iso.hom_inv_id_app_assoc]

/-- The abstract shape of `pullbackFreeIso_smulHom` on one basis vector. -/
theorem basis_smul_shape {C D : Type*} [Category C] [Category D] (P : C ⥤ D) {u F : C}
    {u' F' : D} (ι : u ⟶ F) (ι' : u' ⟶ F') (pf : P.obj F ⟶ F') (um : P.obj u ⟶ u') (a : u ⟶ u)
    (A : F ⟶ F) (b : u' ⟶ u') (B : F' ⟶ F') (hA : ι ≫ A = a ≫ ι) (hB : ι' ≫ B = b ≫ ι')
    (hι : P.map ι ≫ pf = um ≫ ι') (hu : P.map a ≫ um = um ≫ b) :
    P.map ι ≫ P.map A ≫ pf = P.map ι ≫ pf ≫ B := by
  rw [← P.map_comp_assoc, hA, P.map_comp_assoc, hι, reassoc_of% hu, reassoc_of% hι, hB]

/-- `g^*` of multiplication by `r` on `𝒪` is multiplication by `g^*r`. -/
theorem unitMap_smulHom {Y Z : Scheme.{u}} (g : Y ⟶ Z) (r : Γ(Z, ⊤)) :
    (Scheme.Modules.pullback g).map (smulHom (structMod Z) r) ≫ unitMap g =
      unitMap g ≫ smulHom (structMod Y) (g.appTop r) := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    homEquiv_unitMap]
  ext U x
  revert x
  intro (x : Γ(Z, U))
  change g.app U (Z.presheaf.map (homOfLE le_top).op r * x) =
    Y.presheaf.map (homOfLE le_top).op (g.appTop r) * g.app U x
  rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]
  rfl

/-- `g^*` of multiplication by `r` on `𝒪^I` is multiplication by `g^*r`, through
`pullbackFreeIso`. -/
theorem pullbackFreeIso_smulHom {Y Z : Scheme.{u}} (g : Y ⟶ Z) (I : Type u) (r : Γ(Z, ⊤)) :
    (Scheme.Modules.pullback g).map (smulHom (SheafOfModules.free (R := Z.ringCatSheaf) I) r) ≫
      (pullbackFreeIso g I).hom =
    (pullbackFreeIso g I).hom ≫ smulHom (SheafOfModules.free I) (g.appTop r) := by
  refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback g)
    _ _ (SheafOfModules.isColimitFreeCofan (R := Z.ringCatSheaf) I)) _ _ fun i => ?_
  exact basis_smul_shape (Scheme.Modules.pullback g) (ιF i) (ιF i) _ _ _ _ _ _
    (smulHom_naturality _ _) (smulHom_naturality _ _) (ι_pullbackFreeIso g i)
    (unitMap_smulHom g r)

/-- A level structure puts `S × N` where `φ` is defined: the legs avoid `N`. -/
theorem Shtuka.LevelStructure.isDefinedAt {S : Scheme.{u}} {hS : (p : Γ(S, ⊤)) = 0}
    {𝓔 : Shtuka p X n S hS} {N : Scheme.{u}} {ι : N ⟶ X} [IsClosedImmersion ι]
    (L : 𝓔.LevelStructure ι) (w : ↥(S ⨯ N)) : 𝓔.φ.IsDefinedAt (prod.map (𝟙 S) ι w) := by
  obtain ⟨f, hf, h, -⟩ := L.compat
  refine ⟨f, hf, ?_⟩
  have := h ⟨w, rfl⟩
  rwa [Scheme.Opens.range_ι] at this

instance (a : ZMod p) : IsClosedImmersion (evalPt p a) :=
  IsClosedImmersion.spec_of_surjective _ fun b => ⟨Polynomial.C b, by simp⟩

/-- On `Spec 𝔽_p × Spec 𝔽_p`, `1 × x` factors through the first projection. -/
theorem prodMap_evalPt_apply (a : ZMod p) (w : ↥(pt p ⨯ pt p)) :
    prod.map (𝟙 (pt p)) (evalPt p a) w =
      prod.lift (𝟙 _) (evalPt p a) ((prod.fst : pt p ⨯ pt p ⟶ pt p) w) := by
  have e : prod.map (𝟙 (pt p)) (evalPt p a) =
      (prod.fst : pt p ⨯ pt p ⟶ pt p) ≫ prod.lift (𝟙 _) (evalPt p a) := by
    refine prod.hom_ext ?_ ?_
    · rw [prod.map_fst, Category.assoc, prod.lift_fst]
    · simp only [prod.map_snd, Category.assoc, prod.lift_snd]
      rw [ext_to_pt (prod.snd : pt p ⨯ pt p ⟶ pt p) (prod.fst : pt p ⨯ pt p ⟶ pt p)]
  rw [e, Scheme.Hom.comp_apply]

/-- No level structure at `N = {T = 0}` on the elementary shtuka: `T = 0` is a leg. -/
theorem elementaryShtuka_isEmpty_levelStructure_zero :
    IsEmpty ((elementaryShtuka p).LevelStructure (evalPt p 0)) := by
  refine ⟨fun L => ?_⟩
  let z : pt p := ⟨⊥, Ideal.isPrime_bot⟩
  have h := Shtuka.LevelStructure.isDefinedAt L (prod.lift (𝟙 (pt p)) (𝟙 (pt p)) z)
  rw [prodMap_evalPt_apply] at h
  exact (lift_evalPt_mem 0 _).1 ((elementaryShtuka_isDefinedAt_iff _).1 h) rfl

/-- `T` pulls back to `1` along `1 × (T = 1) : Spec 𝔽_p × Spec 𝔽_p ⟶ Spec 𝔽_p × 𝔸¹`. -/
theorem appTop_coordT_one : (prod.map (𝟙 (pt p)) (evalPt p 1)).appTop (coordT p) = 1 := by
  rw [coordT, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, prod.map_snd,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply
      (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp

/-- `Spec 𝔽_p × {T = 1}` lies in `D(T)`. -/
theorem range_evalPt_one :
    Set.range (prod.map (𝟙 (pt p)) (evalPt p 1)) ⊆ Set.range (domT p).ι := by
  rintro _ ⟨w, rfl⟩
  rw [Scheme.Opens.range_ι, prodMap_evalPt_apply]
  exact (lift_evalPt_mem 1 _).2 one_ne_zero

/-- The pullback of a partial isomorphism that is the restriction of a morphism `a` is the
pullback of `a`. -/
theorem pullbackIso_hom {Y Z : Scheme.{u}} {M N : Y.Modules} (f : PartialIso M N) (a : M ⟶ N)
    (ha : f.iso.hom = (restrictFunctor f.dom.ι).map a) (j : Z ⟶ Y)
    (h : Set.range j ⊆ Set.range f.dom.ι) :
    (f.pullbackIso j h).hom = (Scheme.Modules.pullback j).map a := by
  let l := IsOpenImmersion.lift f.dom.ι j h
  let e : Scheme.Modules.pullback j ≅ restrictFunctor f.dom.ι ⋙ Scheme.Modules.pullback l :=
    pullbackCongr (IsOpenImmersion.lift_fac f.dom.ι j h).symm ≪≫ (pullbackComp l f.dom.ι).symm ≪≫
      Functor.isoWhiskerRight (restrictFunctorIsoPullback f.dom.ι).symm (Scheme.Modules.pullback l)
  change (e.app M).hom ≫ (Scheme.Modules.pullback l).map f.iso.hom ≫ (e.app N).inv = _
  rw [ha]
  exact NatIso.naturality_2 e a

/-- The abstract shape of the scalar step in `pullback_scalarHom_comp`. -/
theorem map_comp_smul_shape {C D : Type*} [Category C] [Category D] (P : C ⥤ D) {A B : C}
    {B' : D} (a : A ⟶ B) (m : B ⟶ B) (q : P.obj B ⟶ B') (m' : B' ⟶ B')
    (h : P.map m ≫ q = q ≫ m') (h' : m' = 𝟙 _) : P.map (a ≫ m) ≫ q = P.map a ≫ q := by
  rw [P.map_comp, Category.assoc, h, h', Category.comp_id]

theorem pullbackFrobeniusIso_hom (S : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) {X N : Scheme.{u}}
    (ι : N ⟶ X) (E : (S ⨯ X).Modules) : (pullbackFrobeniusIso p S hS ι E).hom =
      ((pullbackComp (prod.map (𝟙 S) ι) (S.frobeniusProdId p hS X) ≪≫
        pullbackCongr (S.frobeniusProdId_comm p hS ι) ≪≫
        (pullbackComp (S.frobeniusProdId p hS N) (prod.map (𝟙 S) ι)).symm).app E).hom :=
  rfl

/-- Multiplication by `r` on `𝒪^n` pulls back to the canonical map where `r` is `1`. -/
theorem pullback_scalarHom_comp (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    {N : Scheme.{u}} (ι : N ⟶ X) (r : Γ(S ⨯ X, ⊤)) (hr : (prod.map (𝟙 S) ι).appTop r = 1) :
    (Scheme.Modules.pullback (prod.map (𝟙 S) ι)).map (scalarHom p S X hS n r) ≫
      (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom =
    (pullbackFrobeniusIso p S hS ι (SheafOfModules.free (ULift.{u} (Fin n)))).hom ≫
      (Scheme.Modules.pullback (S.frobeniusProdId p hS N)).map
        (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom ≫
      (pullbackFreeIso (S.frobeniusProdId p hS N) (ULift.{u} (Fin n))).hom := by
  refine (map_comp_smul_shape _ _ _ _ _ (pullbackFreeIso_smulHom _ _ _)
    (by rw [hr]; exact smulHom_one _)).trans ?_
  exact compat_shape (pullbackComp (prod.map (𝟙 S) ι) (S.frobeniusProdId p hS X))
    (pullbackCongr (S.frobeniusProdId_comm p hS ι))
    (pullbackComp (S.frobeniusProdId p hS N) (prod.map (𝟙 S) ι)).symm
    (SheafOfModules.free (ULift.{u} (Fin n))) _ (pullbackFrobeniusIso_hom S hS ι _)
    ((Scheme.Modules.pullback (prod.map (𝟙 S) ι)).map
      (pullbackFreeIso (S.frobeniusProdId p hS X) (ULift.{u} (Fin n))).hom)
    (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom
    ((Scheme.Modules.pullback (S.frobeniusProdId p hS N)).map
      (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom)
    (pullbackFreeIso (S.frobeniusProdId p hS N) (ULift.{u} (Fin n))).hom
    (pullbackFreeIso (prod.map (𝟙 S) ι ≫ S.frobeniusProdId p hS X) (ULift.{u} (Fin n))).hom
    (pullbackFreeIso (S.frobeniusProdId p hS N ≫ prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom
    (inv_pullbackFreeIso_comp _ _ _)
    (pullbackCongr_pullbackFreeIso (S.frobeniusProdId_comm p hS ι) _)
    (inv_pullbackFreeIso_comp _ _ _)

theorem scalarIso_compat (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    {U : (S ⨯ X).Opens} (hU : (S ⨯ X).IsSchematicallyDense U) (r : Γ(S ⨯ X, ⊤))
    (hr : IsUnit ((S ⨯ X).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r)) {N : Scheme.{u}}
    (ι : N ⟶ X) (hι : (prod.map (𝟙 S) ι).appTop r = 1)
    (h : Set.range (prod.map (𝟙 S) ι) ⊆ Set.range (scalarIso p S X hS n hU r hr).dom.ι) :
    (scalarIso p S X hS n hU r hr).pullbackIso (prod.map (𝟙 S) ι) h ≪≫
      pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n)) =
    pullbackFrobeniusIso p S hS ι (SheafOfModules.free (ULift.{u} (Fin n))) ≪≫
      (Scheme.Modules.pullback (S.frobeniusProdId p hS N)).mapIso
        (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))) ≪≫
      pullbackFreeIso (S.frobeniusProdId p hS N) (ULift.{u} (Fin n)) := by
  apply Iso.ext
  refine Eq.trans ?_ (pullback_scalarHom_comp S X hS n ι r hι)
  have e := pullbackIso_hom (scalarIso p S X hS n hU r hr) (scalarHom p S X hS n r)
    (scalarIso_iso_hom S X hS n hU r hr) (prod.map (𝟙 S) ι) h
  exact congrArg (fun a => a ≫ (pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))).hom) e

variable (p) in
/-- The level structure `ψ = can` on `(𝒪^n, r·can)`, when `φ` is given near `S × N` and `r`
is `1` there. -/
noncomputable def scalarLevelStructure (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)
    {U : (S ⨯ X).Opens} (hU : (S ⨯ X).IsSchematicallyDense U) (r : Γ(S ⨯ X, ⊤))
    (hr : IsUnit ((S ⨯ X).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r))
    (hd : (prod.fst : S ⨯ X ⟶ S).IsFiberwiseDense U) {N : Scheme.{u}} (ι : N ⟶ X)
    [IsClosedImmersion ι] (hι : (prod.map (𝟙 S) ι).appTop r = 1)
    (h : Set.range (prod.map (𝟙 S) ι) ⊆ Set.range (scalarIso p S X hS n hU r hr).dom.ι) :
    (scalarShtuka p S X hS n hU r hr hd).LevelStructure ι where
  ψ := pullbackFreeIso (prod.map (𝟙 S) ι) (ULift.{u} (Fin n))
  compat := ⟨scalarIso p S X hS n hU r hr, rfl, h, scalarIso_compat S X hS n hU r hr ι hι h⟩

variable (p) in
/-- The level structure `ψ = can` at `N = {T = 1}` on the elementary shtuka `(𝒪, T·can)`, whose leg
is at `T = 0`; `φ = T·can` is the canonical map on `T = 1`. -/
noncomputable def elementaryLevelStructure : (elementaryShtuka p).LevelStructure (evalPt p 1) :=
  scalarLevelStructure p (pt p) (A1 p) pt_natCast_eq_zero 1 _ (coordT p) isUnit_coordT
    isFiberwiseDense_domT (evalPt p 1) appTop_coordT_one range_evalPt_one

/-- The section `1`. -/
abbrev oneSec (Y : Scheme.{u}) (U : Y.Opens) : Γ(Y, U) := 1

/-- Multiplication by a global section on `𝒪^1` determines the section. -/
theorem smulHom_injective {Y : Scheme.{u}} {r s : Γ(Y, ⊤)}
    (h : smulHom (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 1))) r =
      smulHom (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 1))) s) : r = s := by
  have h' := (cancel_epi (freeOneIso Y).hom).1
    ((smulHom_naturality (freeOneIso Y).hom r).trans
      ((congrArg (fun g => g ≫ (freeOneIso Y).hom) h).trans
        (smulHom_naturality (freeOneIso Y).hom s).symm))
  have := congrArg (fun f : structMod Y ⟶ structMod Y => f.app ⊤ (oneSec Y ⊤)) h'
  change (Y.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op r) * 1 =
    (Y.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op s) * 1 at this
  rw [mul_one, mul_one, Subsingleton.elim (homOfLE _) (𝟙 (⊤ : Y.Opens)), op_id,
    Y.presheaf.map_id] at this
  exact this

/-- The abstract shape of `exists_levelStructure_iff`. -/
theorem scalar_compat_shape {C : Type*} [Category C] (P : C ⥤ C) {A B T : C} (a : A ≅ B)
    (y : A ≅ P.obj B) (cF : P.obj T ≅ T) (ψ₀ : B ≅ T) (m : T ≅ T) (m' : T ⟶ T)
    (H0 : a ≪≫ ψ₀ = y ≪≫ P.mapIso ψ₀ ≪≫ cF) (hm : P.map m.hom ≫ cF.hom = cF.hom ≫ m') :
    a ≪≫ ψ₀ ≪≫ m = y ≪≫ P.mapIso (ψ₀ ≪≫ m) ≪≫ cF ↔ m.hom = m' := by
  have h0 := congrArg Iso.hom H0
  simp only [Iso.trans_hom, Functor.mapIso_hom] at h0
  rw [Iso.ext_iff]
  simp only [Iso.trans_hom, Functor.mapIso_hom, reassoc_of% h0, P.map_comp, Category.assoc, hm]
  constructor
  · intro h
    exact (cancel_epi (y.hom ≫ P.map ψ₀.hom ≫ cF.hom)).1 (by simpa using h)
  · rintro rfl
    rfl

/-- Multiplication by a unit, as an automorphism. -/
noncomputable def smulIso {Y : Scheme.{u}} (M : Y.Modules) (v : Γ(Y, ⊤)ˣ) : M ≅ M where
  hom := smulHom M v
  inv := smulHom M (v⁻¹ : Γ(Y, ⊤)ˣ)
  hom_inv_id := by rw [smulHom_comp_smulHom, Units.inv_mul, smulHom_one]
  inv_hom_id := by rw [smulHom_comp_smulHom, Units.mul_inv, smulHom_one]

variable (p) in
/-- The trivial rank-one shtuka `(𝒪, can)`. -/
noncomputable def unitShtuka (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) : Shtuka p X 1 S hS :=
  scalarShtuka p S X hS 1 (isSchematicallyDense_top _) 1 (by rw [map_one]; exact isUnit_one)
    (isFiberwiseDense_top _)

/-- The level structures on the trivial rank-one shtuka: `ψ = v·can`, for a unit `v` on `S × N`, is
one exactly when `(Frob_S × 1_N)^* v = v`. -/
theorem exists_levelStructure_iff (S X : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) {N : Scheme.{u}}
    (ι : N ⟶ X) [IsClosedImmersion ι] (v : Γ(S ⨯ N, ⊤)ˣ) :
    (∃ L : (unitShtuka p S X hS).LevelStructure ι, L.ψ = pullbackFreeIso (prod.map (𝟙 S) ι)
      (ULift.{u} (Fin 1)) ≪≫ smulIso (SheafOfModules.free (ULift.{u} (Fin 1))) v) ↔
      (S.frobeniusProdId p hS N).appTop v = v := by
  have hr : IsUnit ((S ⨯ X).presheaf.map (homOfLE (le_top : (⊤ : (S ⨯ X).Opens) ≤ ⊤)).op 1) := by
    rw [map_one]; exact isUnit_one
  let g := scalarIso p S X hS 1 (isSchematicallyDense_top _) 1 hr
  have hg : Set.range (prod.map (𝟙 S) ι) ⊆ Set.range g.dom.ι := by
    rw [Scheme.Opens.range_ι]; exact fun _ _ => trivial
  have key := scalar_compat_shape (Scheme.Modules.pullback (S.frobeniusProdId p hS N)) _ _ _ _
    (smulIso (SheafOfModules.free (ULift.{u} (Fin 1))) v) _
    (scalarIso_compat S X hS 1 (isSchematicallyDense_top _) 1 hr ι (map_one _) hg)
    (pullbackFreeIso_smulHom (S.frobeniusProdId p hS N) (ULift.{u} (Fin 1)) v)
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨f, hf, h, e⟩ := L.compat
    have hf' : f.iso.hom = (restrictFunctor f.dom.ι).map (scalarHom p S X hS 1 1) :=
      hom_ext_sectionMap fun V hV =>
        ((mk_eq_mk_iff_of_isVectorBundleOfRank (isVectorBundleOfRank_free _ 1) f g).1 hf V hV
          le_top).trans ((sectionMap_scalarIso S X hS 1 (isSchematicallyDense_top _) 1 hr
            le_top).trans (sectionMap_map _ hV).symm)
    have hfg : f.pullbackIso (prod.map (𝟙 S) ι) h = g.pullbackIso (prod.map (𝟙 S) ι) hg :=
      Iso.ext ((pullbackIso_hom f _ hf' _ h).trans (pullbackIso_hom g _
        (scalarIso_iso_hom S X hS 1 (isSchematicallyDense_top _) 1 hr) _ hg).symm)
    rw [hL, hfg] at e
    exact (smulHom_injective (key.1 e)).symm
  · intro hv
    exact ⟨⟨_, g, rfl, hg, key.2 (congrArg (smulHom _) hv.symm)⟩, rfl⟩

variable (p) in
/-- The point `Spec 𝔽_p(s)`. -/
noncomputable abbrev ptRat : Scheme.{0} := Spec (CommRingCat.of (RatFunc (ZMod p)))

/-- `Spec 𝔽_p(s)` has characteristic `p`. -/
theorem ptRat_natCast_eq_zero : (p : Γ(ptRat p, ⊤)) = 0 :=
  spec_natCast_eq_zero _ (by
    rw [← map_natCast (algebraMap (ZMod p) (RatFunc (ZMod p))), ZMod.natCast_self, map_zero])

variable (p) in
/-- The coordinate `s` on `Spec 𝔽_p(s) × Spec 𝔽_p`. -/
noncomputable def coordS : Γ(ptRat p ⨯ pt p, ⊤) :=
  (prod.fst : ptRat p ⨯ pt p ⟶ ptRat p).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (RatFunc (ZMod p)))).inv RatFunc.X)

/-- `s` is a unit. -/
theorem isUnit_coordS : IsUnit (coordS p) :=
  ((Ne.isUnit (RatFunc.X_ne_zero (K := ZMod p))).map
    (Scheme.ΓSpecIso (CommRingCat.of (RatFunc (ZMod p)))).inv.hom).map _

/-- `Frob × 1` pulls `s` back to `s^p ≠ s`. -/
theorem frobeniusProdId_appTop_coordS :
    ((ptRat p).frobeniusProdId p ptRat_natCast_eq_zero (pt p)).appTop (coordS p) ≠ coordS p := by
  intro h
  rw [coordS, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.frobeniusProdId,
    prod.map_fst, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  let σ : ptRat p ⟶ ptRat p ⨯ pt p :=
    prod.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (RatFunc (ZMod p)))))
  have hσ : ∀ x, σ.appTop ((prod.fst : ptRat p ⨯ pt p ⟶ ptRat p).appTop x) = x := fun x => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, prod.lift_fst]; rfl
  have h1 := congrArg σ.appTop h
  rw [hσ, hσ] at h1
  change ((Scheme.ΓSpecIso (CommRingCat.of (RatFunc (ZMod p)))).inv RatFunc.X) ^ p =
    (Scheme.ΓSpecIso (CommRingCat.of (RatFunc (ZMod p)))).inv RatFunc.X at h1
  rw [← map_pow] at h1
  have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (RatFunc (ZMod p)))).hom h1
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, ← RatFunc.algebraMap_X, ← map_pow] at h2
  have h3 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective _ h2)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h3
  exact (Fact.out : p.Prime).one_lt.ne' h3
/-- The compatibility with `φ` excludes a trivialisation: on the trivial rank-one shtuka `(𝒪, can)`
over `S = Spec 𝔽_p(s)` on `𝔸¹_{𝔽_p}`, at `N = {T = 1}`, the isomorphism `ψ = s·can` is not a level
structure, since `(Frob_S × 1_N)^*` pulls `s` back to `s^p ≠ s`. -/
theorem not_exists_levelStructure :
    ¬ ∃ L : (unitShtuka p (ptRat p) (A1 p) ptRat_natCast_eq_zero).LevelStructure (evalPt p 1),
      L.ψ = pullbackFreeIso (prod.map (𝟙 (ptRat p)) (evalPt p 1)) (ULift.{0} (Fin 1)) ≪≫
        smulIso (SheafOfModules.free (ULift.{0} (Fin 1))) (isUnit_coordS (p := p)).unit :=
  fun h => frobeniusProdId_appTop_coordS ((exists_levelStructure_iff _ _ _ _ _).1 h)

/-- The example `μ = (1)` for the lattices `ℤ ⊇ 2ℤ` in `ℚ`, `t = 2`. -/
theorem isRelativePosition_two :
    Submodule.IsRelativePosition (O := ℤ) (2 : ℚ) (Submodule.span ℤ (Set.range ![(1 : ℚ)]))
      (Submodule.span ℤ (Set.range ![(2 : ℚ)])) ![1] := by
  have hli : LinearIndependent ℤ ![(1 : ℚ)] := linearIndependent_unique_iff.2 (by simp)
  have e : (fun i : Fin 1 => (2 : ℚ) ^ (![(1 : ℤ)] i) • ((Module.Basis.span hli i : _) : ℚ)) =
      ![(2 : ℚ)] := by
    ext i; fin_cases i; simp [Module.Basis.span_apply]
  refine ⟨fun i j _ => by fin_cases i; fin_cases j; exact le_rfl, Module.Basis.span hli, ?_, ?_⟩
  · rw [e]
  · rw [e]; exact linearIndependent_unique_iff.2 (by simp)

/-- The elementary divisors are listed in decreasing order. -/
theorem IsRelativePosition.le {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
    [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] (t : K)
    (L L' : Submodule O V) (μ : Fin 2 → ℤ) (h : Submodule.IsRelativePosition t L L' μ) :
    μ 1 ≤ μ 0 :=
  h.1 (by decide)

/-- The sign convention: `ℤ ⊇ 2ℤ` in `ℚ` (`t = 2`) are not in relative position `(-1)`. -/
theorem not_isRelativePosition_two_neg : ¬ Submodule.IsRelativePosition (O := ℤ) (2 : ℚ)
    (Submodule.span ℤ (Set.range ![(1 : ℚ)])) (Submodule.span ℤ (Set.range ![(2 : ℚ)]))
    ![(-1 : ℤ)] := by
  rintro ⟨-, e, h2, -⟩
  have hmem : (2 : ℚ) ^ (![(-1 : ℤ)] 0) • ((e 0 : _) : ℚ) ∈
      Submodule.span ℤ (Set.range ![(2 : ℚ)]) := by
    rw [h2]; exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
  have h1 : (1 : ℚ) ∈ Submodule.span ℤ (Set.range ![(1 : ℚ)]) :=
    Submodule.subset_span ⟨0, rfl⟩
  have hr := congrArg Subtype.val (e.sum_repr ⟨1, h1⟩)
  simp only [Fin.sum_univ_one, Submodule.coe_smul, zsmul_eq_mul] at ha hr
  simp only [Matrix.cons_val_zero, zpow_neg, zpow_one, smul_eq_mul] at ha
  have key : ((e.repr ⟨1, h1⟩ 0 * a 0 * 4 : ℤ) : ℚ) = 1 := by
    push_cast
    linear_combination hr + 2 * (e.repr ⟨1, h1⟩ 0 : ℚ) * ha
  have key' : e.repr ⟨1, h1⟩ 0 * a 0 * 4 = 1 := by exact_mod_cast key
  have : (4 : ℤ) ∣ 1 := ⟨e.repr ⟨1, h1⟩ 0 * a 0, by linarith⟩
  norm_num at this

/-- Dimension zero: the zero lattices are in relative position `()`. -/
theorem isRelativePosition_bot : Submodule.IsRelativePosition (O := ℤ) (2 : ℚ)
    (⊥ : Submodule ℤ ℚ) ⊥ (![] : Fin 0 → ℤ) :=
  ⟨fun i => i.elim0, Module.Basis.empty _, by simp, linearIndependent_empty_type⟩

/-- For finite `f`, a system of partial Frobenii on `f` is exactly an object of the p.Fr.
category `PartialFrobeniusCover` with total space `V` and covering map `f`. -/
theorem partialFrobeniusSystem_iff {m : ℕ} [NeZero m] {Xs : Fin m → Scheme.{u}}
    {hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0} {V : Scheme.{u}} (f : V ⟶ ∏ᶜ Xs) [IsFinite f] [Etale f]
    (φ : Fin m → (V ⟶ V)) :
    (∃ s : Scheme.PartialFrobeniusSystem (p := p) Xs hXs f, s.φ = φ) ↔
      ∃ (hp : ∀ i, IsPullback (φ i) f f (Scheme.partialFrobenius p Xs hXs i))
        (hc : ∀ i j, φ i ≫ φ j = φ j ≫ φ i) (A : PartialFrobeniusCover p Xs hXs),
        A.obj = ⟨V, f, inferInstance, inferInstance, φ, hp, hc⟩ := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s.isPullback, s.comm, ⟨_, s.prod_eq⟩, rfl⟩
  · rintro ⟨hp, hc, A, hA⟩
    have h := A.property
    rw [hA] at h
    exact ⟨⟨φ, hp, hc, h⟩, rfl⟩

/-- For one factor, the partial Frobenius is the Frobenius of `V`. -/
theorem PartialFrobeniusSystem.φ_zero {Xs : Fin 1 → Scheme.{u}} {hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0}
    {V : Scheme.{u}} {f : V ⟶ ∏ᶜ Xs} [Etale f]
    (s : Scheme.PartialFrobeniusSystem (p := p) (Xs := Xs) (hXs := hXs) (f := f))
    (hV : (p : Γ(V, ⊤)) = 0) : s.φ 0 = V.absoluteFrobenius p hV := by
  have := s.prod_eq
  simpa [List.ofFn_succ] using this

/-- The elementary rank-one shtuka `(𝒪, T·can)` over `Spec 𝔽₂` on `𝔸¹_{𝔽₂}`. -/
noncomputable def elementaryShtukaTwo := elementaryShtuka 2

namespace PrepWitness

/-- The projection `Spec 𝔽_p × 𝔸¹ ⟶ 𝔸¹` is injective on points. -/
theorem snd_injective : Function.Injective (prod.snd : pt p ⨯ A1 p ⟶ A1 p) := by
  intro a b h
  have := congrArg (inv (prod.snd : pt p ⨯ A1 p ⟶ A1 p)) h
  rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at this

/-- The only point of `𝔸¹_{𝔽_p}` whose prime contains `T` is `T = 0`. -/
theorem eq_evalPt_zero (z : pt p) (x : A1 p)
    (hx : Polynomial.X ∈ (show PrimeSpectrum (Polynomial (ZMod p)) from x).asIdeal) :
    evalPt p 0 z = x := by
  have hmax : (RingHom.ker (Polynomial.evalRingHom (0 : ZMod p))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a => ⟨Polynomial.C a, by simp⟩
  have hz : (show PrimeSpectrum (Polynomial (ZMod p)) from evalPt p 0 z).asIdeal =
      RingHom.ker (Polynomial.evalRingHom (0 : ZMod p)) := by
    change Ideal.comap (Polynomial.evalRingHom 0) z.asIdeal = _
    rw [pt_asIdeal]
    rfl
  have hle : RingHom.ker (Polynomial.evalRingHom (0 : ZMod p)) ≤
      (show PrimeSpectrum (Polynomial (ZMod p)) from x).asIdeal := by
    rw [Polynomial.ker_evalRingHom, map_zero, sub_zero, Ideal.span_le,
      Set.singleton_subset_iff]
    exact hx
  exact PrimeSpectrum.ext (hz.trans (hmax.eq_of_le x.isPrime.ne_top hle))

/-- The affine line `𝔸¹_{𝔽_p} = Spec 𝔽_p[T]` has characteristic `p`. -/
theorem affineLine_natCast_eq_zero :
    (p : Γ(Spec (CommRingCat.of (Polynomial (ZMod p))), ⊤)) = 0 :=
  spec_natCast_eq_zero _ (by rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero])

/-- The absolute Frobenius is natural, `F_Y ≫ g = g ≫ F_X`. -/
theorem absoluteFrobenius_comp {X Y : Scheme.{u}} (g : Y ⟶ X) (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) :
    Y.absoluteFrobenius p hY ≫ g = g ≫ X.absoluteFrobenius p hX := by
  refine Scheme.Hom.ext rfl fun U => ?_
  ext s
  change (Y.presheaf.map (𝟙 _)) (g.app U s ^ p) = g.app U (s ^ p)
  rw [map_pow, map_pow, Y.presheaf.map_id]
  rfl

/-- The partial Frobenii commute. -/
theorem partialFrobenius_comm {n : ℕ} (Xs : Fin n → Scheme.{u})
    (hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0) (i j : Fin n) :
    Scheme.partialFrobenius p Xs hXs i ≫ Scheme.partialFrobenius p Xs hXs j =
      Scheme.partialFrobenius p Xs hXs j ≫ Scheme.partialFrobenius p Xs hXs i := by
  unfold Scheme.partialFrobenius
  rw [Limits.Pi.map_comp_map, Limits.Pi.map_comp_map]
  congr 1
  funext l
  by_cases hij : i = j
  · rw [hij]
  by_cases hi : l = i
  · rw [hi, Function.update_self, Function.update_of_ne hij, Category.comp_id,
      Category.id_comp]
  by_cases hj : l = j
  · rw [hj, Function.update_self, Function.update_of_ne (Ne.symm hij), Category.comp_id,
      Category.id_comp]
  rw [Function.update_of_ne hi, Function.update_of_ne hj]

/-- The product of all partial Frobenii of `X_1 × ⋯ × X_n` is the absolute Frobenius of
the product. -/
theorem partialFrobenius_prod {n : ℕ} (Xs : Fin n → Scheme.{u})
    (hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0) (h : (p : Γ(∏ᶜ Xs, ⊤)) = 0) :
    (List.ofFn (α := End (∏ᶜ Xs)) fun i => Scheme.partialFrobenius p Xs hXs i).prod =
      (∏ᶜ Xs).absoluteFrobenius p h := by
  have mulSingle_list_prod : ∀ (a : ∀ j, End (Xs j)) (L : List (Fin n)) (j : Fin n),
      (L.map fun i => Pi.mulSingle i (a i)).prod j = a j ^ L.count j := by
    intro a L j
    induction L with
    | nil => simp only [List.map_nil, List.prod_nil, Pi.one_apply, List.count_nil, pow_zero]
    | cons x L ih =>
      rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih, List.count_cons]
      by_cases hx : x = j
      · subst hx
        simp only [Pi.mulSingle_eq_same, BEq.rfl, ↓reduceIte, pow_succ']
      · simp only [ne_eq, hx, not_false_eq_true, Pi.mulSingle_eq_of_ne', one_mul, beq_iff_eq,
          ↓reduceIte, add_zero]
  let M : (∀ j, End (Xs j)) →* End (∏ᶜ Xs) :=
    { toFun := fun a => Limits.Pi.map a
      map_one' := Limits.Pi.hom_ext _ _ fun _ => by
        simp only [Pi.map_π, Pi.one_apply, End.one_def, Category.comp_id, Category.id_comp]
      map_mul' := fun a b => Limits.Pi.hom_ext _ _ fun _ => by
        simp only [Pi.map_π, Pi.mul_apply, End.mul_def, Category.assoc, Pi.map_π_assoc] }
  let a : ∀ j, End (Xs j) := fun j => (Xs j).absoluteFrobenius p (hXs j)
  have e : ∀ i, (Scheme.partialFrobenius p Xs hXs i : End (∏ᶜ Xs)) =
      M (Pi.mulSingle i (a i)) := fun _ => rfl
  have ha : (List.ofFn fun i => Pi.mulSingle i (a i)).prod = a := by
    funext j
    rw [List.ofFn_eq_map, mulSingle_list_prod,
      List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange j), pow_one]
  simp_rw [e]
  rw [show (List.ofFn fun i => M (Pi.mulSingle i (a i))) =
      (List.ofFn fun i => Pi.mulSingle i (a i)).map M by rw [List.map_ofFn]; rfl]
  rw [← map_list_prod, ha]
  refine Limits.Pi.hom_ext _ _ fun j => ?_
  change Limits.Pi.map a ≫ _ = _
  rw [Limits.Pi.map_π, absoluteFrobenius_comp]

variable (p) in
/-- The plane `𝔸¹ × 𝔸¹` as the product of the family `fun _ : Fin 2 => 𝔸¹`. -/
noncomputable abbrev A1s : Fin 2 → Scheme.{0} := fun _ => A1 p

variable (p) in
/-- The split double cover `V = 𝔸² ⨿ 𝔸²` of `𝔸²`. -/
noncomputable abbrev dbl : Scheme.{0} := ∐ fun _ : Fin 2 => ∏ᶜ A1s p

variable (p) in
/-- The covering map `V = 𝔸² ⨿ 𝔸² ⟶ 𝔸²` (the codiagonal). -/
noncomputable abbrev codiag : dbl p ⟶ ∏ᶜ A1s p := Sigma.desc fun _ => 𝟙 _

instance etale_codiag : Etale (codiag p) :=
  haveI : IsZariskiLocalAtSource @Etale.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance

variable (p) in
/-- `φ_i` on the double cover: `F_i` on each sheet, followed by swapping the sheets. -/
noncomputable def swapFrob (i : Fin 2) : dbl p ⟶ dbl p :=
  Sigma.desc fun k => Scheme.partialFrobenius p (A1s p) (fun _ => affineLine_natCast_eq_zero) i ≫
    Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k.rev

/-- `φ_i` on the `k`-th sheet. -/
@[reassoc (attr := simp)]
theorem ι_swapFrob (i k : Fin 2) :
    Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k ≫ swapFrob p i =
      Scheme.partialFrobenius p (A1s p) (fun _ => affineLine_natCast_eq_zero) i ≫
        Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k.rev := by
  simp [swapFrob]

variable (p) in
/-- The swap of the two sheets. -/
noncomputable def swapSheets : dbl p ⟶ dbl p :=
  Sigma.desc fun k => Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k.rev

instance isIso_swapSheets : IsIso (swapSheets p) :=
  ⟨swapSheets p, by ext; simp [swapSheets], by ext; simp [swapSheets]⟩

/-- Each `φ_i` makes a cartesian square over the partial Frobenius `F_i`. -/
theorem isPullback_swapFrob (i : Fin 2) :
    IsPullback (swapFrob p i) (codiag p) (codiag p)
      (Scheme.partialFrobenius p (A1s p) (fun _ => affineLine_natCast_eq_zero) i) := by
  set F := Scheme.partialFrobenius p (A1s p) (fun _ => affineLine_natCast_eq_zero) i
  have h := IsUniversalColimit.isPullback_of_isColimit_right
    (FinitaryPreExtensive.isUniversal_finiteCoproducts
      (coproductIsCoproduct fun _ : Fin 2 => ∏ᶜ A1s p))
    (fun _ => 𝟙 _) (codiag p) F (fun _ => F) (fun _ => 𝟙 _)
    (fun _ => IsPullback.id_vert F) (coproductIsCoproduct _) (fun _ => by simp)
  have e1 : Cofan.IsColimit.desc (coproductIsCoproduct fun _ : Fin 2 => ∏ᶜ A1s p)
      (fun k => F ≫ (Cofan.mk _ (Sigma.ι fun _ : Fin 2 => ∏ᶜ A1s p)).inj k) =
      Sigma.desc fun k => F ≫ Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k := by
    refine Sigma.hom_ext _ _ fun k => ?_
    simp [Cofan.IsColimit.desc, coproductIsCoproduct]
  have e2 : Cofan.IsColimit.desc (coproductIsCoproduct fun _ : Fin 2 => ∏ᶜ A1s p)
      (fun _ => 𝟙 (∏ᶜ A1s p)) = codiag p := by
    refine Sigma.hom_ext _ _ fun k => ?_
    simp [Cofan.IsColimit.desc, coproductIsCoproduct]
  rw [e1, e2] at h
  have hs : IsPullback (swapSheets p) (codiag p) (codiag p) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by ext; simp [swapSheets]⟩
  have := hs.paste_horiz h
  rw [Category.id_comp] at this
  have e3 : swapFrob p i = swapSheets p ≫
      Sigma.desc fun k => F ≫ Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k := by
    refine Sigma.hom_ext _ _ fun k => ?_
    simp [swapSheets, swapFrob, F]
  rw [e3]
  exact this

variable (p) in
/-- The elementary rank-one shtuka `(𝒪, T·can)` over `Spec 𝔽_p` on `𝔸¹_{𝔽_p}` with its one
leg at `T = 0`: `φ` is an isomorphism off the graph of the point `T = 0`. -/
noncomputable def elementaryShtukaWithLeg :
    Shtuka.WithLegs p (A1 p) 1 (pt p) pt_natCast_eq_zero 1 where
  toShtuka := elementaryShtuka p
  legs _ := evalPt p 0
  isDefinedAt_of_notMem y hy := by
    rw [elementaryShtuka_isDefinedAt_iff, mem_basicOpen_coordT]
    intro hX
    refine hy 0 ⟨(prod.fst : pt p ⨯ A1 p ⟶ pt p) y, snd_injective ?_⟩
    rw [← Scheme.Hom.comp_apply, prod.lift_snd]
    exact eq_evalPt_zero _ _ hX

/-- The split double cover `𝔸² ⨿ 𝔸² ⟶ 𝔸²` of the plane over `𝔽_p`, with the partial Frobenii
`φ_i = swap ∘ (F_i ⨿ F_i)`: each `φ_i` exchanges the two sheets, so the system is not the
pullback of the trivial one. -/
noncomputable def swapPartialFrobeniusSystem :
    Scheme.PartialFrobeniusSystem (p := p) (A1s p) (fun _ => affineLine_natCast_eq_zero)
      (codiag p) where
  φ := swapFrob p
  isPullback := isPullback_swapFrob
  comm i j := by
    ext k
    simp only [ι_swapFrob_assoc, ι_swapFrob, Fin.rev_rev]
    rw [← Category.assoc, partialFrobenius_comm, Category.assoc]
  prod_eq := by
    have hP : (p : Γ(∏ᶜ A1s p, ⊤)) = 0 := by
      rw [← map_natCast (Pi.π (A1s p) 0).appTop.hom, affineLine_natCast_eq_zero, map_zero]
    refine Sigma.hom_ext _ _ fun k => ?_
    rw [← absoluteFrobenius_comp (Sigma.ι (fun _ : Fin 2 => ∏ᶜ A1s p) k) _ hP,
      ← partialFrobenius_prod (A1s p) (fun _ => affineLine_natCast_eq_zero) hP]
    simp [List.ofFn_succ, End.mul_def]

end PrepWitness

/-- The elementary shtuka over `Spec 𝔽₂` on `𝔸¹_{𝔽₂}` with its one leg at `T = 0` (`φ = T·can`
is not defined there: `elementaryShtuka_isLeg_iff`).
Catalogue: nt-def-drinfeld-shtuka. -/
noncomputable def withLegTwo_prepWitness :
    Shtuka.WithLegs 2 (A1 2) 1 (pt 2) pt_natCast_eq_zero 1 :=
  PrepWitness.elementaryShtukaWithLeg 2

/-- The level structure `ψ = can` at `T = 1` on the elementary shtuka over `Spec 𝔽₂`. -/
noncomputable def levelTwo_prepWitness : (elementaryShtuka 2).LevelStructure (evalPt 2 1) :=
  elementaryLevelStructure 2

/-- The split double cover of `𝔸²_{𝔽₂}` with sheet-swapping partial Frobenii.
Catalogue: nt-def-system-of-partial-frobenii-and-1-u-m-partial-frob. -/
noncomputable def swap2_prepWitness :
    Scheme.PartialFrobeniusSystem (p := 2) (PrepWitness.A1s 2)
      (fun _ => PrepWitness.affineLine_natCast_eq_zero) (PrepWitness.codiag 2) :=
  PrepWitness.swapPartialFrobeniusSystem (p := 2)

/-- Agreement with the source: an endomorphism `g` of `X_1 × ⋯ × X_m` is the partial Frobenius
`F_i` iff composing `g` with the `i`-th projection gives that projection followed by
`Frob_{X_i}`, and composing `g` with the `j`-th projection gives that projection for every
`j ≠ i`.
Catalogue: nt-def-partial-frobenius. -/
theorem partialFrobenius_agreement {m : ℕ} (Xs : Fin m → Scheme.{u})
    (hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0) (i : Fin m) (g : ∏ᶜ Xs ⟶ ∏ᶜ Xs) :
    g = Scheme.partialFrobenius p Xs hXs i ↔
      g ≫ Pi.π Xs i = Pi.π Xs i ≫ (Xs i).absoluteFrobenius p (hXs i) ∧
        ∀ j, j ≠ i → g ≫ Pi.π Xs j = Pi.π Xs j := by
  constructor
  · rintro rfl
    exact ⟨by simp [Scheme.partialFrobenius],
      fun j hj => by simp [Scheme.partialFrobenius, Function.update_of_ne hj]⟩
  · rintro ⟨h1, h2⟩
    refine Limits.Pi.hom_ext _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [h1]
      simp [Scheme.partialFrobenius]
    · rw [h2 j hj]
      simp [Scheme.partialFrobenius, Function.update_of_ne hj]

/-- Negative elementary divisors occur: `2ℤ ⊆ ℤ` in `ℚ` (`t = 2`) are in relative position
`(-1)`, since `2⁻¹ · 2 = 1`. At a leg `(Frob_S × 1)^* E` can be larger than `E`, so the `k_i` are
integers, not natural numbers; a definition with `μ : Fin n → ℕ` cannot state this.
Catalogue: nt-con-cocharacter-attached-to-a-shtuka-at-a-leg. -/
theorem isRelativePosition_two_inv :
    Submodule.IsRelativePosition (O := ℤ) (2 : ℚ) (Submodule.span ℤ (Set.range ![(2 : ℚ)]))
      (Submodule.span ℤ (Set.range ![(1 : ℚ)])) ![-1] := by
  have hli : LinearIndependent ℤ ![(2 : ℚ)] := linearIndependent_unique_iff.2 (by simp)
  have e : (fun i : Fin 1 => (2 : ℚ) ^ (![(-1 : ℤ)] i) • ((Module.Basis.span hli i : _) : ℚ)) =
      ![(1 : ℚ)] := by
    ext i; fin_cases i; norm_num [Module.Basis.span_apply]
  refine ⟨fun i j _ => by fin_cases i; fin_cases j; exact le_rfl, Module.Basis.span hli, ?_, ?_⟩
  · rw [e]
  · rw [e]; exact linearIndependent_unique_iff.2 (by simp)

end AlgebraicGeometry.ShtukaSanity
