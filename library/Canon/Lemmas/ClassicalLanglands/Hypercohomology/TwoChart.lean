import Canon.Lemmas.ClassicalLanglands.Hypercohomology.TwoTerm
import Canon.Lemmas.ClassicalLanglands.SixOperations.SplitSections

/-!
# Top hypercohomology on two affine charts

Let two affine opens with affine intersection cover a scheme and let `E`, `M` be sheaves of
modules over constants which split on affine opens, such as quasi-coherent modules.  The
extensions from the opens resolve both, by sheaves adapted to global sections, so the second
hypercohomology of a complex `E ⟶ M` consists of the sections of `M` on the intersection modulo
those on the two opens and the image of those of `E`.

## Main definitions

* `ClassicalLanglands.TwoChart.extend`: the extension from an open.
* `ClassicalLanglands.TwoChart.resolution`: the resolution by extensions.

## Main results

* `ClassicalLanglands.TwoChart.nonempty_hypercohomology_double_equiv`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ClassicalLanglands.TwoChart

variable {R : Type u} [CommRing R]

section Space

variable {X : TopCat.{u}}

/-- Restrictions along two chains agree. -/
theorem map_comp_eq (F : TopCat.Sheaf (ModuleCat.{u} R) X) {A B B' C : (Opens X)ᵒᵖ}
    (a : A ⟶ B) (b : B ⟶ C) (a' : A ⟶ B') (b' : B' ⟶ C) :
    F.obj.map a ≫ F.obj.map b = F.obj.map a' ≫ F.obj.map b' := by
  rw [← F.obj.map_comp, ← F.obj.map_comp, Subsingleton.elim (a ≫ b) (a' ≫ b')]

/-- Intersection with an open. -/
abbrev infFunctor (D : Opens X) : Opens X ⥤ Opens X :=
  Monotone.functor (f := fun W => D ⊓ W) fun _ _ h => inf_le_inf_left D h

/-- Sections on the intersection with an open form a sheaf. -/
theorem isSheaf_extend (D : Opens X) (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    TopCat.Presheaf.IsSheaf ((infFunctor D).op ⋙ F.obj) := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun ι U sf hsf => ?_
  obtain ⟨s, hs, hu⟩ := F.existsUnique_gluing' (fun i => D ⊓ U i) (D ⊓ iSup U)
    (fun i => homOfLE (inf_le_inf_left D (le_iSup U i))) (inf_iSup_eq D U).le sf fun i j => by
      have h : D ⊓ U i ⊓ (D ⊓ U j) ≤ D ⊓ (U i ⊓ U j) := (inf_inf_distrib_left _ _ _).ge
      have hres : ∀ {A B C : Opens X} (a : B ≤ A) (b : C ≤ B) (t : F.obj.obj (op A)),
          F.obj.map (homOfLE b).op (F.obj.map (homOfLE a).op t) =
            F.obj.map (homOfLE (b.trans a)).op t := fun a b t =>
        (ConcreteCategory.congr_hom (F.obj.map_comp _ _) t).symm
      exact ((hres _ h (sf i)).symm.trans ((congrArg (F.obj.map (homOfLE h).op) (hsf i j)).trans
        (hres _ h (sf j))))
  exact ⟨s, hs, hu⟩

/-- The extension from an open: the sections on the intersection with it. -/
def extend (D : Opens X) :
    TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf (ModuleCat.{u} R) X where
  obj F := ⟨(infFunctor D).op ⋙ F.obj, isSheaf_extend D F⟩
  map φ := ⟨Functor.whiskerLeft (infFunctor D).op φ.hom⟩

/-- The restriction to an open, into the extension from it. -/
def extendUnit (D : Opens X) : 𝟭 (TopCat.Sheaf (ModuleCat.{u} R) X) ⟶ extend D where
  app F := ⟨{ app := fun W => F.obj.map (homOfLE (inf_le_right : D ⊓ W.unop ≤ W.unop)).op
              naturality := fun _ _ _ => map_comp_eq F _ _ _ _ }⟩
  naturality _ _ φ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    (φ.hom.naturality _).symm))

/-- The restriction between extensions. -/
def extendMap {D D' : Opens X} (h : D' ≤ D) :
    extend (R := R) D ⟶ extend D' where
  app F := ⟨{ app := fun W => F.obj.map (homOfLE (inf_le_inf_right W.unop h)).op
              naturality := fun _ _ _ => map_comp_eq F _ _ _ _ }⟩
  naturality _ _ φ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    (φ.hom.naturality _).symm))

variable (U₀ U₁ : Opens X)

/-- The sequence of a sheaf and its extensions from two opens and their intersection. -/
def resolution : TopCat.Sheaf (ModuleCat.{u} R) X ⥤
    ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X) where
  obj F := ShortComplex.mk
    (biprod.lift ((extendUnit U₀).app F) ((extendUnit U₁).app F))
    (biprod.desc ((extendMap (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).app F)
      (-(extendMap (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).app F))
    (by
      rw [biprod.lift_desc, Preadditive.comp_neg, add_neg_eq_zero]
      exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W => map_comp_eq F _ _ _ _)))
  map φ :=
    { τ₁ := φ
      τ₂ := biprod.map ((extend U₀).map φ) ((extend U₁).map φ)
      τ₃ := (extend (U₀ ⊓ U₁)).map φ
      comm₁₂ := by
        apply biprod.hom_ext
        · simp only [Category.assoc, biprod.map_fst, biprod.lift_fst, biprod.lift_fst_assoc]
          exact (extendUnit U₀).naturality φ
        · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd, biprod.lift_snd_assoc]
          exact (extendUnit U₁).naturality φ
      comm₂₃ := by
        apply biprod.hom_ext'
        · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
          exact (extendMap _).naturality φ
        · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
            Preadditive.comp_neg, Preadditive.neg_comp, neg_inj]
          exact (extendMap _).naturality φ }
  map_id _ := ShortComplex.hom_ext _ _ rfl (biprod.hom_ext _ _
    ((biprod.map_fst _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((biprod.map_snd _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))) rfl
  map_comp _ _ := ShortComplex.hom_ext _ _ rfl (biprod.hom_ext _ _
    (by simp only [ShortComplex.comp_τ₂, Functor.map_comp, biprod.map_fst, biprod.map_fst_assoc,
      Category.assoc])
    (by simp only [ShortComplex.comp_τ₂, Functor.map_comp, biprod.map_snd, biprod.map_snd_assoc,
      Category.assoc])) rfl

/-- The sections of a sum of two sheaves come from the summands. -/
theorem biprod_app_eq {F G : TopCat.Sheaf (ModuleCat.{u} R) X} (W : Opens X)
    (s : (F ⊞ G).obj.obj (op W)) :
    (biprod.inl : F ⟶ F ⊞ G).hom.app (op W) ((biprod.fst : F ⊞ G ⟶ F).hom.app (op W) s) +
      (biprod.inr : G ⟶ F ⊞ G).hom.app (op W) ((biprod.snd : F ⊞ G ⟶ G).hom.app (op W) s) = s :=
  (LinearMap.congr_fun (congrArg (fun φ : F ⊞ G ⟶ F ⊞ G => (φ.hom.app (op W)).hom) biprod.total) s)

/-- A monomorphism of sheaves is injective on sections. -/
theorem app_injective {F G : TopCat.Sheaf (ModuleCat.{u} R) X} (m : F ⟶ G) [hm : Mono m]
    (W : Opens X) : Function.Injective (m.hom.app (op W)) := by
  let T := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⋙
    (evaluation _ _).obj (op W)
  have : PreservesFiniteLimits T := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 (@Functor.map_mono _ _ _ _ T _ _ _ m hm)

variable {U₀ U₁}

/-- The first component of the restrictions. -/
theorem fst_app_f (F : TopCat.Sheaf (ModuleCat.{u} R) X) (W : Opens X) (s : F.obj.obj (op W)) :
    (biprod.fst : (extend U₀).obj F ⊞ (extend U₁).obj F ⟶ _).hom.app (op W)
        (((resolution U₀ U₁).obj F).f.hom.app (op W) s) =
      F.obj.map (homOfLE (inf_le_right : U₀ ⊓ W ≤ W)).op s :=
  LinearMap.congr_fun (congrArg (fun φ : F ⟶ (extend U₀).obj F => (φ.hom.app (op W)).hom)
    (biprod.lift_fst ((extendUnit U₀).app F) ((extendUnit U₁).app F))) s

/-- The second component of the restrictions. -/
theorem snd_app_f (F : TopCat.Sheaf (ModuleCat.{u} R) X) (W : Opens X) (s : F.obj.obj (op W)) :
    (biprod.snd : (extend U₀).obj F ⊞ (extend U₁).obj F ⟶ _).hom.app (op W)
        (((resolution U₀ U₁).obj F).f.hom.app (op W) s) =
      F.obj.map (homOfLE (inf_le_right : U₁ ⊓ W ≤ W)).op s :=
  LinearMap.congr_fun (congrArg (fun φ : F ⟶ (extend U₁).obj F => (φ.hom.app (op W)).hom)
    (biprod.lift_snd ((extendUnit U₀).app F) ((extendUnit U₁).app F))) s

/-- The difference of the two components. -/
theorem g_app_apply (F : TopCat.Sheaf (ModuleCat.{u} R) X) (W : Opens X)
    (s : ((resolution U₀ U₁).obj F).X₂.obj.obj (op W)) :
    ((resolution U₀ U₁).obj F).g.hom.app (op W) s =
      ((extendMap (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).app F).hom.app (op W)
          ((biprod.fst : (extend U₀).obj F ⊞ (extend U₁).obj F ⟶ _).hom.app (op W) s) -
        ((extendMap (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).app F).hom.app (op W)
          ((biprod.snd : (extend U₀).obj F ⊞ (extend U₁).obj F ⟶ _).hom.app (op W) s) :=
  (LinearMap.congr_fun (congrArg (fun φ : (extend U₀).obj F ⊞ (extend U₁).obj F ⟶
    (extend (U₀ ⊓ U₁)).obj F => (φ.hom.app (op W)).hom) biprod.desc_eq) s).trans
      (sub_eq_add_neg _ _).symm

/-- The difference on the first summand. -/
theorem g_app_inl (F : TopCat.Sheaf (ModuleCat.{u} R) X) (W : Opens X)
    (y : ((extend U₀).obj F).obj.obj (op W)) :
    ((resolution U₀ U₁).obj F).g.hom.app (op W)
        ((biprod.inl : _ ⟶ (extend U₀).obj F ⊞ (extend U₁).obj F).hom.app (op W) y) =
      F.obj.map (homOfLE (inf_le_inf_right W (inf_le_left : U₀ ⊓ U₁ ≤ U₀))).op y :=
  LinearMap.congr_fun (congrArg (fun φ : (extend U₀).obj F ⟶ (extend (U₀ ⊓ U₁)).obj F =>
    (φ.hom.app (op W)).hom) (biprod.inl_desc _ _)) y

/-- The difference on the second summand. -/
theorem g_app_inr (F : TopCat.Sheaf (ModuleCat.{u} R) X) (W : Opens X)
    (y : ((extend U₁).obj F).obj.obj (op W)) :
    ((resolution U₀ U₁).obj F).g.hom.app (op W)
        ((biprod.inr : _ ⟶ (extend U₀).obj F ⊞ (extend U₁).obj F).hom.app (op W) y) =
      -(F.obj.map (homOfLE (inf_le_inf_right W (inf_le_right : U₀ ⊓ U₁ ≤ U₁))).op y) :=
  LinearMap.congr_fun (congrArg (fun φ : (extend U₁).obj F ⟶ (extend (U₀ ⊓ U₁)).obj F =>
    (φ.hom.app (op W)).hom) (biprod.inr_desc _ _)) y

/-- **The extensions from two opens covering the space resolve a sheaf.** -/
theorem shortExact_resolution (h : ∀ x : X, x ∈ U₀ ∨ x ∈ U₁)
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) : ((resolution U₀ U₁).obj F).ShortExact := by
  let S := (resolution U₀ U₁).obj F
  have hcover : ∀ W : Opens X, W ≤ U₀ ⊓ W ⊔ U₁ ⊓ W := fun W x hx =>
    (h x).imp (fun h' => ⟨h', hx⟩) fun h' => ⟨h', hx⟩
  have hinj : ∀ (W : Opens X) (s : F.obj.obj (op W)), S.f.hom.app (op W) s = 0 → s = 0 :=
    fun W s hs => F.eq_of_locally_eq₂ (homOfLE (inf_le_right : U₀ ⊓ W ≤ W))
      (homOfLE (inf_le_right : U₁ ⊓ W ≤ W)) (hcover W) s 0
      ((fst_app_f F W s).symm.trans (((congrArg _ hs).trans (map_zero _)).trans (map_zero _).symm))
      ((snd_app_f F W s).symm.trans (((congrArg _ hs).trans (map_zero _)).trans (map_zero _).symm))
  have hf : Mono S.f := by
    have : ∀ W, Mono (S.f.hom.app W) := fun W =>
      (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero (S.f.hom.app W).hom).2
        (hinj W.unop))
    exact (sheafToPresheaf _ _).mono_of_mono_map (NatTrans.mono_of_mono_app S.f.hom)
  have hres : ∀ {A B C : Opens X} (a : B ≤ A) (b : C ≤ B) (t : F.obj.obj (op A)),
      F.obj.map (homOfLE b).op (F.obj.map (homOfLE a).op t) =
        F.obj.map (homOfLE (b.trans a)).op t := fun a b t =>
    (ConcreteCategory.congr_hom (F.obj.map_comp _ _) t).symm
  have hg : Epi S.g := by
    refine (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).1
      ((TopCat.Presheaf.isLocallySurjective_iff _).2 fun W s x hx => ?_)
    rcases h x with hx' | hx'
    · have hle : U₁ ⊓ (W ⊓ U₀) ≤ U₀ ⊓ U₁ ⊓ W := fun y hy => ⟨⟨hy.2.2, hy.1⟩, hy.2.1⟩
      refine ⟨W ⊓ U₀, inf_le_left, ⟨(biprod.inr : _ ⟶ (extend U₀).obj F ⊞ (extend U₁).obj F).hom.app
        (op (W ⊓ U₀)) (-(F.obj.map (homOfLE hle).op s)), ?_⟩, hx, hx'⟩
      refine (g_app_inr F _ _).trans ?_
      rw [map_neg, neg_neg]
      exact hres hle _ s
    · have hle : U₀ ⊓ (W ⊓ U₁) ≤ U₀ ⊓ U₁ ⊓ W := fun y hy => ⟨⟨hy.1, hy.2.2⟩, hy.2.1⟩
      refine ⟨W ⊓ U₁, inf_le_left, ⟨(biprod.inl : _ ⟶ (extend U₀).obj F ⊞ (extend U₁).obj F).hom.app
        (op (W ⊓ U₁)) (F.obj.map (homOfLE hle).op s), ?_⟩, hx, hx'⟩
      exact (g_app_inl F _ _).trans (hres hle _ s)
  refine { exact := ?_, mono_f := hf, epi_g := hg }
  refine S.exact_iff_epi_kernel_lift.2 ((TopCat.Sheaf.isLocallySurjective_iff_epi _).1
    ((TopCat.Presheaf.isLocallySurjective_iff _).2 fun W v x hx => ⟨W, le_rfl, ?_, hx⟩))
  set w := (kernel.ι S.g).hom.app (op W) v with hw
  have hw0 : S.g.hom.app (op W) w = 0 :=
    (LinearMap.congr_fun (congrArg (fun φ : kernel S.g ⟶ S.X₃ => (φ.hom.app (op W)).hom)
      (kernel.condition S.g)) v)
  let w₀ : F.obj.obj (op (U₀ ⊓ W)) :=
    (biprod.fst : (extend U₀).obj F ⊞ (extend U₁).obj F ⟶ _).hom.app (op W) w
  let w₁ : F.obj.obj (op (U₁ ⊓ W)) :=
    (biprod.snd : (extend U₀).obj F ⊞ (extend U₁).obj F ⟶ _).hom.app (op W) w
  have h01 : F.obj.map (homOfLE (inf_le_inf_right W (inf_le_left : U₀ ⊓ U₁ ≤ U₀))).op w₀ =
      F.obj.map (homOfLE (inf_le_inf_right W (inf_le_right : U₀ ⊓ U₁ ≤ U₁))).op w₁ :=
    sub_eq_zero.1 ((g_app_apply F W w).symm.trans hw0)
  let V : Bool → Opens X := fun i => cond i (U₀ ⊓ W) (U₁ ⊓ W)
  let sf : ∀ i, F.obj.obj (op (V i)) := fun i => match i with
    | true => w₀
    | false => w₁
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' V W
    (fun i => homOfLE (by cases i <;> exact inf_le_right))
    ((hcover W).trans (sup_le (le_iSup V true) (le_iSup V false))) sf (by
      have hle : V true ⊓ V false ≤ U₀ ⊓ U₁ ⊓ W := fun y hy => ⟨⟨hy.1.1, hy.2.1⟩, hy.1.2⟩
      have hab : F.obj.map (homOfLE (inf_le_left : V true ⊓ V false ≤ V true)).op w₀ =
          F.obj.map (homOfLE (inf_le_right : V true ⊓ V false ≤ V false)).op w₁ :=
        ((hres _ hle w₀).symm.trans ((congrArg (F.obj.map (homOfLE hle).op) h01).trans
          (hres _ hle w₁)))
      rintro (_ | _) (_ | _)
      · rfl
      · exact ((hres _ (inf_comm (V false) (V true)).le w₀).symm.trans
          ((congrArg _ hab).trans (hres _ _ w₁))).symm
      · exact hab
      · rfl)
  have hl : (kernel.ι S.g).hom.app (op W) ((kernel.lift S.g S.f S.zero).hom.app (op W) t) =
      S.f.hom.app (op W) t :=
    LinearMap.congr_fun (congrArg (fun φ : F ⟶ S.X₂ => (φ.hom.app (op W)).hom)
      (kernel.lift_ι S.g S.f S.zero)) t
  suffices key : (kernel.lift S.g S.f S.zero).hom.app (op W) t = v from
    ⟨t, key.trans (ConcreteCategory.congr_hom ((kernel S.g).obj.map_id (op W)) v).symm⟩
  refine app_injective (kernel.ι S.g) W (hl.trans ?_)
  rw [← hw, ← biprod_app_eq W (S.f.hom.app (op W) t), ← biprod_app_eq W w, fst_app_f, snd_app_f]
  exact congrArg₂ (· + ·) (congrArg _ (ht true)) (congrArg _ (ht false))

end Space

section Scheme

variable {X : Scheme.{u}}

/-- The underlying sheaf of groups. -/
abbrev underlying (F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat) :
    TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat :=
  (toAbelianSheaf R X.toTopCat).obj F

variable (U₀ U₁ : X.Opens)

/-- Sheaves that split on affine opens and on a given pair of opens. -/
def SplitsOnCover : ObjectProperty (TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat) := fun F =>
  SplitsOnAffines (𝟙 X) (underlying F) ∧ ∀ s : F.obj.obj (op (U₀ ⊓ U₁)),
    ∃ (x : F.obj.obj (op U₀)) (y : F.obj.obj (op U₁)),
      F.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op x -
        F.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op y = s

/-- Flasque sheaves split. -/
theorem splitsOnCover_of_isFlasque {F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat}
    (hF : TopCat.Sheaf.IsFlasque F) : SplitsOnCover U₀ U₁ F := by
  refine ⟨splitsOnAffines_of_isFlasque ⟨fun i => (AddCommGrpCat.epi_iff_surjective _).2
    ((ModuleCat.epi_iff_surjective _).1 (hF.epi i))⟩, fun s => ?_⟩
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).1
    (hF.epi (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op) s
  exact ⟨x, 0, by rw [map_zero, sub_zero]; exact hx⟩

variable {U₀ U₁} (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁)
  (hU : IsAffineOpen (U₀ ⊓ U₁)) (h : ∀ x : X, x ∈ U₀ ∨ x ∈ U₁)

/-- Lifts on two opens covering the space give a lift, if the difference splits. -/
theorem exists_glue_lift {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat)}
    (hS : S.ShortExact) (h : ∀ x : X, x ∈ U₀ ∨ x ∈ U₁)
    (h₁ : ∀ s : S.X₁.obj.obj (op (U₀ ⊓ U₁)),
      ∃ (x : S.X₁.obj.obj (op U₀)) (y : S.X₁.obj.obj (op U₁)),
        S.X₁.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op x -
          S.X₁.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op y = s)
    (s : S.X₃.obj.obj (op (⊤ : X.Opens))) (t₀ : S.X₂.obj.obj (op U₀))
    (t₁ : S.X₂.obj.obj (op U₁))
    (ht₀ : S.g.hom.app (op U₀) t₀ = S.X₃.obj.map (homOfLE le_top).op s)
    (ht₁ : S.g.hom.app (op U₁) t₁ = S.X₃.obj.map (homOfLE le_top).op s) :
    ∃ t, S.g.hom.app (op (⊤ : X.Opens)) t = s := by
  let S' := S.map (toAbelianSheaf R X.toTopCat)
  have hS' : S'.ShortExact := shortExact_map_toAbelianSheaf hS
  have hn : ∀ {F G : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat} (φ : F ⟶ G) {A B : X.Opens}
      (i : B ≤ A) (t : F.obj.obj (op A)),
      φ.hom.app (op B) (F.obj.map (homOfLE i).op t) =
        G.obj.map (homOfLE i).op (φ.hom.app (op A) t) := fun {F G} φ {A B} i t =>
    ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE i).op) t
  have hz : ∀ {A : X.Opens} (e : S.X₁.obj.obj (op A)),
      S.g.hom.app (op A) (S.f.hom.app (op A) e) = 0 := fun {A} e =>
    LinearMap.congr_fun (congrArg (fun φ : S.X₁ ⟶ S.X₃ => (φ.hom.app (op A)).hom) S.zero) e
  have hd : S.g.hom.app (op (U₀ ⊓ U₁))
      (S.X₂.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op t₀ -
        S.X₂.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op t₁) = 0 := by
    rw [map_sub, hn, hn, ht₀, ht₁, sub_eq_zero]
    exact ConcreteCategory.congr_hom (map_comp_eq S.X₃ _ _ _ _) s
  obtain ⟨e, he⟩ := TopCat.Sheaf.sections_exact_of_left_exact hS'.1 hS'.2
    (show S'.X₂.obj.obj (op (U₀ ⊓ U₁)) from
      S.X₂.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op t₀ -
        S.X₂.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op t₁) hd
  obtain ⟨x, y, hxy⟩ := h₁ e
  let V : Bool → X.Opens := fun i => cond i U₀ U₁
  let sf : ∀ i, S.X₂.obj.obj (op (V i)) := fun i => match i with
    | true => t₀ - S.f.hom.app _ x
    | false => t₁ - S.f.hom.app _ y
  have hab : S.X₂.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op (sf true) =
      S.X₂.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op (sf false) := by
    have he' : S.f.hom.app (op (U₀ ⊓ U₁)) e = _ := he
    rw [← hxy, map_sub, hn, hn] at he'
    simp only [sf, map_sub]
    rw [sub_eq_sub_iff_sub_eq_sub, he']
  obtain ⟨t, ht, -⟩ := S.X₂.existsUnique_gluing' V ⊤ (fun i => homOfLE le_top)
    (fun x _ => (h x).elim (fun h' => Opens.mem_iSup.2 ⟨true, h'⟩)
      fun h' => Opens.mem_iSup.2 ⟨false, h'⟩) sf (by
      rintro (_ | _) (_ | _)
      · rfl
      · have h' := congrArg (S.X₂.obj.map (homOfLE (inf_comm (V false) (V true)).le).op) hab
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp] at h'
        exact h'.symm
      · exact hab
      · rfl)
  refine ⟨t, TopCat.Sheaf.eq_of_locally_eq₂ S.X₃ (homOfLE (le_top : U₀ ≤ ⊤))
    (homOfLE (le_top : U₁ ≤ ⊤)) (fun x _ => h x) _ _ ?_ ?_⟩
  · rw [← hn, ← ht₀]
    refine (congrArg (S.g.hom.app (op U₀)) (ht true)).trans ?_
    exact (map_sub _ _ _).trans ((congrArg (_ - ·) (hz x)).trans (sub_zero _))
  · rw [← hn, ← ht₁]
    refine (congrArg (S.g.hom.app (op U₁)) (ht false)).trans ?_
    exact (map_sub _ _ _).trans ((congrArg (_ - ·) (hz y)).trans (sub_zero _))

include hU₀ hU₁ hU h in
/-- **Split sheaves are adapted to global sections.** -/
theorem isAcyclicClass_splitsOnCover :
    (globalSections R X.toTopCat).IsAcyclicClass (SplitsOnCover (R := R) U₀ U₁) := by
  have hfl := isAcyclicClass_isFlasque (k := R) (X := X.toTopCat)
  have hlift : ∀ {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat)}, S.ShortExact →
      SplitsOnAffines (𝟙 X) (underlying S.X₁) → ∀ {U : X.Opens}, IsAffineOpen U →
      ∀ s : S.X₃.obj.obj (op U), ∃ t, S.g.hom.app (op U) t = s := fun {S} hS h₁ {U} hU s =>
    SplitsOnAffines.app_surjective (shortExact_map_toAbelianSheaf hS) h₁ hU hU le_rfl s
  exact
  { of_isZero := fun hF => splitsOnCover_of_isFlasque _ _ (hfl.of_isZero hF)
    of_injective := fun F _ => splitsOnCover_of_isFlasque _ _ (hfl.of_injective F)
    of_iso := fun {F G} e hF => by
      refine ⟨hF.1.of_iso ((toAbelianSheaf R X.toTopCat).mapIso e), fun s => ?_⟩
      obtain ⟨x, y, hxy⟩ := hF.2 (e.inv.hom.app _ s)
      refine ⟨e.hom.hom.app _ x, e.hom.hom.app _ y, ?_⟩
      have hn : ∀ {A B : X.Opens} (i : B ≤ A) (t : F.obj.obj (op A)),
          G.obj.map (homOfLE i).op (e.hom.hom.app _ t) =
            e.hom.hom.app _ (F.obj.map (homOfLE i).op t) := fun i t =>
        (ConcreteCategory.congr_hom (e.hom.hom.naturality (homOfLE i).op) t).symm
      rw [hn, hn, ← map_sub, hxy]
      exact LinearMap.congr_fun (congrArg (fun φ : G ⟶ G => (φ.hom.app (op (U₀ ⊓ U₁))).hom)
        e.inv_hom_id) s
    biprod := fun {F G} hF hG => by
      refine ⟨SplitsOnAffines.of_shortExact_middle (shortExact_map_toAbelianSheaf
        (ShortComplex.Splitting.ofHasBinaryBiproduct F G).shortExact) hF.1 hG.1, fun s => ?_⟩
      obtain ⟨x, y, hxy⟩ := hF.2 ((biprod.fst : F ⊞ G ⟶ F).hom.app _ s)
      obtain ⟨x', y', hxy'⟩ := hG.2 ((biprod.snd : F ⊞ G ⟶ G).hom.app _ s)
      refine ⟨(biprod.inl : F ⟶ F ⊞ G).hom.app _ x + (biprod.inr : G ⟶ F ⊞ G).hom.app _ x',
        (biprod.inl : F ⟶ F ⊞ G).hom.app _ y + (biprod.inr : G ⟶ F ⊞ G).hom.app _ y', ?_⟩
      have hl : ∀ {A B : X.Opens} (i : B ≤ A) (t : F.obj.obj (op A)),
          (F ⊞ G).obj.map (homOfLE i).op ((biprod.inl : F ⟶ F ⊞ G).hom.app _ t) =
            (biprod.inl : F ⟶ F ⊞ G).hom.app _ (F.obj.map (homOfLE i).op t) := fun i t =>
        (ConcreteCategory.congr_hom
          ((biprod.inl : F ⟶ F ⊞ G).hom.naturality (homOfLE i).op) t).symm
      have hr : ∀ {A B : X.Opens} (i : B ≤ A) (t : G.obj.obj (op A)),
          (F ⊞ G).obj.map (homOfLE i).op ((biprod.inr : G ⟶ F ⊞ G).hom.app _ t) =
            (biprod.inr : G ⟶ F ⊞ G).hom.app _ (G.obj.map (homOfLE i).op t) := fun i t =>
        (ConcreteCategory.congr_hom
          ((biprod.inr : G ⟶ F ⊞ G).hom.naturality (homOfLE i).op) t).symm
      rw [map_add, map_add, hl, hl, hr, hr, add_sub_add_comm, ← map_sub, ← map_sub, hxy, hxy']
      exact biprod_app_eq _ s
    epi_map := fun {S} hS h₁ => (ModuleCat.epi_iff_surjective _).2 fun s => by
      obtain ⟨t₀, ht₀⟩ := hlift hS h₁.1 hU₀ (S.X₃.obj.map (homOfLE le_top).op s)
      obtain ⟨t₁, ht₁⟩ := hlift hS h₁.1 hU₁ (S.X₃.obj.map (homOfLE le_top).op s)
      obtain ⟨t, ht⟩ := exists_glue_lift hS h (h₁.2) s t₀ t₁ ht₀ ht₁
      exact ⟨t, ht⟩
    of_shortExact := fun {S} hS h₁ h₂ => by
      refine ⟨SplitsOnAffines.of_shortExact (shortExact_map_toAbelianSheaf hS) h₁.1 h₂.1,
        fun s => ?_⟩
      obtain ⟨t, rfl⟩ := hlift hS h₁.1 hU s
      obtain ⟨x, y, rfl⟩ := h₂.2 t
      refine ⟨S.g.hom.app _ x, S.g.hom.app _ y, ?_⟩
      rw [map_sub]
      exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom (S.g.hom.naturality _) x).symm
        (ConcreteCategory.congr_hom (S.g.hom.naturality _) y).symm }

/-- An extension from an open with affine traces on affine opens splits. -/
theorem splitsOnCover_extend {D : X.Opens} (hD : D ≤ U₀ ∨ D ≤ U₁)
    (hDaff : ∀ U, IsAffineOpen U → IsAffineOpen (D ⊓ U))
    {F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat}
    (hF : SplitsOnAffines (𝟙 X) (underlying F)) :
    SplitsOnCover U₀ U₁ ((extend D).obj F) := by
  refine ⟨fun U hUaff V hV hUV a b hab s => ?_, fun s => ?_⟩
  · let a' := X.presheaf.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op a
    let b' := X.presheaf.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op b
    have hbo : ∀ c : Γ(X, U), X.basicOpen (X.presheaf.map
        (homOfLE (inf_le_right : D ⊓ U ≤ U)).op c) = D ⊓ X.basicOpen c := fun c => by
      rw [Scheme.basicOpen_res, inf_assoc, inf_eq_right.2 (X.basicOpen_le c)]
    have hle : X.basicOpen a' ⊓ X.basicOpen b' ≤ D ⊓ (X.basicOpen a ⊓ X.basicOpen b) := by
      rw [hbo, hbo]
      exact (inf_inf_distrib_left _ _ _).ge
    obtain ⟨x, y, hxy⟩ := hF (D ⊓ U) (hDaff U hUaff) (D ⊓ U) (hDaff U hUaff) le_rfl a' b'
      (hab.map (X.presheaf.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op).hom)
      (F.obj.map (homOfLE hle).op s)
    refine ⟨F.obj.map (homOfLE (hbo a).ge).op x, F.obj.map (homOfLE (hbo b).ge).op y, ?_⟩
    have hge : D ⊓ (X.basicOpen a ⊓ X.basicOpen b) ≤ X.basicOpen a' ⊓ X.basicOpen b' := by
      rw [hbo, hbo]
      exact (inf_inf_distrib_left _ _ _).le
    have h' := (map_sub (F.obj.map (homOfLE hge).op).hom _ _).symm.trans
      (congrArg (F.obj.map (homOfLE hge).op) hxy)
    refine Eq.trans (congrArg₂ (· - ·)
      (ConcreteCategory.congr_hom (map_comp_eq F _ _ _ _) x)
      (ConcreteCategory.congr_hom (map_comp_eq F _ _ _ _) y)) (h'.trans ?_)
    exact (ConcreteCategory.congr_hom (F.obj.map_comp _ _) s).symm.trans
      (ConcreteCategory.congr_hom (F.obj.map_id _) s)
  · rcases hD with hD | hD
    · refine ⟨0, -(F.obj.map (homOfLE (show D ⊓ U₁ ≤ D ⊓ (U₀ ⊓ U₁) from
        fun x hx => ⟨hx.1, hD hx.1, hx.2⟩)).op s), ?_⟩
      refine (congrArg₂ (fun p q : F.obj.obj (op (D ⊓ (U₀ ⊓ U₁))) => p - q) (map_zero _)
        (map_neg (F.obj.map _).hom _)).trans (((zero_sub _).trans (neg_neg _)).trans ?_)
      exact (ConcreteCategory.congr_hom (F.obj.map_comp _ _) s).symm.trans
        (ConcreteCategory.congr_hom (F.obj.map_id _) s)
    · refine ⟨F.obj.map (homOfLE (show D ⊓ U₀ ≤ D ⊓ (U₀ ⊓ U₁) from
        fun x hx => ⟨hx.1, hx.2, hD hx.1⟩)).op s, 0, ?_⟩
      refine ((congrArg (_ - ·) (map_zero _)).trans (sub_zero _)).trans ?_
      exact (ConcreteCategory.congr_hom (F.obj.map_comp _ _) s).symm.trans
        (ConcreteCategory.congr_hom (F.obj.map_id _) s)

include hU₀ hU₁ hU h in
/-- **The top hypercohomology on two charts.** -/
theorem nonempty_hypercohomology_double_equiv
    (hsep : ∀ U V : X.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
    {E M : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat} (D : E ⟶ M)
    (hE : SplitsOnAffines (𝟙 X) (underlying E)) (hM : SplitsOnAffines (𝟙 X) (underlying M))
    (hDplus : CochainComplex.IsStrictlyGE
      (HomologicalComplex.double D (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0) :
    Nonempty (((hypercohomology R X.toTopCat 2).obj
        ⟨HomologicalComplex.double D (show (ComplexShape.up ℤ).Rel 0 1 from rfl), 0, hDplus⟩ :
          Type u) ≃ₗ[R]
      M.obj.obj (op (U₀ ⊓ U₁)) ⧸
        (LinearMap.range (M.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom ⊔
          LinearMap.range (M.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom ⊔
          LinearMap.range (D.hom.app (op (U₀ ⊓ U₁))).hom)) := by
  have hsplit : ∀ {F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat},
      SplitsOnAffines (𝟙 X) (underlying F) →
      SplitsOnCover U₀ U₁ ((extend U₀).obj F ⊞ (extend U₁).obj F) ∧
        SplitsOnCover U₀ U₁ ((extend (U₀ ⊓ U₁)).obj F) := fun hF =>
    ⟨(isAcyclicClass_splitsOnCover hU₀ hU₁ hU h).biprod
      (splitsOnCover_extend (.inl le_rfl) (fun U => hsep _ U hU₀) hF)
      (splitsOnCover_extend (.inr le_rfl) (fun U => hsep _ U hU₁) hF),
      splitsOnCover_extend (.inl inf_le_left) (fun U => hsep _ U hU) hF⟩
  obtain ⟨e⟩ := nonempty_hypercohomology_double_equiv_of_isAcyclicClass
    (isAcyclicClass_splitsOnCover hU₀ hU₁ hU h) ((resolution U₀ U₁).map D)
    (shortExact_resolution h E) (shortExact_resolution h M) (hsplit hE).1 (hsplit hE).2
    (hsplit hM).1 (hsplit hM).2
  let r := (M.obj.mapIso (eqToIso (inf_top_eq (U₀ ⊓ U₁)).symm).op).toLinearEquiv
  refine ⟨e.trans (Submodule.Quotient.equiv _ _ r ?_)⟩
  apply le_antisymm
  · rw [Submodule.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      refine Set.mem_of_eq_of_mem ((congrArg r (g_app_apply M ⊤ w)).trans (map_sub r _ _)) ?_
      exact Submodule.sub_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨M.obj.map
            (homOfLE (le_inf le_rfl le_top : U₀ ≤ U₀ ⊓ ⊤)).op _,
          ConcreteCategory.congr_hom (map_comp_eq M _ _ _ _) _⟩))
        (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨M.obj.map
            (homOfLE (le_inf le_rfl le_top : U₁ ≤ U₁ ⊓ ⊤)).op _,
          ConcreteCategory.congr_hom (map_comp_eq M _ _ _ _) _⟩))
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact Submodule.mem_sup_right ⟨E.obj.map
          (homOfLE (le_inf le_rfl le_top : U₀ ⊓ U₁ ≤ U₀ ⊓ U₁ ⊓ ⊤)).op w,
        ConcreteCategory.congr_hom (D.hom.naturality _) w⟩
  · have hg : ∀ w, r (((resolution U₀ U₁).obj M).g.hom.app (op (⊤ : X.Opens)) w) ∈
        Submodule.map r.toLinearMap (LinearMap.range ((globalSections R X.toTopCat).map
          ((resolution U₀ U₁).obj M).g).hom ⊔ LinearMap.range ((globalSections R X.toTopCat).map
            ((resolution U₀ U₁).map D).τ₃).hom) := fun w =>
      Submodule.mem_map_of_mem (Submodule.mem_sup_left ⟨w, rfl⟩)
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨x, rfl⟩
      have h' := hg ((biprod.inl : _ ⟶ (extend U₀).obj M ⊞ (extend U₁).obj M).hom.app (op ⊤)
        (M.obj.map (homOfLE (inf_le_left : U₀ ⊓ ⊤ ≤ U₀)).op x))
      refine Set.mem_of_eq_of_mem (Eq.symm ((congrArg r (g_app_inl M ⊤ _)).trans ?_)) h'
      exact ((congrArg r (ConcreteCategory.congr_hom (M.obj.map_comp _ _) x).symm).trans
        (ConcreteCategory.congr_hom (M.obj.map_comp _ _) x).symm)
    · rintro _ ⟨x, rfl⟩
      have h' := Submodule.neg_mem _ (hg ((biprod.inr : _ ⟶
        (extend U₀).obj M ⊞ (extend U₁).obj M).hom.app (op ⊤)
          (M.obj.map (homOfLE (inf_le_left : U₁ ⊓ ⊤ ≤ U₁)).op x)))
      refine Set.mem_of_eq_of_mem (Eq.symm ((congrArg (fun z => -r z) (g_app_inr M ⊤ _)).trans
        (((congrArg Neg.neg (map_neg r _)).trans (neg_neg _)).trans ?_))) h'
      exact ((congrArg r (ConcreteCategory.congr_hom (M.obj.map_comp _ _) x).symm).trans
        (ConcreteCategory.congr_hom (M.obj.map_comp _ _) x).symm)
    · rintro _ ⟨x, rfl⟩
      refine ⟨D.hom.app (op (U₀ ⊓ U₁ ⊓ ⊤)) (E.obj.map (homOfLE inf_le_left).op x),
        Submodule.mem_sup_right ⟨_, rfl⟩, ?_⟩
      refine (ConcreteCategory.congr_hom (D.hom.naturality _) _).symm.trans
        (congrArg (D.hom.app (op (U₀ ⊓ U₁))).hom ?_)
      exact (ConcreteCategory.congr_hom (E.obj.map_comp _ _) x).symm.trans
        (ConcreteCategory.congr_hom (E.obj.map_id _) x)

end Scheme

end ClassicalLanglands.TwoChart
