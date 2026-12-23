/-
The completions of a bicategory by separable monads and by condensation monads agree.
-/
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjAdjoint
import Canon.Lemmas.Checks.Proofs.KaroubiComplete
import Canon.Lemmas.Checks.Proofs.SeparableBimodules

/-!
# The completion by separable monads is the completion by condensation monads

In a bicategory whose idempotent 2-morphisms split and whose 1-morphisms have adjoints, each
condensation monad is equivalent, in the Karoubi completion, to a separable monad.  So the
completion by separable monads and their bimodules is equivalent to the Karoubi completion, by
condensation monads and their bimodules, and the equivalence is one under the bicategory.  This
applies to the delooping of a fusion category.

## Main results

* `Checks.KaroubiComplete.exists_isEquivalence_separableMonad`: the comparison.
* `Checks.KaroubiComplete.exists_isEquivalence_delooping`: the case of a delooping.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion KarCondensation
open scoped Pseudofunctor.StrongTrans

namespace Checks.KaroubiComplete

section Chase

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- Naturality in the 2-morphisms, on representatives. -/
theorem naturality_chase {f g : a ⟶ b} {η : f ⟶ g} {k k₁ k₂ k₃ : a ⟶ b} {π : f ≫ 𝟙 b ⟶ k}
    {w : k ⟶ k₁} {π₁ : g ≫ 𝟙 b ⟶ k₁} {n : k₁ ⟶ k₂} {π₂ : 𝟙 a ≫ g ⟶ k₂} {n' : k ⟶ k₃}
    {π₃ : 𝟙 a ≫ f ⟶ k₃} {w' : k₃ ⟶ k₂} (h₁ : π ≫ w = η ▷ 𝟙 b ≫ π₁)
    (h₂ : π₁ ≫ n = (ρ_ g).hom ≫ (λ_ g).inv ≫ π₂) (h₃ : π ≫ n' = (ρ_ f).hom ≫ (λ_ f).inv ≫ π₃)
    (h₄ : π₃ ≫ w' = 𝟙 a ◁ η ≫ π₂) : π ≫ w ≫ n = π ≫ n' ≫ w' := by
  rw [reassoc_of% h₁, h₂, reassoc_of% h₃, h₄, rightUnitor_naturality_assoc,
    leftUnitor_inv_naturality_assoc]

/-- Compatibility with identities, on representatives. -/
theorem naturality_id_chase {k k₁ k₂ k₃ : a ⟶ a} {π : 𝟙 a ≫ 𝟙 a ⟶ k} {n : k ⟶ k₁}
    {π₂ : 𝟙 a ≫ 𝟙 a ⟶ k₁} {w : k₁ ⟶ k₂} {v u : 𝟙 a ⟶ 𝟙 a} {π₃ : 𝟙 a ≫ 𝟙 a ⟶ k₂} {w' : k ⟶ k₃}
    {π₄ : 𝟙 a ≫ 𝟙 a ⟶ k₃} {l : k₃ ⟶ 𝟙 a} {r : 𝟙 a ⟶ k₂}
    (h₁ : π ≫ n = (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv ≫ π₂) (h₂ : π₂ ≫ w = 𝟙 a ◁ v ≫ π₃)
    (h₃ : π ≫ w' = u ▷ 𝟙 a ≫ π₄) (h₄ : π₄ ≫ l = (λ_ (𝟙 a)).hom)
    (h₅ : r = (λ_ (𝟙 a)).inv ≫ π₃) (hv : v = 𝟙 (𝟙 a)) (hu : u = 𝟙 (𝟙 a)) :
    π ≫ n ≫ w = π ≫ w' ≫ l ≫ r := by
  rw [reassoc_of% h₁, h₂, reassoc_of% h₃, reassoc_of% h₄, h₅, hv, hu]
  simp [unitors_equal]

/-- Compatibility with composition, on representatives. -/
theorem naturality_comp_chase {f : a ⟶ b} {g : b ⟶ c} {k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ : a ⟶ c}
    {m m' : a ⟶ b} {l l' : b ⟶ c} {q q' : a ⟶ c} {π₁ : (f ≫ g) ≫ 𝟙 c ⟶ k₁} {n : k₁ ⟶ k₂}
    {π₂ : 𝟙 a ≫ f ≫ g ⟶ k₂} {w : k₂ ⟶ k₃} {Q : f ≫ g ⟶ q} {π₃ : 𝟙 a ≫ q ⟶ k₃} {w₁ : k₁ ⟶ k₄}
    {p p' : f ≫ g ⟶ q'} {π₄ : q' ≫ 𝟙 c ⟶ k₄} {a₁ : k₄ ⟶ k₅} {π₅ : g ≫ 𝟙 c ⟶ l}
    {π₆ : f ≫ l ⟶ k₅} {w₂ : k₅ ⟶ k₆} {ng : l ⟶ l'} {π₇ : f ≫ l' ⟶ k₆} {π₈ : 𝟙 b ≫ g ⟶ l'}
    {a₂ : k₆ ⟶ k₇} {π₉ : f ≫ 𝟙 b ⟶ m} {σ : m ≫ g ⟶ k₇} {w₃ : k₇ ⟶ k₈} {nf : m ⟶ m'}
    {τ : m' ≫ g ⟶ k₈} {υ : 𝟙 a ≫ f ⟶ m'} {a₃ : k₈ ⟶ k₃}
    (h₁ : π₁ ≫ n = (ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv ≫ π₂) (h₂ : π₂ ≫ w = 𝟙 a ◁ Q ≫ π₃)
    (h₃ : π₁ ≫ w₁ = p' ▷ 𝟙 c ≫ π₄) (hp : p' = p)
    (h₄ : p ▷ 𝟙 c ≫ π₄ ≫ a₁ = (α_ f g (𝟙 c)).hom ≫ f ◁ π₅ ≫ π₆) (h₅ : π₆ ≫ w₂ = f ◁ ng ≫ π₇)
    (h₆ : π₅ ≫ ng = (ρ_ g).hom ≫ (λ_ g).inv ≫ π₈)
    (h₇ : f ◁ π₈ ≫ π₇ ≫ a₂ = (α_ f (𝟙 b) g).inv ≫ π₉ ▷ g ≫ σ) (h₈ : σ ≫ w₃ = nf ▷ g ≫ τ)
    (h₉ : π₉ ≫ nf = (ρ_ f).hom ≫ (λ_ f).inv ≫ υ)
    (h₀ : υ ▷ g ≫ τ ≫ a₃ = (α_ (𝟙 a) f g).hom ≫ 𝟙 a ◁ Q ≫ π₃) :
    π₁ ≫ n ≫ w = π₁ ≫ w₁ ≫ a₁ ≫ w₂ ≫ a₂ ≫ w₃ ≫ a₃ := by
  calc _ = (ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv ≫ 𝟙 a ◁ Q ≫ π₃ := by rw [reassoc_of% h₁, h₂]
    _ = (α_ f g (𝟙 c)).hom ≫ f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (α_ f (𝟙 b) g).inv ≫
          ((ρ_ f).hom ≫ (λ_ f).inv) ▷ g ≫ (α_ (𝟙 a) f g).hom ≫ 𝟙 a ◁ Q ≫ π₃ := by bicategory
    _ = (α_ f g (𝟙 c)).hom ≫ f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (α_ f (𝟙 b) g).inv ≫
          (π₉ ≫ nf) ▷ g ≫ τ ≫ a₃ := by
        rw [h₉, ← h₀]; simp only [comp_whiskerRight, Category.assoc]
    _ = (α_ f g (𝟙 c)).hom ≫ f ◁ (π₅ ≫ ng) ≫ π₇ ≫ a₂ ≫ w₃ ≫ a₃ := by
        rw [h₆]
        simp only [Bicategory.whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% h₇, reassoc_of% h₈]
        simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by
        rw [reassoc_of% h₃, hp, reassoc_of% h₄, reassoc_of% h₅]
        simp only [Bicategory.whiskerLeft_comp, Category.assoc]

end Chase

variable {B : Type u} [Bicategory.{w, v} B]

/-- The chosen section gives the identity monad of an object the structure of its base point. -/
theorem sectionMonad_trivial (x : B) :
    sectionMonad (SeparableMonad.trivial x).sep = unitMonad x := by
  have h : (SeparableMonad.trivial x).sep.sec = (λ_ (𝟙 x)).inv :=
    (Iso.comp_hom_eq_id (λ_ (𝟙 x))).1 (SeparableMonad.trivial x).sep.sec_mul
  unfold sectionMonad unitMonad
  congr

section Base

variable {x y : B} {m : CondensationMonad (𝟙 x)} (h : m = unitMonad x)

/-- The identity 1-morphism of an object as a bimodule to its base point. -/
def baseBimod : CondBimod ⟨x, 𝟙 x, m⟩ (star x) where
  X := 𝟙 x
  actL := (λ_ (𝟙 x)).hom
  coactL := (λ_ (𝟙 x)).inv
  actR := (λ_ (𝟙 x)).hom
  coactR := (λ_ (𝟙 x)).inv
  coactL_actL := (CondBimod.regular (star x)).coactL_actL
  coactR_actR := (CondBimod.regular (star x)).coactR_actR
  mul_actL := by subst h; exact (CondBimod.regular (star x)).mul_actL
  actR_mul := (CondBimod.regular (star x)).actR_mul
  coactL_comul := by subst h; exact (CondBimod.regular (star x)).coactL_comul
  coactR_comul := (CondBimod.regular (star x)).coactR_comul
  actL_coactL := by subst h; exact (CondBimod.regular (star x)).actL_coactL
  actR_coactR := (CondBimod.regular (star x)).actR_coactR
  actL_actR := (CondBimod.regular (star x)).actL_actR

/-- The identity 1-morphism is an equivalence of base points. -/
theorem isEquivalence_baseBimod [HomSplitting B] :
    Bicategory.IsEquivalence (B := KarObj B) (baseBimod h) := by
  subst h
  exact ⟨𝟙 (star x), ⟨(λ_ (𝟙 (star x))).symm⟩, ⟨λ_ (𝟙 (star x))⟩⟩

/-- Every 2-morphism is a map of bimodules between base points. -/
def baseHom {M N : CondBimod ⟨x, 𝟙 x, m⟩ (star y)} (φ : M.X ⟶ N.X) : M ⟶ N where
  hom := φ
  actL := by
    subst h
    rw [CondBimod.actL_eq_of_star M, CondBimod.actL_eq_of_star N]
    exact (leftUnitor_naturality φ).symm
  actR := by
    rw [CondBimod.actR_eq_of_star M, CondBimod.actR_eq_of_star N]
    exact (rightUnitor_naturality φ).symm

/-- An isomorphism of 1-morphisms is one of bimodules between base points. -/
def baseIso {M N : CondBimod ⟨x, 𝟙 x, m⟩ (star y)} (φ : M.X ≅ N.X) : M ≅ N where
  hom := baseHom h φ.hom
  inv := baseHom h φ.inv
  hom_inv_id := CondBimod.hom_ext φ.hom_inv_id
  inv_hom_id := CondBimod.hom_ext φ.inv_hom_id

include h in
/-- Through an identity monad nothing is divided out of the composite. -/
theorem compπ_compι_base [HomSplitting B] {P Q : KarObj B} (M : CondBimod P ⟨x, 𝟙 x, m⟩)
    (N : CondBimod ⟨x, 𝟙 x, m⟩ Q) :
    CondBimod.compπ M N ≫ CondBimod.compι M N = 𝟙 (M.X ≫ N.X) := by
  subst h
  exact CondBimod.compπ_compι_star M N

/-- Through an identity monad the composite is the composite of 1-morphisms. -/
noncomputable def compBaseIso [HomSplitting B] {P Q : KarObj B} (M : CondBimod P ⟨x, 𝟙 x, m⟩)
    (N : CondBimod ⟨x, 𝟙 x, m⟩ Q) : M.X ≫ N.X ≅ CondBimod.compX M N where
  hom := CondBimod.compπ M N
  inv := CondBimod.compι M N
  hom_inv_id := compπ_compι_base h M N
  inv_hom_id := CondBimod.compι_compπ M N

end Base

variable [∀ a b : B, IsIdempotentComplete (a ⟶ b)] [HomSplitting B]

omit [∀ a b : B, IsIdempotentComplete (a ⟶ b)] [HomSplitting B] in
/-- The identity monad of an object gives its base point. -/
theorem toObj_trivial (x : B) : toObj (SeparableMonad.trivial x) = star x := by
  exact congrArg (KarObj.mk x (𝟙 x)) (sectionMonad_trivial x)

/-- **The completions by separable monads and by condensation monads agree.**  In a bicategory whose
1-morphisms have adjoints every condensation monad is, in the Karoubi completion, equivalent to a
separable monad. -/
theorem isEquivalence_toKar (h : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f) :
    (toKar (B := B)).IsEquivalence := by
  refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _ (fun Q => ?_) inferInstance
  have : ∀ P Q : KarObj B, IsIdempotentComplete (P ⟶ Q) := IsKaroubiComplete.homIdempotentComplete
  let F : B ⥤ᵖ KarObj B := (IdempotentCompletion.inclusion B).comp toKar
  have := isEquivalence_inclusion_mapFunctor Q.obj Q.obj
  have : (F.mapFunctor Q.obj Q.obj).IsEquivalence :=
    Functor.isEquivalence_trans ((IdempotentCompletion.inclusion B).mapFunctor Q.obj Q.obj)
      (toKar.mapFunctor _ _)
  have key := exists_adjunction_star h Q
  rw [← toObj_trivial] at key
  obtain ⟨l, r, adj, t, ht⟩ := key
  obtain ⟨p, _, ⟨c, h₁, h₂, h₃⟩, hQ⟩ := exists_splitsThrough_of_adjunction F adj t ht
  let P : SeparableMonad B := ⟨Q.obj, p, ⟨⟨c, h₃, h₁, h₂⟩⟩⟩
  rw [mapMul_comp] at hQ
  obtain ⟨E⟩ := FarTopology.Fusion.SplitsThrough.nonempty_equivalence_of_idempotentComplete
    ((splitsThrough_inclusion P).map toKar) hQ
  exact ⟨P, E.hom, E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩

/-- The two ways around a base point. -/
noncomputable def baseNaturality {x y : B} (f : x ⟶ y) :
    CondBimod.comp (toBimod (MonadBimod.ofHom f)) (baseBimod (sectionMonad_trivial y)) ≅
      CondBimod.comp (baseBimod (sectionMonad_trivial x)) (KarCondensation.ofHom f) :=
  baseIso (sectionMonad_trivial x) ((compBaseIso (sectionMonad_trivial y)
    (toBimod (MonadBimod.ofHom f)) (baseBimod (sectionMonad_trivial y))).symm ≪≫ ρ_ f ≪≫
      (λ_ f).symm ≪≫
        CondBimod.compStarIso (baseBimod (sectionMonad_trivial x)) (KarCondensation.ofHom f))

omit [∀ a b : B, IsIdempotentComplete (a ⟶ b)] in
/-- The two ways around a base point, on representatives. -/
theorem compπ_baseNaturality {x y : B} (f : x ⟶ y) :
    CondBimod.compπ (toBimod (MonadBimod.ofHom f)) (baseBimod (sectionMonad_trivial y)) ≫
        (baseNaturality f).hom.hom = (ρ_ f).hom ≫ (λ_ f).inv ≫
      CondBimod.compπ (baseBimod (sectionMonad_trivial x)) (KarCondensation.ofHom f) :=
  (compBaseIso (sectionMonad_trivial y) (toBimod (MonadBimod.ofHom f))
    (baseBimod (sectionMonad_trivial y))).hom_inv_id_assoc _

/-- The composition constraint of the composite homomorphism, on representatives. -/
theorem mapComp_comp_hom {x y z : B} (f : x ⟶ y) (g : y ⟶ z) :
    @Eq (f ≫ g ⟶ CondBimod.compX (toBimod (MonadBimod.ofHom f)) (toBimod (MonadBimod.ofHom g)))
      (CondBimod.Hom.hom (((IdempotentCompletion.inclusion B).comp toKar).mapComp f g).hom)
      (CondBimod.compπ (toBimod (MonadBimod.ofHom f)) (toBimod (MonadBimod.ofHom g))) :=
  (congrArg (· ≫ (IdempotentCompletion.relOfHom f g).ι ≫
    CondBimod.compπ (toBimod (MonadBimod.ofHom f)) (toBimod (MonadBimod.ofHom g)))
      (IdempotentCompletion.ofHomCompIso_hom f g)).trans
    (IdempotentCompletion.relOfHom_π_ι_assoc f g _)

/-- The completion by separable monads is one under the bicategory. -/
noncomputable def inclusionTrans : (IdempotentCompletion.inclusion B).comp toKar ⟶ inclusion B where
  app x := baseBimod (sectionMonad_trivial x)
  naturality f := baseNaturality f
  naturality_naturality {_ _ f g} η := CondBimod.hom_ext <|
    CondBimod.cancel_split_epi _ (CondBimod.compι_compπ _ _) <|
      naturality_chase (CondBimod.compπ_whiskerRight_hom (toBimodMap (MonadBimod.ofHomMap η)) _)
        (compπ_baseNaturality g) (compπ_baseNaturality f)
        (CondBimod.compπ_whiskerLeft_hom _ (KarCondensation.ofHomMap η))
  naturality_id x := CondBimod.hom_ext <|
    CondBimod.cancel_split_epi _ (CondBimod.compι_compπ _ _) <|
      naturality_id_chase (compπ_baseNaturality (𝟙 x))
        (CondBimod.compπ_whiskerLeft_hom _ (regularStarIso x).inv)
        (CondBimod.compπ_whiskerRight_hom
          (((IdempotentCompletion.inclusion B).comp toKar).mapId x).hom _)
        (CondBimod.compπ_compLeftUnitor_hom _) rfl rfl (Category.comp_id _)
  naturality_comp {x y z} f g := CondBimod.hom_ext <|
    CondBimod.cancel_split_epi _ (CondBimod.compι_compπ _ _) <|
      naturality_comp_chase (compπ_baseNaturality (f ≫ g))
        (CondBimod.compπ_whiskerLeft_hom _ (compOfHomIso f g).inv)
        (CondBimod.compπ_whiskerRight_hom
          (((IdempotentCompletion.inclusion B).comp toKar).mapComp f g).hom _)
        (mapComp_comp_hom f g)
        (CondBimod.compπ_compAssoc_hom (toBimod (MonadBimod.ofHom f)) (toBimod (MonadBimod.ofHom g))
          (baseBimod (sectionMonad_trivial z)))
        (CondBimod.compπ_whiskerLeft_hom (toBimod (MonadBimod.ofHom f)) (baseNaturality g).hom)
        (compπ_baseNaturality g)
        (CondBimod.compπ_compAssoc_inv (toBimod (MonadBimod.ofHom f))
          (baseBimod (sectionMonad_trivial y)) (KarCondensation.ofHom g))
        (CondBimod.compπ_whiskerRight_hom (baseNaturality f).hom (KarCondensation.ofHom g))
        (compπ_baseNaturality f)
        (CondBimod.compπ_compAssoc_hom (baseBimod (sectionMonad_trivial x))
          (KarCondensation.ofHom f) (KarCondensation.ofHom g))

/-- **The completion by separable monads is the completion by condensation monads.**  Let `B` be a
bicategory in which idempotent 2-morphisms split and 1-morphisms have adjoints.  The bicategory of
its separable monads and their bimodules is equivalent to that of its condensation monads and their
bimodules, compatibly with the inclusions of `B`. -/
theorem exists_isEquivalence_separableMonad (h : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f) :
    ∃ F : SeparableMonad B ⥤ᵖ KarObj B, F.IsEquivalence ∧
      Bicategory.Equivalent (B ⥤ᵖ KarObj B) ((IdempotentCompletion.inclusion B).comp F)
        (inclusion B) :=
  ⟨toKar, isEquivalence_toKar h, Pseudofunctor.StrongTrans.equivalent_of_app inclusionTrans
    fun x => isEquivalence_baseBimod (sectionMonad_trivial x)⟩

section Delooping

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [∀ a b : MonoidalSingleObj C, IsIdempotentComplete (a ⟶ b)] [HomSplitting (MonoidalSingleObj C)]

/-- The completion of the delooping of a rigid monoidal category by separable monads is that by
condensation monads. -/
theorem exists_isEquivalence_delooping :
    ∃ F : SeparableMonad (MonoidalSingleObj C) ⥤ᵖ KarObj (MonoidalSingleObj C), F.IsEquivalence ∧
      Bicategory.Equivalent (MonoidalSingleObj C ⥤ᵖ KarObj (MonoidalSingleObj C))
        ((IdempotentCompletion.inclusion (MonoidalSingleObj C)).comp F)
          (inclusion (MonoidalSingleObj C)) :=
  exists_isEquivalence_separableMonad fun f =>
    ⟨⟨fᘁ, ⟨MonoidalSingleObj.adjunctionOfExactPairing (C := C) f fᘁ⟩⟩,
      ⟨ᘁf, ⟨MonoidalSingleObj.adjunctionOfExactPairing (C := C) (ᘁf) f⟩⟩⟩

end Delooping

end Checks.KaroubiComplete
