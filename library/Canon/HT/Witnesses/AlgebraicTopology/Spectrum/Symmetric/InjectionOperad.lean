import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionOperad
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

open CategoryTheory Limits Equiv SymmetricSpectrum
open scoped TensorProduct

noncomputable section

attribute [local instance high] Finsupp.module Submodule.Quotient.module

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.InjectionOperad

/-- `ker f × coker f`, the fibre and the cone of `f` in both models below. -/
def tri {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (f.hom.ker × (Y ⧸ f.hom.range))

/-- The projection `ker f × coker f → X`. -/
def triProj {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) : tri f ⟶ X :=
  AddCommGrpCat.ofHom (f.hom.ker.subtype.comp (AddMonoidHom.fst _ _))

/-- The inclusion `Y → coker f → ker f × coker f`. -/
def triIncl {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) : Y ⟶ tri f :=
  AddCommGrpCat.ofHom ((AddMonoidHom.inr _ _).comp (QuotientAddGroup.mk' f.hom.range))

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂ {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D) (w : ∀ x, b (a x) = 0)
    (h : ∀ y, b y = 0 → ∃ x, a x = y) : (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- `ker f × coker f → X → Y` is exact. -/
theorem exact_triProj {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (triProj f) f).Exact :=
  exact_mk₂ _ _ (fun x => AddMonoidHom.mem_ker.1 x.1.2)
    (fun y hy => ⟨(⟨y, AddMonoidHom.mem_ker.2 hy⟩, 0), rfl⟩)

/-- `X → Y → ker f × coker f` is exact. -/
theorem exact_triIncl {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ f (triIncl f)).Exact :=
  exact_mk₂ _ _ (fun x => Prod.ext rfl ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩))
    (fun _ hy => (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.snd hy))

/-- `Y → ker f × coker f → X` is exact. -/
theorem exact_triIncl_triProj {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (triIncl f) (triProj f)).Exact :=
  exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.2
    exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃)
    (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact) (h₂ : (ComposableArrows.mk₂ b c).Exact)
    (h₃ : (ComposableArrows.mk₂ c d).Exact) : (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

/-- The map `ker f × coker f → ker g × coker g` induced by a commutative square `f ⟶ g`. -/
def triMap {f g : Arrow AddCommGrpCat.{0}} (φ : f ⟶ g) : tri f.hom ⟶ tri g.hom :=
  AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    ((φ.left.hom.comp f.hom.hom.ker.subtype).codRestrict g.hom.hom.ker fun x => by
      change g.hom (φ.left x.1) = 0
      rw [← ConcreteCategory.comp_apply, Arrow.w, ConcreteCategory.comp_apply, x.2, map_zero])
    (QuotientAddGroup.map _ _ φ.right.hom fun _ ⟨x, hx⟩ =>
      ⟨φ.left x, by
        rw [← hx, ← ConcreteCategory.comp_apply, Arrow.w, ConcreteCategory.comp_apply]⟩))

/-- `ker f × coker f` as a functor on arrows. -/
def triFunctor : Arrow AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj f := tri f.hom
  map φ := triMap φ
  map_id _ := AddCommGrpCat.ext fun ⟨_, y⟩ => by
    induction y using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := AddCommGrpCat.ext fun ⟨_, y⟩ => by
    induction y using QuotientAddGroup.induction_on
    rfl

/-- The inclusion `Y → ker f × coker f`, natural in `f`. -/
def triInclTrans : Arrow.rightFunc ⟶ triFunctor where
  app f := triIncl f.hom
  naturality _ _ _ := AddCommGrpCat.ext fun _ => Prod.ext (Subtype.ext (map_zero _).symm) rfl

/-- The projection `ker f × coker f → X`, natural in `f`. -/
def triProjTrans : triFunctor ⟶ Arrow.leftFunc where
  app f := triProj f.hom
  naturality _ _ _ := AddCommGrpCat.ext fun _ => rfl

/-- `id × (−id)` on `ker f × coker f`: the comparison `F(f) → Ω C(f)` of `idModel`. -/
def negCoker (f : Arrow AddCommGrpCat.{0}) : tri f.hom ⟶ tri f.hom :=
  AddCommGrpCat.ofHom (AddMonoidHom.prodMap (AddMonoidHom.id _) (-AddMonoidHom.id _))

/-- `negCoker` is natural in the arrow. -/
theorem negCoker_natural {f g : Arrow AddCommGrpCat.{0}} (φ : f ⟶ g) :
    triFunctor.map φ ≫ negCoker g = negCoker f ≫ triFunctor.map φ :=
  AddCommGrpCat.ext fun ⟨_, y⟩ => by
    induction y using QuotientAddGroup.induction_on
    refine Prod.ext rfl ?_
    change -(QuotientAddGroup.mk (φ.right _) : g.right ⧸ g.hom.hom.range) =
      QuotientAddGroup.mk (φ.right (-_))
    rw [map_neg]; rfl

/-- `negCoker` anticommutes with the inclusion `i`, as the comparison of Proposition 2.17 does. -/
theorem triIncl_negCoker (f : Arrow AddCommGrpCat.{0}) :
    triIncl f.hom ≫ negCoker f = -triIncl f.hom :=
  AddCommGrpCat.ext fun _ => Prod.ext (Subtype.ext neg_zero.symm) rfl

/-- `negCoker` commutes with the projection `p`. -/
theorem negCoker_triProj (f : Arrow AddCommGrpCat.{0}) :
    negCoker f ≫ triProj f.hom = triProj f.hom :=
  AddCommGrpCat.ext fun _ => rfl

/-- `negCoker` is an involution. -/
theorem negCoker_negCoker (f : Arrow AddCommGrpCat.{0}) : negCoker f ≫ negCoker f = 𝟙 _ :=
  AddCommGrpCat.ext fun _ => Prod.ext rfl (neg_neg _)

/-- `negCoker` as a natural transformation `F(f) → Ω C(f)` (with `Ω = 𝟭`). -/
def negCokerTrans : triFunctor ⟶ triFunctor ⋙ 𝟭 _ where
  app := negCoker
  naturality _ _ φ := negCoker_natural φ

/-- The identity setting on abelian groups: `π̂_k = 𝟭`, `Q = 𝟭`, stable equivalences the
isomorphisms, every object an Ω-spectrum, `S¹ ∧ − = Ω = 𝟭`, `F_m Sⁿ = 𝕊 = ℤ` with class
`f ↦ f 1`, fibre and cone `ker f × coker f`, and `F(f) → Ω C(f)` the signed `id × (−id)`. -/
def idModel : HomotopySetting.{0} AddCommGrpCat.{0} where
  naive _ := 𝟭 _
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive _ h := h 0
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := (inferInstance : IsIso (𝟙 X))
  stableEquivalence_Q _ hf := hf
  isIso_naive _ _ _ _ hf _ _ := hf
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  stableEquivalence_susp _ hf := hf
  stableEquivalence_loop _ hf := hf
  stableEquivalence_unit X := (inferInstance : IsIso (𝟙 X))
  isOmegaSpectrum_loop _ := trivial
  naiveSusp _ := 𝟙 _
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app _ _ := Category.id_comp _
  free _ _ := AddCommGrpCat.of ℤ
  freeClass _ _ _ f := f (1 : ℤ)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective _ _ X _ x := ⟨AddCommGrpCat.ofHom (zmultiplesHom X x), one_zsmul x⟩
  sphere := AddCommGrpCat.of ℤ
  sphereIso := Iso.refl _
  fiber := triFunctor
  fiberIncl := triInclTrans
  fiberProj := triProjTrans
  exact_naive_fiber _ _ _ f := exact_mk₄ _ _ _ _ (exact_triProj f) (exact_triIncl f)
    (exact_triIncl_triProj f)
  stableEquivalence_fiber_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (triFunctor.map φ))
  isOmegaSpectrum_fiber _ _ := trivial
  cone := triFunctor
  coneIncl := triInclTrans
  coneProj := triProjTrans
  exact_naive_cone _ _ _ f := exact_mk₄ _ _ _ _ (exact_triIncl f) (exact_triIncl_triProj f)
    (exact_triProj f)
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (triFunctor.map φ))
  fiberToLoopCone := negCokerTrans
  stableEquivalence_fiberToLoopCone f :=
    (⟨negCoker f, negCoker_negCoker f, negCoker_negCoker f⟩ : IsIso (negCoker f))
  map_fiberIncl_comp_fiberToLoopCone _ f := triIncl_negCoker f
  map_fiberToLoopCone_comp_loop_map_coneProj _ f :=
    (negCoker_triProj f).trans (Category.comp_id _).symm

/-- `π_{k+n} X` as a subgroup of `X`: all of `X` for `k + n ≥ 2`, `0` below. -/
def lvl (X : AddCommGrpCat.{0}) (k : ℤ) (n : ℕ) : AddSubgroup X := if 2 ≤ k + n then ⊤ else ⊥

theorem mem_lvl {X : AddCommGrpCat.{0}} {k : ℤ} {n : ℕ} (h : 2 ≤ k + n) (x : X) :
    x ∈ lvl X k n := by
  simp only [lvl, if_pos h, AddSubgroup.mem_top]

theorem val_eq_zero {X : AddCommGrpCat.{0}} {k : ℤ} {n : ℕ} (h : ¬ 2 ≤ k + n) (x : lvl X k n) :
    (x : X) = 0 := by
  have := x.2
  simp only [lvl, if_neg h, AddSubgroup.mem_bot] at this
  exact this

theorem lvl_mono (X : AddCommGrpCat.{0}) (k : ℤ) {n m : ℕ} (h : n ≤ m) :
    lvl X k n ≤ lvl X k m := fun x hx ↦ by
  by_cases hn : 2 ≤ k + n
  · exact mem_lvl (by omega) x
  · have : x = 0 := val_eq_zero hn ⟨x, hx⟩
    rw [this]; exact zero_mem _

/-- `n ↦ π_{k+n} X` with the inclusions as stabilisations. -/
def levelsFun (X : AddCommGrpCat.{0}) (k : ℤ) : ℕ ⥤ AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (lvl X k n)
  map h := AddCommGrpCat.ofHom (AddSubgroup.inclusion (lvl_mono X k (leOfHom h)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Σₙ` acting on an abelian group by the sign. -/
def signRep (n : ℕ) (A : Type) [AddCommGroup A] : Representation ℤ (Perm (Fin n)) A where
  toFun γ := ((Perm.sign γ : ℤˣ) : ℤ) • LinearMap.id
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' γ τ := LinearMap.ext fun x ↦ by simp [mul_smul]

/-- The level system of `X` at `k`. -/
def levelHom (X : AddCommGrpCat.{0}) (k : ℤ) : LevelHomotopy.{0} where
  levels := levelsFun X k
  act n := signRep n _
  act_map _ σ γ _ x := Subtype.ext (by
    change ((Perm.sign γ : ℤˣ) : ℤ) • Subtype.val x =
      ((Perm.sign γ * Perm.sign σ : ℤˣ) : ℤ) • (((Perm.sign σ : ℤˣ) : ℤ) • Subtype.val x)
    rw [smul_smul, Units.val_mul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      mul_one])

/-- `f_*` on levels: `f` restricted. -/
def lvlMap {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) (k : ℤ) (n : ℕ) : lvl X k n →+ lvl Y k n :=
  (f.hom.comp (lvl X k n).subtype).codRestrict _ fun x ↦ by
    by_cases h : 2 ≤ k + n
    · exact mem_lvl h _
    · change f (x : X) ∈ _
      rw [val_eq_zero h x, map_zero]; exact zero_mem _

/-- `f_*` as a map of level systems. -/
def levelMap (k : ℤ) {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) : levelsFun X k ⟶ levelsFun Y k where
  app n := AddCommGrpCat.ofHom (lvlMap f k n)
  naturality _ _ _ := rfl

/-- The level at which `π_{k+n} X` is all of `X`. -/
def top (k : ℤ) : ℕ := (2 - k).toNat

theorem le_top (k : ℤ) : 2 ≤ k + (top k : ℕ) := by
  rw [top]; omega

/-- Classes in `colim_n π_{k+n} X` agree when their representatives do. -/
theorem ι_eq {X : AddCommGrpCat.{0}} {k : ℤ} {n m : ℕ} (x : (levelsFun X k).obj n)
    (y : (levelsFun X k).obj m) (h : Subtype.val x = Subtype.val y) :
    colimit.ι (levelsFun X k) n x = colimit.ι (levelsFun X k) m y := by
  rw [← colimit.w (levelsFun X k) (homOfLE (le_max_left n m)),
    ← colimit.w (levelsFun X k) (homOfLE (le_max_right n m)), ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  exact congrArg _ (Subtype.ext h)

/-- The inclusions `π_{k+n} X ⊆ X` as a cocone. -/
def levelCocone (X : AddCommGrpCat.{0}) (k : ℤ) : Cocone (levelsFun X k) where
  pt := X
  ι := { app n := AddCommGrpCat.ofHom (lvl X k n).subtype }

theorem desc_ι (X : AddCommGrpCat.{0}) (k : ℤ) (n : ℕ) (x : (levelsFun X k).obj n) :
    colimit.desc _ (levelCocone X k) (colimit.ι (levelsFun X k) n x) = Subtype.val x := by
  rw [← ConcreteCategory.comp_apply, colimit.ι_desc]; rfl

/-- `colim_n π_{k+n} X ≅ X`. -/
def naiveIso (X : AddCommGrpCat.{0}) (k : ℤ) : colimit (levelsFun X k) ≅ X where
  hom := colimit.desc _ (levelCocone X k)
  inv := AddCommGrpCat.ofHom ((colimit.ι (levelsFun X k) (top k)).hom.comp
    ((AddMonoidHom.id X).codRestrict _ fun x ↦ mem_lvl (le_top k) x))
  hom_inv_id := colimit.hom_ext fun n ↦ AddCommGrpCat.ext fun x ↦
    ι_eq ⟨colimit.desc _ (levelCocone X k) (colimit.ι (levelsFun X k) n x), mem_lvl (le_top k) _⟩
      x (desc_ι X k n x)
  inv_hom_id := AddCommGrpCat.ext fun _ ↦ desc_ι X k (top k) _

theorem naiveIso_hom_ι (X : AddCommGrpCat.{0}) (k : ℤ) (n : ℕ) (x : (levelsFun X k).obj n) :
    (naiveIso X k).hom (colimit.ι (levelsFun X k) n x) = Subtype.val x :=
  desc_ι X k n x

/-- The level setting over `idModel`: `π_{k+n} X = X` for `k + n ≥ 2`, `Σₙ` by the sign, `M`
acting trivially on `π̂_k X = X`. -/
def levelSetting : LevelSetting idModel where
  homotopy k X := levelHom X k
  homotopyMap k _ _ f := levelMap k f
  homotopyMap_act k _ _ f n γ x := Subtype.ext (map_zsmul f.hom _ (Subtype.val x))
  homotopyMap_id _ _ := rfl
  homotopyMap_comp _ _ _ _ _ _ := rfl
  subsingleton k X n h :=
    ⟨fun a b ↦ Subtype.ext ((val_eq_zero (by omega) a).trans (val_eq_zero (by omega) b).symm)⟩
  action k X := ⟨Representation.trivial ℤ _ _, fun f n m h γ _ x ↦ by
    rw [Representation.trivial_apply]
    refine ι_eq x _ ?_
    change Subtype.val x = ((Perm.sign γ : ℤˣ) : ℤ) • (((Perm.sign γ : ℤˣ) : ℤ) • Subtype.val x)
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]⟩
  naiveIso k X := naiveIso X k
  naiveIso_naturality k X Y f := colimit.hom_ext fun n ↦ AddCommGrpCat.ext fun x ↦ by
    have h : colimit.ι (levelsFun X k) n ≫ colimMap (levelMap k f) =
        (levelMap k f).app n ≫ colimit.ι (levelsFun Y k) n := ι_colimMap _ _
    change ((levelsFun X k).obj n : Type) at x
    change (naiveIso Y k).hom ((colimit.ι (levelsFun X k) n ≫ colimMap (levelMap k f)) x) =
      f ((naiveIso X k).hom (colimit.ι (levelsFun X k) n x))
    rw [h, ConcreteCategory.comp_apply, naiveIso_hom_ι, naiveIso_hom_ι]
    rfl

/-- `sgn χ_{1,m} = (−1)^m`. -/
theorem sign_blockShuffle_one (m : ℕ) :
    Perm.sign (Perm.blockShuffle 1 m) = ((m : ℤ).negOnePow) := by
  have h : Perm.sign (Perm.blockShuffle 1 m) = Perm.sign (finRotate (m + 1))⁻¹ :=
    Perm.sign_eq_sign_of_equiv _ _ (finCongr (Nat.add_comm 1 m)) fun x ↦ by
      apply (finRotate (m + 1)).injective
      rw [← Perm.mul_apply (finRotate (m + 1)), mul_inv_cancel, Perm.one_apply, finRotate_apply]
      rcases x with ⟨v, hv⟩
      rcases v with _ | v
      · rw [Fin.ext_iff, Fin.val_add]
        simp only [Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
        rw [finAddFlip_apply_mk_left (by omega : 0 < 1) hv]
        simp
      · rw [Fin.ext_iff, Fin.val_add]
        simp only [Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
        rw [finAddFlip_apply_mk_right (by omega) hv]
        simp; omega
  rw [h, map_inv, sign_finRotate, Nat.add_sub_cancel, Int.units_inv_eq_self, Int.negOnePow_def,
    zpow_natCast]

/-- A permutation of one block of `Σ i, Fin (d i)` has its own sign. -/
theorem sign_sigmaCongrRight_single {r : ℕ} (d : Fin r → ℕ) (j : Fin r) (σ : Perm (Fin (d j))) :
    Perm.sign (Perm.sigmaCongrRight (Pi.mulSingle j σ : ∀ i, Perm (Fin (d i)))) = Perm.sign σ := by
  let f : Fin (d j) ≃ {p : Σ i, Fin (d i) // p.1 = j} :=
    { toFun x := ⟨⟨j, x⟩, rfl⟩
      invFun p := p.2 ▸ p.1.2
      left_inv _ := rfl
      right_inv := by rintro ⟨⟨i, x⟩, rfl⟩; rfl }
  rw [show Perm.sigmaCongrRight (Pi.mulSingle j σ : ∀ i, Perm (Fin (d i))) =
      σ.extendDomain f from ?_,
    Perm.sign_extendDomain]
  ext1 ⟨i, x⟩
  by_cases h : i = j
  · subst h
    rw [Perm.extendDomain_apply_subtype σ f (b := ⟨i, x⟩) rfl]
    simp [f]
  · rw [Perm.extendDomain_apply_not_subtype σ f (b := ⟨i, x⟩) h]
    simp [Pi.mulSingle_eq_of_ne h]

/-- `sgn(γ₀ + ⋯ + γ_{r−1}) = ∏ sgn γⱼ` for the blockwise permutation. -/
theorem sign_sigmaCongrRight {r : ℕ} (d : Fin r → ℕ) (γ : ∀ j, Perm (Fin (d j))) :
    Perm.sign (Perm.sigmaCongrRight γ) = ∏ j, Perm.sign (γ j) := by
  have key : ∀ s : Finset (Fin r), Perm.sign (Perm.sigmaCongrRight
      (fun j ↦ if j ∈ s then γ j else 1)) = ∏ j ∈ s, Perm.sign (γ j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, show (Perm.sigmaCongrRight fun j ↦ if j ∈ (∅ : Finset (Fin r)) then
        γ j else 1) = 1 from Equiv.ext fun _ ↦ rfl, map_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih, ← sign_sigmaCongrRight_single d a (γ a), ← map_mul,
        Perm.sigmaCongrRight_mul]
      congr 2
      funext j
      by_cases h : j = a
      · subst h; simp [ha]
      · simp [h]
  simpa using key Finset.univ

/-- `sgn(γ + τ) = sgn γ · sgn τ`. -/
theorem sign_blockSum (n m : ℕ) (p : Perm (Fin n)) (q : Perm (Fin m)) :
    Perm.sign (Perm.blockSum n m (p, q)) = Perm.sign p * Perm.sign q := by
  simp [Perm.blockSum, Perm.sign_sumCongr]

/-- `X¹ ⊗ ⋯ ⊗ Xʳ` over `ℤ`. -/
abbrev smashObj {r : ℕ} (X : Fin r → AddCommGrpCat.{0}) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (⨂[ℤ] i, X i)

/-- `f¹ ⊗ ⋯ ⊗ fʳ`. -/
def smashHom {r : ℕ} {X Y : Fin r → AddCommGrpCat.{0}} (f : ∀ i, X i ⟶ Y i) :
    smashObj X ⟶ smashObj Y :=
  AddCommGrpCat.ofHom (PiTensorProduct.map fun i ↦ (f i).hom.toIntLinearMap).toAddMonoidHom

theorem smashHom_tprod {r : ℕ} {X Y : Fin r → AddCommGrpCat.{0}} (f : ∀ i, X i ⟶ Y i)
    (m : ∀ i, X i) : (smashHom f).hom (PiTensorProduct.tprod ℤ m) =
      PiTensorProduct.tprod ℤ fun i ↦ (f i).hom (m i) :=
  PiTensorProduct.map_tprod _ _

theorem smashHom_ext {r : ℕ} {X : Fin r → AddCommGrpCat.{0}} {Y : AddCommGrpCat.{0}}
    (g h : smashObj X ⟶ Y)
    (H : ∀ m : ∀ i, X i, g.hom (PiTensorProduct.tprod ℤ m) = h.hom (PiTensorProduct.tprod ℤ m)) :
    g = h := by
  have : g.hom.toIntLinearMap = h.hom.toIntLinearMap := PiTensorProduct.ext (MultilinearMap.ext H)
  exact AddCommGrpCat.ext fun t ↦ LinearMap.congr_fun this t

/-- `(−1)^{Σ_{i<j} dᵢkⱼ}`. -/
def koszul {r : ℕ} (k : Fin r → ℤ) (d : Fin r → ℕ) : ℤˣ :=
  (∑ i, ∑ j, if i < j then (d i : ℤ) * k j else 0).negOnePow

/-- The coefficient of the product: the Koszul sign, or `0` where the target level is `0`. -/
def coef {r : ℕ} (k : Fin r → ℤ) (d : Fin r → ℕ) : ℤ :=
  if 2 ≤ ∑ i, k i + ((∑ i, d i : ℕ) : ℤ) then (koszul k d : ℤ) else 0

/-- `x₁ ⋯ xᵣ = (−1)^{Σ_{i<j} dᵢkⱼ} x₁ ⊗ ⋯ ⊗ xᵣ ∈ π_{Σk+Σd}(X¹ ⊗ ⋯ ⊗ Xʳ)`. -/
def productML {r : ℕ} (X : Fin r → AddCommGrpCat.{0}) (k : Fin r → ℤ) (d : Fin r → ℕ) :
    MultilinearMap ℤ (fun i ↦ lvl (X i) (k i) (d i)) (lvl (smashObj X) (∑ i, k i) (∑ i, d i)) :=
  let M := (PiTensorProduct.tprod ℤ).compLinearMap fun i ↦
    (lvl (X i) (k i) (d i)).subtype.toIntLinearMap
  { toFun x := ⟨coef k d • M x, by
      unfold coef
      split_ifs with h
      · exact mem_lvl h _
      · rw [zero_smul]; exact zero_mem _⟩
    map_update_add' x i a b := Subtype.ext (by
      change coef k d • M _ = coef k d • M _ + coef k d • M _
      rw [M.map_update_add, smul_add])
    map_update_smul' x i c a := Subtype.ext (by
      change coef k d • M _ = c • (coef k d • M _)
      rw [M.map_update_smul, smul_comm]) }

theorem productML_val {r : ℕ} (X : Fin r → AddCommGrpCat.{0}) (k : Fin r → ℤ) (d : Fin r → ℕ)
    (x : ∀ i, lvl (X i) (k i) (d i)) :
    Subtype.val (productML X k d x) = coef k d • PiTensorProduct.tprod ℤ fun i ↦ (x i : X i) := rfl

theorem productML_val' {r : ℕ} (X : Fin r → AddCommGrpCat.{0}) (k : Fin r → ℤ) (d : Fin r → ℕ)
    (i : Fin r) (x : ∀ i, lvl (X i) (k i) (d i)) :
    Subtype.val (productML X k d x) =
      (koszul k d : ℤ) • PiTensorProduct.tprod ℤ fun i ↦ (x i : X i) := by
  rw [productML_val, coef]
  split_ifs with h
  · rfl
  · by_cases hj : ∃ j, ¬ 2 ≤ k j + d j
    · obtain ⟨j, hj⟩ := hj
      rw [MultilinearMap.map_coord_zero _ j (val_eq_zero hj (x j)), smul_zero, smul_zero]
    · push Not at hj
      exfalso
      apply h
      have hs := Finset.single_le_sum (f := fun j ↦ k j + (d j : ℤ))
        (fun j _ ↦ by linarith [hj j]) (Finset.mem_univ i)
      rw [Nat.cast_sum, ← Finset.sum_add_distrib]
      linarith [hj i]

theorem koszul_two (k l : ℤ) (n m : ℕ) : koszul ![k, l] ![n, m] = ((n : ℤ) * l).negOnePow := by
  simp [koszul, Fin.sum_univ_two]

theorem koszul_one (k : ℤ) (n : ℕ) : koszul ![k] ![n] = 1 := by
  simp [koszul]

/-- Raising `dᵢ` by one adds `Σ_{j>i} kⱼ` to the Koszul exponent. -/
theorem koszul_exp_succ {r : ℕ} (k : Fin r → ℤ) (d : Fin r → ℕ) (i : Fin r) :
    (∑ a, ∑ b, if a < b then (((d a + if a = i then 1 else 0 : ℕ)) : ℤ) * k b else 0) =
      (∑ a, ∑ b, if a < b then (d a : ℤ) * k b else 0) + ∑ b, if i < b then k b else 0 := by
  have e : ∀ a b, (if a < b then (((d a + if a = i then 1 else 0 : ℕ)) : ℤ) * k b else 0) =
      (if a < b then (d a : ℤ) * k b else 0) + if a = i then (if i < b then k b else 0) else 0 :=
    fun a b ↦ by
      by_cases hab : a < b <;> by_cases hai : a = i
      · subst hai; simp [hab]; ring
      · simp [hab, hai]
      · subst hai; simp [hab]
      · simp [hab, hai]
  simp only [e, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

theorem val_eqToHom {X : AddCommGrpCat.{0}} {k k' : ℤ} {n n' : ℕ} (hk : k = k') (hn : n = n')
    (h : (levelsFun X k).obj n = (levelsFun X k').obj n') (x : (levelsFun X k).obj n) :
    Subtype.val (eqToHom h x) = Subtype.val x := by
  subst hk hn; rfl

/-- Products agree up to `c` when the representatives agree and the Koszul signs differ by `c`. -/
theorem productML_eq {r : ℕ} {X : Fin r → AddCommGrpCat.{0}} {k : Fin r → ℤ} {d d' : Fin r → ℕ}
    (x : ∀ i, lvl (X i) (k i) (d i)) (x' : ∀ i, lvl (X i) (k i) (d' i)) (i₀ : Fin r) (c : ℤ)
    (hval : ∀ i, (x i : X i) = (x' i : X i)) (hc : (koszul k d : ℤ) = c * koszul k d') :
    Subtype.val (productML X k d x) = c • Subtype.val (productML X k d' x') := by
  rw [productML_val' X k d i₀, productML_val' X k d' i₀, smul_smul, ← hc]
  congr 2
  exact funext hval

/-- Scalars on the factors multiply out of the product. -/
theorem productML_smul {r : ℕ} {X : Fin r → AddCommGrpCat.{0}} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (x x' : ∀ i, lvl (X i) (k i) (d i)) (c : Fin r → ℤ)
    (hval : ∀ i, (x i : X i) = c i • (x' i : X i)) :
    Subtype.val (productML X k d x) = (∏ i, c i) • Subtype.val (productML X k d x') := by
  rw [productML_val, productML_val, show (fun i ↦ (x i : X i)) = fun i ↦ c i • (x' i : X i) from
    funext hval, MultilinearMap.map_smul_univ, smul_comm]

/-- `(f¹ ⊗ ⋯ ⊗ fʳ)(x₁ ⋯ xᵣ) = f¹x₁ ⋯ fʳxᵣ`. -/
theorem productML_natural {r : ℕ} {X Y : Fin r → AddCommGrpCat.{0}} (f : ∀ i, X i ⟶ Y i)
    (k : Fin r → ℤ) (d : Fin r → ℕ) (x : ∀ i, lvl (X i) (k i) (d i)) :
    (smashHom f).hom (Subtype.val (productML X k d x)) =
      Subtype.val (productML Y k d fun i ↦ lvlMap (f i) (k i) (d i) (x i)) := by
  rw [productML_val, productML_val]
  change PiTensorProduct.map (fun i ↦ (f i).hom.toIntLinearMap)
    (coef k d • PiTensorProduct.tprod ℤ fun i ↦ (x i : X i)) = _
  rw [map_smul, PiTensorProduct.map_tprod]
  rfl

/-- Under `⨂ over Fin 1 ≅ X`, the `1`-fold product is the identity. -/
theorem productML_one (X : AddCommGrpCat.{0}) (k : ℤ) (n : ℕ)
    (x : ∀ i : Fin 1, lvl (![X] i) (![k] i) (![n] i)) :
    PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun i : Fin 1 ↦ ![X] i) 0
      (Subtype.val (productML ![X] ![k] ![n] x)) = Subtype.val (x 0) := by
  rw [productML_val' _ _ _ 0, map_smul, PiTensorProduct.subsingletonEquiv_apply_tprod,
    koszul_one, Units.val_one, one_smul]

/-- Mutually inverse signs cancel. -/
theorem units_smul_cancel {M : Type*} [AddCommGroup M] (u c : ℤˣ) (h : u * c = 1) (t : M) :
    (u : ℤ) • (c : ℤ) • t = t := by
  rw [smul_smul, ← Units.val_mul, h, Units.val_one, one_smul]

/-- Smash products with products of homotopy classes over `levelSetting`. There the stabilisations
are inclusions and `Σₙ` acts by the sign, so the laws are equations in `X¹ ∧ ⋯ ∧ Xʳ`. -/
structure SmashSetting where
  /-- `X¹ ∧ ⋯ ∧ Xʳ`. -/
  smash {r : ℕ} (X : Fin r → AddCommGrpCat.{0}) : AddCommGrpCat.{0}
  /-- `f¹ ∧ ⋯ ∧ fʳ`. -/
  smashMap {r : ℕ} {X Y : Fin r → AddCommGrpCat.{0}} (f : ∀ i, X i ⟶ Y i) : smash X ⟶ smash Y
  smashMap_id {r : ℕ} (X : Fin r → AddCommGrpCat.{0}) :
    smashMap (fun i ↦ 𝟙 (X i)) = 𝟙 (smash X)
  smashMap_comp {r : ℕ} {X Y Z : Fin r → AddCommGrpCat.{0}} (f : ∀ i, X i ⟶ Y i)
    (g : ∀ i, Y i ⟶ Z i) : smashMap (fun i ↦ f i ≫ g i) = smashMap f ≫ smashMap g
  /-- `(x₁, …, xᵣ) ↦ x₁ ⋯ xᵣ`. -/
  product {r : ℕ} (X : Fin r → AddCommGrpCat.{0}) (k : Fin r → ℤ) (d : Fin r → ℕ) :
    MultilinearMap ℤ (fun i ↦ lvl (X i) (k i) (d i)) (lvl (smash X) (∑ i, k i) (∑ i, d i))
  product_natural {r : ℕ} {X Y : Fin r → AddCommGrpCat.{0}} (f : ∀ i, X i ⟶ Y i)
    (k : Fin r → ℤ) (d : Fin r → ℕ) (x : ∀ i, lvl (X i) (k i) (d i)) :
    lvlMap (smashMap f) (∑ i, k i) (∑ i, d i) (product X k d x) =
      product Y k d fun i ↦ lvlMap (f i) (k i) (d i) (x i)
  /-- `ι(x · y) = x · ι(y)`. -/
  product_map_right {X Y : AddCommGrpCat.{0}} {k l : ℤ} {n m : ℕ} (x : lvl X k n)
    (y : lvl Y l m) :
    Subtype.val (product ![X, Y] ![k, l] ![n, m] (Fin.cons x (Fin.cons y finZeroElim))) =
      Subtype.val (product ![X, Y] ![k, l] ![n, m + 1] (Fin.cons x
        (Fin.cons (AddSubgroup.inclusion (lvl_mono Y l (Nat.le_succ m)) y) finZeroElim)))
  /-- `ι(x · y) = (−1)^{l+m} (1 + χ_{1,m})(ι(x) · y)`. -/
  product_map_left {X Y : AddCommGrpCat.{0}} {k l : ℤ} {n m : ℕ} (x : lvl X k n)
    (y : lvl Y l m) :
    Subtype.val (product ![X, Y] ![k, l] ![n, m] (Fin.cons x (Fin.cons y finZeroElim))) =
      (((l + m).negOnePow *
        Perm.sign (Perm.blockSum n (1 + m) (1, Perm.blockShuffle 1 m)) : ℤˣ) : ℤ) •
      Subtype.val (product ![X, Y] ![k, l] ![n + 1, m] (Fin.cons
        (AddSubgroup.inclusion (lvl_mono X k (Nat.le_succ n)) x) (Fin.cons y finZeroElim)))
  /-- `γx · τy = (γ + τ)(x · y)`. -/
  product_act {X Y : AddCommGrpCat.{0}} {k l : ℤ} {n m : ℕ} (x : lvl X k n) (y : lvl Y l m)
    (γ : Perm (Fin n)) (τ : Perm (Fin m)) :
    Subtype.val (product ![X, Y] ![k, l] ![n, m] (Fin.cons (signRep n (lvl X k n) γ x)
      (Fin.cons (signRep m (lvl Y l m) τ y) finZeroElim))) =
      ((Perm.sign (Perm.blockSum n m (γ, τ)) : ℤˣ) : ℤ) •
      Subtype.val (product ![X, Y] ![k, l] ![n, m] (Fin.cons x (Fin.cons y finZeroElim)))
  /-- Stabilising the `i`-th factor: the sign is `(−1)^{Σ_{j>i} (kⱼ+dⱼ)}` times that of the shuffle
  of the new coordinate past the later blocks. -/
  product_map_coord {r : ℕ} (X : Fin r → AddCommGrpCat.{0}) (k : Fin r → ℤ) (d : Fin r → ℕ)
    (i : Fin r) (x : ∀ j, lvl (X j) (k j) (d j)) :
    Subtype.val (product X k d x) =
      (((∑ j, if i < j then k j + (d j : ℤ) else 0).negOnePow *
        Perm.sign (Perm.blockSum (∑ j, if j ≤ i then d j else 0)
          (1 + (∑ j, if i < j then d j else 0))
          (1, Perm.blockShuffle 1 (∑ j, if i < j then d j else 0))) : ℤˣ) : ℤ) •
      Subtype.val (product X k (fun j ↦ d j + if j = i then 1 else 0) fun j ↦
        AddSubgroup.inclusion (lvl_mono (X j) (k j)
          (Nat.le_add_right (d j) (if j = i then 1 else 0))) (x j))
  /-- `γ₁x₁ ⋯ γᵣxᵣ = (γ₁ + ⋯ + γᵣ)(x₁ ⋯ xᵣ)`. -/
  product_act_blocks {r : ℕ} (X : Fin r → AddCommGrpCat.{0}) (k : Fin r → ℤ) (d : Fin r → ℕ)
    (x : ∀ j, lvl (X j) (k j) (d j)) (γ : ∀ j, Perm (Fin (d j))) :
    Subtype.val (product X k d fun j ↦
      signRep (d j) (lvl (X j) (k j) (d j)) (γ j) (x j)) =
      ((Perm.sign (Perm.sigmaCongrRight γ) : ℤˣ) : ℤ) • Subtype.val (product X k d x)
  /-- The smash product of one factor is that factor. -/
  unitIso (X : AddCommGrpCat.{0}) : smash ![X] ≅ X
  product_one (X : AddCommGrpCat.{0}) (k : ℤ) (n : ℕ) (x : lvl X k n) :
    (unitIso X).hom (Subtype.val (product ![X] ![k] ![n] (Fin.cons x finZeroElim))) =
      Subtype.val x

/-- The smash setting: `X¹ ∧ ⋯ ∧ Xʳ = X¹ ⊗ ⋯ ⊗ Xʳ`, product `(−1)^{Σ_{i<j} dᵢkⱼ} x₁ ⊗ ⋯ ⊗ xᵣ`. -/
def smashSetting : SmashSetting where
  smash X := smashObj X
  smashMap f := smashHom f
  smashMap_id X := smashHom_ext _ _ fun m ↦ by rw [smashHom_tprod]; rfl
  smashMap_comp f g := smashHom_ext _ _ fun m ↦ by
    rw [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, smashHom_tprod, smashHom_tprod,
      smashHom_tprod]; rfl
  product X k d := productML X k d
  product_natural f k d x := Subtype.ext (productML_natural f k d x)
  product_map_right x y := by
    refine (productML_eq _ _ 0 1 (fun i ↦ by fin_cases i <;> rfl) ?_).trans (one_smul _ _)
    rw [koszul_two, koszul_two, one_mul]
  product_map_left {X Y k l n m} x y := by
    refine productML_eq _ _ 0 _ (fun i ↦ by fin_cases i <;> rfl) ?_
    rw [← Units.val_mul, sign_blockSum, map_one, one_mul,
      sign_blockShuffle_one, koszul_two, koszul_two, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨-(l + m), by push_cast; ring⟩
  product_act x y γ τ := by
    refine (productML_smul _ _ ![((Perm.sign γ : ℤˣ) : ℤ), ((Perm.sign τ : ℤˣ) : ℤ)]
      (fun i ↦ by fin_cases i <;> rfl)).trans (congrArg (fun c : ℤ ↦ c • _) ?_)
    rw [sign_blockSum, Fin.prod_univ_two, Units.val_mul]
    rfl
  product_map_coord X k d i x := by
    refine productML_eq _ _ i _ ?_ ?_
    · intro; rfl
    rw [← Units.val_mul, sign_blockSum, map_one, one_mul,
      sign_blockShuffle_one, koszul, koszul, koszul_exp_succ, ← Int.negOnePow_add,
      ← Int.negOnePow_add]
    congr 1
    rw [Int.negOnePow_eq_iff]
    refine ⟨-∑ j, if i < j then k j + d j else 0, ?_⟩
    push_cast
    have h : (∑ j, if i < j then k j + (d j : ℤ) else 0) =
        (∑ j, if i < j then k j else 0) + ∑ j, if i < j then (d j : ℤ) else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [h]
    ring
  product_act_blocks X k d x γ := by
    refine (productML_smul _ _ (fun j ↦ ((Perm.sign (γ j) : ℤˣ) : ℤ)) ?_).trans
      (congrArg (fun c : ℤ ↦ c • _) ?_)
    · intro; rfl
    rw [sign_sigmaCongrRight, Units.coe_prod]
  unitIso X := (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun i : Fin 1 ↦ ![X] i)
    0).toAddEquiv.toAddCommGrpIso
  product_one X k n x := by
    first
    | exact productML_one X k n (Fin.cons x finZeroElim)
    | exact productML_one X k n _

theorem koszul_cancel {M : Type*} [AddCommGroup M] (k l : ℤ) (n m : ℕ) (t : M) :
    (((l * n).negOnePow : ℤˣ) : ℤ) • ((koszul ![k, l] ![n, m] : ℤ) • t) = t := by
  rw [koszul_two, smul_smul, ← Units.val_mul, mul_comm (l : ℤ), Int.units_mul_self, Units.val_one,
    one_smul]

/-- `u ⊗ v` as an element of `⨂ over Fin 2`. -/
def pairT (Z : Fin 2 → AddCommGrpCat.{0}) (u : Z 0) (v : Z (Fin.succ 0)) : ⨂[ℤ] i, Z i :=
  PiTensorProduct.tprod ℤ (Fin.cons u (Fin.cons v finZeroElim))

theorem pairT_eq (Z : Fin 2 → AddCommGrpCat.{0}) (u : Z 0) (v : Z (Fin.succ 0)) :
    pairT Z u v = (PiTensorProduct.tprod ℤ).curryLeft u (Fin.cons v finZeroElim) := rfl

theorem pairT_add_left (Z : Fin 2 → AddCommGrpCat.{0}) (u u' : Z 0) (v : Z (Fin.succ 0)) :
    pairT Z (u + u') v = pairT Z u v + pairT Z u' v :=
  by unfold pairT; exact MultilinearMap.cons_add _ _ _ _

theorem pairT_smul_left (Z : Fin 2 → AddCommGrpCat.{0}) (c : ℤ) (u : Z 0) (v : Z (Fin.succ 0)) :
    pairT Z (c • u) v = c • pairT Z u v :=
  by unfold pairT; exact MultilinearMap.cons_smul _ _ _ _

theorem pairT_add_right (Z : Fin 2 → AddCommGrpCat.{0}) (u : Z 0) (v v' : Z (Fin.succ 0)) :
    pairT Z u (v + v') = pairT Z u v + pairT Z u v' :=
  by rw [pairT_eq, pairT_eq, pairT_eq]; exact MultilinearMap.cons_add _ _ _ _

theorem pairT_smul_right (Z : Fin 2 → AddCommGrpCat.{0}) (c : ℤ) (u : Z 0) (v : Z (Fin.succ 0)) :
    pairT Z u (c • v) = c • pairT Z u v :=
  by rw [pairT_eq, pairT_eq]; exact MultilinearMap.cons_smul _ _ _ _

/-- `(a, b) ↦ a ⊗ b` on `π̂_k X × π̂_l Y → π̂_{k+l}(X ⊗ Y)`, through `π̂ ≅ 𝟭`. -/
def boxBilin (X Y : AddCommGrpCat.{0}) (k l : ℤ) :=
  LinearMap.mk₂ ℤ
    (Pₗ := (levelSetting.homotopy (∑ i, ![k, l] i) (smashObj ![X, Y])).naive)
    (fun (a : (levelSetting.homotopy k X).naive)
      (b : (levelSetting.homotopy l Y).naive) ↦
      ((naiveIso (smashObj ![X, Y]) (∑ i, ![k, l] i)).inv
        (pairT ![X, Y] ((naiveIso X k).hom a) ((naiveIso Y l).hom b)) :
        (levelSetting.homotopy (∑ i, ![k, l] i) (smashObj ![X, Y])).naive))
    (fun a a' b ↦ (congrArg (fun u ↦ (naiveIso (smashObj ![X, Y]) (∑ i, ![k, l] i)).inv
      (pairT ![X, Y] u ((naiveIso Y l).hom b)))
      (map_add _ a a')).trans ((congrArg _ (pairT_add_left _ _ _ _)).trans (map_add _ _ _)))
    (fun c a b ↦ (congrArg (fun u ↦ (naiveIso (smashObj ![X, Y]) (∑ i, ![k, l] i)).inv
      (pairT ![X, Y] u ((naiveIso Y l).hom b)))
      (map_zsmul _ c a)).trans ((congrArg _ (pairT_smul_left _ _ _ _)).trans (map_zsmul _ _ _)))
    (fun a b b' ↦ (congrArg (fun v ↦ (naiveIso (smashObj ![X, Y]) (∑ i, ![k, l] i)).inv
      (pairT ![X, Y] ((naiveIso X k).hom a) v))
      (map_add _ b b')).trans ((congrArg _ (pairT_add_right _ _ _ _)).trans (map_add _ _ _)))
    (fun c a b ↦ (congrArg (fun v ↦ (naiveIso (smashObj ![X, Y]) (∑ i, ![k, l] i)).inv
      (pairT ![X, Y] ((naiveIso X k).hom a) v))
      (map_zsmul _ c b)).trans ((congrArg _ (pairT_smul_right _ _ _ _)).trans (map_zsmul _ _ _)))

/-- `[ϕ ⊗ a ⊗ b] ↦ a ⊗ b` on `(π̂_k X) ⊠ (π̂_l Y)`. -/
def boxLift (X Y : AddCommGrpCat.{0}) (k l : ℤ) :
    InjectionMonoid.BoxProduct (levelSetting.action k X).ρ (levelSetting.action l Y).ρ →ₗ[ℤ]
      (levelSetting.homotopy (∑ i, ![k, l] i) (smashObj ![X, Y])).naive :=
  (InjectionMonoid.boxRelations _ _).liftQ
    (Finsupp.lsum ℤ fun _ ↦ TensorProduct.lift (boxBilin X Y k l))
    (Submodule.span_le.2 fun t ⟨ϕ, h₁, h₂, v, w, ht⟩ ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ht, map_sub, sub_eq_zero]
      exact (Finsupp.lsum_single ℤ (fun _ ↦ TensorProduct.lift (boxBilin X Y k l)) _
        (v ⊗ₜ[ℤ] w)).trans (Finsupp.lsum_single ℤ (fun _ ↦ TensorProduct.lift (boxBilin X Y k l))
        ϕ ((levelSetting.action k X).ρ h₁ v ⊗ₜ[ℤ] (levelSetting.action l Y).ρ h₂ w)).symm)

theorem boxLift_mk (X Y : AddCommGrpCat.{0}) (k l : ℤ) (ϕ : InjectionOperad 2)
    (t : (levelSetting.homotopy k X).naive ⊗[ℤ] (levelSetting.homotopy l Y).naive) :
    boxLift X Y k l (Submodule.Quotient.mk (Finsupp.single ϕ t)) =
      TensorProduct.lift (boxBilin X Y k l) t := by
  exact (Submodule.liftQ_apply _ _ _).trans (Finsupp.lsum_single _ _ _ _)

/-- `x ⊗ y = (−1)^{ln} [x · y]` in `π̂_{k+l}(X ⊗ Y)`. -/
theorem boxBilin_ι (X Y : AddCommGrpCat.{0}) (k l : ℤ) (n m : ℕ) (x : (levelsFun X k).obj n)
    (y : (levelsFun Y l).obj m) :
    boxBilin X Y k l (colimit.ι (levelsFun X k) n x) (colimit.ι (levelsFun Y l) m y) =
      (((l * n).negOnePow : ℤˣ) : ℤ) • colimit.ι (levelsFun (smashObj ![X, Y]) (∑ i, ![k, l] i))
        (∑ i, ![n, m] i)
          (productML ![X, Y] ![k, l] ![n, m] (Fin.cons x (Fin.cons y finZeroElim))) := by
  have hP : (naiveIso _ _).hom ((((l * n).negOnePow : ℤˣ) : ℤ) •
      colimit.ι (levelsFun (smashObj ![X, Y]) (∑ i, ![k, l] i)) (∑ i, ![n, m] i)
        (productML ![X, Y] ![k, l] ![n, m] (Fin.cons x (Fin.cons y finZeroElim)))) =
      PiTensorProduct.tprod ℤ fun i ↦
        Subtype.val ((Fin.cons x (Fin.cons y finZeroElim) : ∀ i : Fin 2,
          lvl (![X, Y] i) (![k, l] i) (![n, m] i)) i) :=
    (map_zsmul _ _ _).trans ((congrArg _ (naiveIso_hom_ι _ _ _ _)).trans
      ((congrArg _ (productML_val' _ _ _ 0 _)).trans (units_smul_cancel
        (l * n).negOnePow _ (by
          rw [koszul_two, ← Int.negOnePow_add]
          exact Int.negOnePow_even _ ⟨l * n, by ring⟩) _)))
  have hT : pairT ![X, Y] ((naiveIso X k).hom (colimit.ι (levelsFun X k) n x))
      ((naiveIso Y l).hom (colimit.ι (levelsFun Y l) m y)) =
      PiTensorProduct.tprod ℤ fun i ↦
        Subtype.val ((Fin.cons x (Fin.cons y finZeroElim) : ∀ i : Fin 2,
          lvl (![X, Y] i) (![k, l] i) (![n, m] i)) i) :=
    congrArg _ (funext fun i ↦ by
      fin_cases i
      · exact naiveIso_hom_ι X k n x
      · exact naiveIso_hom_ι Y l m y)
  exact (congrArg (naiveIso (smashObj ![X, Y]) (∑ i, ![k, l] i)).inv (hT.trans hP.symm)).trans
    (Iso.hom_inv_id_apply (naiveIso (smashObj ![X, Y]) (∑ i, ![k, l] i)) _)

/-- The comparison `(π̂_k X) ⊠ (π̂_l Y) → π̂_{k+l}(X ⊗ Y)`, `[ϕ ⊗ x ⊗ y] ↦ x ⊗ y`. -/
def boxComparison (X Y : AddCommGrpCat.{0}) (k l : ℤ) := boxLift X Y k l

/-- The comparison is equivariant: the injection monoid acts trivially on `π̂_{k+l}(X ⊗ Y)`, and the
comparison is invariant. -/
theorem boxComparison_rep (X Y : AddCommGrpCat.{0}) (k l : ℤ) :
    ∀ g, boxLift X Y k l ∘ₗ InjectionMonoid.BoxProduct.rep _ _ g = boxLift X Y k l :=
  fun _ ↦ Submodule.linearMap_qext _ (Finsupp.lhom_ext fun ϕ t ↦ by
    change boxLift X Y k l (Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.single ϕ t))) =
      boxLift X Y k l (Submodule.Quotient.mk (Finsupp.single ϕ t))
    rw [Finsupp.mapDomain_single, boxLift_mk, boxLift_mk])

/-- The comparison sends `[ϕ ⊗ a ⊗ b]` to `a ⊗ b`, which `boxBilin_ι` computes on classes. -/
theorem boxComparison_mk (X Y : AddCommGrpCat.{0}) (k l : ℤ) (ϕ : InjectionOperad 2)
    (a : (levelSetting.homotopy k X).naive) (b : (levelSetting.homotopy l Y).naive) :
    boxLift X Y k l (Submodule.Quotient.mk (Finsupp.single ϕ (a ⊗ₜ[ℤ] b))) =
      boxBilin X Y k l a b := by
  exact (boxLift_mk _ _ _ _ _ _).trans (TensorProduct.lift.tmul _ _)

/-- The comparison `(π̂₀ℤ) ⊠ (π̂₀ℤ) → π̂₀(ℤ ⊗ ℤ)` at `X = Y = ℤ`, `k = l = 0`. -/
def boxComparisonInt :=
  boxComparison (AddCommGrpCat.of ℤ) (AddCommGrpCat.of ℤ) 0 0

/-- The comparison `(π̂₁ℤ) ⊠ (π̂₁ℤ) → π̂₂(ℤ ⊗ ℤ)` at `X = Y = ℤ`, `k = l = 1`: `[ϕ ⊗ x ⊗ y] ↦ x ⊗ y`
into `π̂₂(ℤ ⊗ ℤ) ≅ ℤ` (Schwede, Symmetric spectra, Exercise E.I.70(ii), p. 215). -/
def boxComparisonIntOne :=
  boxComparison (AddCommGrpCat.of ℤ) (AddCommGrpCat.of ℤ) 1 1

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.InjectionOperad
