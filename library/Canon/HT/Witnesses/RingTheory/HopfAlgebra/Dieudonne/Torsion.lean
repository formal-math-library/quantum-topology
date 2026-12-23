import Canon.RingTheory.HopfAlgebra.Dieudonne.Torsion
import Canon.RingTheory.HopfAlgebra.Dieudonne.Torsion.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open CategoryTheory Limits MonoidalCategory DieudonneRing CommCocommBialgCat WithConv
open scoped ChangeOfRings TensorProduct

namespace HT.Witnesses.RingTheory.HopfAlgebra.Dieudonne.Torsion

/-- `Ab` tensored over itself by `⊗_ℤ`.
Catalogue: ht-con-tensoring-of-an-abelian-category-over-abelian-groups. -/
def abSelfTensoring : AbTensoring (ModuleCat.{0} ℤ) where
  tensor := curriedTensor _
  unitIso := NatIso.ofComponents (fun X => λ_ X) fun f => leftUnitor_naturality f
  preservesColimits_left C :=
    have := (ihom.adjunction C).leftAdjoint_preservesColimits
    preservesColimits_of_natIso (F := tensorLeft C) (G := (curriedTensor _).flip.obj C)
      (NatIso.ofComponents (fun X => β_ C X)
      fun f => BraidedCategory.braiding_naturality_right C f)
  preservesColimits_right M := (ihom.adjunction M).leftAdjoint_preservesColimits

/-- `Mod_{ℤ/2}` with `⊗_{ℤ/2}` satisfies the hypotheses of Construction 1.4.2: it is
`ℤ/2`-linear and `⊗_{ℤ/2}` preserves colimits in each variable.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem zmodTwoTensorHypotheses :
    Unitalization.TensorHypotheses 2 1 (curriedTensor (ModuleCat.{0} (ZMod (2 ^ 1)))) :=
  DieudonneTorsionSanity.zmodTensorHypotheses 2 1

/-- `Mod_{ℤ/2}` with `⊗_{ℤ/2}`, its associator and its braiding (the unit forgotten).
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def zmodTwoNonunital :
    NonunitalSymmetricMonoidal (curriedTensor (ModuleCat.{0} (ZMod (2 ^ 1)))) :=
  (DieudonneTorsionSanity.unitalSymmetricMonoidalOfSymmetric _).toNonunitalSymmetricMonoidal

/-- `Mod_{ℤ/2}` with `⊗_{ℤ/2}`, unit `ℤ/2`, its associator, braiding and unitors.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def zmodTwoUnital : UnitalSymmetricMonoidal (curriedTensor (ModuleCat.{0} (ZMod (2 ^ 1)))) :=
  DieudonneTorsionSanity.unitalSymmetricMonoidalOfSymmetric _

section Hypotheses

variable (p n : ℕ)

local notation "R" => ZMod (p ^ n)

def zmodCounitNatIso :
    ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod (p ^ n))) ⋙
      ModuleCat.extendScalars (Int.castRingHom (ZMod (p ^ n))) ≅ 𝟭 _ :=
  NatIso.ofComponents (DieudonneTorsionSanity.zmodCounitIso p n)
    fun f =>
      (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom (ZMod (p ^ n)))).counit.naturality f

def zmodTensorIso :
    (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n))).zmodTensor p n ≅
      curriedTensor (ModuleCat.{0} (ZMod (p ^ n))) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (zmodCounitNatIso p n) _ ≪≫
    Functor.leftUnitor _

abbrev zT := (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n))).zmodTensor p n

/-- `ℤ/pⁿ ⊗_ℤ M`. -/
abbrev E (M : ModuleCat.{0} (ZMod (p ^ n))) : ModuleCat.{0} (ZMod (p ^ n)) :=
  (ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n))) ⋙
    ModuleCat.extendScalars (Int.castRingHom (ZMod (p ^ n)))).obj M

/-- `1 ⊗ m ∈ ℤ/pⁿ ⊗_ℤ M`. -/
def one {M : ModuleCat.{0} (ZMod (p ^ n))} (m : M) : E p n M :=
  (1 : ZMod (p ^ n)) ⊗ₜ[ℤ, Int.castRingHom (ZMod (p ^ n))] m

theorem counit_one {M : ModuleCat.{0} (ZMod (p ^ n))} (m : M) :
    ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom (ZMod (p ^ n)))).counit.app M).hom
      (one p n m) = m :=
  ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul _ M m

/-- `ℤ/pⁿ ⊗_ℤ M ≅ M`. -/
abbrev counitIso (M : ModuleCat.{0} (ZMod (p ^ n))) : E p n M ≅ M :=
  DieudonneTorsionSanity.zmodCounitIso p n M

theorem counitIso_inv_apply {M : ModuleCat.{0} (ZMod (p ^ n))} (m : M) :
    (counitIso p n M).inv.hom m = one p n m := by
  have h : ∀ x y : E p n M, (counitIso p n M).hom.hom x = (counitIso p n M).hom.hom y → x = y :=
    fun x y hxy => by
      have hx := congrArg (fun φ => φ.hom x) (counitIso p n M).hom_inv_id
      have hy := congrArg (fun φ => φ.hom y) (counitIso p n M).hom_inv_id
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] at hx hy
      rw [← hx, ← hy, hxy]
  apply h
  have := congrArg (fun φ => φ.hom m) (counitIso p n M).inv_hom_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at this
  rw [this]
  exact (counit_one p n m).symm

theorem E_ext {M N : ModuleCat.{0} (ZMod (p ^ n))} {f g : E p n M ⟶ N}
    (h : ∀ m, f.hom (one p n m) = g.hom (one p n m)) : f = g :=
  ModuleCat.ExtendScalars.hom_ext h

section Elements

theorem comp_hom_apply {X Y Z : ModuleCat.{0} (ZMod (p ^ n))} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

variable {M N K : ModuleCat.{0} (ZMod (p ^ n))}

theorem wr_tmul (f : M ⟶ N) (m : M) (k : K) : (f ▷ K).hom (m ⊗ₜ k) = f.hom m ⊗ₜ k := rfl

theorem lu_tmul (r : ZMod (p ^ n)) (m : M) :
    (λ_ M).hom.hom (r ⊗ₜ[ZMod (p ^ n)] m) = r • m :=
  ModuleCat.MonoidalCategory.leftUnitor_hom_apply r m

theorem ru_tmul (r : ZMod (p ^ n)) (m : M) :
    (ρ_ M).hom.hom (m ⊗ₜ[ZMod (p ^ n)] r) = r • m :=
  ModuleCat.MonoidalCategory.rightUnitor_hom_apply m r

end Elements

/-- The generator `(1 ⊗ m) ⊗ c` of `M ⊗ C = (ℤ/pⁿ ⊗_ℤ M) ⊗_{ℤ/pⁿ} C`. -/
def gen {M C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) : ((zT p n).obj M).obj C :=
  (one p n m ⊗ₜ[ZMod (p ^ n)] c : E p n M ⊗ C)

theorem gen_ext {M C N : ModuleCat.{0} (ZMod (p ^ n))} {f g : ((zT p n).obj M).obj C ⟶ N}
    (h : ∀ m c, f.hom (gen p n m c) = g.hom (gen p n m c)) : f = g := by
  refine ModuleCat.MonoidalCategory.tensor_ext (M₁ := E p n M) fun x c => ?_
  have := E_ext p n (N := N) (f := ((MonoidalClosed.curry f).hom c : E p n M ⟶ N))
    (g := ((MonoidalClosed.curry g).hom c : E p n M ⟶ N)) (fun m => h m c)
  exact congrArg (fun φ => φ.hom x) this

theorem zmodTensorIso_hom_gen {M C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) :
    (((zmodTensorIso p n).hom.app M).app C).hom (gen p n m c) = m ⊗ₜ c := by
  change ((counitIso p n M).hom ▷ C).hom (one p n m ⊗ₜ[ZMod (p ^ n)] c) = _
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply]
  exact congrArg (· ⊗ₜ c) (counit_one p n m)

theorem zmodTensorIso_inv_tmul {M C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) :
    (((zmodTensorIso p n).inv.app M).app C).hom (m ⊗ₜ c) = gen p n m c := by
  change ((counitIso p n M).inv ▷ C).hom (m ⊗ₜ[ZMod (p ^ n)] c) = _
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply, counitIso_inv_apply]
  rfl

theorem zT_map_gen {M M' C : ModuleCat.{0} (ZMod (p ^ n))} (f : M ⟶ M') (m : M) (c : C) :
    (((zT p n).map f).app C).hom (gen p n m c) = gen p n (f.hom m) c := rfl

theorem zT_obj_map_gen {M C C' : ModuleCat.{0} (ZMod (p ^ n))} (g : C ⟶ C') (m : M) (c : C) :
    (((zT p n).obj M).map g).hom (gen p n m c) = gen p n m (g.hom c) := rfl

theorem gen_smul_left {M C : ModuleCat.{0} (ZMod (p ^ n))} (r : ZMod (p ^ n)) (m : M) (c : C) :
    gen p n (r • m) c = r • gen p n m c := by
  rw [← zmodTensorIso_inv_tmul, ← zmodTensorIso_inv_tmul, ← map_smul, TensorProduct.smul_tmul']

theorem gen_smul_right {M C : ModuleCat.{0} (ZMod (p ^ n))} (r : ZMod (p ^ n)) (m : M) (c : C) :
    gen p n m (r • c) = r • gen p n m c := by
  rw [← zmodTensorIso_inv_tmul, ← zmodTensorIso_inv_tmul, ← map_smul, TensorProduct.tmul_smul]

/-- `(M ⊗ M') ⊗ C ≅ M ⊗ (M' ⊗ C)`: the associator of `⊗_{ℤ/pⁿ}` through `ℤ/pⁿ ⊗_ℤ M ≅ M`. -/
def actionAssoc : bifunctorComp₁₂ (curriedTensor (ModuleCat.{0} (ZMod (p ^ n)))) (zT p n) ≅
    bifunctorComp₂₃ (zT p n) (zT p n) :=
  (bifunctorComp₁₂Functor.obj (curriedTensor _)).mapIso (zmodTensorIso p n) ≪≫
    curriedAssociatorNatIso _ ≪≫
    ((bifunctorComp₂₃Functor.mapIso (zmodTensorIso p n)).app _ ≪≫
      (bifunctorComp₂₃Functor.obj (curriedTensor _)).mapIso (zmodTensorIso p n)).symm

/-- `(M ⊗ C) ⊗ C' ≅ M ⊗ (C ⊗ C')`. -/
def actionCompat : bifunctorComp₁₂ (zT p n) (curriedTensor (ModuleCat.{0} (ZMod (p ^ n)))) ≅
    bifunctorComp₂₃ (zT p n) (curriedTensor (ModuleCat.{0} (ZMod (p ^ n)))) :=
  (bifunctorComp₁₂Functor.mapIso (zmodTensorIso p n)).app _ ≪≫
    curriedAssociatorNatIso _ ≪≫ ((bifunctorComp₂₃Functor.mapIso (zmodTensorIso p n)).app _).symm

theorem actionAssoc_hom_gen {M M' C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (m' : M') (c : C) :
    ((((actionAssoc p n).hom.app M).app M').app C).hom (gen p n (m ⊗ₜ m') c) =
      gen p n m (gen p n m' c) := by
  change (((zmodTensorIso p n).hom.app (M ⊗ M')).app C ≫ (α_ M M' C).hom ≫
    (M ◁ ((zmodTensorIso p n).inv.app M').app C) ≫
    ((zmodTensorIso p n).inv.app M).app (((zT p n).obj M').obj C)).hom (gen p n (m ⊗ₜ m') c) = _
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, zmodTensorIso_hom_gen]
  have h := zmodTensorIso_inv_tmul p n m' c
  exact (congrArg (fun x => (((zmodTensorIso p n).inv.app M).app
    (((zT p n).obj M').obj C)).hom (m ⊗ₜ x)) h).trans (zmodTensorIso_inv_tmul p n m _)

theorem actionCompat_hom_gen {M C C' : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) (c' : C') :
    ((((actionCompat p n).hom.app M).app C).app C').hom (gen p n m c ⊗ₜ c') =
      gen p n m (c ⊗ₜ c') := by
  change (((zmodTensorIso p n).hom.app M).app C ▷ C' ≫ (α_ M C C').hom ≫
    ((zmodTensorIso p n).inv.app M).app (C ⊗ C')).hom (gen p n m c ⊗ₜ c') = _
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, wr_tmul, zmodTensorIso_hom_gen]
  exact zmodTensorIso_inv_tmul p n (C := C ⊗ C') m (c ⊗ₜ c')

theorem iso_inv_apply {X Y : ModuleCat.{0} (ZMod (p ^ n))} (e : X ≅ Y) {x : X} {y : Y}
    (h : e.hom.hom x = y) : e.inv.hom y = x := by
  rw [← h]
  exact congrArg (fun φ => φ.hom x) e.hom_inv_id

theorem actionAssoc_inv_gen {M M' C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (m' : M') (c : C) :
    ((((actionAssoc p n).inv.app M).app M').app C).hom (gen p n m (gen p n m' c)) =
      gen p n (m ⊗ₜ m') c :=
  iso_inv_apply p n (((actionAssoc p n).app M).app M' |>.app C) (actionAssoc_hom_gen p n m m' c)

/-- Maps out of `X ⊗ C` agree if their curried maps `X ⟶ N` agree at each `c`. -/
theorem tensor_ext_left {X C N : ModuleCat.{0} (ZMod (p ^ n))} {f g : X ⊗ C ⟶ N}
    (h : ∀ c : C, ((MonoidalClosed.curry f).hom c : X ⟶ N) = (MonoidalClosed.curry g).hom c) :
    f = g :=
  ModuleCat.MonoidalCategory.tensor_ext fun x c => congrArg (fun φ => φ.hom x) (h c)

/-- Maps out of `X ⊗ C = (ℤ/pⁿ ⊗_ℤ X) ⊗ C` agree if they agree on the `(1 ⊗ x) ⊗ c`, checked
through the curried maps `X ⟶ N`. -/
theorem zT_ext {X C N : ModuleCat.{0} (ZMod (p ^ n))} {f g : ((zT p n).obj X).obj C ⟶ N}
    (h : ∀ c : C, ((MonoidalClosed.curry (((zmodTensorIso p n).inv.app X).app C ≫ f)).hom c :
      X ⟶ N) = (MonoidalClosed.curry (((zmodTensorIso p n).inv.app X).app C ≫ g)).hom c) :
    f = g :=
  (cancel_epi _).1 (tensor_ext_left p n h)

theorem zmodUnitIso_gen {C : ModuleCat.{0} (ZMod (p ^ n))} (r : ZMod (p ^ n)) (c : C) :
    ((Unitalization.zmodUnitIso p n (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n)))
      (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear).hom.app C).hom
        (gen p n (M := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) r c) = r • c := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
  let T := DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n))
  let π := T.tensor.map (Unitalization.zmodπ p n)
  let x : ((T.tensor.obj (ModuleCat.of ℤ ℤ)).obj C) :=
    ((1 : ZMod (p ^ n)) ⊗ₜ[ℤ, Int.castRingHom (ZMod (p ^ n))] (k : ℤ) :
      (ModuleCat.extendScalars (Int.castRingHom (ZMod (p ^ n)))).obj (ModuleCat.of ℤ ℤ)) ⊗ₜ c
  have hx : gen p n (M := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) (k : ZMod (p ^ n)) c =
      ((π.app C)).hom x := rfl
  have key : π.app C ≫ (Unitalization.zmodUnitIso p n T
      (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear).hom.app C =
      T.unitIso.hom.app C := by
    have : ∀ C, IsIso (π.app C) := fun C => DieudonneTorsionSanity.isIso_tensor_map_zmodπ p n T
      (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear C
    have : IsIso π := NatIso.isIso_of_isIso_app _
    change (asIso π).hom.app C ≫ ((asIso π).inv.app C ≫ T.unitIso.hom.app C) = _
    rw [Iso.hom_inv_id_app_assoc]
  rw [hx]
  refine (congrArg (fun φ => ModuleCat.Hom.hom φ x) key : _).trans ?_
  change ((((Functor.Monoidal.εIso (ModuleCat.extendScalars (Int.castRingHom (ZMod (p ^ n))))).inv
    ▷ C) ≫ (λ_ C).hom).hom x) = _
  have hε : ((Functor.Monoidal.εIso (ModuleCat.extendScalars
      (Int.castRingHom (ZMod (p ^ n))))).inv).hom
      ((1 : ZMod (p ^ n)) ⊗ₜ[ℤ, Int.castRingHom (ZMod (p ^ n))] (k : ℤ)) = (k : ZMod (p ^ n)) := by
    change (k : ZMod (p ^ n)) * 1 = _
    exact mul_one _
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  change (λ_ C).hom.hom (_ ⊗ₜ c) = _
  rw [hε, lu_tmul]

theorem gen_ext₂ {M M' C N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj (M ⊗ M')).obj C ⟶ N}
    (h : ∀ m m' c, f.hom (gen p n (m ⊗ₜ m') c) = g.hom (gen p n (m ⊗ₜ m') c)) : f = g :=
  zT_ext p n fun c => ModuleCat.MonoidalCategory.tensor_ext fun m m' => by
    have := h m m' c
    rw [← zmodTensorIso_inv_tmul] at this
    exact this

theorem gen_ext₃ {M M' M'' C N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj ((M ⊗ M') ⊗ M'')).obj C ⟶ N}
    (h : ∀ m m' m'' c, f.hom (gen p n ((m ⊗ₜ m') ⊗ₜ m'') c) =
      g.hom (gen p n ((m ⊗ₜ m') ⊗ₜ m'') c)) : f = g :=
  zT_ext p n fun c => ModuleCat.MonoidalCategory.tensor_ext₃' fun m m' m'' => by
    have := h m m' m'' c
    rw [← zmodTensorIso_inv_tmul] at this
    exact this

theorem gen_tensor_ext₂ {M M' C C' N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj (M ⊗ M')).obj C ⊗ C' ⟶ N}
    (h : ∀ m m' c c', f.hom (gen p n (m ⊗ₜ m') c ⊗ₜ c') = g.hom (gen p n (m ⊗ₜ m') c ⊗ₜ c')) :
    f = g :=
  tensor_ext_left p n fun c' => gen_ext₂ p n fun m m' c => h m m' c c'

theorem gen_tensor_ext₃ {M C C' C'' N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : (((zT p n).obj M).obj C ⊗ C') ⊗ C'' ⟶ N}
    (h : ∀ m c c' c'', f.hom ((gen p n m c ⊗ₜ c') ⊗ₜ c'') = g.hom ((gen p n m c ⊗ₜ c') ⊗ₜ c'')) :
    f = g :=
  tensor_ext_left p n fun c'' => tensor_ext_left p n fun c' => gen_ext p n fun m c =>
    h m c c' c''

theorem gen_gen_ext {M C M' C' N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj M).obj C ⊗ ((zT p n).obj M').obj C' ⟶ N}
    (h : ∀ m c m' c', f.hom (gen p n m c ⊗ₜ gen p n m' c') =
      g.hom (gen p n m c ⊗ₜ gen p n m' c')) : f = g :=
  tensor_ext_left p n fun y => gen_ext p n fun m c => by
    have := gen_ext p n (f := MonoidalClosed.curry ((β_ _ _).hom ≫ f) |>.hom (gen p n m c))
      (g := MonoidalClosed.curry ((β_ _ _).hom ≫ g) |>.hom (gen p n m c))
      (fun m' c' => h m c m' c')
    exact congrArg (fun φ => φ.hom y) this

/-- `Mod_{ℤ/pⁿ}` with `⊗_{ℤ/pⁿ}` satisfies the monoidal hypotheses of Construction 1.4.2. -/
def zmodMonoidalHypotheses :
    Unitalization.MonoidalHypotheses p n (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n)))
      (DieudonneTorsionSanity.zmodTensorHypotheses p n) where
  toNonunitalSymmetricMonoidal :=
    (DieudonneTorsionSanity.unitalSymmetricMonoidalOfSymmetric _).toNonunitalSymmetricMonoidal
  actionAssoc := actionAssoc p n
  actionCompat := actionCompat p n
  actionPentagon M M' M'' C := gen_ext₃ p n fun m m' m'' c =>
    ((congrArg (((zT p n).obj M).map ((((actionAssoc p n).hom.app M').app M'').app C)).hom
        (actionAssoc_hom_gen p n (M' := M' ⊗ M'') m (m' ⊗ₜ m'') c)).trans
      (congrArg (gen p n m) (actionAssoc_hom_gen p n m' m'' c))).trans
    ((congrArg ((((actionAssoc p n).hom.app M).app M').app (((zT p n).obj M'').obj C)).hom
        (actionAssoc_hom_gen p n (M := M ⊗ M') (m ⊗ₜ m') m'' c)).trans
      (actionAssoc_hom_gen p n m m' (gen p n m'' c))).symm
  actionUnit_left M C := gen_ext₂ p n fun r m c =>
    ((congrArg ((Unitalization.zmodUnitIso p n _
        (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear).hom.app
          (((zT p n).obj M).obj C)).hom
        (actionAssoc_hom_gen p n (M := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) r m c)).trans
      (zmodUnitIso_gen p n r (gen p n m c))).trans
    ((congrArg (fun x => gen p n x c) (lu_tmul p n r m)).trans (gen_smul_left p n r m c)).symm
  actionUnit_right M C := gen_ext₂ p n fun m r c =>
    ((congrArg (((zT p n).obj M).map ((Unitalization.zmodUnitIso p n _
        (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear).hom.app C)).hom
        (actionAssoc_hom_gen p n (M' := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) m r c)).trans
      ((congrArg (gen p n m) (zmodUnitIso_gen p n r c)).trans (gen_smul_right p n r m c))).trans
    ((congrArg (fun x => gen p n x c) (ru_tmul p n r m)).trans (gen_smul_left p n r m c)).symm
  compat_actionAssoc M M' C C' := gen_tensor_ext₂ p n fun m m' c c' =>
    ((congrArg (fun y => (((zT p n).obj M).map ((((actionCompat p n).hom.app M').app C).app C')).hom
        ((((actionCompat p n).hom.app M).app (((zT p n).obj M').obj C)).app C' |>.hom
          (y ⊗ₜ c'))) (actionAssoc_hom_gen p n m m' c)).trans
      ((congrArg (((zT p n).obj M).map ((((actionCompat p n).hom.app M').app C).app C')).hom
        (actionCompat_hom_gen p n m (gen p n m' c) c')).trans
        (congrArg (gen p n m) (actionCompat_hom_gen p n m' c c')))).trans
    ((congrArg ((((actionAssoc p n).hom.app M).app M').app (C ⊗ C')).hom
        (actionCompat_hom_gen p n (M := M ⊗ M') (m ⊗ₜ m') c c')).trans
      (actionAssoc_hom_gen p n (C := C ⊗ C') m m' (c ⊗ₜ c'))).symm
  compat_associator M C C' C'' := gen_tensor_ext₃ p n fun m c c' c'' =>
    ((congrArg (fun y => (((zT p n).obj M).map (α_ C C' C'').hom).hom
        ((((actionCompat p n).hom.app M).app (C ⊗ C')).app C'' |>.hom (y ⊗ₜ c'')))
        (actionCompat_hom_gen p n m c c')).trans
      (congrArg (((zT p n).obj M).map (α_ C C' C'').hom).hom
        (actionCompat_hom_gen p n (C := C ⊗ C') m (c ⊗ₜ c') c''))).trans
    (actionCompat_hom_gen p n (C' := C' ⊗ C'') m c (c' ⊗ₜ c'')).symm
  compat_braiding M M' C C' := gen_gen_ext p n fun m c m' c' =>
    ((congrArg (((zT p n).obj M).map ((β_ C (((zT p n).obj M').obj C')).hom ≫
          (((actionCompat p n).hom.app M').app C').app C ≫
          ((zT p n).obj M').map (β_ C' C).hom)).hom
        (actionCompat_hom_gen p n (C' := ((zT p n).obj M').obj C') m c (gen p n m' c'))).trans
      (congrArg (fun y => gen p n m (((zT p n).obj M').map (β_ C' C).hom |>.hom y))
        (actionCompat_hom_gen p n m' c' c))).trans
    ((congrArg (fun y => ((((actionAssoc p n).hom.app M).app M').app (C ⊗ C')).hom
        (((((zT p n).map (β_ M' M).hom).app (C ⊗ C'))).hom
          ((((actionAssoc p n).inv.app M').app M).app (C ⊗ C') |>.hom
            ((((zT p n).obj M').map ((β_ C' (((zT p n).obj M).obj C)).hom ≫
              (((actionCompat p n).hom.app M).app C).app C')).hom y))))
        (actionCompat_hom_gen p n (C' := ((zT p n).obj M).obj C) m' c' (gen p n m c))).trans
    ((congrArg (fun y => ((((actionAssoc p n).hom.app M).app M').app (C ⊗ C')).hom
        (((((zT p n).map (β_ M' M).hom).app (C ⊗ C'))).hom
          ((((actionAssoc p n).inv.app M').app M).app (C ⊗ C') |>.hom
            (gen p n m' y))))
        ((congrArg ((((actionCompat p n).hom.app M).app C).app C').hom
          (rfl : (β_ C' (((zT p n).obj M).obj C)).hom.hom (c' ⊗ₜ gen p n m c) = _)).trans
          (actionCompat_hom_gen p n m c c'))).trans
      ((congrArg (fun y => ((((actionAssoc p n).hom.app M).app M').app (C ⊗ C')).hom
          ((((zT p n).map (β_ M' M).hom).app (C ⊗ C')).hom y))
        (actionAssoc_inv_gen p n (C := C ⊗ C') m' m (c ⊗ₜ c'))).trans
        (actionAssoc_hom_gen p n (C := C ⊗ C') m m' (c ⊗ₜ c'))))).symm

end Hypotheses

/-- `Mod_{ℤ/2}` with `⊗_{ℤ/2}` and `M ⊗ C = (ℤ/2 ⊗_ℤ M) ⊗_{ℤ/2} C` satisfies the monoidal
hypotheses of Construction 1.4.2: the action is associative and unital, and compatible with the
associator and braiding of `⊗_{ℤ/2}`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def zmodTwoMonoidalHypotheses :
    Unitalization.MonoidalHypotheses 2 1 (DieudonneTorsionSanity.moduleTensoring (ZMod (2 ^ 1)))
      (DieudonneTorsionSanity.zmodTensorHypotheses 2 1) :=
  zmodMonoidalHypotheses 2 1

section Projection

open ZeroObject

variable (p n : ℕ)

/-- The projection `(M, C) ↦ M` is left adjoint to `M ↦ (M, 0)`. -/
def fstAdjunction :
    CategoryTheory.Prod.fst (ModuleCat.{0} (ZMod (p ^ n))) (ModuleCat.{0} (ZMod (p ^ n))) ⊣
      (𝟭 _).prod' ((Functor.const _).obj 0) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := (f, (isZero_zero _).from_ X.2)
          invFun g := g.1
          left_inv f := rfl
          right_inv g := Prod.ext rfl ((isZero_zero _).eq_of_tgt _ _) }
      homEquiv_naturality_left_symm f g := rfl
      homEquiv_naturality_right f g := Prod.ext rfl ((isZero_zero _).eq_of_tgt _ _) }

/-- The projection `Mod_{ℤ/pⁿ}⁺ → Mod_{ℤ/pⁿ}`, `(M, C) ↦ M`, extends `Mod_{ℤ/pⁿ} → 0 ⊆ Mod_{ℤ/pⁿ}`
and carries `⊗⁺` to `⊗`: the `Mod`-part of `(M, C) ⊗⁺ (M', C')` is `M ⊗ M'`. -/
def fstTensorExtension :
    Unitalization.TensorExtension p n (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n)))
      (curriedTensor (ModuleCat.{0} (ZMod (p ^ n))))
      (DieudonneTorsionSanity.zmodTensorHypotheses p n)
      (curriedTensor (ModuleCat.{0} (ZMod (p ^ n))))
      (Unitalization.incl _ p n ⋙ CategoryTheory.Prod.fst _ _) where
  functor := CategoryTheory.Prod.fst _ _
  extendIso := Iso.refl _
  tensorIso := Iso.refl _
  preservesColimits := (fstAdjunction p n).leftAdjoint_preservesColimits

/-- The projection `Mod_{ℤ/pⁿ}⁺ → Mod_{ℤ/pⁿ}` is symmetric monoidal. -/
theorem fstTensorExtension_isSymmetricMonoidal :
    Unitalization.TensorExtension.IsSymmetricMonoidal p n (zmodMonoidalHypotheses p n)
      (DieudonneTorsionSanity.unitalSymmetricMonoidalOfSymmetric _)
      (fstTensorExtension p n) where
  assoc X Y Z := by
    change (α_ X.1 Y.1 Z.1).hom ≫ 𝟙 _ ≫ X.1 ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ Z.1 ≫ (α_ X.1 Y.1 Z.1).hom
    simp
  braid X Y := by
    change (β_ X.1 Y.1).hom ≫ 𝟙 _ = 𝟙 _ ≫ (β_ X.1 Y.1).hom
    simp
  unit := ⟨Iso.refl _, fun X => by
      change (λ_ X.1).hom = 𝟙 _ ≫ 𝟙 (𝟙_ (ModuleCat.{0} (ZMod (p ^ n)))) ▷ X.1 ≫ (λ_ X.1).hom
      simp, fun X => by
      change (ρ_ X.1).hom = 𝟙 _ ≫ X.1 ◁ 𝟙 (𝟙_ (ModuleCat.{0} (ZMod (p ^ n)))) ≫ (ρ_ X.1).hom
      simp⟩

end Projection

/-- The projection `Mod_{ℤ/2}⁺ → Mod_{ℤ/2}`, `(M, C) ↦ M`, for `⊗⁺` built from `⊗_{ℤ/2}`, is
symmetric monoidal for the associator, braiding and unitors of `⊗⁺` and of `⊗_{ℤ/2}`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem zmodTwoFstIsSymmetricMonoidal :
    Unitalization.TensorExtension.IsSymmetricMonoidal 2 1 zmodTwoMonoidalHypotheses
      zmodTwoUnital (fstTensorExtension 2 1) :=
  fstTensorExtension_isSymmetricMonoidal 2 1

section Augmentation

variable (p n : ℕ)

section
variable {p n}
variable {A B W : ModuleCat.{0} (ZMod (p ^ n))}
theorem desc_inl_apply (f : A ⟶ W) (g : B ⟶ W) (a : A) :
    (coprod.desc f g).hom ((coprod.inl : A ⟶ A ⨿ B).hom a) = f.hom a :=
  congrArg (fun φ => φ.hom a) (coprod.inl_desc f g)

theorem desc_inr_apply (f : A ⟶ W) (g : B ⟶ W) (b : B) :
    (coprod.desc f g).hom ((coprod.inr : B ⟶ A ⨿ B).hom b) = g.hom b :=
  congrArg (fun φ => φ.hom b) (coprod.inr_desc f g)

theorem map_inl_apply {A' B' : ModuleCat.{0} (ZMod (p ^ n))} (f : A ⟶ A') (g : B ⟶ B')
    (a : A) :
    (coprod.map f g).hom ((coprod.inl : A ⟶ A ⨿ B).hom a) =
      (coprod.inl : A' ⟶ A' ⨿ B').hom (f.hom a) :=
  congrArg (fun φ => φ.hom a) (coprod.inl_map f g)

theorem map_inr_apply {A' B' : ModuleCat.{0} (ZMod (p ^ n))} (f : A ⟶ A') (g : B ⟶ B')
    (b : B) :
    (coprod.map f g).hom ((coprod.inr : B ⟶ A ⨿ B).hom b) =
      (coprod.inr : B' ⟶ A' ⨿ B').hom (g.hom b) :=
  congrArg (fun φ => φ.hom b) (coprod.inr_map f g)
end

attribute [local simp] ModuleCat.hom_comp LinearMap.comp_apply desc_inl_apply desc_inr_apply
  map_inl_apply map_inr_apply ModuleCat.MonoidalCategory.tensorHom_tmul
  ModuleCat.MonoidalCategory.braiding_hom_apply ModuleCat.MonoidalCategory.whiskerLeft_apply
  ModuleCat.MonoidalCategory.whiskerRight_apply ModuleCat.MonoidalCategory.associator_hom_apply
  ModuleCat.MonoidalCategory.associator_inv_apply

/-- The distributivity map on explicit objects. -/
def dist (A₁ A₂ B₁ B₂ : ModuleCat.{0} (ZMod (p ^ n))) :
    (A₁ ⊗ B₁) ⨿ ((((zT p n).obj A₁).obj B₂ ⨿ ((zT p n).obj B₁).obj A₂) ⨿
      (A₂ ⊗ B₂)) ⟶
      (A₁ ⨿ A₂) ⊗ (B₁ ⨿ B₂) :=
  coprod.desc (coprod.inl ⊗ₘ coprod.inl) (coprod.desc (coprod.desc
    (((zmodTensorIso p n).hom.app A₁).app B₂ ≫ (coprod.inl ⊗ₘ coprod.inr))
    (((zmodTensorIso p n).hom.app B₁).app A₂ ≫ (β_ B₁ A₂).hom ≫
      (coprod.inr ⊗ₘ coprod.inl)))
    (coprod.inr ⊗ₘ coprod.inr))

attribute [local simp] zmodTensorIso_hom_gen zT_map_gen zT_obj_map_gen actionAssoc_hom_gen
  actionCompat_hom_gen actionAssoc_inv_gen zmodUnitIso_gen

theorem braid_clean (X₁ X₂ Y₁ Y₂ : ModuleCat.{0} (ZMod (p ^ n))) :
    coprod.map (β_ X₁ Y₁).hom (coprod.map (coprod.braiding _ _).hom (β_ X₂ Y₂).hom) ≫
      dist p n Y₁ Y₂ X₁ X₂ =
        dist p n X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⨿ X₂) (Y₁ ⨿ Y₂)).hom := by
  refine coprod.hom_ext ?_ (coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_)
  · refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
    simp [dist]
  · refine gen_ext p n fun m c => ?_
    simp [dist, coprod.braiding]
  · refine gen_ext p n fun m c => ?_
    simp [dist, coprod.braiding]
  · refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
    simp [dist]

/-- The braid square of `TensorExtension.IsSymmetricMonoidal` for the augmentation. -/
theorem augmentation_braid (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    (DieudonneTorsionSanity.augmentationTensorExtension p n).functor.map
        (Unitalization.braidingIso p n (zmodMonoidalHypotheses p n) X Y).hom ≫
      (((DieudonneTorsionSanity.augmentationTensorExtension p n).tensorIso.app Y).app X).hom =
    (((DieudonneTorsionSanity.augmentationTensorExtension p n).tensorIso.app X).app Y).hom ≫
      ((DieudonneTorsionSanity.unitalSymmetricMonoidalOfSymmetric _).braiding.hom.app
        ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj X)).app
        ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj Y) :=
  braid_clean p n X.1 X.2 Y.1 Y.2

open ZeroObject in
/-- `E(ℤ/pⁿ, 0) = ℤ/pⁿ ⊕ 0 ≅ ℤ/pⁿ`. -/
def unitIso' : ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n)) ⨿ (0 : ModuleCat.{0} (ZMod (p ^ n))) ≅
    𝟙_ (ModuleCat.{0} (ZMod (p ^ n))) :=
  Unitalization.coprodInitialIso (isZero_zero _).isInitial

theorem inl_coprodInitialIso_hom_apply {X I : ModuleCat.{0} (ZMod (p ^ n))} (h : IsInitial I)
    (x : X) : (Unitalization.coprodInitialIso h).hom.hom ((coprod.inl : X ⟶ X ⨿ I).hom x) = x :=
  desc_inl_apply _ _ x

attribute [local simp] inl_coprodInitialIso_hom_apply

open ZeroObject in
theorem lu_clean (X₁ X₂ : ModuleCat.{0} (ZMod (p ^ n))) :
    coprod.map (W := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n)) ⊗ X₁) (λ_ X₁).hom
      (Unitalization.coprodInitialIso
          (Unitalization.sZeroLeftIsInitial p n
            (DieudonneTorsionSanity.zmodTensorHypotheses p n) X₂) ≪≫
        Unitalization.coprodInitialIso
          (Unitalization.zmodTensorZeroIsInitial p n
            (DieudonneTorsionSanity.moduleTensoring _) X₁) ≪≫
        (Unitalization.zmodUnitIso p n (DieudonneTorsionSanity.moduleTensoring _)
          (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear).app X₂).hom =
      dist p n (ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) 0 X₁ X₂ ≫
        (unitIso' p n).hom ▷ (X₁ ⨿ X₂) ≫ (λ_ (X₁ ⨿ X₂)).hom := by
  refine coprod.hom_ext ?_ (coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_)
  · refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
    simp only [dist, coprod.inl_map, coprod.inl_desc_assoc, ModuleCat.hom_comp,
      LinearMap.comp_apply, unitIso']
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.whiskerRight_apply]
    erw [inl_coprodInitialIso_hom_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply, map_smul]
    rfl
  · refine gen_ext p n fun m c => ?_
    simp [dist, unitIso']
    rw [zmodTensorIso_hom_gen, zmodUnitIso_gen, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.whiskerRight_apply]
    erw [inl_coprodInitialIso_hom_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply, map_smul]
  · exact (Unitalization.zmodTensorZeroIsInitial p n _ X₁).hom_ext _ _
  · exact (Unitalization.sZeroLeftIsInitial p n
      (DieudonneTorsionSanity.zmodTensorHypotheses p n) X₂).hom_ext _ _

/-- The left unit square of `TensorExtension.IsSymmetricMonoidal` for the augmentation, with
`ε = unitIso' : ℤ/pⁿ ⊕ 0 ≅ ℤ/pⁿ`. -/
theorem augmentation_leftUnit (X : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    (DieudonneTorsionSanity.augmentationTensorExtension p n).functor.map
        ((Unitalization.leftUnitor p n (DieudonneTorsionSanity.moduleTensoring _)
          (DieudonneTorsionSanity.zmodTensorHypotheses p n)).hom.app X) =
      (((DieudonneTorsionSanity.augmentationTensorExtension p n).tensorIso.app
          (Unitalization.unit _ p n)).app X).hom ≫
        ((curriedTensor _).map (unitIso' p n).hom).app
          ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj X) ≫
        (DieudonneTorsionSanity.unitalSymmetricMonoidalOfSymmetric _).leftUnitor.hom.app
          ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj X) :=
  lu_clean p n X.1 X.2

section Distrib
variable {p n}

theorem distrib_hom_inl (G : ModuleCat.{0} (ZMod (p ^ n)) ⥤ ModuleCat.{0} (ZMod (p ^ n)))
    (hG : PreservesColimitsOfSize.{0, 0} G) {A B : ModuleCat.{0} (ZMod (p ^ n))} (x : G.obj A) :
    (Unitalization.coprodDistribIso G hG A B).hom.hom ((G.map coprod.inl).hom x) =
      (coprod.inl : G.obj A ⟶ G.obj A ⨿ G.obj B).hom x := by
  have : G.map coprod.inl ≫ (Unitalization.coprodDistribIso G hG A B).hom = coprod.inl := by
    simp [Unitalization.coprodDistribIso, Iso.comp_inv_eq, coprodComparison]
    exact (coprod.inl_desc _ _).symm
  exact congrArg (fun φ => φ.hom x) this

theorem distrib_hom_inr (G : ModuleCat.{0} (ZMod (p ^ n)) ⥤ ModuleCat.{0} (ZMod (p ^ n)))
    (hG : PreservesColimitsOfSize.{0, 0} G) {A B : ModuleCat.{0} (ZMod (p ^ n))} (x : G.obj B) :
    (Unitalization.coprodDistribIso G hG A B).hom.hom ((G.map coprod.inr).hom x) =
      (coprod.inr : G.obj B ⟶ G.obj A ⨿ G.obj B).hom x := by
  have : G.map coprod.inr ≫ (Unitalization.coprodDistribIso G hG A B).hom = coprod.inr := by
    simp [Unitalization.coprodDistribIso, Iso.comp_inv_eq, coprodComparison]
    exact (coprod.inr_desc _ _).symm
  exact congrArg (fun φ => φ.hom x) this

theorem distrib_inv_inl (G : ModuleCat.{0} (ZMod (p ^ n)) ⥤ ModuleCat.{0} (ZMod (p ^ n)))
    (hG : PreservesColimitsOfSize.{0, 0} G) {A B : ModuleCat.{0} (ZMod (p ^ n))} (x : G.obj A) :
    (Unitalization.coprodDistribIso G hG A B).inv.hom
      ((coprod.inl : G.obj A ⟶ G.obj A ⨿ G.obj B).hom x) = (G.map coprod.inl).hom x := by
  have : coprod.inl ≫ (Unitalization.coprodDistribIso G hG A B).inv = G.map coprod.inl := by
    simp [Unitalization.coprodDistribIso, coprodComparison]
    exact coprod.inl_desc _ _
  exact congrArg (fun φ => φ.hom x) this

theorem distrib_inv_inr (G : ModuleCat.{0} (ZMod (p ^ n)) ⥤ ModuleCat.{0} (ZMod (p ^ n)))
    (hG : PreservesColimitsOfSize.{0, 0} G) {A B : ModuleCat.{0} (ZMod (p ^ n))} (x : G.obj B) :
    (Unitalization.coprodDistribIso G hG A B).inv.hom
      ((coprod.inr : G.obj B ⟶ G.obj A ⨿ G.obj B).hom x) = (G.map coprod.inr).hom x := by
  have : coprod.inr ≫ (Unitalization.coprodDistribIso G hG A B).inv = G.map coprod.inr := by
    simp [Unitalization.coprodDistribIso, coprodComparison]
    exact coprod.inr_desc _ _
  exact congrArg (fun φ => φ.hom x) this

end Distrib

section Ext
variable {p n}

theorem zT_coprod_ext {M A B N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj M).obj (A ⨿ B) ⟶ N}
    (h₁ : ((zT p n).obj M).map coprod.inl ≫ f = ((zT p n).obj M).map coprod.inl ≫ g)
    (h₂ : ((zT p n).obj M).map coprod.inr ≫ f = ((zT p n).obj M).map coprod.inr ≫ g) :
    f = g := by
  have hG := (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n))).preservesColimits_right
    ((ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n)))).obj M)
  refine (cancel_epi (Unitalization.coprodDistribIso ((zT p n).obj M) hG A B).inv).1
    (coprod.hom_ext ?_ ?_)
  · simp only [Unitalization.coprodDistribIso, Iso.symm_inv, PreservesColimitPair.iso_hom,
      coprodComparison, coprod.desc_comp]
    exact (coprod.inl_desc _ _).trans (h₁.trans (coprod.inl_desc _ _).symm)
  · simp only [Unitalization.coprodDistribIso, Iso.symm_inv, PreservesColimitPair.iso_hom,
      coprodComparison, coprod.desc_comp]
    exact (coprod.inr_desc _ _).trans (h₂.trans (coprod.inr_desc _ _).symm)

theorem tensor_coprod_ext {A B C N : ModuleCat.{0} (ZMod (p ^ n))} {f g : (A ⨿ B) ⊗ C ⟶ N}
    (h₁ : coprod.inl ▷ C ≫ f = coprod.inl ▷ C ≫ g)
    (h₂ : coprod.inr ▷ C ≫ f = coprod.inr ▷ C ≫ g) : f = g := by
  have hG := (DieudonneTorsionSanity.zmodTensorHypotheses p n).preservesColimits_left C
  refine (cancel_epi (Unitalization.coprodDistribIso _ hG A B).inv).1
    (coprod.hom_ext ?_ ?_)
  · simp only [Unitalization.coprodDistribIso, Iso.symm_inv, PreservesColimitPair.iso_hom,
      coprodComparison, coprod.desc_comp]
    exact (coprod.inl_desc _ _).trans (h₁.trans (coprod.inl_desc _ _).symm)
  · simp only [Unitalization.coprodDistribIso, Iso.symm_inv, PreservesColimitPair.iso_hom,
      coprodComparison, coprod.desc_comp]
    exact (coprod.inr_desc _ _).trans (h₂.trans (coprod.inr_desc _ _).symm)

theorem gen_gen_ext' {M M' C N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj M).obj (((zT p n).obj M').obj C) ⟶ N}
    (h : ∀ m m' c, f.hom (gen p n m (gen p n m' c)) = g.hom (gen p n m (gen p n m' c))) :
    f = g := by
  let φ : ((zT p n).obj (M ⊗ M')).obj C ⟶ ((zT p n).obj M).obj (((zT p n).obj M').obj C) :=
    ((((actionAssoc p n).app M).app M').app C).hom
  have : Epi φ := inferInstanceAs (Epi ((((actionAssoc p n).app M).app M').app C).hom)
  refine (cancel_epi φ).1 (gen_ext₂ p n fun m m' c => ?_)
  have e : φ.hom (gen p n (m ⊗ₜ m') c) = gen p n m (gen p n m' c) :=
    actionAssoc_hom_gen p n m m' c
  change f.hom (φ.hom (gen p n (m ⊗ₜ m') c)) = g.hom (φ.hom (gen p n (m ⊗ₜ m') c))
  rw [e]
  exact h m m' c

theorem gen_tmul_ext' {M C C' N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj M).obj (C ⊗ C') ⟶ N}
    (h : ∀ m c c', f.hom (gen p n m (c ⊗ₜ c')) = g.hom (gen p n m (c ⊗ₜ c'))) :
    f = g := by
  let φ : ((zT p n).obj M).obj C ⊗ C' ⟶ ((zT p n).obj M).obj (C ⊗ C') :=
    ((((actionCompat p n).app M).app C).app C').hom
  have : Epi φ := inferInstanceAs (Epi ((((actionCompat p n).app M).app C).app C').hom)
  refine (cancel_epi φ).1 (tensor_ext_left p n fun c' => gen_ext p n fun m c => ?_)
  change (φ ≫ f).hom (gen p n m c ⊗ₜ c') = (φ ≫ g).hom (gen p n m c ⊗ₜ c')
  have e : φ.hom (gen p n m c ⊗ₜ c') = gen p n m (c ⊗ₜ c') :=
    actionCompat_hom_gen p n m c c'
  change f.hom (φ.hom (gen p n m c ⊗ₜ c')) = g.hom (φ.hom (gen p n m c ⊗ₜ c'))
  rw [e]
  exact h m c c'

theorem gen_tensor_ext {M C C' N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj M).obj C ⊗ C' ⟶ N}
    (h : ∀ m c c', f.hom (gen p n m c ⊗ₜ c') = g.hom (gen p n m c ⊗ₜ c')) : f = g :=
  tensor_ext_left p n fun c' => gen_ext p n fun m c => h m c c'

end Ext

theorem initialCoprodIso_hom_inr_apply {X I : ModuleCat.{0} (ZMod (p ^ n))} (h : IsInitial I)
    (x : X) : (Unitalization.initialCoprodIso h).hom.hom ((coprod.inr : X ⟶ I ⨿ X).hom x) = x :=
  desc_inr_apply _ _ x

attribute [local simp] initialCoprodIso_hom_inr_apply

open ZeroObject in
theorem ru_clean (X₁ X₂ : ModuleCat.{0} (ZMod (p ^ n))) :
    coprod.map (W := X₁ ⊗ ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) (ρ_ X₁).hom
      (Unitalization.coprodInitialIso
          (Unitalization.sZeroRightIsInitial p n
            (DieudonneTorsionSanity.zmodTensorHypotheses p n) X₂) ≪≫
        Unitalization.initialCoprodIso
          (Unitalization.zmodTensorZeroIsInitial p n
            (DieudonneTorsionSanity.moduleTensoring _) X₁) ≪≫
        (Unitalization.zmodUnitIso p n (DieudonneTorsionSanity.moduleTensoring _)
          (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear).app X₂).hom =
      dist p n X₁ X₂ (ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) 0 ≫
        (X₁ ⨿ X₂) ◁ (unitIso' p n).hom ≫ (ρ_ (X₁ ⨿ X₂)).hom := by
  refine coprod.hom_ext ?_ (coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_)
  · refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
    simp only [dist, coprod.inl_map, coprod.inl_desc_assoc, ModuleCat.hom_comp,
      LinearMap.comp_apply, unitIso']
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.whiskerLeft_apply]
    erw [inl_coprodInitialIso_hom_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
      map_smul]
    rfl
  · exact (Unitalization.zmodTensorZeroIsInitial p n _ X₁).hom_ext _ _
  · refine gen_ext p n fun m c => ?_
    simp [dist, unitIso']
    rw [zmodTensorIso_hom_gen, zmodUnitIso_gen, ModuleCat.MonoidalCategory.braiding_hom_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.whiskerLeft_apply]
    erw [inl_coprodInitialIso_hom_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
      map_smul]
  · exact (Unitalization.sZeroRightIsInitial p n
      (DieudonneTorsionSanity.zmodTensorHypotheses p n) X₂).hom_ext _ _

theorem augmentation_rightUnit (X : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    (DieudonneTorsionSanity.augmentationTensorExtension p n).functor.map
        ((Unitalization.rightUnitor p n (DieudonneTorsionSanity.moduleTensoring _)
          (DieudonneTorsionSanity.zmodTensorHypotheses p n)).hom.app X) =
      (((DieudonneTorsionSanity.augmentationTensorExtension p n).tensorIso.app X).app
          (Unitalization.unit _ p n)).hom ≫
        ((curriedTensor _).obj
          ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj X)).map
          (unitIso' p n).hom ≫
        (DieudonneTorsionSanity.unitalSymmetricMonoidalOfSymmetric _).rightUnitor.hom.app
          ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj X) :=
  ru_clean p n X.1 X.2

section AssocHelpers
variable {p n}

theorem tensor_ext₃h {A B C N : ModuleCat.{0} (ZMod (p ^ n))} {f g : (A ⊗ B) ⊗ C ⟶ N}
    (h : ∀ a b c, f.hom ((a ⊗ₜ b) ⊗ₜ c) = g.hom ((a ⊗ₜ b) ⊗ₜ c)) : f = g :=
  ModuleCat.MonoidalCategory.tensor_ext₃' h

section
variable {A B C D : ModuleCat.{0} (ZMod (p ^ n))}
theorem tensorHom_tmul' (f : A ⟶ B) (g : C ⟶ D) (a : A) (c : C) :
    (f ⊗ₘ g).hom (a ⊗ₜ c) = f.hom a ⊗ₜ g.hom c := rfl
theorem whiskerLeft_tmul' (f : A ⟶ B) (c : C) (a : A) :
    (C ◁ f).hom (c ⊗ₜ a) = c ⊗ₜ f.hom a := rfl
theorem whiskerRight_tmul' (f : A ⟶ B) (a : A) (c : C) :
    (f ▷ C).hom (a ⊗ₜ c) = f.hom a ⊗ₜ c := rfl
theorem braiding_tmul' (a : A) (b : B) :
    (β_ A B).hom.hom (a ⊗ₜ b) = (b ⊗ₜ a : ↑(B ⊗ A)) := rfl
theorem assoc_hom_tmul' (a : A) (b : B) (c : C) :
    (α_ A B C).hom.hom ((a ⊗ₜ b) ⊗ₜ c) = (a ⊗ₜ (b ⊗ₜ c : ↑(B ⊗ C)) : ↑(A ⊗ (B ⊗ C))) :=
  rfl
theorem assoc_inv_tmul' (a : A) (b : B) (c : C) :
    (α_ A B C).inv.hom (a ⊗ₜ (b ⊗ₜ c)) = ((a ⊗ₜ b : ↑(A ⊗ B)) ⊗ₜ c : ↑((A ⊗ B) ⊗ C)) :=
  rfl
theorem zmodTensorIso_hom_gen' {M C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) :
    (((zmodTensorIso p n).hom.app M).app C).hom (gen p n m c) = (m ⊗ₜ c : ↑(M ⊗ C)) :=
  zmodTensorIso_hom_gen p n m c
end

end AssocHelpers

theorem zT_preserves (M : ModuleCat.{0} (ZMod (p ^ n))) :
    PreservesColimitsOfSize.{0, 0} ((zT p n).obj M) :=
  (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n))).preservesColimits_right _

/-- `(M ⊗ M') ⊗ C ≅ M ⊗ (M' ⊗ C)`. -/
def aA (M M' C : ModuleCat.{0} (ZMod (p ^ n))) :
    ((zT p n).obj (M ⊗ M')).obj C ≅ ((zT p n).obj M).obj (((zT p n).obj M').obj C) :=
  (((actionAssoc p n).app M).app M').app C

/-- `(M ⊗ C) ⊗ C' ≅ M ⊗ (C ⊗ C')`. -/
def aC (M C C' : ModuleCat.{0} (ZMod (p ^ n))) :
    ((zT p n).obj M).obj C ⊗ C' ≅ ((zT p n).obj M).obj (C ⊗ C') :=
  (((actionCompat p n).app M).app C).app C'

/-- `(M ⊗ M') ⊗ C ≅ (M' ⊗ M) ⊗ C`. -/
def zTβ (M M' C : ModuleCat.{0} (ZMod (p ^ n))) :
    ((zT p n).obj (M ⊗ M')).obj C ≅ ((zT p n).obj (M' ⊗ M)).obj C :=
  ((zT p n).mapIso (β_ M M')).app C

/-- `M ⊗ (C ⊗ C') ≅ M ⊗ (C' ⊗ C)`. -/
def zTβ' (M C C' : ModuleCat.{0} (ZMod (p ^ n))) :
    ((zT p n).obj M).obj (C ⊗ C') ≅ ((zT p n).obj M).obj (C' ⊗ C) :=
  ((zT p n).obj M).mapIso (β_ C C')

/-- `M ⊗ (A ⊕ B) ≅ M ⊗ A ⊕ M ⊗ B`. -/
def dZ (M A B : ModuleCat.{0} (ZMod (p ^ n))) :
    ((zT p n).obj M).obj (A ⨿ B) ≅ ((zT p n).obj M).obj A ⨿ ((zT p n).obj M).obj B :=
  Unitalization.coprodDistribIso ((zT p n).obj M) (zT_preserves p n M) A B

/-- `(A ⊕ B) ⊗ C ≅ A ⊗ C ⊕ B ⊗ C`. -/
def dR (C A B : ModuleCat.{0} (ZMod (p ^ n))) : (A ⨿ B) ⊗ C ≅ (A ⊗ C) ⨿ (B ⊗ C) :=
  Unitalization.coprodDistribIso ((curriedTensor _).flip.obj C)
    ((DieudonneTorsionSanity.zmodTensorHypotheses p n).preservesColimits_left C) A B

/-- `C ⊗ (A ⊕ B) ≅ C ⊗ A ⊕ C ⊗ B`. -/
def dL (C A B : ModuleCat.{0} (ZMod (p ^ n))) : C ⊗ (A ⨿ B) ≅ (C ⊗ A) ⨿ (C ⊗ B) :=
  Unitalization.coprodDistribIso ((curriedTensor _).obj C)
    ((DieudonneTorsionSanity.zmodTensorHypotheses p n).preservesColimits_right C) A B

section
variable {p n}
variable {A B C M : ModuleCat.{0} (ZMod (p ^ n))}
theorem dZ_hom_inl (m : M) (a : A) :
    (dZ p n M A B).hom.hom (gen p n m ((coprod.inl : A ⟶ A ⨿ B).hom a)) =
      (coprod.inl : _ ⟶ _ ⨿ ((zT p n).obj M).obj B).hom (gen p n m a) :=
  distrib_hom_inl ((zT p n).obj M) _ (gen p n m a)
theorem dZ_hom_inr (m : M) (b : B) :
    (dZ p n M A B).hom.hom (gen p n m ((coprod.inr : B ⟶ A ⨿ B).hom b)) =
      (coprod.inr : _ ⟶ ((zT p n).obj M).obj A ⨿ _).hom (gen p n m b) :=
  distrib_hom_inr ((zT p n).obj M) _ (gen p n m b)
theorem dZ_inv_inl (m : M) (a : A) :
    (dZ p n M A B).inv.hom ((coprod.inl : _ ⟶ _ ⨿ ((zT p n).obj M).obj B).hom (gen p n m a)) =
      gen p n m ((coprod.inl : A ⟶ A ⨿ B).hom a) :=
  distrib_inv_inl ((zT p n).obj M) _ (gen p n m a)
theorem dZ_inv_inr (m : M) (b : B) :
    (dZ p n M A B).inv.hom ((coprod.inr : _ ⟶ ((zT p n).obj M).obj A ⨿ _).hom (gen p n m b)) =
      gen p n m ((coprod.inr : B ⟶ A ⨿ B).hom b) :=
  distrib_inv_inr ((zT p n).obj M) _ (gen p n m b)
theorem dR_hom_inl (a : A) (c : C) :
    (dR p n C A B).hom.hom ((coprod.inl : A ⟶ A ⨿ B).hom a ⊗ₜ c) =
      (coprod.inl : A ⊗ C ⟶ (A ⊗ C) ⨿ (B ⊗ C)).hom (a ⊗ₜ c) :=
  distrib_hom_inl ((curriedTensor _).flip.obj C) _ (a ⊗ₜ c)
theorem dR_hom_inr (b : B) (c : C) :
    (dR p n C A B).hom.hom ((coprod.inr : B ⟶ A ⨿ B).hom b ⊗ₜ c) =
      (coprod.inr : B ⊗ C ⟶ (A ⊗ C) ⨿ (B ⊗ C)).hom (b ⊗ₜ c) :=
  distrib_hom_inr ((curriedTensor _).flip.obj C) _ (b ⊗ₜ c)
theorem dL_inv_inl (c : C) (a : A) :
    (dL p n C A B).inv.hom ((coprod.inl : C ⊗ A ⟶ (C ⊗ A) ⨿ (C ⊗ B)).hom (c ⊗ₜ a)) =
      (c ⊗ₜ (coprod.inl : A ⟶ A ⨿ B).hom a : ↑(C ⊗ (A ⨿ B))) :=
  distrib_inv_inl ((curriedTensor _).obj C) _ (c ⊗ₜ a)
theorem dL_inv_inr (c : C) (b : B) :
    (dL p n C A B).inv.hom ((coprod.inr : C ⊗ B ⟶ (C ⊗ A) ⨿ (C ⊗ B)).hom (c ⊗ₜ b)) =
      (c ⊗ₜ (coprod.inr : B ⟶ A ⨿ B).hom b : ↑(C ⊗ (A ⨿ B))) :=
  distrib_inv_inr ((curriedTensor _).obj C) _ (c ⊗ₜ b)
end

/-- The `A`-part of `associatorIso` on explicit objects. -/
def assocA (M C M' C' M'' C'' : ModuleCat.{0} (ZMod (p ^ n))) :
    (((zT p n).obj (M ⊗ M')).obj C'' ⨿
        ((zT p n).obj M'').obj ((((zT p n).obj M).obj C' ⨿ ((zT p n).obj M').obj C) ⨿
          C ⊗ C')) ⨿
      (((((zT p n).obj M).obj C' ⨿ ((zT p n).obj M').obj C) ⨿ C ⊗ C') ⊗ C'') ≅
    (((zT p n).obj M).obj ((((zT p n).obj M').obj C'' ⨿ ((zT p n).obj M'').obj C') ⨿
          C' ⊗ C'') ⨿
        ((zT p n).obj (M' ⊗ M'')).obj C) ⨿
      (C ⊗ ((((zT p n).obj M').obj C'' ⨿ ((zT p n).obj M'').obj C') ⨿ C' ⊗ C'')) :=
    (coprod.mapIso (coprod.mapIso (Iso.refl _)
        (dZ p n M'' _ _ ≪≫
          coprod.mapIso (dZ p n M'' _ _) (Iso.refl _)))
      (dR p n C'' _ _ ≪≫
          coprod.mapIso (dR p n C'' _ _)
            (Iso.refl _)) ≪≫
    coprod.mapIso (coprod.mapIso (aA p n M M' C'')
        (coprod.mapIso (coprod.mapIso
          ((aA p n M'' M C').symm ≪≫ zTβ p n M'' M C' ≪≫ aA p n M M'' C')
          ((aA p n M'' M' C).symm ≪≫ zTβ p n M'' M' C))
          (zTβ' p n M'' C C' ≪≫ (aC p n M'' C' C).symm ≪≫
            β_ (((zT p n).obj M'').obj C') C)))
      (coprod.mapIso (coprod.mapIso (aC p n M C' C'')
          (aC p n M' C C'' ≪≫ zTβ' p n M' C C'' ≪≫ (aC p n M' C'' C).symm ≪≫
            β_ (((zT p n).obj M').obj C'') C))
        (α_ C C' C'')) ≪≫
    Unitalization.coprodShuffleIso _ _ _ _ _ _ _ ≪≫
    (coprod.mapIso (coprod.mapIso
        (dZ p n M _ _ ≪≫
          coprod.mapIso (dZ p n M _ _) (Iso.refl _)) (Iso.refl _))
      (dL p n C _ _ ≪≫
          coprod.mapIso (dL p n C _ _)
            (Iso.refl _))).symm)

theorem aA_hom_gen {M M' C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (m' : M') (c : C) :
    (aA p n M M' C).hom.hom (gen p n (m ⊗ₜ m') c) = gen p n m (gen p n m' c) :=
  actionAssoc_hom_gen p n m m' c

theorem aA_inv_gen {M M' C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (m' : M') (c : C) :
    (aA p n M M' C).inv.hom (gen p n m (gen p n m' c)) = gen p n (m ⊗ₜ m') c :=
  actionAssoc_inv_gen p n m m' c

theorem aC_hom_gen {M C C' : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) (c' : C') :
    (aC p n M C C').hom.hom (gen p n m c ⊗ₜ c') = gen p n m (c ⊗ₜ c') :=
  actionCompat_hom_gen p n m c c'

theorem aC_inv_gen {M C C' : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) (c' : C') :
    (aC p n M C C').inv.hom (gen p n m (c ⊗ₜ c')) = gen p n m c ⊗ₜ c' :=
  iso_inv_apply p n _ (aC_hom_gen p n m c c')

theorem zTβ_hom_gen {M M' C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (m' : M') (c : C) :
    (zTβ p n M M' C).hom.hom (gen p n (m ⊗ₜ m') c) = gen p n (m' ⊗ₜ m) c := rfl

theorem zTβ'_hom_gen {M C C' : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) (c' : C') :
    (zTβ' p n M C C').hom.hom (gen p n m (c ⊗ₜ c')) = gen p n m (c' ⊗ₜ c) := rfl

attribute [local simp] aA_hom_gen aA_inv_gen aC_hom_gen aC_inv_gen zTβ_hom_gen zTβ'_hom_gen

set_option maxHeartbeats 1000000 in
/-- The associativity square of `TensorExtension.IsSymmetricMonoidal` for the augmentation, on
explicit objects: every summand of `((M, C) ⊗⁺ (M', C')) ⊗⁺ (M'', C'')` is checked on
generators. -/
theorem assoc_clean (M C M' C' M'' C'' : ModuleCat.{0} (ZMod (p ^ n))) :
    coprod.map (α_ M M' M'').hom (assocA p n M C M' C' M'' C'').hom ≫
      dist p n M C (M' ⊗ M'')
        ((((zT p n).obj M').obj C'' ⨿ ((zT p n).obj M'').obj C') ⨿ C' ⊗ C'') ≫
      (M ⨿ C) ◁ dist p n M' C' M'' C'' =
    dist p n (M ⊗ M') ((((zT p n).obj M).obj C' ⨿ ((zT p n).obj M').obj C) ⨿ C ⊗ C')
        M'' C'' ≫
      dist p n M C M' C' ▷ (M'' ⨿ C'') ≫ (α_ _ _ _).hom := by
  refine coprod.hom_ext (tensor_ext₃h fun _ _ _ => ?_) (coprod.hom_ext (coprod.hom_ext
      (gen_ext₂ p n fun _ _ _ => ?_) (zT_coprod_ext (zT_coprod_ext
        (gen_gen_ext' fun _ _ _ => ?_) (gen_gen_ext' fun _ _ _ => ?_))
        (gen_tmul_ext' fun _ _ _ => ?_)))
    (tensor_coprod_ext (tensor_coprod_ext (gen_tensor_ext fun _ _ _ => ?_)
      (gen_tensor_ext fun _ _ _ => ?_)) (tensor_ext₃h fun _ _ _ => ?_)))
  all_goals
    repeat
      first
      | simp only [dist, assocA, Unitalization.coprodShuffleIso, Unitalization.coprodSwapMidIso,
        Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
        coprod.mapIso_hom, coprod.mapIso_inv, coprod.associator_hom, coprod.associator_inv,
        coprod.braiding_hom, coprod.braiding_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_id, LinearMap.id_apply, desc_inl_apply, desc_inr_apply, map_inl_apply,
        map_inr_apply, tensorHom_tmul', whiskerLeft_tmul', whiskerRight_tmul', braiding_tmul',
        assoc_hom_tmul', assoc_inv_tmul', zmodTensorIso_hom_gen', zT_map_gen, zT_obj_map_gen,
        aA_hom_gen, aA_inv_gen, aC_hom_gen, aC_inv_gen, zTβ_hom_gen, zTβ'_hom_gen,
        dZ_hom_inl, dZ_hom_inr, dZ_inv_inl, dZ_inv_inr, dR_hom_inl, dR_hom_inr,
        dL_inv_inl, dL_inv_inr]
      | rw [tensorHom_tmul']
      | rw [braiding_tmul']
      | rw [whiskerLeft_tmul']
      | rw [whiskerRight_tmul']
      | rw [assoc_hom_tmul']

theorem augmentation_assoc (X Y Z : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    (DieudonneTorsionSanity.augmentationTensorExtension p n).functor.map
        (Unitalization.associatorIso p n (zmodMonoidalHypotheses p n) X Y Z).hom ≫
      (((DieudonneTorsionSanity.augmentationTensorExtension p n).tensorIso.app X).app
        (((Unitalization.tensor p n _ _ (DieudonneTorsionSanity.zmodTensorHypotheses p n)).obj
          Y).obj Z)).hom ≫
      ((curriedTensor _).obj ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj
        X)).map (((DieudonneTorsionSanity.augmentationTensorExtension p n).tensorIso.app
          Y).app Z).hom =
    (((DieudonneTorsionSanity.augmentationTensorExtension p n).tensorIso.app
        (((Unitalization.tensor p n _ _ (DieudonneTorsionSanity.zmodTensorHypotheses p n)).obj
          X).obj Y)).app Z).hom ≫
      ((curriedTensor _).map
        (((DieudonneTorsionSanity.augmentationTensorExtension p n).tensorIso.app X).app Y).hom).app
        ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj Z) ≫
      (((DieudonneTorsionSanity.unitalSymmetricMonoidalOfSymmetric _).associator.hom.app
        ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj X)).app
        ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj Y)).app
        ((DieudonneTorsionSanity.augmentationTensorExtension p n).functor.obj Z) :=
  assoc_clean p n X.1 X.2 Y.1 Y.2 Z.1 Z.2

/-- MODEL (non-degenerate) of `TensorExtension.IsSymmetricMonoidal`: the augmentation
`Mod_{ℤ/pⁿ}⁺ → Mod_{ℤ/pⁿ}`, `(M, C) ↦ M ⊕ C`, is symmetric monoidal for `⊗⁺` (built from `⊗`
and `M ⊗ C = (ℤ/pⁿ ⊗_ℤ M) ⊗ C`) and `⊗`, with `ε : ℤ/pⁿ ⊕ 0 ≅ ℤ/pⁿ`. -/
theorem augmentation_isSymmetricMonoidal :
    Unitalization.TensorExtension.IsSymmetricMonoidal p n (zmodMonoidalHypotheses p n)
      (DieudonneTorsionSanity.unitalSymmetricMonoidalOfSymmetric _)
      (DieudonneTorsionSanity.augmentationTensorExtension p n) where
  assoc := augmentation_assoc p n
  braid := augmentation_braid p n
  unit := ⟨unitIso' p n, augmentation_leftUnit p n, augmentation_rightUnit p n⟩

end Augmentation

/-- The augmentation `Mod_{ℤ/2}⁺ → Mod_{ℤ/2}`, `(M, C) ↦ M ⊕ C`, extending the identity of
`Mod_{ℤ/2}` and carrying `⊗⁺` to `⊗_{ℤ/2}` by distributivity, is symmetric monoidal: compatible
with the associators, braidings and unitors of `⊗⁺` (for `S = ⊗_{ℤ/2}`) and of `⊗_{ℤ/2}`, with
`ε : ℤ/2 ⊕ 0 ≅ ℤ/2`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem zmodTwoAugmentationIsSymmetricMonoidal :
    Unitalization.TensorExtension.IsSymmetricMonoidal 2 1 zmodTwoMonoidalHypotheses
      zmodTwoUnital (DieudonneTorsionSanity.augmentationTensorExtension 2 1) :=
  augmentation_isSymmetricMonoidal 2 1

section Galois

variable (p : ℕ) [Fact p.Prime] (κ L : Type) [Field κ] [Field L] [Algebra κ L] [CharP L p]

/-- Multiplication by `p` on a Galois module, a morphism of `(LMod_{D_L/pⁿ})^{Gal}`. -/
def mulPHom {n : ℕ} (X : GaloisModule p κ L n) : GaloisModule.Hom p κ L X X where
  hom := ObjectProperty.homMk (ModuleCat.ofHom (p • LinearMap.id))
  comm σ x := (map_nsmul (X.act σ) p x).symm

end Galois

/-- `D_{𝔽₄} ⊗_{D_{𝔽₂}} W(𝔽₂)/4` with its `Gal(𝔽₄/𝔽₂)`-action (on the `D_{𝔽₄}` factor through
`W(σ)`): the base change of the unit `W(𝔽₂)/4` of `LMod_{D_{𝔽₂}/4}`.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def wittF4ModFour : GaloisModule 2 (ZMod 2) (GaloisField 2 2) 2 :=
  baseChangeObj 2 (ZMod 2) (GaloisField 2 2) 2 (unitModP 2 (ZMod 2) 2)

/-- Multiplication by `2` on `D_{𝔽₄} ⊗_{D_{𝔽₂}} W(𝔽₂)/4`, `Gal(𝔽₄/𝔽₂)`-equivariant and
`D_{𝔽₄}`-linear.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def wittF4ModFourMulTwo :
    GaloisModule.Hom 2 (ZMod 2) (GaloisField 2 2) wittF4ModFour wittF4ModFour :=
  mulPHom 2 (ZMod 2) (GaloisField 2 2) wittF4ModFour

section GroupHopf

variable (κ : Type) [Field κ] (G : Type) [CommGroup G]

/-- The group algebra `κ[G]` of a commutative group, an object of `BiAlg_κ`. -/
def groupBialg : CommCocommBialgCat.{0, 0} κ :=
  ⟨CommBialgCat.of κ (MonoidAlgebra κ G), inferInstance⟩

/-- `κ[G]` is Hopf: `f : C → κ[G]` has convolution inverse `S ∘ f`, where `S = mapDomain (·⁻¹)`
is Mathlib's antipode of `κ[G]`, a bialgebra map since `G` is commutative. -/
theorem groupBialg_isHopf : IsHopf (groupBialg κ G) := by
  intro C (f : C.obj →ₗc[κ] MonoidAlgebra κ G)
  let S : MonoidAlgebra κ G →ₗc[κ] MonoidAlgebra κ G :=
    (MonoidAlgebra.mapDomainBialgHom κ (invMonoidHom : G →* G) :
      MonoidAlgebra κ G →ₗc[κ] MonoidAlgebra κ G)
  have hS : (S : MonoidAlgebra κ G →ₗ[κ] MonoidAlgebra κ G) =
      HopfAlgebra.antipode κ (A := MonoidAlgebra κ G) := by
    refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
    simp [S, MonoidAlgebra.antipode_single]
  refine ⟨S.comp f, WithConv.ext ?_⟩
  change (toConv ((toConv (LinearMap.id : MonoidAlgebra κ G →ₗ[κ] _)).ofConv ∘ₗ f.toLinearMap) *
    toConv ((toConv (S : MonoidAlgebra κ G →ₗ[κ] MonoidAlgebra κ G)).ofConv ∘ₗ
      f.toLinearMap)).ofConv = _
  rw [← LinearMap.convMul_comp_coalgHom_distrib, hS, LinearMap.id_mul_antipode]
  ext c
  simp only [LinearMap.convOne_def, LinearMap.coe_comp, Function.comp_apply,
    CoalgHom.toLinearMap_eq_coe, LinearMap.coe_coe, CoalgHomClass.counit_comp_apply]
  rfl

/-- `κ[ℤ/pⁿ]` (group-like `g`, `Δg = g ⊗ g`) as an object of `Hopf_{κ,n}`. -/
def groupHopfTorsion (p n : ℕ) : HopfTorsionCat κ p n :=
  ⟨⟨groupBialg κ (Multiplicative (ZMod (p ^ n))), groupBialg_isHopf _ _⟩,
    DieudonneTorsionSanity.isTorsionBy_zmod κ p n⟩

/-- `[p] : κ[ℤ/pⁿ] → κ[ℤ/pⁿ]`, `g ↦ gᵖ`, a morphism of `Hopf_{κ,n}`. -/
def groupHopfPowP (p n : ℕ) : groupHopfTorsion κ p n ⟶ groupHopfTorsion κ p n :=
  ObjectProperty.homMk (ObjectProperty.homMk (ObjectProperty.homMk
    (CommBialgCat.ofHom (MonoidAlgebra.mapDomainBialgHom κ (powMonoidHom p)))))

end GroupHopf

/-- `𝔽₄ ⊗_{𝔽₂} 𝔽₂[ℤ/4]` with `σ ∈ Gal(𝔽₄/𝔽₂)` acting by `σ ⊗ id`, an object of
`Hopf^{Gal}_{𝔽₄,2}`: the base change of the group algebra `𝔽₂[ℤ/4] ∈ Hopf_{𝔽₂,2}`.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def f4GroupZ4 : GaloisHopf 2 (ZMod 2) (GaloisField 2 2) 2 :=
  baseChangeHopfObj 2 (ZMod 2) (GaloisField 2 2) 2 (groupHopfTorsion (ZMod 2) 2 2)

/-- `id ⊗ [2] : 𝔽₄ ⊗_{𝔽₂} 𝔽₂[ℤ/4] → 𝔽₄ ⊗_{𝔽₂} 𝔽₂[ℤ/4]`, `l ⊗ g ↦ l ⊗ g²`, a
`Gal(𝔽₄/𝔽₂)`-equivariant morphism of `Hopf_{𝔽₄,2}`.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def f4GroupZ4PowTwo : GaloisHopf.Hom 2 (ZMod 2) (GaloisField 2 2) f4GroupZ4 f4GroupZ4 :=
  (baseChangeHopf 2 (ZMod 2) (GaloisField 2 2) 2).map (groupHopfPowP (ZMod 2) 2 2)

/-- `f4GroupZ4PowTwo` sends `l ⊗ g` to `l ⊗ g²`. -/
theorem f4GroupZ4PowTwo_tmul (l : GaloisField 2 2) (g : Multiplicative (ZMod (2 ^ 2))) :
    f4GroupZ4PowTwo.hom.hom.hom.hom.hom (l ⊗ₜ[ZMod 2] MonoidAlgebra.single g 1) =
      l ⊗ₜ[ZMod 2] MonoidAlgebra.single (g ^ 2) 1 := by
  change l ⊗ₜ[ZMod 2] MonoidAlgebra.mapDomainBialgHom (ZMod 2) (powMonoidHom 2)
    (MonoidAlgebra.single g 1) = _
  rw [MonoidAlgebra.mapDomainBialgHom_single, powMonoidHom_apply]
  rfl

end HT.Witnesses.RingTheory.HopfAlgebra.Dieudonne.Torsion
