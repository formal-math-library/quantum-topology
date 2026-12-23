import Canon.AlgebraicGeometry.DModule.Twisted.Gerbe

/-!
# Multiplications on the structure sheaf

For a cosimplicial ring `A` and a unit `c` of `A_2` that satisfies the multiplicative cocycle
identity, `structureTwist A c` is the object of `G(V)` whose line bundle is the structure sheaf of
`V⟨2⟩` and whose multiplication `β` sends `1 ⊗ 1` to `c`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial ChangeOfRings CosimplicialObject

namespace ComplementaryLemmas

section Elements

variable {A : CosimplicialObject CommRingCat.{u}}

/-- The element `s ⊗ x` of the pullback `f^* M = A_n ⊗_{A_m} M`. -/
abbrev pureTensor {m n : SimplexCategory} (f : m ⟶ n) {M : ModuleCat.{u} (A.obj m)} (s : A.obj n)
    (x : M) : (A.baseChange f).obj M :=
  s ⊗ₜ[A.obj m, (A.map f).hom] x

theorem pureTensor_smul {m n : SimplexCategory} (f : m ⟶ n) {M : ModuleCat.{u} (A.obj m)}
    (s : A.obj n) (a : A.obj m) (x : M) :
    pureTensor f s (a • x) = (A.map f).hom a • pureTensor f s x := by
  let m1 : Module (A.obj m) (A.obj n) := Module.compHom _ (A.map f).hom
  exact (TensorProduct.smul_tmul (R := A.obj m) a s x).symm.trans
    (ModuleCat.ExtendScalars.smul_tmul (A.map f).hom _ _ _).symm

theorem pureTensor_eq_smul {m n : SimplexCategory} (f : m ⟶ n) {M : ModuleCat.{u} (A.obj m)}
    (s : A.obj n) (x : M) : pureTensor f s x = s • pureTensor f 1 x :=
  ((ModuleCat.ExtendScalars.smul_tmul (A.map f).hom s 1 x).trans
    (congrArg (pureTensor f · x) (mul_one s))).symm

theorem eqToHom_pureTensor {R S : Type u} [CommRing R] [CommRing S] {φ ψ : R →+* S} (e : φ = ψ)
    (M : ModuleCat.{u} R)
    (h : (ModuleCat.extendScalars φ).obj M = (ModuleCat.extendScalars ψ).obj M)
    (s : S) (x : M) : (eqToHom h).hom (s ⊗ₜ[R, φ] x) = s ⊗ₜ[R, ψ] x := by
  subst e
  rfl

theorem baseChangeComp_hom_pureTensor {l m n : SimplexCategory} {f : l ⟶ m} {g : m ⟶ n} {h : l ⟶ n}
    (w : f ≫ g = h) (M : ModuleCat.{u} (A.obj l)) (x : M) :
    (A.baseChangeComp w M).hom (pureTensor g 1 (pureTensor f 1 x)) = pureTensor h 1 x := by
  have e : (A.map g).hom.comp (A.map f).hom = (A.map h).hom := by
    subst w
    exact (congrArg CommRingCat.Hom.hom ((A : SimplexCategory ⥤ CommRingCat).map_comp f g)).symm
  let i := (ModuleCat.extendScalarsComp (A.map f).hom (A.map g).hom).app M
  have h1 : i.inv (pureTensor g 1 (pureTensor f 1 x)) =
      (1 : A.obj n) ⊗ₜ[A.obj l, (A.map g).hom.comp (A.map f).hom] x :=
    (congrArg i.inv (ModuleCat.extendScalarsComp_hom_app_one_tmul (A.map f).hom (A.map g).hom M
      x).symm).trans (i.hom_inv_id_apply _)
  exact (congrArg _ h1).trans (eqToHom_pureTensor e M
    (congrArg (fun φ => (ModuleCat.extendScalars φ).obj M) e) 1 x)

theorem baseChangeComp_inv_pureTensor {l m n : SimplexCategory} {f : l ⟶ m} {g : m ⟶ n} {h : l ⟶ n}
    (w : f ≫ g = h) (M : ModuleCat.{u} (A.obj l)) (x : M) :
    (A.baseChangeComp w M).inv (pureTensor h 1 x) = pureTensor g 1 (pureTensor f 1 x) := by
  rw [← baseChangeComp_hom_pureTensor w M x]
  exact (A.baseChangeComp w M).hom_inv_id_apply _

theorem μIso_hom_pureTensor {m n : SimplexCategory} (f : m ⟶ n) {M N : ModuleCat.{u} (A.obj m)}
    (x : M) (y : N) : (Functor.Monoidal.μIso (A.baseChange f) M N).hom
      (pureTensor f 1 x ⊗ₜ pureTensor f 1 y) = pureTensor f 1 (x ⊗ₜ y) := by
  have h : (Functor.Monoidal.μIso (A.baseChange f) M N).inv (pureTensor f 1 (x ⊗ₜ y)) =
      pureTensor f 1 x ⊗ₜ pureTensor f 1 y :=
    ModuleCat.extendScalars_δ_tmul (A.map f).hom M N x y
  rw [← h]
  exact (Functor.Monoidal.μIso (A.baseChange f) M N).inv_hom_id_apply _

end Elements

variable (A : CosimplicialObject CommRingCat.{u})

/-- The structure sheaf of `Spec A_n`. -/
abbrev structureModule (n : SimplexCategory) : ModuleCat.{u} (A.obj n) :=
  ModuleCat.of (A.obj n) (A.obj n)

/-- The pullback of the structure sheaf is the structure sheaf. -/
def pullStructure {m n : SimplexCategory} (f : m ⟶ n) :
    (A.baseChange f).obj (structureModule A m) ≅ structureModule A n :=
  letI := (A.map f).hom.toAlgebra
  (TensorProduct.AlgebraTensorModule.rid (A.obj m) (A.obj n) (A.obj n)).toModuleIso

theorem pullStructure_inv {m n : SimplexCategory} (f : m ⟶ n) (s : A.obj n) :
    (pullStructure A f).inv s = pureTensor f s (1 : A.obj m) :=
  rfl

theorem pullStructure_hom {m n : SimplexCategory} (f : m ⟶ n) (s : A.obj n) :
    (pullStructure A f).hom (pureTensor f s (1 : A.obj m)) = s :=
  (pullStructure A f).inv_hom_id_apply s

/-- The isomorphism `p₁₂^* O ⊗ p₂₃^* O ≅ p₁₃^* O` that sends `1 ⊗ 1` to `c`. -/
def structureMul (c : (A.obj ⦋2⦌)ˣ) :
    (A.baseChange (SimplexCategory.δ 2)).obj (structureModule A ⦋1⦌) ⊗
        (A.baseChange (SimplexCategory.δ 0)).obj (structureModule A ⦋1⦌) ≅
      (A.baseChange (SimplexCategory.δ 1)).obj (structureModule A ⦋1⦌) :=
  (pullStructure A _ ⊗ᵢ pullStructure A _) ≪≫ λ_ (structureModule A ⦋2⦌) ≪≫
    (LinearEquiv.smulOfUnit c).toModuleIso ≪≫ (pullStructure A _).symm

variable {A}

theorem structureMul_hom (c : (A.obj ⦋2⦌)ˣ) :
    (structureMul A c).hom (pureTensor (SimplexCategory.δ 2) 1 (1 : A.obj ⦋1⦌) ⊗ₜ
        pureTensor (SimplexCategory.δ 0) 1 (1 : A.obj ⦋1⦌)) =
      (c : A.obj ⦋2⦌) • pureTensor (SimplexCategory.δ 1) 1 (1 : A.obj ⦋1⦌) := by
  change (pullStructure A _).inv ((LinearEquiv.smulOfUnit c) ((λ_ (structureModule A ⦋2⦌)).hom
    ((pullStructure A _).hom (pureTensor _ 1 (1 : A.obj ⦋1⦌)) ⊗ₜ
      (pullStructure A _).hom (pureTensor _ 1 (1 : A.obj ⦋1⦌))))) = _
  rw [pullStructure_hom, pullStructure_hom, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change (pullStructure A _).inv ((c : A.obj ⦋2⦌) • ((1 : A.obj ⦋2⦌) • (1 : A.obj ⦋2⦌))) = _
  rw [one_smul, map_smul, pullStructure_inv]

/-- The pullback of `β` along `f`, on the generator `1 ⊗ 1`. -/
theorem mulAt_hom (c : (A.obj ⦋2⦌)ˣ) {n : SimplexCategory} (f : ⦋2⦌ ⟶ n) {a b d : ⦋1⦌ ⟶ n}
    (ha : SimplexCategory.δ 2 ≫ f = a) (hb : SimplexCategory.δ 0 ≫ f = b)
    (hd : SimplexCategory.δ 1 ≫ f = d) :
    (A.mulAt (structureMul A c) f ha hb hd).hom
        (pureTensor a 1 (1 : A.obj ⦋1⦌) ⊗ₜ pureTensor b 1 (1 : A.obj ⦋1⦌)) =
      (A.map f).hom c • pureTensor d 1 (1 : A.obj ⦋1⦌) := by
  change (A.baseChangeComp hd _).hom ((A.baseChange f).map (structureMul A c).hom
    ((Functor.Monoidal.μIso (A.baseChange f) _ _).hom
      ((A.baseChangeComp ha _).inv (pureTensor a 1 (1 : A.obj ⦋1⦌)) ⊗ₜ
        (A.baseChangeComp hb _).inv (pureTensor b 1 (1 : A.obj ⦋1⦌))))) = _
  rw [baseChangeComp_inv_pureTensor, baseChangeComp_inv_pureTensor, μIso_hom_pureTensor]
  change (A.baseChangeComp hd _).hom (pureTensor f 1 ((structureMul A c).hom _)) = _
  rw [structureMul_hom, pureTensor_smul, map_smul, baseChangeComp_hom_pureTensor]

/-- Every element of `f^* O` is a multiple of the generator. -/
theorem exists_eq_smul_pureTensor {m n : SimplexCategory} (f : m ⟶ n)
    (x : (A.baseChange f).obj (structureModule A m)) :
    ∃ s : A.obj n, x = s • pureTensor f 1 (1 : A.obj m) := by
  refine ⟨(pullStructure A f).hom x, ?_⟩
  rw [← pureTensor_eq_smul, ← pullStructure_inv]
  exact ((pullStructure A f).hom_inv_id_apply x).symm

/-- Two maps out of `M ⊗ a^* O ⊗ b^* O` are equal if they agree on the elements `x ⊗ 1 ⊗ 1`. -/
theorem hom_ext_structure {m n : SimplexCategory} {a b : m ⟶ n} {M N : ModuleCat.{u} (A.obj n)}
    {F G : (M ⊗ (A.baseChange a).obj (structureModule A m)) ⊗
      (A.baseChange b).obj (structureModule A m) ⟶ N}
    (h : ∀ x : M, F (x ⊗ₜ pureTensor a 1 (1 : A.obj m) ⊗ₜ pureTensor b 1 (1 : A.obj m)) =
      G (x ⊗ₜ pureTensor a 1 (1 : A.obj m) ⊗ₜ pureTensor b 1 (1 : A.obj m))) : F = G := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  obtain ⟨s, rfl⟩ := exists_eq_smul_pureTensor a y
  obtain ⟨t, rfl⟩ := exists_eq_smul_pureTensor b z
  rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul,
    map_smul, map_smul, map_smul, h]

variable (A) in
/-- The object `(O, c)` of `G(V)`, for a unit `c` with `d₃ c · d₁ c = d₀ c · d₂ c`. -/
def structureTwist (c : (A.obj ⦋2⦌)ˣ)
    (hc : (A.map (SimplexCategory.δ (n := 2) 3)).hom c *
        (A.map (SimplexCategory.δ (n := 2) 1)).hom c =
      (A.map (SimplexCategory.δ (n := 2) 0)).hom c *
        (A.map (SimplexCategory.δ (n := 2) 2)).hom c) : A.MultiplicativeLineBundle where
  R := structureModule A ⦋1⦌
  invertible := inferInstanceAs (Module.Invertible (A.obj ⦋1⦌) (A.obj ⦋1⦌))
  β := structureMul A c
  assoc := hom_ext_structure fun x => by
    obtain ⟨s, rfl⟩ := exists_eq_smul_pureTensor _ x
    rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, map_smul]
    refine congrArg (s • ·) ?_
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply, mulAt_hom,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, mulAt_hom, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_smul, map_smul, mulAt_hom, mulAt_hom, smul_smul, smul_smul, hc]

end ComplementaryLemmas
