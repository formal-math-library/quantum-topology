import Canon.RepresentationTheory.GeometricLanglands.Satake.Tannakian
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The tower of Satake categories of the trivial group

For the trivial group over a finite field the Satake category with coefficients `ℤ/n` is the category
of representations of the Weil group of the field on finitely generated projective modules, and the
fibre functor is the identity.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry.Perfectoid.PerfdData
open scoped TensorProduct

namespace ComplementaryLemmas.SatakeTower

section Tower

variable {W : Type} [Group W]

/-- `S ⊗_R V`, `W` acting on `V`. -/
def bcRep {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (V : Rep.{0} R W) :
    Rep.{0} S W :=
  Rep.of (X := S ⊗[R] V)
    { toFun := fun w => (V.ρ w).baseChange S
      map_one' := by ext; simp
      map_mul' := fun _ _ => by ext; simp }

/-- Base change `S ⊗_R − : Rep_W(R) → Rep_W(S)`. -/
def bcFunctor (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    Rep.{0} R W ⥤ Rep.{0} S W where
  obj := bcRep
  map f := Rep.ofHom
    { toLinearMap := f.hom.toLinearMap.baseChange S
      isIntertwining' := fun w => by ext; simp [Rep.hom_comm_apply] }
  map_id _ := by ext; exact (Rep.id_apply _ _).symm
  map_comp _ _ := by ext; rfl

@[simp]
theorem bcRep_ρ_tmul {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (V : Rep.{0} R W)
    (w : W) (s : S) (v : V) : ((bcFunctor R S).obj V).ρ w (s ⊗ₜ[R] v) = s ⊗ₜ V.ρ w v :=
  rfl

@[simp]
theorem bcFunctor_map_tmul {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {V V' : Rep.{0} R W} (f : V ⟶ V') (s : S) (v : V) :
    ((bcFunctor R S).map f).hom (s ⊗ₜ[R] v) = s ⊗ₜ f.hom v :=
  rfl

/-- `S`-linear maps out of `S ⊗_R M` agree if they agree on pure tensors. -/
theorem tensor_linearMap_ext {R S M P : Type} [CommRing R] [CommRing S] [A : Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module S P] {f g : S ⊗[R] M →ₗ[S] P}
    (h : ∀ s m, f (s ⊗ₜ m) = g (s ⊗ₜ m)) : f = g :=
  LinearMap.ext fun x => x.induction_on (by rw [map_zero, map_zero]) h
    fun x y hx hy => by rw [map_add, map_add, hx, hy]

/-- A `W`-equivariant linear equivalence is an isomorphism of representations. -/
def repIso {R : Type} [CommRing R] {A B : Rep.{0} R W} (e : A.V ≃ₗ[R] B.V)
    (he : ∀ w, e.toLinearMap ∘ₗ A.ρ w = B.ρ w ∘ₗ e.toLinearMap) : A ≅ B where
  hom := ConcreteCategory.ofHom (C := Rep.{0} R W) ⟨e.toLinearMap, he⟩
  inv := ConcreteCategory.ofHom (C := Rep.{0} R W)
    ⟨e.symm.toLinearMap, fun w => LinearMap.ext fun x => e.injective (by
      simpa using (LinearMap.congr_fun (he w) (e.symm x)).symm)⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

@[simp]
theorem repIso_hom_apply {R : Type} [CommRing R] {A B : Rep.{0} R W} (e : A.V ≃ₗ[R] B.V) (he)
    (x : A) : (repIso e he).hom.hom x = e x :=
  rfl

/-- `R ⊗_R − ≅ 𝟭`. -/
def bcSelfIso (R : Type) [CommRing R] : bcFunctor (W := W) R R ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun V => repIso (TensorProduct.lid R V) fun w => TensorProduct.ext' fun r v =>
      ((V.ρ w).map_smul r v).symm)
    fun f => Rep.hom_ext (Representation.IntertwiningMap.ext
      (TensorProduct.ext' fun r v => (f.hom.toLinearMap.map_smul r v).symm))

/-- `R ⊗_R − ≅ 𝟭` for an algebra structure `R → R` equal to the identity one. -/
def bcSelfIso' (R : Type) [CommRing R] (A : Algebra R R) (hA : A = Algebra.id R) :
    @bcFunctor W _ R R _ _ A ≅ 𝟭 _ := by
  subst hA
  exact bcSelfIso R

theorem bcSelfIso'_hom_tmul (R : Type) [CommRing R] (A : Algebra R R) (hA : A = Algebra.id R)
    (V : Rep.{0} R W) (r : R) (v : V) :
    ((bcSelfIso' R A hA).hom.app V).hom (@TensorProduct.tmul R _ R V _ _ A.toModule _ r v) =
      r • v := by
  subst hA
  rfl

theorem bcSelfIso'_inv_apply (R : Type) [CommRing R] (A : Algebra R R) (hA : A = Algebra.id R)
    (V : Rep.{0} R W) (v : V) :
    ((bcSelfIso' R A hA).inv.app V).hom v =
      @TensorProduct.tmul R _ R V _ _ A.toModule _ 1 v := by
  subst hA
  rfl

/-- `T ⊗_R − ≅ T ⊗_S (S ⊗_R −)`. -/
def bcCompIso (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] :
    bcFunctor (W := W) R T ≅ bcFunctor R S ⋙ bcFunctor S T :=
  NatIso.ofComponents
    (fun V => repIso (B := (bcFunctor S T).obj ((bcFunctor R S).obj V))
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T V).symm
      fun _ => tensor_linearMap_ext fun _ _ => rfl)
    fun _ => Rep.hom_ext (Representation.IntertwiningMap.ext
      (tensor_linearMap_ext fun _ _ => rfl))

theorem bcCompIso_hom_tmul (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra S T] [Algebra R T] [IsScalarTower R S T] (V : Rep.{0} R W) (t : T) (v : V) :
    (((bcCompIso R S T).hom.app V).hom (t ⊗ₜ[R] v) : T ⊗[S] (S ⊗[R] V)) = t ⊗ₜ (1 ⊗ₜ v) :=
  rfl

/-- Left unit law: `T ⊗_R − → T ⊗_T (T ⊗_R −) → T ⊗_R −` is the identity. -/
theorem bcCompIso_bcSelfIso'_left {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (A : Algebra S S) (hA : A = Algebra.id S) (hT : @IsScalarTower R S S _ A.toSMul _)
    (V : Rep.{0} R W) :
    (@bcCompIso W _ R S S _ _ _ _ A _ hT).hom.app V ≫
      (bcSelfIso' S A hA).hom.app ((bcFunctor R S).obj V) = 𝟙 _ := by
  subst hA
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (tensor_linearMap_ext fun s v => ?_))
  change s • ((1 : S) ⊗ₜ[R] v) = s ⊗ₜ v
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Right unit law: `S ⊗_R − → S ⊗_R (R ⊗_R −) → S ⊗_R −` is the identity. -/
theorem bcCompIso_bcSelfIso'_right {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (A : Algebra R R) (hA : A = Algebra.id R) (hT : @IsScalarTower R R S A.toSMul _ _)
    (V : Rep.{0} R W) :
    (@bcCompIso W _ R R S _ _ _ A _ _ hT).hom.app V ≫
      (bcFunctor R S).map ((bcSelfIso' R A hA).hom.app V) = 𝟙 _ := by
  subst hA
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (tensor_linearMap_ext fun s v => ?_))
  change s ⊗ₜ[R] ((1 : R) • v) = s ⊗ₜ v
  rw [one_smul]

end Tower

section ZModTower

/-- `ℤ/n → ℤ/m` for `m ∣ n`, as an algebra. -/
abbrev zAlg {m n : ℕ} (h : m ∣ n) : Algebra (ZMod n) (ZMod m) :=
  (ZMod.castHom h (ZMod m)).toAlgebra

theorem zAlg_refl (n : ℕ) : zAlg (dvd_refl n) = Algebra.id (ZMod n) :=
  Algebra.algebra_ext _ _ fun r => by
    change ZMod.castHom (dvd_refl n) (ZMod n) r = r
    rw [ZMod.castHom_self]
    rfl

theorem zAlg_comp {l m n : ℕ} (h₁ : l ∣ m) (h₂ : m ∣ n) (x : ZMod n) :
    ZMod.castHom h₁ (ZMod l) (ZMod.castHom h₂ (ZMod m) x) = ZMod.castHom (h₁.trans h₂) (ZMod l) x :=
  RingHom.congr_fun (Subsingleton.elim ((ZMod.castHom h₁ (ZMod l)).comp (ZMod.castHom h₂ _))
    (ZMod.castHom (h₁.trans h₂) _)) x

theorem zTower {l m n : ℕ} (h₁ : l ∣ m) (h₂ : m ∣ n) :
    letI := zAlg h₁; letI := zAlg h₂; letI := zAlg (h₁.trans h₂)
    IsScalarTower (ZMod n) (ZMod m) (ZMod l) := by
  let := zAlg h₁; let := zAlg h₂; let := zAlg (h₁.trans h₂)
  exact IsScalarTower.of_algebraMap_eq fun x => (zAlg_comp h₁ h₂ x).symm

/-- For discrete `W`, every linear action is continuous in the module topology. -/
theorem isContinuousAction_of_discrete (Λ : Type) [CommRing Λ] [TopologicalSpace Λ]
    [IsTopologicalRing Λ] {V : Type} [AddCommGroup V] [Module Λ V] {W : Type}
    [TopologicalSpace W] [DiscreteTopology W] (a : W → V →ₗ[Λ] V) :
    Module.IsContinuousAction Λ fun w v => a w v := by
  let := moduleTopology Λ V
  have : IsModuleTopology Λ V := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd Λ V
  exact continuous_prod_of_discrete_left.mpr fun w => IsModuleTopology.continuous_of_linearMap (a w)

/-- The Weil group `ℤ` of a finite field (discrete). -/
abbrev WeilFq : Type := Multiplicative ℤ

/-- `Rep_W(ℤ/n)`, `W = ℤ`. -/
abbrev RepCont (p : ℕ) (n : ZMod.PrimeToPIndex p) : Type 1 :=
  (Rep.continuousObjects (ZMod n.1) WeilFq).FullSubcategory

/-- `Rep_W(ℤ/n)` (`W = ℤ` discrete) is closed under `⊗` and contains the unit `ℤ/n`. -/
instance continuousObjects_isMonoidal (n : ℕ) :
    (Rep.continuousObjects (ZMod n) WeilFq).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Finite (ZMod n) (ZMod n)),
    inferInstanceAs (Module.Projective (ZMod n) (ZMod n)),
    isContinuousAction_of_discrete _ fun w => (𝟙_ (Rep.{0} (ZMod n) WeilFq)).ρ w⟩
  prop_tensor X Y hX hY := by
    have := hX.1
    have := hX.2.1
    have := hY.1
    have := hY.2.1
    exact ⟨inferInstanceAs (Module.Finite (ZMod n) (X.V ⊗[ZMod n] Y.V)),
      inferInstanceAs (Module.Projective (ZMod n) (X.V ⊗[ZMod n] Y.V)),
      isContinuousAction_of_discrete _ fun w => (X ⊗ Y).ρ w⟩

theorem bc_mem {m n : ℕ} (h : m ∣ n) (V : Rep.{0} (ZMod n) WeilFq)
    (hV : Rep.continuousObjects (ZMod n) WeilFq V) :
    Rep.continuousObjects (ZMod m) WeilFq ((@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).obj V) := by
  let := zAlg h
  have := hV.1
  have := hV.2.1
  exact ⟨(inferInstance : Module.Finite (ZMod m) (ZMod m ⊗[ZMod n] V)),
    (inferInstance : Module.Projective (ZMod m) (ZMod m ⊗[ZMod n] V)),
    isContinuousAction_of_discrete _ fun w => _⟩

/-- `− ⊗ ℤ/m : Rep_W(ℤ/n) → Rep_W(ℤ/m)`. -/
def redZ (p : ℕ) {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) : RepCont p n ⥤ RepCont p m :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ @bcFunctor WeilFq _ _ _ _ _ (zAlg h))
    fun V => bc_mem h V.obj V.property

/-- `− ⊗_{ℤ/n} ℤ/n ≅ 𝟭`. -/
def redIdZ (p : ℕ) (n : ZMod.PrimeToPIndex p) : redZ p (dvd_refl n.1) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun V => ObjectProperty.isoMk _
      ((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).app V.obj))
    fun f => ObjectProperty.hom_ext _
      ((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).hom.naturality f.hom)

/-- `− ⊗_{ℤ/n} ℤ/l ≅ (− ⊗_{ℤ/n} ℤ/m) ⊗_{ℤ/m} ℤ/l`. -/
def redCompZ (p : ℕ) {l m n : ZMod.PrimeToPIndex p} (h₁ : l.1 ∣ m.1) (h₂ : m.1 ∣ n.1) :
    redZ p (h₁.trans h₂) ≅ redZ p h₂ ⋙ redZ p h₁ :=
  letI := zAlg h₁; letI := zAlg h₂; letI := zAlg (h₁.trans h₂); haveI := zTower h₁ h₂
  NatIso.ofComponents
    (fun V => ObjectProperty.isoMk _ ((bcCompIso (ZMod n.1) (ZMod m.1) (ZMod l.1)).app V.obj))
    fun f => ObjectProperty.hom_ext _
      ((bcCompIso (W := WeilFq) (ZMod n.1) (ZMod m.1) (ZMod l.1)).hom.naturality f.hom)

theorem redCompZ_redIdZ_left (p : ℕ) {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)
    (X : RepCont p n) :
    (redCompZ p (dvd_refl m.1) h).hom.app X ≫ (redIdZ p m).hom.app ((redZ p h).obj X) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  let := zAlg h
  exact bcCompIso_bcSelfIso'_left (zAlg (dvd_refl m.1)) (zAlg_refl m.1) (zTower _ _) X.obj

theorem redCompZ_redIdZ_right (p : ℕ) {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)
    (X : RepCont p n) :
    (redCompZ p h (dvd_refl n.1)).hom.app X ≫ (redZ p h).map ((redIdZ p n).hom.app X) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  let := zAlg h
  exact bcCompIso_bcSelfIso'_right (zAlg (dvd_refl n.1)) (zAlg_refl n.1) (zTower _ _) X.obj

theorem redCompZ_assoc (p : ℕ) {k l m n : ZMod.PrimeToPIndex p} (h₁ : k.1 ∣ l.1)
    (h₂ : l.1 ∣ m.1) (h₃ : m.1 ∣ n.1) (X : RepCont p n) :
    (redCompZ p (h₁.trans h₂) h₃).hom.app X ≫ (redCompZ p h₁ h₂).hom.app ((redZ p h₃).obj X) =
      (redCompZ p h₁ (h₂.trans h₃)).hom.app X ≫ (redZ p h₁).map ((redCompZ p h₂ h₃).hom.app X) := by
  refine ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
    (tensor_linearMap_ext (A := zAlg ((h₁.trans h₂).trans h₃)) fun s v => ?_)))
  rfl
/-- Two morphisms of a full subcategory have an equalizer if that of the underlying morphisms lies in
the subcategory. -/
theorem hasEqualizer_fullSubcategory {C : Type*} [Category* C] {P : ObjectProperty C}
    {A B : P.FullSubcategory} (f g : A ⟶ B) [HasEqualizer f.hom g.hom]
    (h : P (equalizer f.hom g.hom)) : HasEqualizer f g :=
  ⟨⟨Fork.ofι (P := ⟨_, h⟩) (ObjectProperty.homMk (equalizer.ι f.hom g.hom))
      (ObjectProperty.hom_ext _ (equalizer.condition f.hom g.hom)),
    Fork.IsLimit.mk' _ fun s => ⟨ObjectProperty.homMk (equalizer.lift s.ι.hom
        (congrArg (fun t => t.hom) s.condition)),
      ObjectProperty.hom_ext _ (equalizer.lift_ι _ _), fun hm =>
        ObjectProperty.hom_ext _ (equalizer.hom_ext ((congrArg (fun t => t.hom) hm).trans
          (equalizer.lift_ι _ _).symm))⟩⟩⟩

/-- Two morphisms of a full subcategory have a coequalizer if that of the underlying morphisms lies
in the subcategory. -/
theorem hasCoequalizer_fullSubcategory {C : Type*} [Category* C] {P : ObjectProperty C}
    {A B : P.FullSubcategory} (f g : A ⟶ B) [HasCoequalizer f.hom g.hom]
    (h : P (coequalizer f.hom g.hom)) : HasCoequalizer f g :=
  ⟨⟨Cofork.ofπ (P := ⟨_, h⟩) (ObjectProperty.homMk (coequalizer.π f.hom g.hom))
      (ObjectProperty.hom_ext _ (coequalizer.condition f.hom g.hom)),
    Cofork.IsColimit.mk' _ fun s => ⟨ObjectProperty.homMk (coequalizer.desc s.π.hom
        (congrArg (fun t => t.hom) s.condition)),
      ObjectProperty.hom_ext _ (coequalizer.π_desc _ _), fun hm =>
        ObjectProperty.hom_ext _ (coequalizer.hom_ext ((congrArg (fun t => t.hom) hm).trans
          (coequalizer.π_desc _ _).symm))⟩⟩⟩

/-- A direct summand of a representation on a finitely generated projective module with continuous
action is one. -/
theorem mem_continuousObjects_of_retract {Λ : Type} [CommRing Λ] [TopologicalSpace Λ]
    [IsTopologicalRing Λ] {W : Type} [Group W] [TopologicalSpace W] {K V : Rep.{0} Λ W} (i : K ⟶ V)
    (r : V ⟶ K) (h : i ≫ r = 𝟙 K) (hV : Rep.continuousObjects Λ W V) :
    Rep.continuousObjects Λ W K := by
  have hri (x : K) : r.hom (i.hom x) = x := congrArg (fun t => t.hom x) h
  have := hV.1
  have := hV.2.1
  refine ⟨Module.Finite.of_surjective r.hom.toLinearMap fun x => ⟨i.hom x, hri x⟩,
    Module.Projective.of_split i.hom.toLinearMap r.hom.toLinearMap (LinearMap.ext hri), ?_⟩
  let _ := moduleTopology Λ V
  let _ := moduleTopology Λ K
  have : IsModuleTopology Λ V := ⟨rfl⟩
  have : IsModuleTopology Λ K := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd Λ V
  have := IsModuleTopology.toContinuousAdd Λ K
  have hi : Continuous i.hom.toLinearMap := IsModuleTopology.continuous_of_linearMap _
  have hr : Continuous r.hom.toLinearMap := IsModuleTopology.continuous_of_linearMap _
  have hc : Continuous fun x : W × V => V.ρ x.1 x.2 := hV.2.2
  have e : (fun x : W × K => K.ρ x.1 x.2) =
      fun x : W × K => r.hom.toLinearMap (V.ρ x.1 (i.hom.toLinearMap x.2)) := funext fun x => by
    have h1 := Rep.hom_comm_apply r x.1 (i.hom x.2)
    exact ((h1.trans (congrArg (K.ρ x.1) (hri x.2))).symm)
  change Continuous fun x : W × K => K.ρ x.1 x.2
  rw [e]
  exact hr.comp (hc.comp (continuous_fst.prodMk (hi.comp continuous_snd)))


/-- The tower `(Sat_G(ℤ/n))_n` for the trivial group `G = 1` over a finite field: by Drinfeld's
lemma `Sat_1(ℤ/n) = LocSys(Div¹, ℤ/n) ≃ Rep_W(ℤ/n)`, `W = ℤ`, with base change `− ⊗ ℤ/m` and the
fibre functor the identity. -/
def trivialGroupSatakeTower (p : ℕ) : SatakeTower p WeilFq (RepCont p) where
  red h := redZ p h
  redId n := redIdZ p n
  redComp h₁ h₂ := redCompZ p h₁ h₂
  redComp_redId_left h X := redCompZ_redIdZ_left p h X
  redComp_redId_right h X := redCompZ_redIdZ_right p h X
  redComp_assoc h₁ h₂ h₃ X := redCompZ_assoc p h₁ h₂ h₃ X
  fibre _ := 𝟭 _
  fibre_faithful _ := inferInstance
  fibre_reflectsIsomorphisms _ := inferInstance
  fibre_preservesFiniteLimits _ := inferInstance
  fibre_preservesFiniteColimits _ := inferInstance
  hasEqualizer n {A _} f g hfg := hasEqualizer_fullSubcategory f g
    (mem_continuousObjects_of_retract (equalizer.ι f.hom g.hom)
      (retraction (equalizer.ι f.hom g.hom) (hf := hfg)) (IsSplitMono.id _ (hf := hfg)) A.property)
  hasCoequalizer n {_ B} f g hfg := hasCoequalizer_fullSubcategory f g
    (mem_continuousObjects_of_retract (section_ (coequalizer.π f.hom g.hom) (hf := hfg))
      (coequalizer.π f.hom g.hom) (IsSplitEpi.id _ (hf := hfg)) B.property)
  fibreTensor _ _ _ := Iso.refl _
  fibreTensor_natural _ _ _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  fibreUnit _ := Iso.refl _
  fibreRed _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  fibreRed_refl n A x := by
    exact (bcSelfIso'_inv_apply _ _ _ A.obj x).symm
  fibreRed_trans h₁ h₂ A x := rfl

/-- The unit `ℤ/n ∈ Rep_W(ℤ/n)` (trivial action). -/
def unitRep (p : ℕ) (n : ZMod.PrimeToPIndex p) : RepCont p n :=
  ⟨Rep.trivial (ZMod n.1) WeilFq (ZMod n.1),
    ⟨inferInstanceAs (Module.Finite (ZMod n.1) (ZMod n.1)),
      inferInstanceAs (Module.Projective (ZMod n.1) (ZMod n.1)),
      isContinuousAction_of_discrete _ fun w => (Rep.trivial (ZMod n.1) WeilFq (ZMod n.1)).ρ w⟩⟩

/-- `ℤ/n ⊗_{ℤ/n} ℤ/m ≅ ℤ/m`. -/
def unitIso (p : ℕ) {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) :
    ((trivialGroupSatakeTower p).red h).obj (unitRep p n) ≅ unitRep p m :=
  letI := zAlg h
  ObjectProperty.isoMk _ (repIso (B := (unitRep p m).obj)
    (TensorProduct.AlgebraTensorModule.rid (ZMod n.1) (ZMod m.1) (ZMod m.1))
    fun _ => tensor_linearMap_ext fun _ _ => rfl)

/-- The unit object `Ẑ^p = (ℤ/n)_n` of `Ŝat_1(Ẑ^p)` for the trivial group. -/
def trivialGroupUnitCompleted (p : ℕ) : (trivialGroupSatakeTower p).Completed where
  obj := unitRep p
  iso h := unitIso p h
  iso_refl n := by
    refine Iso.ext (ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
      (tensor_linearMap_ext (A := zAlg (dvd_refl n.1)) fun s r => ?_))))
    change ZMod.castHom (dvd_refl n.1) (ZMod n.1) r * s =
      ((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).hom.app (unitRep p n).obj).hom
        (@TensorProduct.tmul _ _ _ _ _ _ (zAlg (dvd_refl n.1)).toModule _ s r)
    rw [bcSelfIso'_hom_tmul, ZMod.castHom_self]
    exact mul_comm _ _
  cocycle {l m n} h₁ h₂ := by
    refine ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
      (tensor_linearMap_ext (A := zAlg (h₁.trans h₂)) fun s r => ?_)))
    change ZMod.castHom h₁ (ZMod l.1) (ZMod.castHom h₂ (ZMod m.1) r * 1) * s =
      ZMod.castHom (h₁.trans h₂) (ZMod l.1) r * s
    rw [mul_one]
    exact congrArg (· * s) (zAlg_comp h₁ h₂ (show ZMod n.1 from r))

/-- The tower `(Sat_1(ℤ/n))_{5 ∤ n} = (Rep_W(ℤ/n))_n`, `W = ℤ`, of the trivial group over a
finite field of characteristic `5`, with base change and the identity fibre functor. -/
def trivSatakeTower5 : SatakeTower 5 WeilFq (RepCont 5) :=
  trivialGroupSatakeTower 5

/-- The unit object `(ℤ/n)_{5 ∤ n}` of `Ŝat_1(Ẑ^5)`. -/
def trivUnitCompleted5 : trivSatakeTower5.Completed :=
  trivialGroupUnitCompleted 5

section Fibre

variable {p : ℕ}

/-- `v ↦ 1 ⊗ v`, `V → ℤ/m ⊗_{ℤ/n} V`. -/
def redVec {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (V : Rep.{0} (ZMod n.1) WeilFq) :
    V →+ (@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).obj V :=
  letI := zAlg h
  (TensorProduct.mk (ZMod n.1) (ZMod m.1) V 1).toAddMonoidHom

/-- `ℤ/n → ℤ/m` is surjective. -/
theorem castHom_surjective {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) :
    Function.Surjective (ZMod.castHom h (ZMod m.1)) := fun y => by
  have : NeZero m.1 := ⟨m.2.1.ne'⟩
  exact ⟨(y.val : ZMod n.1), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- The kernel of `ℤ/n → ℤ/m` is generated by `m`. -/
theorem castHom_eq_zero_iff {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (x : ZMod n.1) :
    ZMod.castHom h (ZMod m.1) x = 0 ↔ ∃ y : ZMod n.1, x = (m.1 : ZMod n.1) * y := by
  have : NeZero n.1 := ⟨n.2.1.ne'⟩
  constructor
  · intro hx
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨(k : ZMod n.1), by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- Right exactness: `1 ⊗ x = 0` in `ℤ/m ⊗_{ℤ/n} V` iff `x ∈ m V`. -/
theorem redVec_eq_zero_iff {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)
    (V : Rep.{0} (ZMod n.1) WeilFq) (x : V) :
    redVec h V x = 0 ↔ ∃ y : V, x = (m.1 : ZMod n.1) • y := by
  let := zAlg h
  let f : ZMod n.1 →ₗ[ZMod n.1] ZMod n.1 := (m.1 : ZMod n.1) • LinearMap.id
  let g : ZMod n.1 →ₗ[ZMod n.1] ZMod m.1 := Algebra.linearMap (ZMod n.1) (ZMod m.1)
  have hfg : Function.Exact f g := fun y => by
    rw [Set.mem_range]
    refine (castHom_eq_zero_iff h y).trans ?_
    exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩
  have hg : Function.Surjective g := castHom_surjective h
  have hex := rTensor_exact V hfg hg
  have h1 : redVec h V x = 0 ↔ g.rTensor V ((1 : ZMod n.1) ⊗ₜ x) = 0 := by
    change _ ↔ algebraMap (ZMod n.1) (ZMod m.1) 1 ⊗ₜ x = 0
    rw [map_one]
    rfl
  rw [h1, hex]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨TensorProduct.lid (ZMod n.1) V z, ?_⟩
    have := congrArg (TensorProduct.lid (ZMod n.1) V) hz
    rw [TensorProduct.lid_tmul, one_smul] at this
    rw [← this, LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul]
  · rintro ⟨y, rfl⟩
    refine ⟨1 ⊗ₜ y, ?_⟩
    rw [LinearMap.rTensor_tmul]
    change ((m.1 : ZMod n.1) • (1 : ZMod n.1)) ⊗ₜ y = _
    rw [TensorProduct.smul_tmul]

/-- `1 ⊗ −` is surjective onto `ℤ/m ⊗_{ℤ/n} V`. -/
theorem redVec_surjective {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)
    (V : Rep.{0} (ZMod n.1) WeilFq) : Function.Surjective (redVec h V) := by
  let := zAlg h
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul s v =>
    obtain ⟨r, rfl⟩ := castHom_surjective h s
    refine ⟨r • v, ?_⟩
    change (1 : ZMod m.1) ⊗ₜ[ZMod n.1] (r • v) = _
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩

variable (A : (trivialGroupSatakeTower p).Completed)

/-- The reduction `V_n → V_m` of `F̂(A)`: `v ↦ 1 ⊗ v`, then `A_n ⊗ ℤ/m ≅ A_m`. -/
def piZ {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) : (A.obj n).obj →+ (A.obj m).obj :=
  (A.iso h).hom.hom.hom.toLinearMap.toAddMonoidHom.comp (redVec h (A.obj n).obj)

theorem piZ_apply {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (x : (A.obj n).obj) :
    piZ A h x = (A.iso h).hom.hom.hom (redVec h (A.obj n).obj x) :=
  rfl

/-- `F̂(A) = (A_n)_n ∈ Rep^{cont}_W(Ẑ^p)`, with the reductions `piZ`. -/
def fibreSystem : Rep.ContinuousSystem WeilFq p where
  obj n := (A.obj n).obj
  mem n := (A.obj n).property
  π h := piZ A h
  π_smul {m n} h r x := by
    let := zAlg h
    have e : redVec h (A.obj n).obj (r • x) =
        (ZMod.castHom h (ZMod m.1) r • ((1 : ZMod m.1) ⊗ₜ[ZMod n.1] x) :
          ZMod m.1 ⊗[ZMod n.1] (A.obj n).obj) := by
      change (1 : ZMod m.1) ⊗ₜ[ZMod n.1] (r • x) = _
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
      rfl
    rw [piZ_apply, piZ_apply, e]
    exact (A.iso h).hom.hom.hom.toLinearMap.map_smul _ _
  π_equivariant {m n} h w x := by
    rw [piZ_apply, piZ_apply]
    exact Rep.hom_comm_apply (A.iso h).hom.hom w (redVec h (A.obj n).obj x)
  π_surjective {m n} h := by
    intro y
    obtain ⟨x, hx⟩ := redVec_surjective h (A.obj n).obj ((A.iso h).inv.hom.hom y)
    refine ⟨x, ?_⟩
    rw [piZ_apply, hx]
    exact congrArg (fun f => f.hom.hom y) (A.iso h).inv_hom_id
  π_eq_zero_iff {m n} h x := by
    rw [piZ_apply, ← redVec_eq_zero_iff h]
    constructor
    · intro hx
      have := congrArg (A.iso h).inv.hom.hom hx
      rw [map_zero] at this
      exact (congrArg (fun f => f.hom.hom (redVec h (A.obj n).obj x))
        (A.iso h).hom_inv_id).symm.trans this
    · intro hx
      rw [hx]
      exact (A.iso h).hom.hom.hom.toLinearMap.map_zero
  π_refl n x := by
    rw [piZ_apply, A.iso_refl]
    exact (bcSelfIso'_hom_tmul _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1) _ 1 x).trans (one_smul _ _)
  π_trans {l m n} h₁ h₂ x := by
    rw [piZ_apply, ← A.cocycle h₁ h₂]
    rfl

/-- `F̂ : Ŝat_1(Ẑ^p) → Rep^{cont}_W(Ẑ^p)`, `A ↦ (A_n)_n`. -/
def completedFibre (p : ℕ) :
    (trivialGroupSatakeTower p).Completed ⥤ Rep.ContinuousSystem WeilFq p where
  obj := fibreSystem
  map {A B} f := ⟨fun n => (f.1 n).hom, fun {m n} h x => by
    change piZ B h ((f.1 n).hom.hom x) = (f.1 m).hom.hom (piZ A h x)
    exact congrArg (fun g => g.hom.hom (redVec h (A.obj n).obj x)) (f.2 h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibre functor `F̂ : Ŝat_1(Ẑ^p) → Rep^{cont}_W(Ẑ^p)` of the trivial group, `A ↦ (A_n)_n`
(level `n`: the identity fibre functor of `Sat_1(ℤ/n) = Rep_W(ℤ/n)`). -/
def trivialGroupCompletedFibre (p : ℕ) : (trivialGroupSatakeTower p).CompletedFibreFunctor where
  functor := completedFibre p
  reduction _ _ := Iso.refl _
  reduction_naturality _ _ := rfl
  reduction_π _ _ _ _ _ := rfl

end Fibre

/-- The fibre functor `Ŝat_1(Ẑ^5) → Rep^{cont}_W(Ẑ^5)`, `A ↦ (A_n)_{5 ∤ n}`, of the trivial group
over a finite field of characteristic `5`, `W = ℤ`. -/
def trivCompletedFibre5 : trivSatakeTower5.CompletedFibreFunctor :=
  trivialGroupCompletedFibre 5

end ZModTower

end ComplementaryLemmas.SatakeTower
