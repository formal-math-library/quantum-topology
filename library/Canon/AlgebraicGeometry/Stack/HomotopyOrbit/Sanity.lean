import Canon.AlgebraicGeometry.Stack.HomotopyOrbit
import Mathlib.Algebra.Module.PUnit
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Bicategory Simplicial
open scoped MonObj

namespace AlgebraicGeometry.Scheme.HomotopyOrbit

variable {S : Scheme.{u}} {Λ : Over S} [GrpObj Λ] {X : Over S} [RightActObj Λ X]

/-- Freeness: a point of `Λ` fixing a point of the torsor is `1`. -/
theorem eq_one_of_act_eq_self (a : HomotopyOrbit Λ X) {T : Over S} (x : T ⟶ a.tot)
    (g : T ⟶ Λ) (hg : lift x g ≫ RightActObj.act = x) : g = 1 :=
  (a.existsUnique_act x x rfl).unique hg (RightActObj.act_one x)

/-- Test (Example 3.2): for the trivial group scheme, `BΛ → S` is faithful (torsors are `U`). -/
theorem classifyingStack_toBase_faithful_of_trivial :
    (toBase (𝟙_ (Over S)) (𝟙_ (Over S))).Faithful where
  map_injective := by
    intro a b f g h
    have hb : f.base = g.base := h
    obtain ⟨e, he, -⟩ := b.existsUnique_act f.tot g.tot (by rw [← f.proj_comp, ← g.proj_comp, hb])
    rw [toUnit_unique e 1, RightActObj.act_one] at he
    exact Hom.ext hb he

/-- Helper (descent of morphisms): for the trivial group scheme the projection `P ⟶ U` of a torsor
is an isomorphism. It is a monomorphism (free action of `1`) whose sieve is fpqc-covering, hence an
effective epimorphism by subcanonicity of the fpqc topology (`Scheme.fpqcTopology.Subcanonical`). -/
theorem classifyingStack_isIso_proj_of_trivial
    (a : HomotopyOrbit (𝟙_ (Over S)) (𝟙_ (Over S))) : IsIso a.proj := by
  have : Mono a.proj := ⟨fun x y h => by
    obtain ⟨e, he, -⟩ := a.existsUnique_act x y h
    rwa [toUnit_unique e 1, RightActObj.act_one] at he⟩
  have hE : (Presieve.singleton a.proj.left).EffectiveEpimorphic := by
    rw [Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
    intro Y
    rw [Presieve.isSheafFor_iff_generate]
    exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := fpqcTopology)
      (yoneda.obj Y)).isSheafFor _ (by rw [Sieve.generate_sieve]; exact a.generate_mem_fpqcTopology)
  have : EffectiveEpi a.proj.left := (Sieve.effectiveEpimorphic_singleton _).mp hE
  have : IsIso ((Over.forget S).map a.proj) := isIso_of_mono_of_strongEpi a.proj.left
  exact isIso_of_reflects_iso a.proj (Over.forget S)

/-- Test (Example 3.2): for the trivial group scheme, `BΛ → S` is an equivalence (`BΛ ≃ S`):
faithful, full by `P ≅ U` (descent of morphisms), essentially surjective by the trivial torsor. -/
theorem classifyingStack_toBase_isEquivalence_of_trivial :
    (toBase (𝟙_ (Over S)) (𝟙_ (Over S))).IsEquivalence where
  faithful := classifyingStack_toBase_faithful_of_trivial
  full := ⟨fun {a b} f => by
    change a.base ⟶ b.base at f
    have := classifyingStack_isIso_proj_of_trivial b
    refine ⟨⟨f, a.proj ≫ f ≫ inv b.proj, ?_, ?_, toUnit_unique _ _⟩, rfl⟩
    · simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · intro T x g
      rw [toUnit_unique g 1, RightActObj.act_one, Category.comp_id, RightActObj.act_one]⟩
  essSurj := ⟨fun U => ⟨orbitPoint (𝟙_ (Over S)) (toUnit U), ⟨Iso.refl _⟩⟩⟩

/-- Every `g : U ⟶ Λ` gives an automorphism of the trivial torsor in `BΛ` over `𝟙 U`, namely
left multiplication by `g`: `BΛ` is not a scheme when `Λ` is nontrivial. -/
theorem classifyingStack_exists_leftMul (U : Over S) (g : U ⟶ Λ) :
    ∃ φ : (orbitPoint Λ (toUnit U) : ClassifyingStack Λ) ⟶ orbitPoint Λ (toUnit U),
      φ.base = 𝟙 U ∧ lift (𝟙 U) 1 ≫ φ.tot ≫ snd U Λ = g := by
  refine ⟨(Hom.mk (𝟙 U) (lift (fst U Λ) ((fst U Λ ≫ g) * snd U Λ))
    ((Category.comp_id _).trans (lift_fst _ _).symm) ?_ (toUnit_unique _ _) :
      Hom (orbitPoint Λ (toUnit U)) (orbitPoint Λ (toUnit U))), rfl, ?_⟩
  · rintro T (x : T ⟶ U ⊗ Λ) k
    show (lift x k ≫ lift (fst (U ⊗ Λ) Λ ≫ fst U Λ) ((fst (U ⊗ Λ) Λ ≫ snd U Λ) * snd (U ⊗ Λ) Λ)) ≫
        lift (fst U Λ) ((fst U Λ ≫ g) * snd U Λ) =
      lift (x ≫ lift (fst U Λ) ((fst U Λ ≫ g) * snd U Λ)) (k ≫ 𝟙 Λ) ≫
        lift (fst (U ⊗ Λ) Λ ≫ fst U Λ) ((fst (U ⊗ Λ) Λ ≫ snd U Λ) * snd (U ⊗ Λ) Λ)
    apply hom_ext <;>
      simp only [comp_lift, lift_fst_assoc, MonObj.comp_mul, lift_snd, lift_fst, Category.assoc,
        Category.comp_id, mul_assoc]
  · show lift (𝟙 U) 1 ≫ lift (fst U Λ) ((fst U Λ ≫ g) * snd U Λ) ≫ snd U Λ = g
    simp only [lift_snd, MonObj.comp_mul, lift_fst_assoc, Category.id_comp, mul_one]

/-- Rigidity: a morphism of torsors over `U` is determined by its value on a section of `P → U`. -/
theorem Hom.tot_eq_of_section {a b : HomotopyOrbit Λ X} (φ ψ : a ⟶ b) (s : a.base ⟶ a.tot)
    (hs : s ≫ a.proj = 𝟙 _) (h : s ≫ φ.tot = s ≫ ψ.tot) : φ.tot = ψ.tot := by
  obtain ⟨g, hg, -⟩ := a.existsUnique_act (a.proj ≫ s) (𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have eφ := φ.isEquivariant_tot (a.proj ≫ s) g
  have eψ := ψ.isEquivariant_tot (a.proj ≫ s) g
  rw [hg, Category.id_comp] at eφ eψ
  rw [eφ, eψ, Category.assoc, Category.assoc, h]

/-- Degenerate case: along `𝟙 Λ` and `𝟙 X` the induced map exists (the identity, `P ×^Λ Λ = P`). -/
theorem nonempty_inducedMap_id : Nonempty (InducedMap (𝟙 Λ) (𝟙 X)) :=
  ⟨{ functor := 𝟭 _
     functor_comp_toBase := Functor.id_comp _
     incl := fun _ => 𝟙 _
     incl_proj := fun a => by
       simp only [Functor.id_obj, Category.id_comp]
       exact (Category.comp_id _).symm
     isEquivariant_incl := fun a => by
       intro T x g; simp only [Functor.id_obj, Category.comp_id]
     incl_orbit := fun a => by simp only [Functor.id_obj, Category.id_comp, Category.comp_id]
     incl_natural := fun f => by
       simp only [Functor.id_obj, Functor.id_map, Category.id_comp, Category.comp_id] }⟩

/-- Goerss's diagram: `P → P ×^{Λ₁} Λ₂ → X₂` is `qα` and is `φ`-equivariant on `Λ₁`-translates. -/
theorem InducedMap.orbit_incl_act {Λ₁ Λ₂ X₁ X₂ : Over S} [GrpObj Λ₁] [GrpObj Λ₂]
    [RightActObj Λ₁ X₁] [RightActObj Λ₂ X₂] {φ : Λ₁ ⟶ Λ₂} [IsMonHom φ] {q : X₁ ⟶ X₂}
    (I : InducedMap φ q) (a : HomotopyOrbit Λ₁ X₁) {T : Over S} (x : T ⟶ a.tot) (g : T ⟶ Λ₁) :
    ((lift x g ≫ RightActObj.act) ≫ I.incl a) ≫ (I.functor.obj a).orbit =
      lift (x ≫ a.orbit ≫ q) (g ≫ φ) ≫ RightActObj.act := by
  rw [I.isEquivariant_incl a x g, (I.functor.obj a).isEquivariant_orbit (x ≫ I.incl a) (g ≫ φ),
    Category.comp_id, Category.assoc, I.incl_orbit]

/-- An `InducedMap φ q` forces `q` to be `φ`-equivariant (apply `orbit_incl_act` to the trivial
torsor `orbitPoint Λ₁ (𝟙 X₁)` at `(x, 1)`): a non-equivariant `q` admits no induced map. -/
theorem InducedMap.isEquivariant {Λ₁ Λ₂ X₁ X₂ : Over S} [GrpObj Λ₁] [GrpObj Λ₂]
    [RightActObj Λ₁ X₁] [RightActObj Λ₂ X₂] {φ : Λ₁ ⟶ Λ₂} [IsMonHom φ] {q : X₁ ⟶ X₂}
    (I : InducedMap φ q) : RightActObj.IsEquivariant φ q := by
  intro T x g
  let _ := RightActObj.prodRight X₁ Λ₁
  have key := InducedMap.orbit_incl_act I (orbitPoint Λ₁ (𝟙 X₁)) (lift x 1 : T ⟶ X₁ ⊗ Λ₁) g
  rw [Category.assoc, I.incl_orbit] at key
  have h1 : (lift (lift x 1 : T ⟶ X₁ ⊗ Λ₁) g ≫ RightActObj.act) =
      (lift x g : T ⟶ X₁ ⊗ Λ₁) := by
    change lift (lift x 1) g ≫ lift (fst _ _ ≫ fst X₁ Λ₁) ((fst _ _ ≫ snd X₁ Λ₁) * snd _ Λ₁) = _
    simp only [comp_lift, lift_fst_assoc, lift_fst, lift_snd, MonObj.comp_mul, one_mul]
  have h3 : (orbitPoint Λ₁ (𝟙 X₁)).orbit = (RightActObj.act : X₁ ⊗ Λ₁ ⟶ X₁) := by
    change lift (fst X₁ Λ₁ ≫ 𝟙 X₁) (snd X₁ Λ₁) ≫ RightActObj.act = _
    simp only [Category.comp_id, lift_fst_snd, Category.id_comp]
  simp only [h3] at key
  erw [h1] at key
  rw [Category.assoc]
  refine Eq.trans (by exact key) ?_
  have h4 : lift x (1 : T ⟶ Λ₁) ≫ RightActObj.act ≫ q = x ≫ q := by
    rw [← Category.assoc, RightActObj.act_one]
  exact congrArg (fun y => lift y (g ≫ φ) ≫ RightActObj.act) h4

section SemidirectInclusion

open RightMulDistribModObj

variable {S : Scheme.{u}} {H Λ₀ : Over S} [GrpObj H] [GrpObj Λ₀] [RightMulDistribModObj H Λ₀]

/-- Products of `T`-points of `Λ₀ ⋉ H`, `(g, u) (g', u') = (g g'^{u⁻¹}, u u')`. -/
theorem semidirectProduct_mul_eq {T : Over S} (p q : T ⟶ (semidirectProduct H Λ₀).X) :
    p * q = lift ((p ≫ fst Λ₀ H) * (lift (q ≫ fst Λ₀ H) (p ≫ snd Λ₀ H)⁻¹ ≫ RightActObj.act))
      ((p ≫ snd Λ₀ H) * (q ≫ snd Λ₀ H)) := by
  have hm : (semidirectProductRepresentableBy H Λ₀).homEquiv (p * q) =
      (semidirectProductRepresentableBy H Λ₀).homEquiv p *
        (semidirectProductRepresentableBy H Λ₀).homEquiv q :=
    ((yonedaGrpObjIsoOfRepresentableBy _ _ (semidirectProductRepresentableBy H Λ₀)).hom.app
      (op T)).hom.map_mul p q
  apply (semidirectProductRepresentableBy H Λ₀).homEquiv.injective
  rw [hm]
  refine SemidirectProduct.ext ?_ ?_
  · change (p ≫ fst Λ₀ H) * (lift (q ≫ fst Λ₀ H) (p ≫ snd Λ₀ H)⁻¹ ≫ RightActObj.act) =
      lift _ _ ≫ fst Λ₀ H
    rw [lift_fst]
  · change (p ≫ snd Λ₀ H) * (q ≫ snd Λ₀ H) = lift _ _ ≫ snd Λ₀ H
    rw [lift_snd]

/-- The unit `T`-point of `Λ₀ ⋉ H` is `(1, 1)`. -/
theorem semidirectProduct_one_eq {T : Over S} :
    (1 : T ⟶ (semidirectProduct H Λ₀).X) = lift 1 1 := by
  have h1 : (semidirectProductRepresentableBy H Λ₀).homEquiv (1 : T ⟶ (semidirectProduct H Λ₀).X)
      = 1 :=
    ((yonedaGrpObjIsoOfRepresentableBy _ _ (semidirectProductRepresentableBy H Λ₀)).hom.app
      (op T)).hom.map_one
  apply (semidirectProductRepresentableBy H Λ₀).homEquiv.injective
  rw [h1]
  refine SemidirectProduct.ext ?_ ?_
  · change (1 : T ⟶ Λ₀) = lift _ _ ≫ fst Λ₀ H
    rw [lift_fst]
  · change (1 : T ⟶ H) = lift _ _ ≫ snd Λ₀ H
    rw [lift_snd]

/-- `inl : Λ₀ ⟶ Λ₀ ⋉ H` on `T`-points is `g ↦ (g, 1)`. -/
theorem comp_inl {T : Over S} (g : T ⟶ Λ₀) : g ≫ (inl H Λ₀).hom.hom = lift g 1 := by
  apply (semidirectProductRepresentableBy H Λ₀).homEquiv.injective
  refine SemidirectProduct.ext ?_ ?_
  · change (g ≫ (inl H Λ₀).hom.hom) ≫ fst Λ₀ H = lift g 1 ≫ fst Λ₀ H
    rw [lift_fst]
    change (g ≫ lift (𝟙 Λ₀) 1) ≫ fst Λ₀ H = g
    rw [Category.assoc, lift_fst, Category.comp_id]
  · change (g ≫ (inl H Λ₀).hom.hom) ≫ snd Λ₀ H = lift g 1 ≫ snd Λ₀ H
    rw [lift_snd]
    change (g ≫ lift (𝟙 Λ₀) 1) ≫ snd Λ₀ H = 1
    rw [Category.assoc, lift_snd, MonObj.comp_one]

theorem semidirectProduct_mul_fst {T : Over S} (p q : T ⟶ (semidirectProduct H Λ₀).X) :
    (p * q) ≫ fst Λ₀ H =
      (p ≫ fst Λ₀ H) * (lift (q ≫ fst Λ₀ H) (p ≫ snd Λ₀ H)⁻¹ ≫ RightActObj.act) := by
  rw [semidirectProduct_mul_eq]; exact lift_fst _ _

theorem semidirectProduct_mul_snd {T : Over S} (p q : T ⟶ (semidirectProduct H Λ₀).X) :
    (p * q) ≫ snd Λ₀ H = (p ≫ snd Λ₀ H) * (q ≫ snd Λ₀ H) := by
  rw [semidirectProduct_mul_eq]; exact lift_snd _ _

theorem semidirectProduct_one_fst {T : Over S} :
    (1 : T ⟶ (semidirectProduct H Λ₀).X) ≫ fst Λ₀ H = 1 := by
  rw [semidirectProduct_one_eq]; exact lift_fst _ _

theorem semidirectProduct_one_snd {T : Over S} :
    (1 : T ⟶ (semidirectProduct H Λ₀).X) ≫ snd Λ₀ H = 1 := by
  rw [semidirectProduct_one_eq]; exact lift_snd _ _

theorem comp_inl_fst {T : Over S} (g : T ⟶ Λ₀) : (g ≫ (inl H Λ₀).hom.hom) ≫ fst Λ₀ H = g := by
  rw [comp_inl]; exact lift_fst _ _

theorem comp_inl_snd {T : Over S} (g : T ⟶ Λ₀) : (g ≫ (inl H Λ₀).hom.hom) ≫ snd Λ₀ H = 1 := by
  rw [comp_inl]; exact lift_snd _ _

/-- `1^u = 1` for the action of `H` on `Λ₀` by automorphisms. -/
theorem one_act_eq {T : Over S} (u : T ⟶ H) : lift (1 : T ⟶ Λ₀) u ≫ RightActObj.act = 1 := by
  have h := RightMulDistribModObj.mul_act (1 : T ⟶ Λ₀) 1 u
  rwa [mul_one, eq_comm, mul_eq_left] at h

section Proj

variable {A T : Over S} (f : T ⟶ A) (g : T ⟶ (semidirectProduct H Λ₀).X)

/-- `lift_snd_assoc` through `(Λ₀ ⋉ H).X = Λ₀ ⊗ H`. -/
theorem lift_snd_fst_semidirect :
    lift f g ≫ snd A (semidirectProduct H Λ₀).X ≫ fst Λ₀ H = g ≫ fst Λ₀ H := by
  erw [lift_snd_assoc]

/-- `lift_snd_assoc` through `(Λ₀ ⋉ H).X = Λ₀ ⊗ H`. -/
theorem lift_snd_snd_semidirect :
    lift f g ≫ snd A (semidirectProduct H Λ₀).X ≫ snd Λ₀ H = g ≫ snd Λ₀ H := by
  erw [lift_snd_assoc]

end Proj

/-- The right `Λ₀ ⋉ H`-action `(p, u) (g', u') = (p g'^{u⁻¹}, u u')` on `P ⊗ H`, for a right
`Λ₀`-object `P`: the classes `[p, (g, u)] = [p g, (1, u)]` of `P ×^{Λ₀} (Λ₀ ⋉ H)`. -/
@[instance_reducible]
noncomputable def rightActObjTensorRight (P : Over S) [RightActObj Λ₀ P] :
    RightActObj (semidirectProduct H Λ₀).X (P ⊗ H) where
  act := lift (lift (fst _ (semidirectProduct H Λ₀).X ≫ fst P H)
      (lift (snd (P ⊗ H) (semidirectProduct H Λ₀).X ≫ fst Λ₀ H)
        (fst _ (semidirectProduct H Λ₀).X ≫ snd P H)⁻¹ ≫ RightActObj.act) ≫ RightActObj.act)
    ((fst _ (semidirectProduct H Λ₀).X ≫ snd P H) *
      (snd (P ⊗ H) (semidirectProduct H Λ₀).X ≫ snd Λ₀ H))
  act_one x := by
    simp only [comp_lift, comp_lift_assoc, lift_fst_assoc, lift_snd_fst_semidirect,
      lift_snd_snd_semidirect, GrpObj.comp_inv, MonObj.comp_mul, semidirectProduct_one_fst,
      semidirectProduct_one_snd, one_act_eq, RightActObj.act_one, mul_one, lift_comp_fst_snd]
  act_mul x g h := by
    simp only [comp_lift, comp_lift_assoc, lift_fst_assoc, lift_snd_fst_semidirect,
      lift_snd_snd_semidirect, GrpObj.comp_inv, MonObj.comp_mul, semidirectProduct_mul_fst,
      semidirectProduct_mul_snd, lift_fst, lift_snd, RightMulDistribModObj.mul_act,
      ← RightActObj.act_mul, mul_inv_rev, mul_assoc]

variable {P : Over S} [RightActObj Λ₀ P]

theorem rightActObjTensorRight_act_eq {T : Over S} (x : T ⟶ P ⊗ H)
    (g : T ⟶ (semidirectProduct H Λ₀).X) :
    letI := rightActObjTensorRight (H := H) (Λ₀ := Λ₀) P
    lift x g ≫ RightActObj.act = lift (lift (x ≫ fst P H)
      (lift (g ≫ fst Λ₀ H) (x ≫ snd P H)⁻¹ ≫ RightActObj.act) ≫ RightActObj.act)
      ((x ≫ snd P H) * (g ≫ snd Λ₀ H)) := by
  change lift x g ≫ lift _ _ = _
  simp only [comp_lift, comp_lift_assoc, lift_fst_assoc, lift_snd_fst_semidirect,
    lift_snd_snd_semidirect, GrpObj.comp_inv, MonObj.comp_mul]

/-- The `T`-point `(g, u)` of `Λ₀ ⋉ H`. -/
noncomputable def semidirectMk {T : Over S} (g : T ⟶ Λ₀) (u : T ⟶ H) :
    T ⟶ (semidirectProduct H Λ₀).X :=
  lift g u

@[simp] theorem semidirectMk_fst {T : Over S} (g : T ⟶ Λ₀) (u : T ⟶ H) :
    semidirectMk g u ≫ fst Λ₀ H = g :=
  lift_fst _ _

@[simp] theorem semidirectMk_snd {T : Over S} (g : T ⟶ Λ₀) (u : T ⟶ H) :
    semidirectMk g u ≫ snd Λ₀ H = u :=
  lift_snd _ _

theorem semidirect_hom_ext {T : Over S} {p q : T ⟶ (semidirectProduct H Λ₀).X}
    (h₁ : p ≫ fst Λ₀ H = q ≫ fst Λ₀ H) (h₂ : p ≫ snd Λ₀ H = q ≫ snd Λ₀ H) : p = q :=
  hom_ext (X := Λ₀) (Y := H) p q h₁ h₂

theorem comp_semidirectMk {T T' : Over S} (f : T' ⟶ T) (g : T ⟶ Λ₀) (u : T ⟶ H) :
    f ≫ semidirectMk g u = semidirectMk (f ≫ g) (f ≫ u) :=
  comp_lift _ _ _

variable {X : Over S} [RightActObj (semidirectProduct H Λ₀).X X]

/-- The restricted action `x g = x (g, 1)` on `T`-points. -/
theorem restrict_act_eq {T : Over S} (y : T ⟶ X) (c : T ⟶ Λ₀) :
    letI := SemidirectInclusion.rightActObjRestrict H Λ₀ X
    lift y c ≫ RightActObj.act = lift y (c ≫ (inl H Λ₀).hom.hom) ≫ RightActObj.act := by
  change lift y c ≫ lift _ _ ≫ RightActObj.act = _
  rw [comp_lift_assoc, lift_fst, lift_snd_assoc]

/-- `(P, α) ↦ (P ⊗ H, (p, u) ↦ α(p) (1, u))`, the image `P ×^{Λ₀} (Λ₀ ⋉ H) = P ⊗ H` in
`X//(Λ₀ ⋉ H)` of an object of `X//Λ₀`; no descent is needed, as every class has a unique
representative `[p, (1, u)]`. -/
noncomputable def inlObj (a : SemidirectInclusion.Source H Λ₀ X) :
    HomotopyOrbit (semidirectProduct H Λ₀).X X :=
  letI := SemidirectInclusion.rightActObjRestrict H Λ₀ X
  letI := rightActObjTensorRight (H := H) (Λ₀ := Λ₀) a.tot
  { base := a.base
    tot := a.tot ⊗ H
    proj := fst a.tot H ≫ a.proj
    proj_act := by
      change lift _ _ ≫ fst a.tot H ≫ a.proj = (fst _ _ ≫ fst a.tot H) ≫ a.proj
      rw [lift_fst_assoc, Category.assoc, a.proj_act, lift_fst_assoc, Category.assoc]
    existsUnique_act := fun x y h => by
      obtain ⟨b, hb, hb'⟩ := a.existsUnique_act (x ≫ fst a.tot H) (y ≫ fst a.tot H)
        (by simpa only [Category.assoc] using h)
      refine ⟨semidirectMk (lift b (x ≫ snd a.tot H) ≫ RightActObj.act) ((x ≫ snd a.tot H)⁻¹ *
        (y ≫ snd a.tot H)), ?_, fun g hg => ?_⟩
      · beta_reduce
        rw [rightActObjTensorRight_act_eq]
        refine hom_ext _ _ ?_ ?_
        · rw [lift_fst, semidirectMk_fst, ← RightActObj.act_mul, mul_inv_cancel,
            RightActObj.act_one, hb]
        · rw [lift_snd, semidirectMk_snd, mul_inv_cancel_left]
      · beta_reduce at hg
        rw [rightActObjTensorRight_act_eq] at hg
        have h₁ := congrArg (· ≫ fst a.tot H) hg
        have h₂ := congrArg (· ≫ snd a.tot H) hg
        simp only [lift_fst, lift_snd] at h₁ h₂
        have e₁ := hb' _ h₁
        refine semidirect_hom_ext ?_ ?_
        · rw [semidirectMk_fst, ← e₁, ← RightActObj.act_mul, inv_mul_cancel, RightActObj.act_one]
        · rw [semidirectMk_snd, ← h₂, inv_mul_cancel_left]
    generate_mem_fpqcTopology := by
      refine GrothendieckTopology.superset_covering _ ?_ a.generate_mem_fpqcTopology
      rw [Sieve.generate_le_iff]
      rintro _ _ ⟨⟩
      exact ⟨_, (lift (𝟙 a.tot) 1).left, (fst a.tot H ≫ a.proj).left, Presieve.singleton_self _,
        by rw [← Over.comp_left, lift_fst_assoc, Category.id_comp]⟩
    orbit := lift (fst a.tot H ≫ a.orbit) (semidirectMk (H := H) (Λ₀ := Λ₀) 1 (snd a.tot H)) ≫
      RightActObj.act
    isEquivariant_orbit := by
      intro T x g
      have hα := a.isEquivariant_orbit (x ≫ fst a.tot H)
        (lift (g ≫ fst Λ₀ H) (x ≫ snd a.tot H)⁻¹ ≫ RightActObj.act)
      rw [restrict_act_eq, Category.comp_id] at hα
      rw [rightActObjTensorRight_act_eq, comp_lift_assoc, lift_fst_assoc, ← Category.assoc, hα,
        comp_semidirectMk, MonObj.comp_one, lift_snd, ← RightActObj.act_mul, Category.comp_id]
      have hR : (x ≫ lift (fst a.tot H ≫ a.orbit)
          (semidirectMk (H := H) (Λ₀ := Λ₀) 1 (snd a.tot H))) ≫ RightActObj.act =
          lift ((x ≫ fst a.tot H) ≫ a.orbit) (semidirectMk (Λ₀ := Λ₀) 1 (x ≫ snd a.tot H)) ≫
            RightActObj.act := by
        simp only [comp_lift, comp_semidirectMk, MonObj.comp_one, Category.assoc]
      rw [hR, ← RightActObj.act_mul]
      congr 2
      refine semidirect_hom_ext ?_ ?_
      · rw [semidirectProduct_mul_fst, semidirectProduct_mul_fst, comp_inl_fst, comp_inl_snd,
          semidirectMk_fst, semidirectMk_fst, inv_one, one_act_eq, mul_one, one_mul,
          semidirectMk_snd]
      · rw [semidirectProduct_mul_snd, semidirectProduct_mul_snd, comp_inl_snd, semidirectMk_snd,
          semidirectMk_snd, one_mul] }

theorem semidirectMk_one_one {T : Over S} : semidirectMk (H := H) (Λ₀ := Λ₀) (T := T) 1 1 = 1 :=
  semidirect_hom_ext (by rw [semidirectMk_fst, semidirectProduct_one_fst])
    (by rw [semidirectMk_snd, semidirectProduct_one_snd])

/-- `f ↦ f ⊗ H` on morphisms of `X//Λ₀`. -/
noncomputable def inlMap {a b : SemidirectInclusion.Source H Λ₀ X} (f : a ⟶ b) :
    inlObj a ⟶ inlObj b :=
  letI := SemidirectInclusion.rightActObjRestrict H Λ₀ X
  letI := rightActObjTensorRight (H := H) (Λ₀ := Λ₀) a.tot
  letI := rightActObjTensorRight (H := H) (Λ₀ := Λ₀) b.tot
  (Hom.mk f.base (lift (fst a.tot H ≫ f.tot) (snd a.tot H))
    (by
      change (fst a.tot H ≫ a.proj) ≫ f.base =
        lift (fst a.tot H ≫ f.tot) (snd a.tot H) ≫ fst b.tot H ≫ b.proj
      rw [Category.assoc, f.proj_comp, lift_fst_assoc, Category.assoc])
    (fun {T} (x : T ⟶ a.tot ⊗ H) g => by
      change (lift x g ≫ RightActObj.act) ≫ lift (fst a.tot H ≫ f.tot) (snd a.tot H) =
        lift (x ≫ lift (fst a.tot H ≫ f.tot) (snd a.tot H)) (g ≫ 𝟙 _) ≫ RightActObj.act
      have hf := f.isEquivariant_tot (x ≫ fst a.tot H)
        (lift (g ≫ fst Λ₀ H) (x ≫ snd a.tot H)⁻¹ ≫ RightActObj.act)
      rw [Category.comp_id] at hf
      rw [Category.comp_id, rightActObjTensorRight_act_eq, rightActObjTensorRight_act_eq, comp_lift,
        lift_fst_assoc, lift_snd, hf]
      simp only [Category.assoc, lift_snd, lift_fst])
    (by
      change lift (fst a.tot H ≫ f.tot) (snd a.tot H) ≫
          lift (fst b.tot H ≫ b.orbit) (semidirectMk 1 (snd b.tot H)) ≫ RightActObj.act =
        lift (fst a.tot H ≫ a.orbit) (semidirectMk 1 (snd a.tot H)) ≫ RightActObj.act
      rw [comp_lift_assoc, lift_fst_assoc, Category.assoc, f.tot_comp_orbit, comp_semidirectMk,
        MonObj.comp_one, lift_snd]) : Hom (inlObj a) (inlObj b))

/-- `P ↦ P ⊗ H`, the functor `X//Λ₀ ⥤ X//(Λ₀ ⋉ H)`. -/
noncomputable def inlFunctor :
    SemidirectInclusion.Source H Λ₀ X ⥤ HomotopyOrbit (semidirectProduct H Λ₀).X X :=
  letI := SemidirectInclusion.rightActObjRestrict H Λ₀ X
  { obj := inlObj
    map := inlMap
    map_id a := Hom.ext rfl (by
      change lift (fst a.tot H ≫ 𝟙 a.tot) (snd a.tot H) = 𝟙 _
      rw [Category.comp_id, lift_fst_snd])
    map_comp f g := Hom.ext rfl (by
      change lift (fst _ H ≫ f.tot ≫ g.tot) (snd _ H) =
        lift (fst _ H ≫ f.tot) (snd _ H) ≫ lift (fst _ H ≫ g.tot) (snd _ H)
      rw [comp_lift, lift_fst_assoc, lift_snd, Category.assoc]) }

/-- The induced map `X//Λ₀ → X//(Λ₀ ⋉ H)`, `P ↦ P ×^{Λ₀} (Λ₀ ⋉ H) = P ⊗ H`, with `p ↦ (p, 1)`. -/
noncomputable def inlInducedMap : SemidirectInclusion H Λ₀ X :=
  letI := SemidirectInclusion.rightActObjRestrict H Λ₀ X
  { functor := inlFunctor
    functor_comp_toBase := rfl
    incl a := lift (𝟙 a.tot) 1
    incl_proj a := by
      change lift (𝟙 a.tot) 1 ≫ fst a.tot H ≫ a.proj = _
      rw [lift_fst_assoc, Category.id_comp]
      exact (Category.comp_id _).symm
    isEquivariant_incl a := by
      intro T x b
      let _ := rightActObjTensorRight (H := H) (Λ₀ := Λ₀) a.tot
      have key : (lift x b ≫ RightActObj.act) ≫ lift (𝟙 a.tot) (1 : a.tot ⟶ H) =
          lift (x ≫ lift (𝟙 a.tot) (1 : a.tot ⟶ H)) (b ≫ (inl H Λ₀).hom.hom) ≫
            RightActObj.act := by
        rw [rightActObjTensorRight_act_eq, comp_inl_fst, comp_inl_snd]
        simp only [comp_lift, Category.comp_id, MonObj.comp_one, lift_fst, lift_snd, inv_one,
          RightActObj.act_one, mul_one]
      exact key
    incl_orbit a := by
      change lift (𝟙 a.tot) 1 ≫ lift (fst a.tot H ≫ a.orbit) (semidirectMk 1 (snd a.tot H)) ≫
        RightActObj.act = a.orbit ≫ 𝟙 X
      rw [comp_lift_assoc, lift_fst_assoc, Category.id_comp, comp_semidirectMk, MonObj.comp_one,
        lift_snd, semidirectMk_one_one, RightActObj.act_one, Category.comp_id]
    incl_natural f := by
      change lift (𝟙 _) 1 ≫ lift (fst _ H ≫ f.tot) (snd _ H) = f.tot ≫ lift (𝟙 _) 1
      rw [comp_lift, lift_fst_assoc, Category.id_comp, lift_snd, comp_lift, Category.comp_id,
        MonObj.comp_one] }

variable (H Λ₀ X) in
/-- Every `X//Λ₀ → X//(Λ₀ ⋉ H)` exists, with no descent: `inlInducedMap`, `P ↦ P ⊗ H`. -/
theorem nonempty_semidirectInclusion : Nonempty (SemidirectInclusion H Λ₀ X) :=
  ⟨inlInducedMap⟩

/-- Degenerate case `q = 𝟙 X`: `P → P ×^{Λ₀} Λ → X` is `α` on every object of `X//Λ₀`. -/
theorem SemidirectInclusion.incl_orbit_eq (s : SemidirectInclusion H Λ₀ X)
    (a : SemidirectInclusion.Source H Λ₀ X) :
    letI := SemidirectInclusion.rightActObjRestrict H Λ₀ X
    s.incl a ≫ (s.functor.obj a).orbit = a.orbit :=
  letI := SemidirectInclusion.rightActObjRestrict H Λ₀ X
  (s.incl_orbit a).trans (Category.comp_id _)

/-- The presentations commute with `X//Λ₀ → X//Λ`: for every `s` and `f : U ⟶ X` there is a map
`q_Λ(f) ⟶ s(q_{Λ₀}(f))` over `𝟙 U`, `(u, g) ↦ incl(u, 1) g`; no descent is needed. -/
theorem SemidirectInclusion.nonempty_orbitPoint_hom (s : SemidirectInclusion H Λ₀ X)
    {U : Over S} (f : U ⟶ X) :
    letI := SemidirectInclusion.rightActObjRestrict H Λ₀ X
    Nonempty (orbitPoint (semidirectProduct H Λ₀).X f ⟶ s.functor.obj (orbitPoint Λ₀ f)) := by
  let _ := SemidirectInclusion.rightActObjRestrict H Λ₀ X
  set a := orbitPoint Λ₀ f
  set b := s.functor.obj a
  have hU : b.base = U := Functor.congr_obj s.functor_comp_toBase a
  let _ := RightActObj.prodRight U (semidirectProduct H Λ₀).X
  have act_eq {T : Over S} (x : T ⟶ U ⊗ (semidirectProduct H Λ₀).X)
      (g : T ⟶ (semidirectProduct H Λ₀).X) :
      lift x g ≫ RightActObj.act = lift (x ≫ fst U _) ((x ≫ snd U _) * g) := by
    change lift x g ≫ lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) = _
    simp only [comp_lift, MonObj.comp_mul, lift_fst_assoc, lift_snd]
  obtain ⟨j, hproj, horb⟩ : ∃ j : U ⊗ Λ₀ ⟶ b.tot, j ≫ b.proj = fst U Λ₀ ≫ eqToHom hU.symm ∧
      j ≫ b.orbit = lift (fst U Λ₀ ≫ f) (snd U Λ₀) ≫ RightActObj.act :=
    ⟨s.incl a, s.incl_proj a, (s.incl_orbit a).trans (Category.comp_id _)⟩
  let i : U ⊗ (semidirectProduct H Λ₀).X ⟶ U ⊗ Λ₀ := lift (fst U _) 1
  let t : U ⊗ (semidirectProduct H Λ₀).X ⟶ b.tot := lift (i ≫ j) (snd U _) ≫ RightActObj.act
  refine ⟨Hom.mk (eqToHom hU.symm) t ?_ ?_ ?_⟩
  · change fst U _ ≫ eqToHom hU.symm = (lift (i ≫ j) (snd U _) ≫ RightActObj.act) ≫ b.proj
    rw [Category.assoc, b.proj_act, lift_fst_assoc, Category.assoc, hproj, lift_fst_assoc]
  · intro T (x : T ⟶ U ⊗ _) g
    change (lift x g ≫ RightActObj.act) ≫ t = lift (x ≫ t) (g ≫ 𝟙 _) ≫ RightActObj.act
    rw [act_eq, Category.comp_id]
    have hi : lift (x ≫ fst U _) ((x ≫ snd U _) * g) ≫ i = x ≫ i := by
      rw [comp_lift, comp_lift, lift_fst, MonObj.comp_one, MonObj.comp_one]
    change lift _ _ ≫ lift (i ≫ j) (snd U _) ≫ RightActObj.act =
      lift (x ≫ lift (i ≫ j) (snd U _) ≫ RightActObj.act) g ≫ RightActObj.act
    rw [comp_lift_assoc, ← Category.assoc _ i, hi, lift_snd, RightActObj.act_mul]
    simp only [comp_lift_assoc, Category.assoc]
  · have hi : i ≫ lift (fst U Λ₀ ≫ f) (snd U Λ₀) ≫ RightActObj.act = fst U _ ≫ f := by
      rw [comp_lift_assoc, lift_fst_assoc, lift_snd, restrict_act_eq, MonObj.one_comp,
        RightActObj.act_one]
    change (lift (i ≫ j) (snd U _) ≫ RightActObj.act) ≫ b.orbit =
      lift (fst U _ ≫ f) (snd U _) ≫ RightActObj.act
    rw [b.isEquivariant_orbit, Category.comp_id, Category.assoc, horb, hi]

end SemidirectInclusion

/-- The trivial action `g^u = g` of `H` on `N` by automorphisms (`N ⋉ H = N × H`). -/
@[instance_reducible]
noncomputable def rightMulDistribModObjTrivial (H N : Over S) [GrpObj H] [GrpObj N] :
    RightMulDistribModObj H N where
  act := fst N H
  act_one _ := lift_fst _ _
  act_mul _ _ _ := by simp only [lift_fst]
  mul_act _ _ _ := by simp only [lift_fst]

/-- `Spec ℤ`. -/
noncomputable abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹]` over `Spec ℤ` (Mathlib's Hopf
algebra). -/
noncomputable abbrev Gm : Over specZ := (Spec (CommRingCat.of (LaurentPolynomial ℤ))).asOver specZ

open RightMulDistribModObj in
/-- The induced map `B𝔾ₘ → B(𝔾ₘ × 𝔾ₘ)` along the product inclusion `inl : 𝔾ₘ ⟶ 𝔾ₘ ⋉ 𝔾ₘ` (trivial
action) over `Spec ℤ`: `P ↦ P ×^{𝔾ₘ} (𝔾ₘ × 𝔾ₘ) = P ×_S 𝔾ₘ`, a `SemidirectInclusion` whose target
group is not trivial. -/
noncomputable def gmInducedMap :
    letI := rightMulDistribModObjTrivial Gm Gm
    letI := SemidirectInclusion.rightActObjRestrict Gm Gm (𝟙_ (Over specZ))
    InducedMap (inl Gm Gm).hom.hom (𝟙 (𝟙_ (Over specZ))) :=
  letI := rightMulDistribModObjTrivial Gm Gm
  inlInducedMap

/-- The trivial `𝔾ₘ`-torsor `𝔾ₘ ×_S 𝔾ₘ → 𝔾ₘ` over `U = 𝔾ₘ`, an object of `B𝔾ₘ = S ×_{𝔾ₘ} E𝔾ₘ`
over `S = Spec ℤ` (the image of `𝔾ₘ → S` under the presentation `q : S → B𝔾ₘ`); the group `𝔾ₘ`
acting is not trivial and the base `𝔾ₘ` is not `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Example 3.2.
Catalogue: ht-con-homotopy-orbit-stack-x-e-of-a-group-scheme-action. -/
noncomputable def bGm_prepWitness : HomotopyOrbit Gm (𝟙_ (Over specZ)) :=
  orbitPoint Gm (toUnit Gm)

/-- The tautological automorphism of the trivial `𝔾ₘ`-torsor over `𝔾ₘ`: left multiplication by
the universal point `𝟙 𝔾ₘ`, i.e. `(u, g) ↦ (u, u g)`. It is not the identity: `B𝔾ₘ` has
automorphism sheaf `𝔾ₘ`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Example 3.2.
Catalogue: ht-con-homotopy-orbit-stack-x-e-of-a-group-scheme-action. -/
noncomputable def gmAut_prepWitness : Hom bGm_prepWitness bGm_prepWitness :=
  Hom.mk (𝟙 Gm) (lift (fst Gm Gm) ((fst Gm Gm ≫ 𝟙 Gm) * snd Gm Gm))
    ((Category.comp_id _).trans (lift_fst _ _).symm)
    (by
      rintro T (x : T ⟶ Gm ⊗ Gm) k
      show (lift x k ≫ lift (fst (Gm ⊗ Gm) Gm ≫ fst Gm Gm)
          ((fst (Gm ⊗ Gm) Gm ≫ snd Gm Gm) * snd (Gm ⊗ Gm) Gm)) ≫
          lift (fst Gm Gm) ((fst Gm Gm ≫ 𝟙 Gm) * snd Gm Gm) =
        lift (x ≫ lift (fst Gm Gm) ((fst Gm Gm ≫ 𝟙 Gm) * snd Gm Gm)) (k ≫ 𝟙 Gm) ≫
          lift (fst (Gm ⊗ Gm) Gm ≫ fst Gm Gm) ((fst (Gm ⊗ Gm) Gm ≫ snd Gm Gm) * snd (Gm ⊗ Gm) Gm)
      apply hom_ext <;> simp [MonObj.comp_mul, mul_assoc])
    (toUnit_unique _ _)

end AlgebraicGeometry.Scheme.HomotopyOrbit

namespace SSet

/-- Degenerate case: the homotopy orbits of an empty set have no vertices. -/
theorem homotopyOrbit_isEmpty_zero (Λ X : Type u) [Group Λ] [MulAction Λᵐᵒᵖ X] [IsEmpty X] :
    IsEmpty ((homotopyOrbit Λ X) _⦋0⦌) :=
  ⟨fun s => IsEmpty.false (α := X) (Sigma.snd
    ((s : ComposableArrows (ActionCategory Λᵐᵒᵖ X) 0).obj 0 : Σ _ : SingleObj Λᵐᵒᵖ, X))⟩

/-- For `g ≠ 1` acting on a point, `X ×_Λ EΛ = BΛ` has two distinct edges (`1` and `g`). -/
theorem homotopyOrbit_punit_exists_ne {Λ : Type} [Group Λ] {g : Λ} (hg : g ≠ 1) :
    ∃ s t : (homotopyOrbit Λ PUnit) _⦋1⦌, s ≠ t := by
  let o : ActionCategory Λᵐᵒᵖ PUnit := ActionCategory.objEquiv Λᵐᵒᵖ PUnit PUnit.unit
  let e : o ⟶ o := Subtype.mk (MulOpposite.op g) rfl
  refine ⟨ComposableArrows.mk₁ (𝟙 o), ComposableArrows.mk₁ e, fun h => hg ?_⟩
  have h2 := congrArg (fun s : ComposableArrows (ActionCategory Λᵐᵒᵖ PUnit) 1 =>
    ((ActionCategory.π Λᵐᵒᵖ PUnit).map s.hom : Λᵐᵒᵖ)) h
  have h3 : Subtype.val (𝟙 o) = MulOpposite.op g := h2
  rw [ActionCategory.id_val] at h3
  exact MulOpposite.op_injective (h3.symm.trans MulOpposite.op_one.symm)

end SSet

namespace CategoryTheory.Pseudofunctor

open AlgebraicGeometry

/-- The constant pseudofunctor on `Over X` with fibre `C` (every pull-back the identity). -/
abbrev constStackOverScheme (X : Scheme.{u}) (C : Cat.{0, 0}) :
    LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const (Over X)ᵒᵖ).obj C).toPseudofunctor'

/-- Non-instance: the empty stack over an affine scheme is not a gerbe (condition (ii) fails). -/
theorem not_isGerbe_empty (X : Scheme.{u}) [IsAffine X] :
    ¬ (constStackOverScheme X (Cat.of (Discrete PEmpty.{1}))).IsGerbe := by
  intro h
  obtain ⟨V, f, -, -, -, ⟨x⟩⟩ :=
    h.locallyNonempty (U := Over.mk (𝟙 X)) (inferInstanceAs (IsAffine X))
  exact (x : Discrete PEmpty).as.elim

/-- Non-instance: the constant two-point stack is not a gerbe (condition (i) fails). -/
theorem not_isGerbe_bool (X : Scheme.{u}) [IsAffine X] :
    ¬ (constStackOverScheme X (Cat.of (Discrete Bool))).IsGerbe := by
  intro h
  obtain ⟨V, f, -, -, -, ⟨e⟩⟩ := h.locallyIso (U := Over.mk (𝟙 X))
    (inferInstanceAs (IsAffine X)) (⟨true⟩ : Discrete Bool) ⟨false⟩
  exact absurd (Discrete.eq_of_hom (X := ⟨true⟩) (Y := ⟨false⟩) e.hom) (by decide)

/-- Non-instance: a section alone does not make a neutral gerbe (the two-point stack). -/
theorem not_isNeutralGerbe_bool (X : Scheme.{u}) [IsAffine X] :
    Nonempty ((constStackOverScheme X (Cat.of (Discrete Bool))).obj (.mk (op (Over.mk (𝟙 X))))) ∧
      ¬ (constStackOverScheme X (Cat.of (Discrete Bool))).IsNeutralGerbe :=
  ⟨⟨(⟨true⟩ : Discrete Bool)⟩, fun h => not_isGerbe_bool X h.toIsGerbe⟩

/-- A neutral gerbe has an object over every `U → X` (pull back the section). -/
theorem IsNeutralGerbe.nonempty_obj {X : Scheme.{u}} (F : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat)
    [F.IsNeutralGerbe] (U : Over X) : Nonempty (F.obj (.mk (op U))) := by
  obtain ⟨s⟩ := IsNeutralGerbe.nonempty_section (F := F)
  exact ⟨(F.map (Over.homMk U.hom : U ⟶ Over.mk (𝟙 X)).op.toLoc).toFunctor.obj s⟩

/-- Any two objects of `Discrete PUnit` are equal. -/
theorem discretePUnit_obj_eq (a b : Discrete PUnit.{1}) : a = b :=
  Discrete.ext (Subsingleton.elim _ _)

/-- Any two parallel morphisms of `Discrete PUnit` are equal. -/
theorem discretePUnit_hom_eq {a b : Discrete PUnit.{1}} (f g : a ⟶ b) : f = g := by
  rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl

/-- The constant one-point stack `X → X` is an fpqc stack: every descent datum is the unique one. -/
theorem constStackOverScheme_punit_isStack (X : Scheme.{u}) :
    (constStackOverScheme X (Cat.of (Discrete PUnit.{1}))).IsStack
      (Scheme.fpqcTopology.over X) :=
  IsStack.of_isStackFor fun U R _ => by
    rw [isStackFor_iff]
    have : ((constStackOverScheme X (Cat.of (Discrete PUnit.{1}))).toDescentData
        (fun (f : R.arrows.category) ↦ f.obj.hom)).Full :=
      ⟨fun {a b} ψ => ⟨𝟙 a, DescentData.hom_ext fun _ => discretePUnit_hom_eq _ _⟩⟩
    have : ((constStackOverScheme X (Cat.of (Discrete PUnit.{1}))).toDescentData
        (fun (f : R.arrows.category) ↦ f.obj.hom)).Faithful :=
      ⟨fun {_ _} {f g} _ => discretePUnit_hom_eq f g⟩
    have : ((constStackOverScheme X (Cat.of (Discrete PUnit.{1}))).toDescentData
        (fun (f : R.arrows.category) ↦ f.obj.hom)).EssSurj :=
      ⟨fun D => ⟨⟨PUnit.unit⟩, ⟨DescentData.isoMk (fun _ => Iso.refl _)
        (fun _ _ _ _ _ _ _ _ => discretePUnit_hom_eq _ _)⟩⟩⟩
    exact { }

/-- Degenerate case: the constant one-point stack over `Spec ℤ` is a neutral gerbe, the trivial
gerbe `X → X` (`B` of the trivial group, with its unique section). -/
theorem isNeutralGerbe_point :
    (constStackOverScheme (Spec (CommRingCat.of ℤ)) (Cat.of (Discrete PUnit.{1}))).IsNeutralGerbe
    where
  toIsStack := constStackOverScheme_punit_isStack _
  isGroupoid _ := inferInstanceAs (IsGroupoid (Discrete PUnit.{1}))
  locallyIso {U} hU _ _ := ⟨U, 𝟙 U, hU, show Flat (𝟙 U.left) from inferInstance,
    show Surjective (𝟙 U.left) from inferInstance, ⟨eqToIso (discretePUnit_obj_eq _ _)⟩⟩
  locallyNonempty {U} hU := ⟨U, 𝟙 U, hU, show Flat (𝟙 U.left) from inferInstance,
    show Surjective (𝟙 U.left) from inferInstance, ⟨⟨PUnit.unit⟩⟩⟩
  nonempty_section := ⟨⟨PUnit.unit⟩⟩

/-- Degenerate case: the constant one-point stack over `Spec ℤ` is a gerbe (the trivial gerbe). -/
theorem isGerbe_point :
    (constStackOverScheme (Spec (CommRingCat.of ℤ)) (Cat.of (Discrete PUnit.{1}))).IsGerbe :=
  isNeutralGerbe_point.toIsGerbe

end CategoryTheory.Pseudofunctor

