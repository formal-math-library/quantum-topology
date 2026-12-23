import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DGModule.Cells

/-!
# Dg modules over varying algebras

Pairs of a dg algebra and a module over it form a category: a map is a map of algebras with a map
of modules that is semilinear over it.  The semifree modules form a full subcategory, and a map
out of one is given by values on the generators.

## Main definitions

* `DerivedGeometry.DGModuleOver k`, `DerivedGeometry.SemifreeOver k`;
* `DerivedGeometry.SemifreeModule.pushChain`: a combination pushed along maps of coefficients
  and of generators.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

variable (k) in
/-- A dg algebra with a module over it. -/
structure DGModuleOver where
  /-- The algebra. -/
  alg : DGAlgCat.{u} k
  /-- The module. -/
  module : DGModule alg

namespace DGModuleOver

/-- A map: one of algebras and a semilinear one of modules. -/
structure Hom (X Y : DGModuleOver.{u} k) where
  /-- The map of algebras. -/
  algHom : X.alg ⟶ Y.alg
  /-- The map of modules. -/
  map : X.module ⟶ Y.module.restrictScalars algHom

variable {X Y Z : DGModuleOver.{u} k}

/-- The map of modules on elements. -/
def Hom.apply (f : Hom X Y) (x : X.module.carrier) : Y.module.carrier :=
  f.map.toLinearMap x

/-- A map is semilinear. -/
theorem Hom.apply_smul (f : Hom X Y) (a : X.alg.carrier) (x : X.module.carrier) :
    f.apply (a • x) = f.algHom.toAlgHom a • f.apply x :=
  f.map.toLinearMap.map_smul a x

/-- A map respects degrees. -/
theorem Hom.apply_mem (f : Hom X Y) {n : ℤ} {x : X.module.carrier} (hx : x ∈ X.module.deg n) :
    f.apply x ∈ Y.module.deg n :=
  f.map.map_mem hx

/-- A map commutes with the differentials. -/
theorem Hom.apply_d (f : Hom X Y) (x : X.module.carrier) :
    f.apply (X.module.d x) = Y.module.d (f.apply x) :=
  f.map.map_d x

/-- A map is additive. -/
theorem Hom.apply_add (f : Hom X Y) (x y : X.module.carrier) :
    f.apply (x + y) = f.apply x + f.apply y :=
  f.map.toLinearMap.map_add x y

/-- Maps with the same map of algebras and the same values are equal. -/
theorem Hom.ext {f g : Hom X Y} (h : f.algHom = g.algHom) (h' : ∀ x, f.apply x = g.apply x) :
    f = g := by
  obtain ⟨φ, f⟩ := f
  obtain ⟨ψ, g⟩ := g
  subst h
  congr
  exact DGModule.hom_ext h'

instance : Category.{u} (DGModuleOver.{u} k) where
  Hom := Hom
  id X :=
    { algHom := 𝟙 X.alg
      map :=
        { toLinearMap :=
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          map_mem := fun hx => hx
          map_d := fun _ => rfl } }
  comp f g :=
    { algHom := f.algHom ≫ g.algHom
      map :=
        { toLinearMap :=
            { toFun := fun x => g.apply (f.apply x)
              map_add' := fun x y => (congrArg g.apply (f.apply_add x y)).trans (g.apply_add _ _)
              map_smul' := fun a x => (congrArg g.apply (f.apply_smul a x)).trans
                (g.apply_smul _ _) }
          map_mem := fun hx => g.apply_mem (f.apply_mem hx)
          map_d := fun x => (congrArg g.apply (f.apply_d x)).trans (g.apply_d _) } }
  id_comp _ := Hom.ext (Category.id_comp _) fun _ => rfl
  comp_id _ := Hom.ext (Category.comp_id _) fun _ => rfl
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) fun _ => rfl

/-- Maps with the same map of algebras and the same values are equal. -/
@[ext (iff := false)] theorem hom_ext {f g : X ⟶ Y} (h : f.algHom = g.algHom)
    (h' : ∀ x, f.apply x = g.apply x) : f = g :=
  Hom.ext h h'

@[simp] theorem id_algHom (X : DGModuleOver.{u} k) : (𝟙 X : X ⟶ X).algHom = 𝟙 X.alg := rfl

@[simp] theorem comp_algHom (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).algHom = f.algHom ≫ g.algHom := rfl

@[simp] theorem id_apply (x : X.module.carrier) : (𝟙 X : X ⟶ X).apply x = x := rfl

@[simp] theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.module.carrier) :
    (f ≫ g).apply x = g.apply (f.apply x) := rfl

/-- A map given by a semilinear additive map. -/
def homMk {X Y : DGModuleOver.{u} k} (φ : X.alg ⟶ Y.alg)
    (f : X.module.carrier →+ Y.module.carrier)
    (hsmul : ∀ a x, f (a • x) = φ.toAlgHom a • f x)
    (hmem : ∀ {n x}, x ∈ X.module.deg n → f x ∈ Y.module.deg n)
    (hd : ∀ x, f (X.module.d x) = Y.module.d (f x)) : X ⟶ Y :=
  ⟨φ, { toLinearMap := { toFun := f, map_add' := f.map_add, map_smul' := hsmul },
        map_mem := hmem, map_d := hd }⟩

@[simp] theorem homMk_apply {X Y : DGModuleOver.{u} k} (φ : X.alg ⟶ Y.alg)
    (f : X.module.carrier →+ Y.module.carrier) (hsmul hmem hd) (x : X.module.carrier) :
    (homMk φ f hsmul hmem hd).apply x = f x := rfl

end DGModuleOver

variable (k) in
/-- A dg algebra with a semifree module over it. -/
structure SemifreeOver where
  /-- The algebra. -/
  alg : DGAlgCat.{u} k
  /-- The module. -/
  module : SemifreeModule alg

/-- The underlying dg module of a semifree one. -/
noncomputable abbrev SemifreeOver.toDGModuleOver (X : SemifreeOver.{u} k) : DGModuleOver.{u} k :=
  ⟨X.alg, X.module.toDGModule⟩

noncomputable instance : Category.{u} (SemifreeOver.{u} k) where
  Hom X Y := X.toDGModuleOver ⟶ Y.toDGModuleOver
  id X := 𝟙 X.toDGModuleOver
  comp f g := f ≫ g

/-- A map out of a semifree module is known on the generators. -/
theorem DGModuleOver.hom_ext_gen {A : DGAlgCat.{u} k} {M : SemifreeModule A}
    {Y : DGModuleOver.{u} k} {f g : (⟨A, M.toDGModule⟩ : DGModuleOver.{u} k) ⟶ Y}
    (h : f.algHom = g.algHom) (h' : ∀ i, f.apply (M.gen i).val = g.apply (M.gen i).val) :
    f = g := by
  obtain ⟨φ, f⟩ := f
  obtain ⟨ψ, g⟩ := g
  change φ = ψ at h
  subst h
  exact congrArg (DGModuleOver.Hom.mk φ) (M.hom_ext h')

namespace SemifreeModule

variable {A B C : DGAlgCat.{u} k} {ι κ l : Type u}

/-- A combination with its coefficients pushed along a map of algebras and its generators along
a map of generators. -/
noncomputable def pushChain (φ : A ⟶ B) (h : ι → κ) : (ι →₀ A.carrier) →+ (κ →₀ B.carrier) :=
  (Finsupp.mapDomain.addMonoidHom h).comp
    (Finsupp.mapRange.addMonoidHom φ.toAlgHom.toRingHom.toAddMonoidHom)

variable (φ : A ⟶ B) (h : ι → κ)

@[simp] theorem pushChain_single (i : ι) (a : A.carrier) :
    pushChain φ h (Finsupp.single i a) = Finsupp.single (h i) (φ.toAlgHom a) := by
  simp [pushChain]

/-- Pushing a combination twice. -/
theorem pushChain_pushChain (ψ : B ⟶ C) (h' : κ → l) (x : ι →₀ A.carrier) :
    pushChain ψ h' (pushChain φ h x) = pushChain (φ ≫ ψ) (h' ∘ h) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i a =>
    simp only [pushChain_single]
    rfl

/-- Pushing along identities does nothing. -/
theorem pushChain_id (x : ι →₀ A.carrier) : pushChain (𝟙 A) id x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i a =>
    simp only [pushChain_single]
    rfl

/-- Pushing commutes with renaming the generators. -/
theorem pushChain_mapDomain {ι' κ' : Type u} (e : ι → ι') (e' : κ → κ') (h' : ι' → κ')
    (he : ∀ i, h' (e i) = e' (h i)) (x : ι →₀ A.carrier) :
    pushChain φ h' (Finsupp.mapDomain e x) = Finsupp.mapDomain e' (pushChain φ h x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [Finsupp.mapDomain_add, map_add, hx, hy]
  | single i a => simp [he]

/-- Pushing commutes with the differentials. -/
theorem extendD_pushChain (δ : ι → (ι →₀ A.carrier)) (δ' : κ → (κ →₀ B.carrier))
    (hδ : ∀ i, δ' (h i) = pushChain φ h (δ i)) (x : ι →₀ A.carrier) :
    extendD B δ' (pushChain φ h x) = pushChain φ h (extendD A δ x) := by
  have hsmul : ∀ (a : A.carrier) (y : ι →₀ A.carrier),
      pushChain φ h (a • y) = φ.toAlgHom a • pushChain φ h y := fun a y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    | single i b => simp [Finsupp.smul_single]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i a =>
    rw [pushChain_single, extendD_single, extendD_single, map_add, pushChain_single, φ.map_d,
      hδ, hsmul, Twist.map_twist]

/-- The combination of values of a pushed combination. -/
theorem linearCombination_pushChain {M : DGModule A} {N : DGModule B}
    (g : M ⟶ N.restrictScalars φ) {v : ι → M.carrier} {v' : κ → N.carrier}
    (hv : ∀ i, v' (h i) = g.toLinearMap (v i)) (x : ι →₀ A.carrier) :
    Finsupp.linearCombination B.carrier v' (pushChain φ h x) =
      g.toLinearMap (Finsupp.linearCombination A.carrier v x) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
    rfl
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    rfl
  | single i a =>
    rw [pushChain_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_smul, hv]
    rfl

variable {M : SemifreeModule A} {M' : SemifreeModule B}

/-- Pushing respects degrees. -/
theorem pushChain_mem (h : M.basis → M'.basis) (hdeg : ∀ i, M'.degree (h i) = M.degree i)
    {n : ℤ} {x : M.basis →₀ A.carrier} (hx : x ∈ M.degSubgroup n) :
    pushChain φ h x ∈ M'.degSubgroup n := by
  rw [← x.sum_single, Finsupp.sum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [pushChain_single]
  exact M'.single_mem (φ.map_mem (hx i)) (by rw [hdeg]; ring)

/-- The semilinear map of semifree modules given by a map of algebras and one of generators. -/
noncomputable def semilinearMap (h : M.basis → M'.basis)
    (hdeg : ∀ i, M'.degree (h i) = M.degree i)
    (hδ : ∀ i, M'.differential (h i) = pushChain φ h (M.differential i)) :
    M.toDGModule ⟶ M'.toDGModule.restrictScalars φ :=
  { toLinearMap :=
      { toFun := fun x => pushChain φ h x
        map_add' := fun x y => map_add (pushChain φ h) x y
        map_smul' := fun a x => by
          change pushChain φ h (a • (show M.basis →₀ A.carrier from x)) =
            φ.toAlgHom a • pushChain φ h x
          generalize (show M.basis →₀ A.carrier from x) = y
          induction y using Finsupp.induction_linear with
          | zero => simp
          | add y z hy hz => simp only [smul_add, map_add, hy, hz]
          | single i b => simp [Finsupp.smul_single] }
    map_mem := fun hx => pushChain_mem φ h hdeg hx
    map_d := fun x => (extendD_pushChain φ h _ _ hδ x).symm }

end SemifreeModule

end DerivedGeometry
