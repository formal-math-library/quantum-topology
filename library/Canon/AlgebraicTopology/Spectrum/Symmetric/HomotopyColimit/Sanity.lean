import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyColimit

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Simplicial Limits

universe u

namespace SSet.SymmetricSpectrum.HomotopyColimitSanity

variable {X : SSet.SymmetricSpectrum.{u}} (P : FreeSkeleta X)

/-- `i_m : F_m X_m → X` is adjoint to the identity: along the unit `X_m → (F_m X_m)_m` its level
`m` is the identity of `X_m`.
Catalogue: ht-con-comparison-map-from-the-homotopy-colimit-of-semifree-skeleta. -/
theorem unit_incl (m : ℕ) : (P.free m).unit ≫ Hom.app (P.incl m) m = 𝟙 (X.X m) :=
  (P.free m).unit_desc _ _ _

/-- The square of symmetric spectra formed by `F_{m+1}σ_m`, `λ_m`, `i_{m+1}` and `i_m` commutes:
`i_{m+1} ∘ F_{m+1}σ_m = i_m ∘ λ_m : F_{m+1}(X_m ∧ S¹) → X`.
Catalogue: ht-con-comparison-map-from-the-homotopy-colimit-of-semifree-skeleta. -/
theorem freeStructureMap_incl (m : ℕ) :
    P.freeStructureMap m ≫ P.incl (m + 1) = P.lam m ≫ P.incl m := by
  refine (P.freeSmash m).hom_ext _ _ ?_
  have h1 : (P.freeSmash m).unit ≫ Hom.app (P.freeStructureMap m) (m + 1) =
      X.σ m ≫ (P.free (m + 1)).unit := (P.freeSmash m).unit_desc _ _ _
  have h2 : (P.freeSmash m).unit ≫ Hom.app (P.lam m) (m + 1) =
      ((P.free m).unit ▷ Δ[1]) ≫ (P.free m).obj.σ m := (P.freeSmash m).unit_desc _ _ _
  change (P.freeSmash m).unit ≫ Hom.app (P.freeStructureMap m) (m + 1) ≫
      Hom.app (P.incl (m + 1)) (m + 1) =
    (P.freeSmash m).unit ≫ Hom.app (P.lam m) (m + 1) ≫ Hom.app (P.incl m) (m + 1)
  rw [reassoc_of% h1, reassoc_of% h2, unit_incl, Category.comp_id, Hom.σ (P.incl m) m,
    ← comp_whiskerRight_assoc, unit_incl, id_whiskerRight, Category.id_comp]

variable {D : Type*} [Category* D] (L : SSet.SymmetricSpectrum.{u} ⥤ D)
  [L.IsLocalization stableEquivalences] (hlam : ∀ m, IsStableEquivalence (P.lam m))

/-- In `SHC`, `γ(i_{m+1}) ∘ j_m = γ(i_m)` for `j_m = γ(F_{m+1}σ_m) ∘ γ(λ_m)⁻¹`.
Catalogue: ht-con-comparison-map-from-the-homotopy-colimit-of-semifree-skeleta. -/
theorem transition_incl (m : ℕ) :
    P.transition L hlam m ≫ L.map (P.incl (m + 1)) = L.map (P.incl m) := by
  rw [FreeSkeleta.transition, Category.assoc, ← L.map_comp, freeStructureMap_incl, L.map_comp,
    Localization.isoOfHom_inv_hom_id_assoc]

/-- A comparison map `j` is compatible with the sequence: `j ∘ φ_{m+1} ∘ j_m = j ∘ φ_m`, since
both sides are `γ(i_m)`.
Catalogue: ht-con-comparison-map-from-the-homotopy-colimit-of-semifree-skeleta. -/
theorem isComparison_transition {Z : D} {φ : ∀ m, L.obj (P.free m).obj ⟶ Z}
    {j : Z ⟶ L.obj X} (h : P.IsComparison L φ j) (m : ℕ) :
    P.transition L hlam m ≫ φ (m + 1) ≫ j = φ m ≫ j := by
  rw [h (m + 1), h m, transition_incl]

/-- For every homotopy colimit `(Z, φ_m)` of the sequence `j_m` in a pretriangulated `SHC` there
is a (not necessarily unique) comparison map `j : Z → X` with `j ∘ φ_m = γ(i_m)` for all `m`.
Catalogue: ht-con-comparison-map-from-the-homotopy-colimit-of-semifree-skeleta. -/
theorem exists_isComparison_of_isHomotopyColimit [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasCoproduct fun m => L.obj (P.free m).obj] {Z : D} (φ : ∀ m, L.obj (P.free m).obj ⟶ Z)
    (hφ : Pretriangulated.IsHomotopyColimit (P.transition L hlam) φ) :
    ∃ j : Z ⟶ L.obj X, P.IsComparison L φ j := by
  obtain ⟨δ, hT⟩ := hφ
  obtain ⟨j, hj⟩ := Pretriangulated.Triangle.yoneda_exact₂ _ hT
    (Limits.Sigma.desc fun m => L.map (P.incl m)) (by
      refine Limits.Sigma.hom_ext _ _ fun m => ?_
      change Limits.Sigma.ι (fun m => L.obj (P.free m).obj) m ≫
          Pretriangulated.sequenceOneSubShift (P.transition L hlam) ≫
            Limits.Sigma.desc (fun m => L.map (P.incl m)) =
        Limits.Sigma.ι (fun m => L.obj (P.free m).obj) m ≫ 0
      rw [← Category.assoc, Pretriangulated.ι_sequenceOneSubShift]
      simp only [Preadditive.sub_comp, Category.assoc, Limits.Sigma.ι_desc, transition_incl,
        sub_self, comp_zero])
  change Limits.Sigma.desc _ = Limits.Sigma.desc φ ≫ j at hj
  refine ⟨j, ?_⟩
  intro m
  exact (congrArg (· ≫ j) (Limits.Sigma.ι_desc φ m)).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (Limits.Sigma.ι (fun m => L.obj (P.free m).obj) m ≫ ·) hj).symm.trans
      (Limits.Sigma.ι_desc (fun m => L.map (P.incl m)) m)))

/-- A morphism out of the trivial spectrum `∗` is unique (each level is the basepoint). -/
theorem trivial_hom_ext {Y : SSet.SymmetricSpectrum.{u}} (f f' : trivial.{u} ⟶ Y) : f = f' :=
  Hom.ext (funext fun n => (Category.id_comp (Hom.app f n)).symm.trans
    (((Hom.base f n).trans (Hom.base f' n).symm).trans (Category.id_comp (Hom.app f' n))))

/-- `F_m ∗ = ∗`, with unit the identity of the point. -/
def trivialFree (m : ℕ) : FreeSpectrum m (trivial.{u}.X m) (basepointCollapse trivial.{u} m) where
  obj := trivial
  unit := 𝟙 _
  collapses_unit _ := toUnit_unique _ _
  desc Y _ _ := fromTrivial Y
  unit_desc Y g hg := by
    have h : 𝟙 _ ≫ g = toUnit (𝟙_ SSet.{u}) ≫ Y.base m := hg ()
    exact (Category.id_comp _).trans (((Category.id_comp g).symm.trans h).trans
      ((congrArg (· ≫ Y.base m) toUnit_unit).trans (Category.id_comp _))).symm
  hom_ext f f' _ := trivial_hom_ext f f'

/-- `F_{m+1}(∗ ∧ S¹) = ∗`. -/
def trivialFreeSmash (m : ℕ) :
    FreeSpectrum (m + 1) (trivial.{u}.X m ⊗ Δ[1]) (smashCircleCollapse trivial.{u} m) where
  obj := trivial
  unit := toUnit _
  collapses_unit _ := toUnit_unique _ _
  desc Y _ _ := fromTrivial Y
  unit_desc Y g hg := by
    have h : (𝟙 (𝟙_ SSet.{u}) ▷ Δ[1]) ≫ g = toUnit _ ≫ Y.base (m + 1) := hg true
    exact ((Category.id_comp g).symm.trans
      ((congrArg (· ≫ g) (id_whiskerRight (𝟙_ SSet.{u}) Δ[1])).symm.trans h)).symm
  hom_ext f f' _ := trivial_hom_ext f f'

/-- Degenerate case: the trivial spectrum `∗` has free skeleta (`F_m ∗ = ∗ = F_{m+1}(∗ ∧ S¹)`),
so `FreeSkeleta` is inhabited and its laws are consistent.
Catalogue: ht-con-comparison-map-from-the-homotopy-colimit-of-semifree-skeleta. -/
theorem nonempty_freeSkeleta_trivial : Nonempty (FreeSkeleta trivial.{u}) :=
  ⟨⟨trivialFree, trivialFreeSmash⟩⟩

end SSet.SymmetricSpectrum.HomotopyColimitSanity

namespace SSet.SymmetricSpectrum.HomotopyColimitSanity.FreeModel

noncomputable section

instance (k : SimplexCategoryᵒᵖ) : Subsingleton ((𝟙_ SSet.{u}).obj k) := ⟨fun _ _ => rfl⟩

/-- Transport a simplex along an equality of levels. -/
def castX (Y : SSet.SymmetricSpectrum.{u}) {p r : ℕ} (h : p = r) {k : SimplexCategoryᵒᵖ}
    (x : (Y.X p).obj k) : (Y.X r).obj k :=
  h ▸ x

/-- Elementwise form of an equation of maps of simplicial sets. -/
theorem el {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    f.app k x = g.app k x := by rw [h]

/-- Elementwise naturality of a map of simplicial sets. -/
theorem nat_el {X Y : SSet.{u}} (φ : X ⟶ Y) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : X.obj k) : Y.map θ (φ.app k x) = φ.app k' (X.map θ x) :=
  (NatTrans.naturality_apply φ θ x).symm

/-- Iterated structure maps are natural. -/
theorem iter_map (E : SSet.SymmetricSpectrum.{u}) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (n : ℕ) : ∀ (m : ℕ) (x : (E.X n).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    (E.X (n + m)).map θ (iterStructureMap E.σ n k m x v) =
      iterStructureMap E.σ n k' m ((E.X n).map θ x)
        (fun i => (Δ[1] : SSet.{u}).map θ (v i)) := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m iht =>
    intro x v
    have ih := iht x (Fin.init v)
    change (E.X (n + m + 1)).map θ ((E.σ (n + m)).app k ⟨_, _⟩) =
      (E.σ (n + m)).app k' ⟨_, _⟩
    refine (nat_el (E.σ (n + m)) θ _).trans ?_
    exact congrArg
      (fun y => (E.σ (n + m)).app k' ⟨y, (Δ[1] : SSet.{u}).map θ (v (Fin.last m))⟩) ih

/-- Maps of spectra commute with iterated structure maps. -/
theorem hom_iter {E F : SSet.SymmetricSpectrum.{u}} (h : E ⟶ F) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) :
    ∀ (m : ℕ) (x : (E.X n).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    (Hom.app h (n + m)).app k (iterStructureMap E.σ n k m x v) =
      iterStructureMap F.σ n k m ((Hom.app h n).app k x) v := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m iht =>
    intro x v
    have ih := iht x (Fin.init v)
    have e := el (Hom.σ h (n + m)) k
      ⟨iterStructureMap E.σ n k m x (Fin.init v), v (Fin.last m)⟩
    change (Hom.app h (n + m + 1)).app k ((E.σ (n + m)).app k ⟨_, _⟩) =
      (F.σ (n + m)).app k ⟨_, _⟩
    refine e.trans ?_
    exact congrArg (fun y => (F.σ (n + m)).app k ⟨y, v (Fin.last m)⟩) ih

/-- The action of a product, elementwise. -/
theorem act_mul_apply (Y : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ δ : Equiv.Perm (Fin n))
    (k : SimplexCategoryᵒᵖ) (x : (Y.X n).obj k) :
    (Y.act n (γ * δ)).hom.app k x = (Y.act n γ).hom.app k ((Y.act n δ).hom.app k x) := by
  rw [map_mul]
  rfl

/-- The identity permutation acts trivially, elementwise. -/
theorem act_one_apply (Y : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (Y.X n).obj k) : (Y.act n 1).hom.app k x = x := by
  rw [map_one]
  rfl

/-- `X.map (𝟙 k)` is the identity, elementwise. -/
theorem map_id_el (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    X.map (𝟙 k) x = x := by
  simp

/-- `X.map (θ ≫ θ')`, elementwise. -/
theorem map_comp_el (X : SSet.{u}) {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'')
    (x : X.obj k) : X.map (θ ≫ θ') x = X.map θ' (X.map θ x) := by
  simp

/-- The `k`-simplices of `Δ[1]`. -/
abbrev Int1 (k : SimplexCategoryᵒᵖ) : Type u := (Δ[1] : SSet.{u}).obj k

variable (n : ℕ) (K : SSet.{u}) {ι : Type} (a : ι → Σ A : SSet.{u}, A ⟶ K)

/-- A generating simplex of level `N` of `F_n(K/A)`: the basepoint, or `γ · σ^q(x, v)`. -/
inductive Raw (N : ℕ) (k : SimplexCategoryᵒᵖ) : Type u where
  | base (s : (𝟙_ SSet.{u}).obj k)
  | gen (q : ℕ) (h : n + q = N) (γ : Equiv.Perm (Fin N)) (x : K.obj k) (v : Fin q → Int1.{u} k)

variable {n K}

/-- The value of a generating simplex under the map induced by `g : K → Y_n`. -/
def evr {Y : SSet.SymmetricSpectrum.{u}} (g : K ⟶ Y.X n) {N : ℕ} {k : SimplexCategoryᵒᵖ}
    (t : Raw n K N k) : (Y.X N).obj k :=
  match t with
  | .base s => (Y.base N).app k s
  | .gen q h γ x v =>
    (Y.act N γ).hom.app k (castX Y h (iterStructureMap Y.σ n k q (g.app k x) v))

variable (n K) in
/-- Two generators are identified when every based map out of `K/A` agrees on them. -/
def Rel (N : ℕ) (k : SimplexCategoryᵒᵖ) (s t : Raw n K N k) : Prop :=
  ∀ (Y : SSet.SymmetricSpectrum.{u}) (g : K ⟶ Y.X n), Collapses a (Y.base n) g →
    evr g s = evr g t

/-- The simplicial operators on generating simplices. -/
def Raw.map {N : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw n K N k) : Raw n K N k' :=
  match t with
  | .base s => .base ((𝟙_ SSet.{u}).map θ s)
  | .gen q h γ x v => .gen q h γ (K.map θ x) fun i => (Δ[1] : SSet.{u}).map θ (v i)

/-- `evr g` commutes with the simplicial operators. -/
theorem evr_map {Y : SSet.SymmetricSpectrum.{u}} (g : K ⟶ Y.X n) {N : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw n K N k) :
    evr g (t.map θ) = (Y.X N).map θ (evr g t) := by
  rcases t with s | ⟨q, rfl, γ, x, v⟩
  · exact (nat_el (Y.base N) θ s).symm
  · refine Eq.trans ?_ (nat_el (Y.act (n + q) γ).hom θ _).symm
    refine congrArg (fun y => (Y.act (n + q) γ).hom.app k' y) ?_
    refine Eq.trans ?_ (iter_map Y θ n q _ v).symm
    exact congrArg (fun y => iterStructureMap Y.σ n k' q y _) (nat_el g θ x).symm

variable (n K) in
/-- Level `N` of `F_n(K/A)`. -/
def fLevel (N : ℕ) : SSet.{u} where
  obj k := Quot (Rel n K a N k)
  map θ := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.map θ)) fun s t hst =>
    Quot.sound fun Y g hg => by rw [evr_map, evr_map, hst Y g hg])
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact (Quot.sound (r := Rel n K a N k) (a := t.map (𝟙 k)) (b := t) fun Y g _ => by
      rw [evr_map, map_id_el])
  map_comp {k k' k''} θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact (Quot.sound (r := Rel n K a N k'') (a := t.map (θ ≫ θ')) (b := (t.map θ).map θ')
      fun Y g _ => by rw [evr_map, evr_map, evr_map, map_comp_el])

/-- Maps out of a level of `F_n(K/A)` are determined on generators. -/
theorem fLevel_hom_ext {N : ℕ} {Z : SSet.{u}} {f g : fLevel n K a N ⟶ Z}
    (h : ∀ k (t : Raw n K N k), f.app k (Quot.mk _ t) = g.app k (Quot.mk _ t)) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => exact h k t)

/-- The map `F_n(K/A) → Y` induced by a based `g : K → Y_n`, on simplices. -/
def evQ {Y : SSet.SymmetricSpectrum.{u}} {g : K ⟶ Y.X n} (hg : Collapses a (Y.base n) g)
    {N : ℕ} {k : SimplexCategoryᵒᵖ} (x : (fLevel n K a N).obj k) : (Y.X N).obj k :=
  Quot.lift (evr g) (fun _ _ h => h Y g hg) x

/-- Two simplices of `F_n(K/A)` agreeing under every induced map are equal. -/
theorem level_ext {N : ℕ} {k : SimplexCategoryᵒᵖ} (x y : (fLevel n K a N).obj k)
    (h : ∀ (Y : SSet.SymmetricSpectrum.{u}) (g : K ⟶ Y.X n) (hg : Collapses a (Y.base n) g),
      evQ a hg x = evQ a hg y) : x = y := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

/-- `evQ` commutes with the simplicial operators. -/
theorem evQ_map {Y : SSet.SymmetricSpectrum.{u}} {g : K ⟶ Y.X n}
    (hg : Collapses a (Y.base n) g) {N : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (fLevel n K a N).obj k) :
    evQ a hg ((fLevel n K a N).map θ x) = (Y.X N).map θ (evQ a hg x) := by
  induction x using Quot.ind with | mk t => exact evr_map g θ t

variable (n) in
/-- The basepoint of level `N`. -/
def baseF (N : ℕ) : 𝟙_ SSet.{u} ⟶ fLevel n K a N where
  app _ := TypeCat.ofHom fun s => Quot.mk _ (Raw.base s)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- `γ` acting on a generating simplex. -/
def Raw.act {N : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin N)) (t : Raw n K N k) :
    Raw n K N k :=
  match t with
  | .base s => .base s
  | .gen q h δ x v => .gen q h (γ * δ) x v

/-- `evr g` is equivariant. -/
theorem evr_act {Y : SSet.SymmetricSpectrum.{u}} (g : K ⟶ Y.X n) {N : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin N)) (t : Raw n K N k) :
    evr g (t.act γ) = (Y.act N γ).hom.app k (evr g t) := by
  cases t with
  | base s => exact (el (Y.act_base N γ) k s).symm
  | gen q h δ x v => exact act_mul_apply _ _ _ _ _ _

variable (n) in
/-- `γ` acting on level `N`. -/
def actMap (N : ℕ) (γ : Equiv.Perm (Fin N)) : fLevel n K a N ⟶ fLevel n K a N where
  app k := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.act γ)) fun s t h =>
    Quot.sound fun Y g hg => by rw [evr_act, evr_act, h Y g hg])
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => cases t <;> rfl

variable (n) in
/-- `actMap` is multiplicative. -/
theorem actMap_mul (N : ℕ) (γ δ : Equiv.Perm (Fin N)) :
    actMap n a N δ ≫ actMap n a N γ = actMap n a N (γ * δ) :=
  fLevel_hom_ext a fun k t => by
    cases t with
    | base s => rfl
    | gen q h ε x v =>
      change Quot.mk _ (Raw.gen q h (γ * (δ * ε)) x v : Raw n K N k) =
        Quot.mk _ (Raw.gen q h (γ * δ * ε) x v)
      rw [mul_assoc]

variable (n) in
/-- `actMap` is unital. -/
theorem actMap_one (N : ℕ) : actMap n a N 1 = 𝟙 _ :=
  fLevel_hom_ext a fun k t => by
    cases t with
    | base s => rfl
    | gen q h ε x v =>
      change Quot.mk _ (Raw.gen q h (1 * ε) x v : Raw n K N k) = Quot.mk _ (Raw.gen q h ε x v)
      rw [one_mul]

variable (n) in
/-- The `Σ_N`-action on level `N`. -/
def actHom (N : ℕ) : Equiv.Perm (Fin N) →* Aut (fLevel n K a N) where
  toFun γ := ⟨actMap n a N γ, actMap n a N γ⁻¹,
    by rw [actMap_mul, inv_mul_cancel, actMap_one],
    by rw [actMap_mul, mul_inv_cancel, actMap_one]⟩
  map_one' := Iso.ext (actMap_one n a N)
  map_mul' γ δ := Iso.ext (actMap_mul n a N γ δ).symm

/-- `evQ` is equivariant. -/
theorem evQ_act {Y : SSet.SymmetricSpectrum.{u}} {g : K ⟶ Y.X n}
    (hg : Collapses a (Y.base n) g) {N : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin N))
    (x : (fLevel n K a N).obj k) :
    evQ a hg ((actHom n a N γ).hom.app k x) = (Y.act N γ).hom.app k (evQ a hg x) := by
  induction x using Quot.ind with | mk t => exact evr_act g γ t

/-- The structure map on a generating simplex, `σ(γ · σ^q(x, v), s) =
`(γ + 1) · σ^{q+1}(x, v, s)`, and the basepoint to the basepoint. -/
def Raw.shift {N : ℕ} {k : SimplexCategoryᵒᵖ} (t : Raw n K N k)
    (s : (Δ[1] : SSet.{u}).obj k) : Raw n K (N + 1) k :=
  match t with
  | .base b => .base b
  | .gen q h γ x v => .gen (q + 1) (by omega) (Equiv.Perm.blockSum N 1 (γ, 1)) x
      (Fin.snoc (α := fun _ => _) v s)

/-- `evr g` commutes with the structure maps. -/
theorem evr_shift {Y : SSet.SymmetricSpectrum.{u}} (g : K ⟶ Y.X n) {N : ℕ}
    {k : SimplexCategoryᵒᵖ} (t : Raw n K N k) (s : (Δ[1] : SSet.{u}).obj k) :
    evr g (t.shift s) = (Y.σ N).app k ⟨evr g t, s⟩ := by
  rcases t with b | ⟨q, rfl, γ, x, v⟩
  · exact (el (Y.σ_base N) k ⟨b, s⟩).symm
  · have e := Y.equivariant (n + q) 1 γ 1 k
      (iterStructureMap Y.σ n k q (g.app k x) v) fun _ => s
    refine Eq.trans ?_ e.symm
    change (Y.act _ _).hom.app k ((Y.σ (n + q)).app k ⟨iterStructureMap Y.σ n k q _
      (Fin.init (Fin.snoc (α := fun _ => _) v s)),
        Fin.snoc (α := fun _ => _) v s (Fin.last q)⟩) =
        (Y.act _ _).hom.app k ((Y.σ (n + q)).app k ⟨iterStructureMap Y.σ n k q _ v, s⟩)
    rw [Fin.init_snoc, Fin.snoc_last]

variable (n) in
/-- The structure maps of `F_n(K/A)`. -/
def σF (N : ℕ) : fLevel n K a N ⊗ Δ[1] ⟶ fLevel n K a (N + 1) where
  app k := TypeCat.ofHom fun xs => Quot.lift (fun t => Quot.mk _ (t.shift xs.2))
    (fun s t h => Quot.sound fun Y g hg => by rw [evr_shift, evr_shift, h Y g hg]) xs.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
    induction x using Quot.ind with | mk t =>
    refine Quot.sound fun Y g _ => ?_
    change evr g ((t.map θ).shift _) = evr g ((t.shift s).map θ)
    rw [evr_shift, evr_map, evr_map, evr_shift]
    exact (nat_el (Y.σ N) θ (evr g t, s)).symm

/-- `evQ` commutes with the structure maps. -/
theorem evQ_σ {Y : SSet.SymmetricSpectrum.{u}} {g : K ⟶ Y.X n}
    (hg : Collapses a (Y.base n) g) {N : ℕ} {k : SimplexCategoryᵒᵖ}
    (x : (fLevel n K a N).obj k) (s : (Δ[1] : SSet.{u}).obj k) :
    evQ a hg ((σF n a N).app k ⟨x, s⟩) = (Y.σ N).app k ⟨evQ a hg x, s⟩ := by
  induction x using Quot.ind with | mk t => exact evr_shift g t s

/-- `evQ` commutes with the iterated structure maps. -/
theorem evQ_iter {Y : SSet.SymmetricSpectrum.{u}} {g : K ⟶ Y.X n}
    (hg : Collapses a (Y.base n) g) (N : ℕ) (k : SimplexCategoryᵒᵖ) :
    ∀ (m : ℕ) (x : (fLevel n K a N).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    evQ a hg (iterStructureMap (σF n a) N k m x v) =
      iterStructureMap Y.σ N k m (evQ a hg x) v := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro x v
    refine (evQ_σ a hg _ _).trans ?_
    exact congrArg (fun y => (Y.σ (N + m)).app k ⟨y, v (Fin.last m)⟩) (ih x (Fin.init v))

variable (n K) in
/-- The spectrum `F_n(K/A)`: level `N` generated by the basepoint and the simplices
`γ · σ^q(x, v)`, `n + q = N`, up to the identifications forced by every based map
`K/A → Y_n`. -/
def freeSp : SSet.SymmetricSpectrum.{u} where
  X := fLevel n K a
  base := baseF n a
  act := actHom n a
  act_base _ _ := rfl
  σ := σF n a
  σ_base _ := rfl
  σ_boundary N := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ =>
    level_ext a _ _ fun Y g hg => by
      refine (evQ_σ a hg x _).trans ?_
      refine Eq.trans ?_ ((el (Y.σ_boundary N) k ⟨evQ a hg x, b⟩).trans ?_) <;> rfl)
  equivariant N m γ τ k x w := level_ext a _ _ fun Y g hg => by
    rw [evQ_iter, evQ_act, evQ_act, evQ_iter]
    exact Y.equivariant N m γ τ k (evQ a hg x) w

/-- The generator `σ⁰(x)` of level `n` for `x ∈ K`. -/
def unitRaw {k : SimplexCategoryᵒᵖ} (x : K.obj k) : Raw n K n k :=
  .gen 0 rfl 1 x Fin.elim0

/-- `evr g` on `σ⁰(x)` is `g x`. -/
theorem evr_unit {Y : SSet.SymmetricSpectrum.{u}} (g : K ⟶ Y.X n) {k : SimplexCategoryᵒᵖ}
    (x : K.obj k) : evr g (unitRaw x) = g.app k x :=
  act_one_apply Y n k _

/-- The universal map `K → (F_n(K/A))_n`, `x ↦ σ⁰(x)`. -/
def unitF : K ⟶ (freeSp n K a).X n where
  app k := TypeCat.ofHom fun x => Quot.mk _ (unitRaw x)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => Quot.sound fun Y g _ => by
    rw [evr_map, evr_unit, evr_unit]
    exact (nat_el g θ x).symm

/-- The map `F_n(K/A) → Y` induced by a based `g : K → Y_n`. -/
def descF {Y : SSet.SymmetricSpectrum.{u}} {g : K ⟶ Y.X n} (hg : Collapses a (Y.base n) g) :
    freeSp n K a ⟶ Y where
  app _ :=
    { app _ := TypeCat.ofHom (evQ a hg)
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => evQ_map a hg θ x }
  base _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  act _ γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    evQ_act a hg γ x)
  σ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ =>
    evQ_σ a hg x s)

/-- Every non-basepoint generator is `γ · σ^q(η x, v)`. -/
theorem decomp {q : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin (n + q))) (x : K.obj k)
    (v : Fin q → (Δ[1] : SSet.{u}).obj k) :
    (Quot.mk _ (Raw.gen q rfl γ x v : Raw n K (n + q) k) : (fLevel n K a (n + q)).obj k) =
      ((freeSp n K a).act (n + q) γ).hom.app k
        (iterStructureMap (freeSp n K a).σ n k q ((unitF a).app k x) v) :=
  level_ext a _ _ fun Y g hg => by
    refine Eq.trans ?_ (evQ_act a hg γ _).symm
    refine congrArg (fun y => (Y.act (n + q) γ).hom.app k y) ?_
    refine Eq.trans ?_ (evQ_iter a hg n k q _ v).symm
    exact congrArg (fun y => iterStructureMap Y.σ n k q y v) (evr_unit g x).symm

variable (n K) in
/-- The free symmetric spectrum `F_n(K/A)` with its universal property, for every `n`,
`K` and family `aᵢ : Aᵢ → K` of collapsed pieces. -/
def freeSpectrum : FreeSpectrum n K a where
  obj := freeSp n K a
  unit := unitF a
  collapses_unit i := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun y =>
    level_ext a _ _ fun Y g hg => by
      refine Eq.trans ?_ ((evr_unit g _).trans ((el (hg i) k y).trans ?_)) <;> rfl)
  desc _ _ hg := descF a hg
  unit_desc _ g _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    evr_unit g x)
  hom_ext {Y} f f' h := by
    refine Hom.ext (funext fun N => fLevel_hom_ext a fun k t => ?_)
    rcases t with s | ⟨q, rfl, γ, x, v⟩
    · exact (el (Hom.base f N) k s).trans (el (Hom.base f' N) k s).symm
    · rw [decomp]
      refine (el (Hom.act f (n + q) γ) k _).trans
        (Eq.trans ?_ (el (Hom.act f' (n + q) γ) k _).symm)
      refine congrArg (fun y => (Y.act (n + q) γ).hom.app k y) ?_
      refine (hom_iter f n k q _ v).trans (Eq.trans ?_ (hom_iter f' n k q _ v).symm)
      exact congrArg (fun y => iterStructureMap Y.σ n k q y v) (el h k x)

end

end SSet.SymmetricSpectrum.HomotopyColimitSanity.FreeModel

namespace SSet.SymmetricSpectrum.HomotopyColimitSanity

/-- The free symmetric spectrum `F_1 S¹` in level `1` on the simplicial circle
`S¹ = Δ[1]/∂Δ[1]` (`K = Δ[1]`, the boundary `∂Δ[1]` collapsed), with its universal property:
maps `F_1 S¹ → Y` are the based maps `S¹ → Y_1`. Non-degenerate: `K = Δ[1]` is not collapsed
to the point, and `F_1 S¹` is stably the sphere spectrum.
Schwede, Symmetric spectra, Chapter II, §5, p. 258 (`F_m X_m`).
Catalogue: ht-con-comparison-map-from-the-homotopy-colimit-of-semifree-skeleta. -/
noncomputable def freeSpectrumCircle_prepWitness :
    FreeSpectrum 1 (Δ[1] : SSet.{u}) (fun _ : Unit => ⟨(∂Δ[1] : SSet.{u}), (∂Δ[1]).ι⟩) :=
  FreeModel.freeSpectrum 1 _ _

/-- The free skeleta of the sphere spectrum `S`: `F_m S^m` and `F_{m+1}(S^m ∧ S¹)` for every
`m ≥ 0`, each the free symmetric spectrum with its universal property. Non-degenerate: `S` is
not the trivial spectrum and `F_m S^m` is not `∗`.
Schwede, Symmetric spectra, Chapter II, §5, p. 258.
Catalogue: ht-con-comparison-map-from-the-homotopy-colimit-of-semifree-skeleta. -/
noncomputable def sphereFreeSkeleta_prepWitness : FreeSkeleta sphereSpectrum.{u} :=
  ⟨fun m => FreeModel.freeSpectrum m _ _, fun m => FreeModel.freeSpectrum (m + 1) _ _⟩

variable {X : SSet.SymmetricSpectrum.{u}} (P : FreeSkeleta X)

/-- The uniqueness clause `FreeSpectrum.hom_ext` of `F_m X_m` pins `i_m`: a morphism
`f : F_m X_m → X` adjoint to the identity of `X_m` equals `i_m`, by that clause. Catches a
`FreeSpectrum` without the uniqueness clause, under which `F_m X_m` (a free spectrum with junk
wedged on satisfies the other clauses), hence `i_m`, `λ_m` and `j_m`, are no longer pinned: the
statement then does not elaborate.
Catalogue: ht-con-comparison-map-from-the-homotopy-colimit-of-semifree-skeleta. -/
theorem hom_ext_eq_incl (m : ℕ) (f : (P.free m).obj ⟶ X)
    (hf : (P.free m).unit ≫ Hom.app f m = 𝟙 (X.X m)) :
    ∃ h : f = P.incl m, h = (P.free m).hom_ext f (P.incl m) (hf.trans (unit_incl P m).symm) :=
  ⟨_, rfl⟩

end SSet.SymmetricSpectrum.HomotopyColimitSanity

